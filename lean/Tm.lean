import TmPat
namespace Dnr

theorem nous_append {x y : Str} : nous (x ++ y) ↔ nous x ∧ nous y := by
  unfold nous; simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc); exact h1 c hc; exact h2 c hc

theorem nous_cons {d : Char} {x : Str} : nous (d :: x) ↔ d ≠ '_' ∧ nous x := by
  unfold nous; simp

theorem nous_nil : nous ([] : Str) := by unfold nous; simp

inductive Dir | L | R deriving DecidableEq

structure Tm where
  blank : Char
  δ : Str → Char → Option (Str × Char × Dir)

structure Cfg where
  l : Str
  q : Str
  r : Str

def Cfg.enc (c : Cfg) : Str := c.l ++ '_' :: (c.q ++ '_' :: c.r)

/-- well-formed machine: names/symbols avoid the separator, state names non-empty -/
structure Tm.Wf (M : Tm) : Prop where
  blank : M.blank ≠ '_'
  tr : ∀ q a q2 b d, M.δ q a = some (q2, b, d) →
        q ≠ [] ∧ nous q ∧ q2 ≠ [] ∧ nous q2 ∧ b ≠ '_'

structure Cfg.Wf (c : Cfg) : Prop where
  hl : nous c.l
  hqn : c.q ≠ []
  hq : nous c.q
  hr : nous c.r
  hrn : c.r ≠ []

inductive Kind | ri | rb | li | lb deriving DecidableEq

def Kind.dir : Kind → Dir
  | .ri => .R | .rb => .R | .li => .L | .lb => .L

/-- reference TM semantics: the paper's four cases -/
inductive StepK (M : Tm) : Kind → Cfg → Cfg → Prop where
  | ri {q a q2 b l c r} : M.δ q a = some (q2, b, .R) →
      StepK M .ri ⟨l, q, a :: c :: r⟩ ⟨l ++ [b], q2, c :: r⟩
  | rb {q a q2 b l} : M.δ q a = some (q2, b, .R) →
      StepK M .rb ⟨l, q, [a]⟩ ⟨l ++ [b], q2, [M.blank]⟩
  | li {q a q2 b x y r} : M.δ q a = some (q2, b, .L) →
      StepK M .li ⟨x ++ [y], q, a :: r⟩ ⟨x, q2, y :: b :: r⟩
  | lb {q a q2 b r} : M.δ q a = some (q2, b, .L) →
      StepK M .lb ⟨[], q, a :: r⟩ ⟨[], q2, M.blank :: b :: r⟩

def Step (M : Tm) (c c' : Cfg) : Prop := ∃ k, StepK M k c c'

/-- DNR rules -/
structure Rule where
  re : Re
  prio : Nat
  sub : Caps → Str

def cap : Caps → Nat → Str
  | [], _ => []
  | (k, v) :: t, n => if k = n then v else cap t n

def mkRule (blank : Char) : Kind → Str → Char → Str → Char → Rule
  | .ri, q, a, q2, b => ⟨riRe q a, 3, fun cs =>
      Ptm ++ (cap cs 1 ++ b :: '_' :: (q2 ++ '_' :: (cap cs 2 ++ cap cs 3)))⟩
  | .rb, q, a, q2, b => ⟨rbRe q a, 2, fun cs =>
      Ptm ++ (cap cs 1 ++ b :: '_' :: (q2 ++ '_' :: [blank]))⟩
  | .li, q, a, q2, b => ⟨liRe q a, 3, fun cs =>
      Ptm ++ (cap cs 1 ++ '_' :: (q2 ++ '_' :: (cap cs 2 ++ b :: cap cs 3)))⟩
  | .lb, q, a, q2, b => ⟨lbRe q a, 2, fun cs =>
      Ptm ++ ('_' :: (q2 ++ '_' :: (blank :: b :: cap cs 1)))⟩

/-- the compiled rule set (membership; one rule per kind per transition) -/
def RS (M : Tm) (ρ : Rule) : Prop :=
  ∃ k q a q2 b, M.δ q a = some (q2, b, k.dir) ∧ ρ = mkRule M.blank k q a q2 b

/-- one DNR navigation step: unique highest-priority matching rule fires -/
def DStep (M : Tm) (u v : Str) : Prop :=
  ∃ ρ, RS M ρ ∧ ∃ caps, Matches ρ.re u caps ∧ ρ.sub caps = v ∧
    ∀ ρ' caps', RS M ρ' → Matches ρ'.re u caps' → ρ' = ρ ∨ ρ'.prio < ρ.prio

/-! ### Lemma 1 on well-formed encodings -/

theorem ri_enc {c : Cfg} {q : Str} {a : Char} (hq : nous q) (hc : c.Wf) {caps : Caps} :
    Matches (riRe q a) (Ptm ++ c.enc) caps ↔
      ∃ c0 r0, c.q = q ∧ c.r = a :: c0 :: r0 ∧ caps = [(1, c.l), (2, [c0]), (3, r0)] := by
  rw [matches_ri]; constructor
  · rintro ⟨l', c1, r1, hl', hu, rfl⟩
    have hu' := List.append_cancel_left hu
    unfold Cfg.enc at hu'
    obtain ⟨h1, h2⟩ := cut_unique '_' c.l l' _ _ hc.hl hl' hu'
    obtain ⟨h3, h4⟩ := cut_unique '_' c.q q _ _ hc.hq hq h2
    subst h1; exact ⟨c1, r1, h3, h4, rfl⟩
  · rintro ⟨c0, r0, hq', hr, rfl⟩
    refine ⟨c.l, c0, r0, hc.hl, ?_, rfl⟩
    unfold Cfg.enc; rw [hq', hr]

theorem rb_enc {c : Cfg} {q : Str} {a : Char} (hq : nous q) (hc : c.Wf) {caps : Caps} :
    Matches (rbRe q a) (Ptm ++ c.enc) caps ↔
      c.q = q ∧ c.r = [a] ∧ caps = [(1, c.l)] := by
  rw [matches_rb]; constructor
  · rintro ⟨l', hl', hu, rfl⟩
    have hu' := List.append_cancel_left hu
    unfold Cfg.enc at hu'
    obtain ⟨h1, h2⟩ := cut_unique '_' c.l l' _ _ hc.hl hl' hu'
    obtain ⟨h3, h4⟩ := cut_unique '_' c.q q _ _ hc.hq hq h2
    subst h1; exact ⟨h3, h4, rfl⟩
  · rintro ⟨hq', hr, rfl⟩
    refine ⟨c.l, hc.hl, ?_, rfl⟩
    unfold Cfg.enc; rw [hq', hr]

theorem li_enc {c : Cfg} {q : Str} {a : Char} (hq : nous q) (hc : c.Wf) {caps : Caps} :
    Matches (liRe q a) (Ptm ++ c.enc) caps ↔
      ∃ x y z, c.l = x ++ [y] ∧ c.q = q ∧ c.r = a :: z ∧
        caps = [(1, x), (2, [y]), (3, z)] := by
  rw [matches_li]; constructor
  · rintro ⟨x, y, z, hx, hu, rfl⟩
    have hu' := List.append_cancel_left hu
    unfold Cfg.enc at hu'
    by_cases hy : y = '_'
    · exfalso
      subst hy
      have e : x ++ '_' :: '_' :: (q ++ '_' :: a :: z) = c.l ++ '_' :: (c.q ++ '_' :: c.r) := by
        simpa using hu'.symm
      obtain ⟨h1, h2⟩ := cut_unique '_' x c.l _ _ hx hc.hl e
      cases hcq : c.q with
      | nil => exact hc.hqn hcq
      | cons d ds =>
        rw [hcq] at h2
        simp at h2
        exact hc.hq d (by rw [hcq]; simp) h2.1.symm
    · have hxy : nous (x ++ [y]) := nous_append.mpr ⟨hx, by unfold nous; simpa using hy⟩
      have e : (x ++ [y]) ++ '_' :: (q ++ '_' :: a :: z) = c.l ++ '_' :: (c.q ++ '_' :: c.r) := by
        simpa using hu'.symm
      obtain ⟨h1, h2⟩ := cut_unique '_' (x ++ [y]) c.l _ _ hxy hc.hl e
      obtain ⟨h3, h4⟩ := cut_unique '_' q c.q _ _ hq hc.hq h2
      exact ⟨x, y, z, h1.symm, h3.symm, h4.symm, rfl⟩
  · rintro ⟨x, y, z, hl, hq', hr, rfl⟩
    refine ⟨x, y, z, ?_, ?_, rfl⟩
    · have := hc.hl; rw [hl] at this; exact (nous_append.mp this).1
    · unfold Cfg.enc; rw [hl, hq', hr]; simp

theorem lb_enc {c : Cfg} {q : Str} {a : Char} (hq : nous q) (hc : c.Wf) {caps : Caps} :
    Matches (lbRe q a) (Ptm ++ c.enc) caps ↔
      ∃ z, c.l = [] ∧ c.q = q ∧ c.r = a :: z ∧ caps = [(1, z)] := by
  rw [matches_lb]; constructor
  · rintro ⟨z, hu, rfl⟩
    have hu' := List.append_cancel_left hu
    unfold Cfg.enc at hu'
    cases hl : c.l with
    | cons d ds =>
      exfalso
      rw [hl] at hu'; simp at hu'
      exact hc.hl d (by rw [hl]; simp) hu'.1
    | nil =>
      rw [hl] at hu'; simp at hu'
      obtain ⟨h3, h4⟩ := cut_unique '_' c.q q _ _ hc.hq hq (by simpa using hu')
      exact ⟨z, rfl, h3, h4, rfl⟩
  · rintro ⟨z, hl, hq', hr, rfl⟩
    refine ⟨z, ?_, rfl⟩
    unfold Cfg.enc; rw [hl, hq', hr]; simp

end Dnr
