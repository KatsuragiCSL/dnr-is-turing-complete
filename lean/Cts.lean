import Thm1
namespace Dnr

/-- binary strings -/
def Bin (w : Str) : Prop := ∀ c ∈ w, c = '0' ∨ c = '1'
def nosl (w : Str) : Prop := ∀ c ∈ w, c ≠ '/'

def binC : Re := .cls (fun c => c == '0' || c == '1')
def notSl : Re := .cls (fun c => c != '/')

theorem star_binC {w : Str} {c : Caps} : Matches (.star binC) w c ↔ c = [] ∧ Bin w := by
  unfold binC Bin; rw [matches_star_cls]; simp

theorem star_notSl {w : Str} {c : Caps} : Matches (.star notSl) w c ↔ c = [] ∧ nosl w := by
  unfold notSl nosl; rw [matches_star_cls]; simp

def Pc : Str := "http://127.0.0.1/cts/".toList

/-- `^P([01]*),([^/]*)/b([01]*)$` -/
def creRe (b : Char) : Re :=
  .seq (.lit Pc) (.seq (.grp 1 (.star binC)) (.seq (.lit [','])
    (.seq (.grp 2 (.star notSl)) (.seq (.lit ['/', b]) (.grp 3 (.star binC))))))

theorem matches_cre {b : Char} {u : Str} {caps : Caps} :
    Matches (creRe b) u caps ↔
      ∃ a e d, Bin a ∧ nosl e ∧ Bin d ∧ u = Pc ++ (a ++ ',' :: (e ++ '/' :: b :: d)) ∧
        caps = [(1, a), (2, e), (3, d)] := by
  unfold creRe
  constructor
  · intro h
    rw [matches_seq] at h
    obtain ⟨w1, w2, c1, c2, rfl, rfl, h1, h2⟩ := h
    rw [matches_lit] at h1; obtain ⟨rfl, rfl⟩ := h1
    rw [matches_seq] at h2
    obtain ⟨w3, w4, c3, c4, rfl, rfl, h3, h4⟩ := h2
    rw [matches_grp] at h3; obtain ⟨c3', rfl, h3⟩ := h3
    rw [star_binC] at h3; obtain ⟨rfl, h3⟩ := h3
    rw [matches_seq] at h4
    obtain ⟨w5, w6, c5, c6, rfl, rfl, h5, h6⟩ := h4
    rw [matches_lit] at h5; obtain ⟨rfl, rfl⟩ := h5
    rw [matches_seq] at h6
    obtain ⟨w7, w8, c7, c8, rfl, rfl, h7, h8⟩ := h6
    rw [matches_grp] at h7; obtain ⟨c7', rfl, h7⟩ := h7
    rw [star_notSl] at h7; obtain ⟨rfl, h7⟩ := h7
    rw [matches_seq] at h8
    obtain ⟨w9, w10, c9, c10, rfl, rfl, h9, h10⟩ := h8
    rw [matches_lit] at h9; obtain ⟨rfl, rfl⟩ := h9
    rw [matches_grp] at h10; obtain ⟨c10', rfl, h10⟩ := h10
    rw [star_binC] at h10; obtain ⟨rfl, h10⟩ := h10
    exact ⟨w3, w7, w10, h3, h7, h10, by simp, by simp⟩
  · rintro ⟨a, e, d, ha, he, hd, rfl, rfl⟩
    refine Matches.seq' (Matches.lit _) (Matches.seq' (Matches.grp (star_binC.mpr ⟨rfl, ha⟩))
      (Matches.seq' (Matches.lit _) (Matches.seq' (Matches.grp (star_notSl.mpr ⟨rfl, he⟩))
        (Matches.seq' (Matches.lit _) (Matches.grp (star_binC.mpr ⟨rfl, hd⟩)) rfl rfl) rfl rfl)
        rfl rfl) rfl rfl) (by simp) (by simp)

/-- `a_1,a_2,...,a_m` -/
def encP : List Str → Str
  | [] => []
  | [p] => p
  | p :: q :: ps => p ++ ',' :: encP (q :: ps)

theorem encP_cons {p : Str} {ps : List Str} (hne : ps ≠ []) :
    encP (p :: ps) = p ++ ',' :: encP ps := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons q qs => rfl

theorem encP_snoc {p : Str} : ∀ {l : List Str}, l ≠ [] → encP (l ++ [p]) = encP l ++ ',' :: p := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    cases xs with
    | nil => simp [encP]
    | cons y ys =>
      have := ih (by simp)
      show encP (x :: (y :: ys ++ [p])) = encP (x :: y :: ys) ++ ',' :: p
      rw [encP_cons (p := x) (ps := y :: ys ++ [p]) (by simp), this, encP_cons (p := x) (ps := y :: ys) (by simp)]
      simp

theorem nosl_encP : ∀ (ps : List Str), (∀ p ∈ ps, Bin p) → nosl (encP ps) := by
  intro ps
  induction ps with
  | nil => intro _ c hc; simp [encP] at hc
  | cons p ps ih =>
    intro h
    cases ps with
    | nil =>
      intro c hc; simp only [encP] at hc
      rcases h p (by simp) c hc with h | h <;> simp [h]
    | cons q qs =>
      intro c hc
      have ih' := ih (fun r hr => h r (by simp [hr]))
      simp only [encP, List.mem_append, List.mem_cons] at hc
      rcases hc with hc | hc | hc
      · rcases h p (by simp) c hc with h | h <;> simp [h]
      · simp [hc]
      · exact ih' c (by simpa [encP] using hc)

structure CCfg where
  prods : List Str
  w : Str

def CCfg.enc (c : CCfg) : Str := Pc ++ (encP c.prods ++ '/' :: c.w)

structure CCfg.Wf (c : CCfg) : Prop where
  hp : ∀ p ∈ c.prods, Bin p
  hlen : 2 ≤ c.prods.length
  hw : Bin c.w

/-- cyclic tag system step -/
inductive CStep : CCfg → CCfg → Prop where
  | one {p ps w} : CStep ⟨p :: ps, '1' :: w⟩ ⟨ps ++ [p], w ++ p⟩
  | zero {p ps w} : CStep ⟨p :: ps, '0' :: w⟩ ⟨ps ++ [p], w⟩

def mkC (b : Char) : Rule :=
  ⟨creRe b, 2, fun cs =>
    Pc ++ (cap cs 2 ++ ',' :: (cap cs 1 ++ '/' :: (cap cs 3 ++ (if b = '1' then cap cs 1 else []))))⟩

def RSC (ρ : Rule) : Prop := ρ = mkC '0' ∨ ρ = mkC '1'

def DStepC (u v : Str) : Prop :=
  ∃ ρ, RSC ρ ∧ ∃ caps, Matches ρ.re u caps ∧ ρ.sub caps = v ∧
    ∀ ρ' caps', RSC ρ' → Matches ρ'.re u caps' → ρ' = ρ ∨ ρ'.prio < ρ.prio

theorem cre_enc {c : CCfg} (hc : c.Wf) {b : Char} {caps : Caps} :
    Matches (creRe b) c.enc caps ↔
      ∃ p ps w', c.prods = p :: ps ∧ c.w = b :: w' ∧ caps = [(1, p), (2, encP ps), (3, w')] := by
  obtain ⟨prods, w⟩ := c
  have hlen := hc.hlen
  have hp := hc.hp
  rw [CCfg.enc, matches_cre]
  rcases prods with _ | ⟨p, _ | ⟨q, qs⟩⟩
  · simp at hlen
  · simp at hlen
  · have hpb : Bin p := hp p (by simp)
    have hrest : ∀ r ∈ q :: qs, Bin r := fun r hr => hp r (by simp [hr])
    have hnc : ∀ x : Str, Bin x → ∀ c ∈ x, c ≠ ',' := by
      intro x hx c hc; rcases hx c hc with h | h <;> simp [h]
    constructor
    · rintro ⟨a, e, d, ha, he, hd, hu, rfl⟩
      have hu' := List.append_cancel_left hu
      simp only [encP] at hu'
      obtain ⟨h1, h2⟩ := cut_unique ',' a p _ _ (hnc a ha) (hnc p hpb)
        (by simpa using hu'.symm)
      obtain ⟨h3, h4⟩ := cut_unique '/' e (encP (q :: qs)) _ _ he (nosl_encP _ hrest)
        (by simpa using h2)
      subst h1; subst h3
      subst h4
      exact ⟨_, q :: qs, d, rfl, rfl, rfl⟩
    · rintro ⟨p', ps', w', hpp, hww, rfl⟩
      simp only [List.cons.injEq] at hpp
      obtain ⟨rfl, rfl⟩ := hpp
      dsimp only at hww; subst hww
      refine ⟨p, encP (q :: qs), w', hpb, nosl_encP _ hrest, ?_, ?_, rfl⟩
      · have := hc.hw; exact fun x hx => this x (by simp [hx])
      · simp [encP]

theorem CStep.wf {c c' : CCfg} (hc : c.Wf) (h : CStep c c') : c'.Wf := by
  cases h with
  | @one p ps w =>
    have hp := hc.hp; have hw := hc.hw; have hl := hc.hlen
    exact ⟨fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hp x (by simp [hx])
        · exact hp x (by simp),
      by simpa using hl,
      fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hw x (by simp [hx])
        · exact hp p (by simp) x hx⟩
  | @zero p ps w =>
    have hp := hc.hp; have hw := hc.hw; have hl := hc.hlen
    exact ⟨fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hp x (by simp [hx])
        · exact hp x (by simp),
      by simpa using hl,
      fun x hx => hw x (by simp [hx])⟩

theorem CStep.det {c c' c'' : CCfg} (h1 : CStep c c') (h2 : CStep c c'') : c' = c'' := by
  generalize hc : c = cc at h2
  cases h1 <;> cases h2 <;> simp_all

theorem csim_fwd {c c' : CCfg} (hc : c.Wf) (h : CStep c c') : DStepC c.enc c'.enc := by
  have hlen := hc.hlen
  cases h with
  | @one p ps w =>
    have hne : ps ≠ [] := by intro h; subst h; simp at hlen
    have hm : Matches (mkC '1').re (CCfg.enc ⟨p :: ps, '1' :: w⟩)
        [(1, p), (2, encP ps), (3, w)] :=
      (cre_enc hc).mpr ⟨p, ps, w, rfl, rfl, rfl⟩
    refine ⟨mkC '1', Or.inr rfl, _, hm, ?_, ?_⟩
    · simp [mkC, cap, CCfg.enc, encP_snoc hne]
    · rintro ρ' caps' (rfl | rfl) hm'
      · rw [mkC] at hm'
        obtain ⟨p', ps', w', hp', hw', _⟩ := (cre_enc hc).mp hm'
        simp at hw'
      · left; rfl
  | @zero p ps w =>
    have hne : ps ≠ [] := by intro h; subst h; simp at hlen
    have hm : Matches (mkC '0').re (CCfg.enc ⟨p :: ps, '0' :: w⟩)
        [(1, p), (2, encP ps), (3, w)] :=
      (cre_enc hc).mpr ⟨p, ps, w, rfl, rfl, rfl⟩
    refine ⟨mkC '0', Or.inl rfl, _, hm, ?_, ?_⟩
    · simp [mkC, cap, CCfg.enc, encP_snoc hne]
    · rintro ρ' caps' (rfl | rfl) hm'
      · left; rfl
      · rw [mkC] at hm'
        obtain ⟨p', ps', w', hp', hw', _⟩ := (cre_enc hc).mp hm'
        simp at hw'

theorem csim_bwd {c : CCfg} (hc : c.Wf) {v : Str} (h : DStepC c.enc v) :
    ∃ c', CStep c c' ∧ v = c'.enc := by
  have hlen := hc.hlen
  obtain ⟨ρ, hρ, caps, hm, hs, _⟩ := h
  rcases hρ with rfl | rfl
  · rw [mkC] at hm
    obtain ⟨p, ps, w', hp, hw, rfl⟩ := (cre_enc hc).mp hm
    obtain ⟨prods, w⟩ := c
    dsimp only at hp hw; subst hp; subst hw
    have hne : ps ≠ [] := by intro h; subst h; simp at hlen
    refine ⟨⟨ps ++ [p], w'⟩, CStep.zero, ?_⟩
    rw [← hs]; simp [mkC, cap, CCfg.enc, encP_snoc hne]
  · rw [mkC] at hm
    obtain ⟨p, ps, w', hp, hw, rfl⟩ := (cre_enc hc).mp hm
    obtain ⟨prods, w⟩ := c
    dsimp only at hp hw; subst hp; subst hw
    have hne : ps ≠ [] := by intro h; subst h; simp at hlen
    refine ⟨⟨ps ++ [p], w' ++ p⟩, CStep.one, ?_⟩
    rw [← hs]; simp [mkC, cap, CCfg.enc, encP_snoc hne]

/-- halting of the CTS (empty data) iff no rule matches -/
theorem chalt_iff {c : CCfg} (hc : c.Wf) :
    (∀ ρ caps, RSC ρ → ¬ Matches ρ.re c.enc caps) ↔ ∀ c', ¬ CStep c c' := by
  constructor
  · intro H c' h
    obtain ⟨ρ, hρ, caps, hm, _⟩ := csim_fwd hc h
    exact H ρ caps hρ hm
  · rintro H ρ caps hρ hm
    rcases hρ with rfl | rfl
    · rw [mkC] at hm
      obtain ⟨p, ps, w', hp, hw, rfl⟩ := (cre_enc hc).mp hm
      obtain ⟨prods, w⟩ := c
      dsimp only at hp hw; subst hp; subst hw
      exact H _ CStep.zero
    · rw [mkC] at hm
      obtain ⟨p, ps, w', hp, hw, rfl⟩ := (cre_enc hc).mp hm
      obtain ⟨prods, w⟩ := c
      dsimp only at hp hw; subst hp; subst hw
      exact H _ CStep.one

theorem CIter.wf : ∀ (n : Nat) (c c' : CCfg), c.Wf → Iter CStep n c c' → c'.Wf := by
  intro n; induction n with
  | zero => intro c c' hc h; simp [Iter] at h; subst h; exact hc
  | succ n ih => rintro c c' hc ⟨d, hd, hr⟩; exact ih d c' (CStep.wf hc hd) hr

/-- Theorem 2 (n steps) -/
theorem csim_iter : ∀ (n : Nat) (c : CCfg), c.Wf → ∀ v,
    Iter DStepC n c.enc v ↔ ∃ c', Iter CStep n c c' ∧ v = c'.enc := by
  intro n; induction n with
  | zero =>
    intro c hc v
    simp only [Iter]
    constructor
    · intro h; exact ⟨c, rfl, h.symm⟩
    · rintro ⟨c', h, rfl⟩; subst h; rfl
  | succ n ih =>
    intro c hc v
    constructor
    · rintro ⟨w, hd, hr⟩
      obtain ⟨c1, hs, rfl⟩ := csim_bwd hc hd
      obtain ⟨c', hi, hv⟩ := (ih c1 (CStep.wf hc hs) v).mp hr
      exact ⟨c', ⟨c1, hs, hi⟩, hv⟩
    · rintro ⟨c', ⟨c1, hs, hi⟩, hv⟩
      exact ⟨c1.enc, csim_fwd hc hs, (ih c1 (CStep.wf hc hs) v).mpr ⟨c', hi, hv⟩⟩

/-- Theorem 2 (halting, both directions) -/
theorem csim_halts {c : CCfg} (hc : c.Wf) :
    (∃ n c', Iter CStep n c c' ∧ ∀ c'', ¬ CStep c' c'') ↔
    (∃ n v, Iter DStepC n c.enc v ∧ ∀ ρ caps, RSC ρ → ¬ Matches ρ.re v caps) := by
  constructor
  · rintro ⟨n, c', hi, hh⟩
    exact ⟨n, c'.enc, (csim_iter n c hc _).mpr ⟨c', hi, rfl⟩,
      (chalt_iff (CIter.wf n c c' hc hi)).mpr hh⟩
  · rintro ⟨n, v, hi, hh⟩
    obtain ⟨c', hi', rfl⟩ := (csim_iter n c hc v).mp hi
    exact ⟨n, c', hi', (chalt_iff (CIter.wf n c c' hc hi')).mp hh⟩

/-- the CTS halts exactly when the data string is empty -/
theorem cstep_none_iff {c : CCfg} (hc : c.Wf) : (∀ c', ¬ CStep c c') ↔ c.w = [] := by
  obtain ⟨prods, w⟩ := c
  have hlen := hc.hlen; have hw := hc.hw
  rcases prods with _ | ⟨p, ps⟩
  · simp at hlen
  · cases w with
    | nil => simp; intro c' h; cases h
    | cons b w' =>
      have hb := hw b (by simp)
      simp only [reduceCtorEq, iff_false]
      intro H
      rcases hb with rfl | rfl
      · exact H _ CStep.zero
      · exact H _ CStep.one

end Dnr
