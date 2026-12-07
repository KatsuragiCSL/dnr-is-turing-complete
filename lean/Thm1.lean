import Tm
namespace Dnr

variable {M : Tm}

theorem rule_fwd (hM : M.Wf) {c : Cfg} (hc : c.Wf) {k : Kind} {q : Str} {a : Char} {q2 : Str} {b : Char}
    (hδ : M.δ q a = some (q2, b, k.dir)) {caps : Caps}
    (hm : Matches (mkRule M.blank k q a q2 b).re (Ptm ++ c.enc) caps) :
    ∃ c', StepK M k c c' ∧ (mkRule M.blank k q a q2 b).sub caps = Ptm ++ c'.enc ∧
      c.q = q ∧ ∃ z, c.r = a :: z := by
  have hq := (hM.tr q a q2 b _ hδ).2.1
  obtain ⟨l, q', r⟩ := c
  cases k with
  | ri =>
    simp only [mkRule] at hm
    rw [ri_enc hq hc] at hm
    obtain ⟨c0, r0, hq', hr, rfl⟩ := hm
    dsimp only at hq' hr; subst hq'; subst hr
    exact ⟨⟨l ++ [b], q2, c0 :: r0⟩, StepK.ri hδ, by simp [mkRule, cap, Cfg.enc], rfl, c0 :: r0, rfl⟩
  | rb =>
    simp only [mkRule] at hm
    rw [rb_enc hq hc] at hm
    obtain ⟨hq', hr, rfl⟩ := hm
    dsimp only at hq' hr; subst hq'; subst hr
    exact ⟨⟨l ++ [b], q2, [M.blank]⟩, StepK.rb hδ, by simp [mkRule, cap, Cfg.enc], rfl, [], rfl⟩
  | li =>
    simp only [mkRule] at hm
    rw [li_enc hq hc] at hm
    obtain ⟨x, y, z, hl, hq', hr, rfl⟩ := hm
    dsimp only at hl hq' hr; subst hl; subst hq'; subst hr
    exact ⟨⟨x, q2, y :: b :: z⟩, StepK.li hδ, by simp [mkRule, cap, Cfg.enc], rfl, z, rfl⟩
  | lb =>
    simp only [mkRule] at hm
    rw [lb_enc hq hc] at hm
    obtain ⟨z, hl, hq', hr, rfl⟩ := hm
    dsimp only at hl hq' hr; subst hl; subst hq'; subst hr
    exact ⟨⟨[], q2, M.blank :: b :: z⟩, StepK.lb hδ, by simp [mkRule, cap, Cfg.enc], rfl, z, rfl⟩

theorem rule_bwd {c c' : Cfg} (hc : c.Wf) {k : Kind} (h : StepK M k c c') :
    ∃ q a q2 b, M.δ q a = some (q2, b, k.dir) ∧ ∃ caps,
      Matches (mkRule M.blank k q a q2 b).re (Ptm ++ c.enc) caps ∧
      (mkRule M.blank k q a q2 b).sub caps = Ptm ++ c'.enc ∧ c.q = q ∧ ∃ z, c.r = a :: z := by
  cases h with
  | @ri q a q2 b l c r hδ =>
    refine ⟨q, a, q2, b, hδ, [(1, l), (2, [c]), (3, r)], ?_, ?_, rfl, c :: r, rfl⟩
    · simp only [mkRule]; exact (ri_enc hc.hq hc).mpr ⟨c, r, rfl, rfl, rfl⟩
    · simp [mkRule, cap, Cfg.enc]
  | @rb q a q2 b l hδ =>
    refine ⟨q, a, q2, b, hδ, [(1, l)], ?_, ?_, rfl, [], rfl⟩
    · simp only [mkRule]; exact (rb_enc hc.hq hc).mpr ⟨rfl, rfl, rfl⟩
    · simp [mkRule, cap, Cfg.enc]
  | @li q a q2 b x y r hδ =>
    refine ⟨q, a, q2, b, hδ, [(1, x), (2, [y]), (3, r)], ?_, ?_, rfl, r, rfl⟩
    · simp only [mkRule]; exact (li_enc hc.hq hc).mpr ⟨x, y, r, rfl, rfl, rfl, rfl⟩
    · simp [mkRule, cap, Cfg.enc]
  | @lb q a q2 b r hδ =>
    refine ⟨q, a, q2, b, hδ, [(1, r)], ?_, ?_, rfl, r, rfl⟩
    · simp only [mkRule]; exact (lb_enc hc.hq hc).mpr ⟨r, rfl, rfl, rfl, rfl⟩
    · simp [mkRule, cap, Cfg.enc]

theorem StepK.det {k k' : Kind} {c c' c'' : Cfg} (h1 : StepK M k c c') (h2 : StepK M k' c c'') :
    k = k' ∧ c' = c'' := by
  generalize hc : c = cc at h2
  cases h1 <;> cases h2 <;> simp_all

theorem StepK.wf (hM : M.Wf) {k : Kind} {c c' : Cfg} (hc : c.Wf) (h : StepK M k c c') : c'.Wf := by
  have hb := hM.blank
  cases h with
  | @ri q a q2 b l c r hδ =>
    obtain ⟨_, _, h3, h4, h5⟩ := hM.tr q a q2 b _ hδ
    have hr := (nous_cons.mp hc.hr).2; have hl := hc.hl
    exact ⟨nous_append.mpr ⟨hl, nous_cons.mpr ⟨h5, nous_nil⟩⟩, h3, h4, hr, by simp⟩
  | @rb q a q2 b l hδ =>
    obtain ⟨_, _, h3, h4, h5⟩ := hM.tr q a q2 b _ hδ
    exact ⟨nous_append.mpr ⟨hc.hl, nous_cons.mpr ⟨h5, nous_nil⟩⟩, h3, h4,
      nous_cons.mpr ⟨hb, nous_nil⟩, by simp⟩
  | @li q a q2 b x y r hδ =>
    obtain ⟨_, _, h3, h4, h5⟩ := hM.tr q a q2 b _ hδ
    have hr := hc.hr; have hl := hc.hl
    have hl' : nous x ∧ nous [y] := nous_append.mp hl
    have hy : y ≠ '_' := (nous_cons.mp hl'.2).1
    simp only [nous_cons] at hr
    exact ⟨hl'.1, h3, h4, nous_cons.mpr ⟨hy, nous_cons.mpr ⟨h5, hr.2⟩⟩, by simp⟩
  | @lb q a q2 b r hδ =>
    obtain ⟨_, _, h3, h4, h5⟩ := hM.tr q a q2 b _ hδ
    have hr := hc.hr
    simp only [nous_cons] at hr
    exact ⟨nous_nil, h3, h4, nous_cons.mpr ⟨hb, nous_cons.mpr ⟨h5, hr.2⟩⟩, by simp⟩

theorem Step.det {c c' c'' : Cfg} (h1 : Step M c c') (h2 : Step M c c'') : c' = c'' := by
  obtain ⟨k, h1⟩ := h1; obtain ⟨k', h2⟩ := h2; exact (StepK.det h1 h2).2

theorem Step.wf (hM : M.Wf) {c c' : Cfg} (hc : c.Wf) (h : Step M c c') : c'.Wf := by
  obtain ⟨k, h⟩ := h; exact StepK.wf hM hc h

/-- Theorem 1 (one step, forward): every TM step is one DNR step. -/
theorem sim_fwd (hM : M.Wf) {c c' : Cfg} (hc : c.Wf) (h : Step M c c') :
    DStep M (Ptm ++ c.enc) (Ptm ++ c'.enc) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨q, a, q2, b, hδ, caps, hm, hs, hq, z, hz⟩ := rule_bwd hc h
  refine ⟨mkRule M.blank k q a q2 b, ⟨k, q, a, q2, b, hδ, rfl⟩, caps, hm, hs, ?_⟩
  rintro ρ' caps' ⟨k', q', a', q2', b', hδ', rfl⟩ hm'
  obtain ⟨c'', h'', _, hq', z', hz'⟩ := rule_fwd hM hc hδ' hm'
  obtain ⟨hk, _⟩ := StepK.det h h''
  subst hk
  left
  have e1 : q' = q := hq'.symm.trans hq
  have e2 : a' = a := by rw [hz] at hz'; simp at hz'; exact hz'.1.symm
  subst e1; subst e2
  rw [hδ] at hδ'
  simp only [Option.some.injEq, Prod.mk.injEq] at hδ'
  obtain ⟨h1, h2, -⟩ := hδ'
  subst h1; subst h2; rfl

/-- Theorem 1 (one step, backward): every DNR step from an encoding is a TM step. -/
theorem sim_bwd (hM : M.Wf) {c : Cfg} (hc : c.Wf) {v : Str} (h : DStep M (Ptm ++ c.enc) v) :
    ∃ c', Step M c c' ∧ v = Ptm ++ c'.enc := by
  obtain ⟨ρ, ⟨k, q, a, q2, b, hδ, rfl⟩, caps, hm, hs, _⟩ := h
  obtain ⟨c', h', hs', _⟩ := rule_fwd hM hc hδ hm
  exact ⟨c', ⟨k, h'⟩, hs.symm.trans hs'⟩

/-- Halting: no rule matches the encoding iff the TM has no transition. -/
theorem halt_iff (hM : M.Wf) {c : Cfg} (hc : c.Wf) :
    (∀ ρ caps, RS M ρ → ¬ Matches ρ.re (Ptm ++ c.enc) caps) ↔ ∀ c', ¬ Step M c c' := by
  constructor
  · rintro H c' ⟨k, h⟩
    obtain ⟨q, a, q2, b, hδ, caps, hm, _⟩ := rule_bwd hc h
    exact H _ caps ⟨k, q, a, q2, b, hδ, rfl⟩ hm
  · rintro H ρ caps ⟨k, q, a, q2, b, hδ, rfl⟩ hm
    obtain ⟨c', h, _⟩ := rule_fwd hM hc hδ hm
    exact H c' ⟨k, h⟩

def Iter {α : Type} (R : α → α → Prop) : Nat → α → α → Prop
  | 0, a, b => a = b
  | n + 1, a, c => ∃ b, R a b ∧ Iter R n b c

theorem Iter.wf (hM : M.Wf) : ∀ (n : Nat) (c c' : Cfg), c.Wf → Iter (Step M) n c c' → c'.Wf := by
  intro n; induction n with
  | zero => intro c c' hc h; simp [Iter] at h; subst h; exact hc
  | succ n ih => rintro c c' hc ⟨d, hd, hr⟩; exact ih d c' (Step.wf hM hc hd) hr

/-- Theorem 1 (n steps): DNR runs from `enc c` are exactly the images of TM runs. -/
theorem sim_iter (hM : M.Wf) : ∀ (n : Nat) (c : Cfg), c.Wf → ∀ v,
    Iter (DStep M) n (Ptm ++ c.enc) v ↔ ∃ c', Iter (Step M) n c c' ∧ v = Ptm ++ c'.enc := by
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
      obtain ⟨c1, hs, rfl⟩ := sim_bwd hM hc hd
      obtain ⟨c', hi, hv⟩ := (ih c1 (Step.wf hM hc hs) v).mp hr
      exact ⟨c', ⟨c1, hs, hi⟩, hv⟩
    · rintro ⟨c', ⟨c1, hs, hi⟩, hv⟩
      exact ⟨Ptm ++ c1.enc, sim_fwd hM hc hs, (ih c1 (Step.wf hM hc hs) v).mpr ⟨c', hi, hv⟩⟩

/-- Theorem 1 (halting, both directions): the TM halts from `c` iff the DNR run from
`enc c` reaches a URL on which no rule matches, and that URL encodes the halting config. -/
theorem sim_halts (hM : M.Wf) {c : Cfg} (hc : c.Wf) :
    (∃ n c', Iter (Step M) n c c' ∧ ∀ c'', ¬ Step M c' c'') ↔
    (∃ n v, Iter (DStep M) n (Ptm ++ c.enc) v ∧ ∀ ρ caps, RS M ρ → ¬ Matches ρ.re v caps) := by
  constructor
  · rintro ⟨n, c', hi, hh⟩
    refine ⟨n, Ptm ++ c'.enc, (sim_iter hM n c hc _).mpr ⟨c', hi, rfl⟩, ?_⟩
    exact (halt_iff hM (Iter.wf hM n c c' hc hi)).mpr hh
  · rintro ⟨n, v, hi, hh⟩
    obtain ⟨c', hi', rfl⟩ := (sim_iter hM n c hc v).mp hi
    exact ⟨n, c', hi', (halt_iff hM (Iter.wf hM n c c' hc hi')).mp hh⟩

end Dnr
