/-!
  Regex fragment used by the DNR constructions, with an explicit *relational* semantics
  that records every capture group.  `Matches r w caps` = "r matches the whole string w
  with these capture-group contents".  (All patterns in the paper are anchored ^…$, so
  full-match is the right notion.)
-/
namespace Dnr

abbrev Str := List Char
abbrev Caps := List (Nat × Str)

inductive Re where
  | lit : Str → Re
  | cls : (Char → Bool) → Re
  | seq : Re → Re → Re
  | star : Re → Re
  | grp : Nat → Re → Re

/-- `.` (our model also lets it match `\n`; no encoding we use contains one). -/
def Re.any : Re := .cls (fun _ => true)

inductive Matches : Re → Str → Caps → Prop where
  | lit (s : Str) : Matches (.lit s) s []
  | cls (p : Char → Bool) (c : Char) (h : p c = true) : Matches (.cls p) [c] []
  | seq {r s : Re} {w1 w2 : Str} {c1 c2 : Caps} :
      Matches r w1 c1 → Matches s w2 c2 → Matches (.seq r s) (w1 ++ w2) (c1 ++ c2)
  | starNil (r : Re) : Matches (.star r) [] []
  | starCons {r : Re} {w1 w2 : Str} {c1 c2 : Caps} :
      Matches r w1 c1 → Matches (.star r) w2 c2 → Matches (.star r) (w1 ++ w2) (c1 ++ c2)
  | grp {n : Nat} {r : Re} {w : Str} {c : Caps} :
      Matches r w c → Matches (.grp n r) w ((n, w) :: c)

theorem matches_lit {s w : Str} {c : Caps} : Matches (.lit s) w c ↔ w = s ∧ c = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact Matches.lit _

theorem matches_cls {p : Char → Bool} {w : Str} {c : Caps} :
    Matches (.cls p) w c ↔ ∃ x, p x = true ∧ w = [x] ∧ c = [] := by
  constructor
  · intro h; cases h with | cls _ x hx => exact ⟨x, hx, rfl, rfl⟩
  · rintro ⟨x, hx, rfl, rfl⟩; exact Matches.cls p x hx

theorem matches_any {w : Str} {c : Caps} :
    Matches Re.any w c ↔ ∃ x, w = [x] ∧ c = [] := by
  unfold Re.any; rw [matches_cls]; constructor
  · rintro ⟨x, -, h1, h2⟩; exact ⟨x, h1, h2⟩
  · rintro ⟨x, h1, h2⟩; exact ⟨x, rfl, h1, h2⟩

theorem matches_seq {r s : Re} {w : Str} {c : Caps} :
    Matches (.seq r s) w c ↔
      ∃ w1 w2 c1 c2, w = w1 ++ w2 ∧ c = c1 ++ c2 ∧ Matches r w1 c1 ∧ Matches s w2 c2 := by
  constructor
  · intro h; cases h with | seq h1 h2 => exact ⟨_, _, _, _, rfl, rfl, h1, h2⟩
  · rintro ⟨w1, w2, c1, c2, rfl, rfl, h1, h2⟩; exact Matches.seq h1 h2

theorem matches_grp {n : Nat} {r : Re} {w : Str} {c : Caps} :
    Matches (.grp n r) w c ↔ ∃ c', c = (n, w) :: c' ∧ Matches r w c' := by
  constructor
  · intro h; cases h with | grp h => exact ⟨_, rfl, h⟩
  · rintro ⟨c', rfl, h⟩; exact Matches.grp h

/-- star of a character class: matches exactly the strings all of whose chars are in the class,
    and (having no groups inside) captures nothing. -/
theorem matches_star_cls {p : Char → Bool} {w : Str} {c : Caps} :
    Matches (.star (.cls p)) w c ↔ c = [] ∧ ∀ x ∈ w, p x = true := by
  constructor
  · intro h
    have key : ∀ (r : Re) (w : Str) (c : Caps), Matches r w c → r = .star (.cls p) →
        c = [] ∧ ∀ x ∈ w, p x = true := by
      intro r w c h
      induction h with
      | lit _ => intro e; cases e
      | cls _ _ _ => intro e; cases e
      | seq _ _ _ _ => intro e; cases e
      | grp _ _ => intro e; cases e
      | starNil r => intro _; exact ⟨rfl, by simp⟩
      | @starCons r' w1 w2 c1 c2 h1 h2 ih1 ih2 =>
        intro e
        cases e
        obtain ⟨rfl, hall2⟩ := ih2 rfl
        cases h1 with
        | cls _ x hx =>
          refine ⟨by simp, ?_⟩
          intro y hy
          simp at hy
          rcases hy with rfl | hy
          · exact hx
          · exact hall2 y hy
    exact key _ _ _ h rfl
  · rintro ⟨rfl, hall⟩
    induction w with
    | nil => exact Matches.starNil _
    | cons x w ih =>
      have h1 : Matches (.cls p) [x] [] := Matches.cls p x (hall x (by simp))
      have h2 := ih (fun y hy => hall y (by simp [hy]))
      simpa using Matches.starCons h1 h2

theorem matches_star_any {w : Str} {c : Caps} : Matches (.star Re.any) w c ↔ c = [] := by
  unfold Re.any; rw [matches_star_cls]; simp

/-- Separator-cut uniqueness: the first occurrence of `s` splits a string uniquely. -/
theorem cut_unique (s : Char) :
    ∀ (x x' y y' : Str), (∀ c ∈ x, c ≠ s) → (∀ c ∈ x', c ≠ s) →
      x ++ s :: y = x' ++ s :: y' → x = x' ∧ y = y' := by
  intro x
  induction x with
  | nil =>
    intro x' y y' _ hx' h
    cases x' with
    | nil => simp at h; exact ⟨rfl, h⟩
    | cons c xs =>
      simp at h
      exact absurd h.1.symm (hx' c (by simp))
  | cons c xs ih =>
    intro x' y y' hx hx' h
    cases x' with
    | nil =>
      simp at h
      exact absurd h.1 (hx c (by simp))
    | cons c' xs' =>
      simp at h
      obtain ⟨rfl, h2⟩ := h
      have := ih xs' y y' (fun d hd => hx d (by simp [hd])) (fun d hd => hx' d (by simp [hd])) h2
      exact ⟨by rw [this.1], this.2⟩

end Dnr
