import Regex
namespace Dnr

def nous (x : Str) : Prop := ∀ c ∈ x, c ≠ '_'
def notUs : Re := .cls (fun c => c != '_')

theorem star_notUs {w : Str} {c : Caps} : Matches (.star notUs) w c ↔ c = [] ∧ nous w := by
  unfold notUs nous; rw [matches_star_cls]; simp

theorem Matches.seq' {r s : Re} {w1 w2 w : Str} {c1 c2 c : Caps}
    (h1 : Matches r w1 c1) (h2 : Matches s w2 c2) (hw : w = w1 ++ w2) (hc : c = c1 ++ c2) :
    Matches (.seq r s) w c := by subst hw; subst hc; exact Matches.seq h1 h2

/-- the URL prefix of the Turing-machine encoding -/
def Ptm : Str := "http://127.0.0.1/tm/".toList
/-- `_ q _ a` -/
def body (q : Str) (a : Char) : Str := '_' :: (q ++ '_' :: [a])

def riRe (q : Str) (a : Char) : Re :=
  .seq (.lit Ptm) (.seq (.grp 1 (.star notUs)) (.seq (.lit (body q a))
    (.seq (.grp 2 Re.any) (.grp 3 (.star Re.any)))))
def rbRe (q : Str) (a : Char) : Re :=
  .seq (.lit Ptm) (.seq (.grp 1 (.star notUs)) (.lit (body q a)))
def liRe (q : Str) (a : Char) : Re :=
  .seq (.lit Ptm) (.seq (.grp 1 (.star notUs)) (.seq (.grp 2 Re.any)
    (.seq (.lit (body q a)) (.grp 3 (.star Re.any)))))
def lbRe (q : Str) (a : Char) : Re :=
  .seq (.lit Ptm) (.seq (.lit (body q a)) (.grp 1 (.star Re.any)))

theorem matches_ri {q : Str} {a : Char} {u : Str} {caps : Caps} :
    Matches (riRe q a) u caps ↔
      ∃ l c r, nous l ∧ u = Ptm ++ (l ++ '_' :: (q ++ '_' :: a :: c :: r)) ∧
        caps = [(1, l), (2, [c]), (3, r)] := by
  unfold riRe
  constructor
  · intro h
    rw [matches_seq] at h
    obtain ⟨w1, w2, c1, c2, rfl, rfl, h1, h2⟩ := h
    rw [matches_lit] at h1; obtain ⟨rfl, rfl⟩ := h1
    rw [matches_seq] at h2
    obtain ⟨w3, w4, c3, c4, rfl, rfl, h3, h4⟩ := h2
    rw [matches_grp] at h3; obtain ⟨c3', rfl, h3⟩ := h3
    rw [star_notUs] at h3; obtain ⟨rfl, h3⟩ := h3
    rw [matches_seq] at h4
    obtain ⟨w5, w6, c5, c6, rfl, rfl, h5, h6⟩ := h4
    rw [matches_lit] at h5; obtain ⟨rfl, rfl⟩ := h5
    rw [matches_seq] at h6
    obtain ⟨w7, w8, c7, c8, rfl, rfl, h7, h8⟩ := h6
    rw [matches_grp] at h7; obtain ⟨c7', rfl, h7⟩ := h7
    rw [matches_any] at h7; obtain ⟨x, rfl, rfl⟩ := h7
    rw [matches_grp] at h8; obtain ⟨c8', rfl, h8⟩ := h8
    rw [matches_star_any] at h8; subst h8
    exact ⟨w3, x, w8, h3, by simp [body], by simp⟩
  · rintro ⟨l, c, r, hl, rfl, rfl⟩
    refine Matches.seq' (Matches.lit _) (Matches.seq' (Matches.grp (star_notUs.mpr ⟨rfl, hl⟩))
      (Matches.seq' (Matches.lit _) (Matches.seq' (Matches.grp (matches_any.mpr ⟨c, rfl, rfl⟩))
        (Matches.grp ((matches_star_any (w := r)).mpr rfl)) rfl rfl) rfl rfl) rfl rfl) (by simp [body]) (by simp)

theorem matches_rb {q : Str} {a : Char} {u : Str} {caps : Caps} :
    Matches (rbRe q a) u caps ↔
      ∃ l, nous l ∧ u = Ptm ++ (l ++ '_' :: (q ++ '_' :: [a])) ∧ caps = [(1, l)] := by
  unfold rbRe
  constructor
  · intro h
    rw [matches_seq] at h
    obtain ⟨w1, w2, c1, c2, rfl, rfl, h1, h2⟩ := h
    rw [matches_lit] at h1; obtain ⟨rfl, rfl⟩ := h1
    rw [matches_seq] at h2
    obtain ⟨w3, w4, c3, c4, rfl, rfl, h3, h4⟩ := h2
    rw [matches_grp] at h3; obtain ⟨c3', rfl, h3⟩ := h3
    rw [star_notUs] at h3; obtain ⟨rfl, h3⟩ := h3
    rw [matches_lit] at h4; obtain ⟨rfl, rfl⟩ := h4
    exact ⟨w3, h3, by simp [body], by simp⟩
  · rintro ⟨l, hl, rfl, rfl⟩
    exact Matches.seq' (Matches.lit _) (Matches.seq' (Matches.grp (star_notUs.mpr ⟨rfl, hl⟩))
      (Matches.lit _) (by simp [body]) rfl) rfl (by simp)

theorem matches_li {q : Str} {a : Char} {u : Str} {caps : Caps} :
    Matches (liRe q a) u caps ↔
      ∃ x y z, nous x ∧ u = Ptm ++ (x ++ y :: '_' :: (q ++ '_' :: a :: z)) ∧
        caps = [(1, x), (2, [y]), (3, z)] := by
  unfold liRe
  constructor
  · intro h
    rw [matches_seq] at h
    obtain ⟨w1, w2, c1, c2, rfl, rfl, h1, h2⟩ := h
    rw [matches_lit] at h1; obtain ⟨rfl, rfl⟩ := h1
    rw [matches_seq] at h2
    obtain ⟨w3, w4, c3, c4, rfl, rfl, h3, h4⟩ := h2
    rw [matches_grp] at h3; obtain ⟨c3', rfl, h3⟩ := h3
    rw [star_notUs] at h3; obtain ⟨rfl, h3⟩ := h3
    rw [matches_seq] at h4
    obtain ⟨w5, w6, c5, c6, rfl, rfl, h5, h6⟩ := h4
    rw [matches_grp] at h5; obtain ⟨c5', rfl, h5⟩ := h5
    rw [matches_any] at h5; obtain ⟨y, rfl, rfl⟩ := h5
    rw [matches_seq] at h6
    obtain ⟨w7, w8, c7, c8, rfl, rfl, h7, h8⟩ := h6
    rw [matches_lit] at h7; obtain ⟨rfl, rfl⟩ := h7
    rw [matches_grp] at h8; obtain ⟨c8', rfl, h8⟩ := h8
    rw [matches_star_any] at h8; subst h8
    exact ⟨w3, y, w8, h3, by simp [body], by simp⟩
  · rintro ⟨x, y, z, hx, rfl, rfl⟩
    refine Matches.seq' (Matches.lit _) (Matches.seq' (Matches.grp (star_notUs.mpr ⟨rfl, hx⟩))
      (Matches.seq' (Matches.grp (matches_any.mpr ⟨y, rfl, rfl⟩)) (Matches.seq' (Matches.lit _)
        (Matches.grp ((matches_star_any (w := z)).mpr rfl)) rfl rfl) rfl rfl) rfl rfl) (by simp [body]) (by simp)

theorem matches_lb {q : Str} {a : Char} {u : Str} {caps : Caps} :
    Matches (lbRe q a) u caps ↔
      ∃ z, u = Ptm ++ ('_' :: (q ++ '_' :: a :: z)) ∧ caps = [(1, z)] := by
  unfold lbRe
  constructor
  · intro h
    rw [matches_seq] at h
    obtain ⟨w1, w2, c1, c2, rfl, rfl, h1, h2⟩ := h
    rw [matches_lit] at h1; obtain ⟨rfl, rfl⟩ := h1
    rw [matches_seq] at h2
    obtain ⟨w3, w4, c3, c4, rfl, rfl, h3, h4⟩ := h2
    rw [matches_lit] at h3; obtain ⟨rfl, rfl⟩ := h3
    rw [matches_grp] at h4; obtain ⟨c4', rfl, h4⟩ := h4
    rw [matches_star_any] at h4; subst h4
    exact ⟨w4, by simp [body], by simp⟩
  · rintro ⟨z, rfl, rfl⟩
    exact Matches.seq' (Matches.lit _) (Matches.seq' (Matches.lit _)
      (Matches.grp ((matches_star_any (w := z)).mpr rfl)) (by simp [body]) rfl) rfl (by simp)

end Dnr
