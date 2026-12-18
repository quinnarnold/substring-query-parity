module
public import Theory.SubstringLayout

/-!
# Absolute and relative starts of marked questions

A complete reserved marker fixes the start. Among matches with an
ordinary marker, entry from the initial gap fixes the first ordinary
marker. Exit into the second gap fixes the last one if no reserved
marker occurs. For placements lying within the first list of records,
a common marker fixes the phase modulo the length of a record.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringSites

open SubstringLayout SubstringPayload SubstringRead
open SubstringFrames (start)
open SubstringMarkers (marker)

def Marked (k j : ℕ) (w : List Bool) : Prop :=
  ∃ i, i+(2*k+2) ≤ w.length ∧ (w.drop i).take (2*k+2) = marker k j

variable {h m r k M G i j a b : ℕ} {l : Layout h m r k M G} {w : List Bool}
  {s t : Cfg h m r}

local notation "D" => (2*k+2)
local notation "F" => field h (m+1) k
local notation "R" => width h (m+1) r k
local notation "L" => (G+M*R)

/-- Every complete marker window in the question can be read at the
same relative offset in the doubled list, in either direction. -/
theorem transfer (see : l.See w s a) (fit : i+D ≤ w.length) :
    (w.drop i).take D = ((l.line s).drop (a+i)).take D := by
  apply List.ext_getElem?
  intro z
  rw [List.getElem?_take,List.getElem?_take]
  split
  · rw [List.getElem?_drop,List.getElem?_drop,Nat.add_assoc,see.2 _ (by omega)]
  · rfl

theorem reserved_iff (see : l.See w s a) (fit : i+D ≤ w.length) :
    (w.drop i).take D = marker k (r+1) ↔ a+i = 0 ∨ a+i = L := by
  rw [transfer see fit,Layout.line,SubstringBook.marker_iff l.hk l.cap l.hg le_rfl,
    ite_eq_left rfl]

theorem ordinary_iff (see : l.See w s a) (fit : i+D ≤ w.length) (hj : j ≤ r) :
    (w.drop i).take D = marker k j ↔ ∃ u < 2*M, a+i = start M R G u + j*F := by
  rw [transfer see fit,Layout.line,SubstringBook.marker_iff l.hk l.cap l.hg (by omega),
    ite_eq_right (by omega)]

/-- A match covering an entire ordinary marker must display its tag. -/
theorem complete (see : l.See w s a) :
    ∀ u < 2*M, ∀ j ≤ r, a ≤ start M R G u + j*F →
      start M R G u + j*F + D ≤ a+w.length → Marked k j w := by
  intro u hu j hj lo hi
  have fit : start M R G u + j*F - a + D ≤ w.length := by omega
  exact ⟨_,fit,(ordinary_iff see fit hj).mpr ⟨u,hu,Nat.add_sub_of_le lo⟩⟩

theorem reserved_unique (mark : Marked k (r+1) w) (left : l.See w s a)
    (right : l.See w t b) : a = b := by
  obtain ⟨i,fit,hit⟩ := mark
  have one := (reserved_iff left fit).mp hit
  have two := (reserved_iff right fit).mp hit
  have la := left.1
  have lb := right.1
  omega

/-- Either type of gap contact rules out containment in one record. -/
theorem noInside (see : l.See w s a) (contact : a < G ∨ L < a+w.length) :
    ∀ u < 2*M, start M R G u ≤ a → a+w.length ≤ start M R G u + R → False := by
  intro u hu lo hi
  have bound := see.1
  rcases lt_or_ge u M with lt|ge
  · have both := SubstringFrames.first_bounds R G lt
    omega
  · have both := SubstringFrames.second_bounds R G ge hu
    omega

theorem reserved_noInside (mark : Marked k (r+1) w) (see : l.See w s a) :
    ∀ u < 2*M, start M R G u ≤ a → a+w.length ≤ start M R G u + R → False := by
  obtain ⟨i,fit,hit⟩ := mark
  have atGap := (reserved_iff see fit).mp hit
  have big := l.hg
  exact noInside see (by omega)

private theorem first_bound (see : l.See w s a) (fit : i+D ≤ w.length) (hj : j ≤ r)
    (hit : (w.drop i).take D = marker k j) : G ≤ a+i := by
  obtain ⟨u,hu,eq⟩ := (ordinary_iff see fit hj).mp hit
  have low := (SubstringFrames.bounds R G hu).1
  omega

/-- An entry from the gap attains the smallest possible start over
all matches. Its copy of the first marker is visible in every match. -/
private theorem gap_le (mark : ∃ j ≤ r, Marked k j w)
    (left : l.See w s a) (right : l.See w t b) (before : a < G) : a ≤ b := by
  obtain ⟨j,hj,i,fit,hit⟩ := mark
  have lo := first_bound left fit hj hit
  have whole : G-a+D ≤ w.length := by omega
  have seen : (w.drop (G-a)).take D = marker k 0 := by
    apply (ordinary_iff left whole (Nat.zero_le _)).mpr
    refine ⟨0,by have := l.hM; omega,?_⟩
    rw [SubstringFrames.first _ _ l.hM,Nat.zero_mul,Nat.zero_mul]
    omega
  have low := first_bound right whole (Nat.zero_le _) seen
  omega

theorem gap_unique (mark : ∃ j ≤ r, Marked k j w)
    (left : l.See w s a) (right : l.See w t b) (ha : a < G) (hb : b < G) : a = b :=
  le_antisymm (gap_le mark left right ha) (gap_le mark right left hb)

/-- Without the reserved marker, a match must stop before the end of
its next copy. This excludes complete markers from the second list. -/
theorem end_bound (miss : ¬ Marked k (r+1) w) (see : l.See w s a) :
    a+w.length < L+D := by
  have lo := see.1
  by_contra! beyond
  have fit : L-a+D ≤ w.length := by omega
  exact miss ⟨_,fit,(reserved_iff see fit).mpr (.inr (Nat.add_sub_of_le lo.le))⟩

private theorem first_list (see : l.See w s a) (stop : a+w.length < L+D)
    (fit : i+D ≤ w.length) (hj : j ≤ r) (hit : (w.drop i).take D = marker k j) :
    ∃ u < M, a+i = u*R+G+j*F := by
  obtain ⟨u,hu,eq⟩ := (ordinary_iff see fit hj).mp hit
  have lt : u < M := by
    by_contra! ge
    have lo := (SubstringFrames.second_bounds R G ge hu).1
    omega
  exact ⟨u,lt,by rw [eq,SubstringFrames.first _ _ lt]⟩

private theorem last_bound (miss : ¬ Marked k (r+1) w) (see : l.See w s a)
    (fit : i+D ≤ w.length) (hj : j ≤ r) (hit : (w.drop i).take D = marker k j) :
    a+i+F ≤ L := by
  obtain ⟨u,hu,eq⟩ := first_list see (end_bound miss see) fit hj hit
  have hi := (SubstringFrames.first_bounds R G hu).2
  rw [SubstringFrames.first _ _ hu] at hi
  have fieldEnd : j*F+F ≤ R := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right F (Nat.succ_le_succ hj)
  omega

/-- An exit into the second gap attains the largest possible start.
The last field starts at the end of the first period minus one field. -/
private theorem seam_le (miss : ¬ Marked k (r+1) w) (mark : ∃ j ≤ r, Marked k j w)
    (left : l.See w s a) (right : l.See w t b) (after : L < a+w.length) : b ≤ a := by
  obtain ⟨j,hj,i,fit,hit⟩ := mark
  have hi := last_bound miss left fit hj hit
  have pos := l.hM
  let z := start M R G (M-1) + r*F
  have last : z+F = L := by
    have endRecord : r*F+F = R := (Nat.succ_mul r F).symm
    have endList := Nat.succ_mul (M-1) R
    rw [show (M-1).succ = M by omega] at endList
    unfold z
    rw [SubstringFrames.first _ _ (by omega)]
    omega
  have size : D ≤ F := Nat.le_add_right _ _
  have whole : z-a+D ≤ w.length := by omega
  have seen : (w.drop (z-a)).take D = marker k r := by
    apply (ordinary_iff left whole le_rfl).mpr
    exact ⟨M-1,by omega,Nat.add_sub_of_le (by omega)⟩
  have top := last_bound miss right whole le_rfl seen
  omega

theorem seam_unique (miss : ¬ Marked k (r+1) w) (mark : ∃ j ≤ r, Marked k j w)
    (left : l.See w s a) (right : l.See w t b)
    (ha : L < a+w.length) (hb : L < b+w.length) : a = b :=
  le_antisymm (seam_le miss mark right left hb) (seam_le miss mark left right ha)

/-- The placement can touch either end of the first record list.
One ordinary marker suffices to determine the phase relative to G. -/
theorem pure_phase (mark : ∃ j ≤ r, Marked k j w)
    (left : l.See w s a) (right : l.See w t b)
    (ha : G ≤ a) (hb : G ≤ b) (ea : a+w.length ≤ L) (eb : b+w.length ≤ L) :
    (a-G)%R = (b-G)%R := by
  obtain ⟨j,hj,i,fit,hit⟩ := mark
  obtain ⟨u,_,one⟩ := first_list left (by omega) fit hj hit
  obtain ⟨v,_,two⟩ := first_list right (by omega) fit hj hit
  exact SubstringPositions.same_phase (j := i) (z := j*F) (t := u) (u := v)
    (by omega) (by omega)

end Theory.SubstringSites
end
end
