module
public import Theory.SubstringPlacement

/-!
# A crossing query with visible intermediate data fixes the start

In the gap-free
case, equal phases align every record met by the question. Crossing
a boundary exposes a whole address window on at least one side of
each record with visible intermediate data. Its position in the
first copy then determines the start uniquely.
-/

@[expose] public section
namespace Theory.SubstringCrossing

open SubstringPlacement SubstringLayout SubstringPayload SubstringRead SubstringFrames

variable {h m r k M G a b n t : ℕ} {w : List Bool}
variable {l : Layout h m r k M G} {s s' : Cfg h m r} {g : Endpoints h m}

private theorem positive (h m r k : ℕ) : 0 < width h m r k :=
  Nat.mul_pos (Nat.succ_pos _) (field_pos h m k)

private theorem length_pos (big : width h (m+1) r k < Phase h m r k G a + n) : 0 < n := by
  have lt : Phase h m r k G a < width h (m+1) r k :=
    Nat.mod_lt _ (positive _ _ _ _)
  omega

theorem first_index (pa : Pure l a n) (hit : origin l t < a+n) : t < M := by
  have lower : t*width h (m+1) r k+G ≤ origin l t := by
    unfold origin start
    split <;> omega
  have := pa.2
  exact Nat.lt_of_mul_lt_mul_right (by omega :
    t*width h (m+1) r k < M*width h (m+1) r k)

theorem visible_meets (v : Varies l a n t) :
    a < origin l t + width h (m+1) r k ∧ origin l t < a+n := by
  obtain ⟨i,hi,_⟩ := v
  have wide := loc_lt_width k hi.1
  have lo := hi.2.1
  have top := hi.2.2
  omega

/-- A question extending strictly beyond the record boundary cannot
be contained even in one of the records in the second copy. -/
theorem span (l : Layout h m r k M G) (pa : Pure l a n)
    (big : width h (m+1) r k < Phase h m r k G a + n) : Span l a n := by
  intro t _ lo hi
  have hn := length_pos big
  have ht := first_index (t := t) pa (by omega)
  have eq : origin l t = t*width h (m+1) r k+G := first _ _ ht
  have hG := pa.1
  have inside : t*width h (m+1) r k ≤ a-G ∧
      a-G+n ≤ t*width h (m+1) r k+width h (m+1) r k := by omega
  exact big.not_ge ((SubstringPositions.containing (positive _ _ _ _) hn).mp inside).2

/-- Transfer a visible record to the other placement at the same
phase, with both record indices in the first copy. -/
theorem align (pa : Pure l a n) (pb : Pure l b n)
    (same : Phase h m r k G a = Phase h m r k G b)
    (v : Varies l a n t) :
    t < M ∧ ∃ u < M, a+origin l u = b+origin l t := by
  obtain ⟨lo,hi⟩ := visible_meets v
  have ht := first_index pa hi
  have eq : origin l t = t*width h (m+1) r k+G := first _ _ ht
  obtain ⟨ga,fa⟩ := pa
  obtain ⟨gb,fb⟩ := pb
  have hn : 0 < n := by
    obtain ⟨i,hit,_⟩ := v
    have := hit.2.1
    have := hit.2.2
    omega
  obtain ⟨u,hu,_,_,rel⟩ :=
    SubstringPositions.alignment (M := M) (n := n) (a := a-G) (b := b-G)
      (positive h (m+1) r k) hn (by omega) (by omega) same ht (by omega) (by omega)
  have eq' : origin l u = u*width h (m+1) r k+G := first _ _ hu
  exact ⟨ht,u,hu,by omega⟩

/-- The public initial address or the common terminal permutation
identifies the aligned record before completing any partial letters. -/
theorem anchor (one : l.See w s a) (two : l.See w s' b)
    (pa : Pure l a w.length) (pb : Pure l b w.length)
    (same : Phase h m r k G a = Phase h m r k G b)
    (big : width h (m+1) r k < Phase h m r k G a + w.length)
    (hs : fiber r g s) (hs' : fiber r g s')
    (vis : ∃ t < 2*M, Varies l a w.length t) : a = b := by
  obtain ⟨t,ht,v⟩ := vis
  obtain ⟨lt,u,lu,eq⟩ := align pa pb same v
  have part := SubstringPlacement.compare one two ht (show u < 2*M by omega) eq
  have side : a-origin l t = 0 ∨ width h (m+1) r k ≤ a+w.length-origin l t := by
    by_cases lo : origin l t ≤ a
    · have outside := Nat.lt_of_not_ge (span l pa big t ht lo)
      right
      omega
    left
    omega
  have address : l.A (u%M) = l.A (t%M) :=
    SubstringRead.address l.hh hs hs' v side part
  rw [Nat.mod_eq_of_lt lu,Nat.mod_eq_of_lt lt] at address
  have id := l.inj u t lu lt address
  rw [id] at eq
  exact Nat.add_right_cancel eq

end Theory.SubstringCrossing
end
