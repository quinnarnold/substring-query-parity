module
public import Theory.SubstringParity

/-!
# Prefix queries and exceptional words

The queries are unanchored and use the Boolean oracle on finite words. A
repeated prefix may overlap its original occurrence.
-/
@[expose] public section
noncomputable section
namespace Theory.SubstringPrefix

open Finset SubstringParity
open scoped Classical

variable {n a l r : ℕ} {x y : Fin n → Bool}

def flipBit (i : Fin n) (x : Fin n → Bool) (j : Fin n) : Bool :=
  if j = i then !(x j) else x j

def «prefix» (x : Fin n → Bool) (l : ℕ) : Question n :=
  ⟨⟨min l n,by omega⟩,fun i => x ⟨i.val,by omega⟩⟩

/-- The copy starts at position r, with positions indexed from zero. -/
def CopyAt (a r : ℕ) (x : Fin n → Bool) : Prop :=
  ∃ h : r + a ≤ n, ∀ i : Fin a, x ⟨r+i.val,by omega⟩ = x ⟨i.val,by omega⟩

def Exceptional (a : ℕ) (x : Fin n → Bool) : Prop :=
  ∃ r : ℕ, 0 < r ∧ CopyAt a r x

theorem prefix_eq (h : ∀ i : Fin n, i.val < l → x i = y i) :
    «prefix» x l = «prefix» y l := by
  unfold «prefix»
  congr 1
  funext i
  exact h _ (by simp; omega)

theorem prefix_eq_iff : «prefix» x l = «prefix» y l ↔
    ∀ i : Fin n, i.val < l → x i = y i := by
  refine ⟨fun he i hi => ?_,prefix_eq⟩
  have h := eq_of_heq (Sigma.mk.inj he).2
  exact congrFun h (⟨i.val,by omega⟩ : Fin (min l n))

/-- When the length fits, the test is exactly an unanchored copy of
that many initial bits. -/
theorem oracle_prefix_iff (hl : l ≤ n) :
    oracle x («prefix» y l) = true ↔
      ∃ r : ℕ, ∃ h : r + l ≤ n,
        ∀ j : Fin l, x ⟨r+j.val,by omega⟩ = y ⟨j.val,by omega⟩ := by
  simp only [oracle,«prefix»,decide_eq_true_eq,Nat.min_eq_left hl]
  constructor
  · rintro ⟨r,h,s⟩
    exact ⟨r,h,fun j => s (⟨j.val,by omega⟩ : Fin (min l n))⟩
  · rintro ⟨r,h,s⟩
    refine ⟨r,h,?_⟩
    intro j
    exact s ⟨j.val,by omega⟩

theorem oracle_prefix (x : Fin n → Bool) (l : ℕ) :
    oracle x («prefix» x l) = true := by
  unfold oracle
  apply decide_eq_true
  exact ⟨0,by simp [«prefix»],fun j => congrArg x (Fin.ext (Nat.zero_add j.val))⟩

theorem oracle_full (x y : Fin n → Bool) :
    oracle x («prefix» y n) = true ↔ y = x := by
  constructor
  · intro h
    obtain ⟨r,hr,hs⟩ := (oracle_prefix_iff le_rfl).mp h
    have e : r = 0 := by omega
    subst r
    funext i
    simpa using (hs i).symm
  · rintro rfl
    exact oracle_prefix _ _

/-- Extending a unique initial segment preserves uniqueness. -/
theorem unique_offset (hx : ¬ Exceptional a x) (hal : a ≤ l) (hc : CopyAt l r x) :
    r = 0 := by
  by_contra hr
  obtain ⟨h,s⟩ := hc
  exact hx ⟨r,by omega,by omega,fun j => s ⟨j.val,by omega⟩⟩

/-- At a true prefix with a unique initial segment, the sibling
obtained by flipping the final bit cannot occur anywhere. -/
theorem oracle_flip (hx : ¬ Exceptional a x) (i : Fin n) (hi : a ≤ i.val) :
    oracle x («prefix» (flipBit i x) (i.val+1)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨r,hr,hs⟩ := (oracle_prefix_iff (by omega : i.val+1 ≤ n)).mp h
  by_cases he : r = 0
  · subst r
    have heq := hs ⟨i.val,by omega⟩
    simp [flipBit] at heq
  · apply hx
    refine ⟨r,by omega,by omega,fun j => ?_⟩
    have heq := hs ⟨j.val,by omega⟩
    have hne : (⟨j.val,by omega⟩ : Fin n) ≠ i := by
      intro e
      have : j.val = i.val := congrArg Fin.val e
      omega
    simpa only [flipBit,ite_eq_right hne] using heq

/-! ### Counting repeated prefixes, including overlaps -/

/-- Delete the second copy, retaining positions below r and at least r+a. -/
private def eraseCopy (a r : ℕ) (x : Fin n → Bool) (j : Fin (n-a)) : Bool :=
  if j.val < r then x ⟨j.val,by omega⟩ else x ⟨j.val+a,by omega⟩

private theorem erase_injective (hr : 0 < r) (hx : CopyAt a r x) (hy : CopyAt a r y)
    (he : eraseCopy a r x = eraseCopy a r y) : x = y := by
  obtain ⟨h,ex⟩ := hx
  obtain ⟨_,ey⟩ := hy
  have recovered (k : ℕ) (hk : k < n) : x ⟨k,hk⟩ = y ⟨k,hk⟩ := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases before : k < r
      · let j : Fin (n-a) := ⟨k,by omega⟩
        have hj : j.val < r := before
        simpa only [eraseCopy,ite_eq_left hj] using congrFun he j
      by_cases inside : k < r+a
      · -- For an overlap, k-r might itself have been deleted. The
        -- induction gives its value because r is strictly positive.
        let j : Fin a := ⟨k-r,by omega⟩
        have hs : r + j.val = k := Nat.add_sub_of_le (le_of_not_gt before)
        have eq := (ex j).trans ((ih j.val (by omega) (by omega)).trans (ey j).symm)
        simpa only [hs] using eq
      · let j : Fin (n-a) := ⟨k-a,by omega⟩
        have hj : ¬ j.val < r := by dsimp [j]; omega
        have hs : j.val + a = k := Nat.sub_add_cancel (by omega)
        simpa only [eraseCopy,ite_eq_right hj,hs] using congrFun he j
  exact funext fun i => recovered i.val i.isLt

theorem copyAt_card (a n : ℕ) (hr : 0 < r) :
    (univ.filter (CopyAt (n := n) a r)).card ≤ 2^(n-a) := by
  have h : (univ.filter (CopyAt (n := n) a r)).card ≤
      (univ : Finset (Fin (n-a) → Bool)).card := by
    refine card_le_card_of_injOn (eraseCopy a r) (fun _ _ => mem_univ _) ?_
    exact fun _ hx _ hy => erase_injective hr (mem_filter.mp hx).2 (mem_filter.mp hy).2
  simpa only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h

/-- Union bound over positive shifts. We sum over shifts 1 through n,
with the impossible shifts contributing nothing. -/
theorem exceptional_card (_ha : a ≤ n) :
    (univ.filter (Exceptional (n := n) a)).card ≤ n*2^(n-a) := by
  let S (j : ℕ) := univ.filter (CopyAt (n := n) a (j+1))
  have sub : univ.filter (Exceptional (n := n) a) ⊆ (range n).biUnion S := by
    intro x hx
    obtain ⟨r,hr,hc⟩ := (mem_filter.mp hx).2
    obtain ⟨h,hs⟩ := hc
    cases r with
    | zero => omega
    | succ j =>
      exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨mem_univ x,h,hs⟩⟩
  calc
    _ ≤ ∑ j ∈ range n, (S j).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ range n, 2^(n-a) :=
      sum_le_sum fun j _ => copyAt_card a n (Nat.succ_pos j)
    _ = _ := by simp

/-! ### A uniformly guessed prefix -/

/-- Among all full-length guesses, exactly 2^a agree on the specified
first n-a bits. The last a bits are free. -/
theorem matching_count (x : Fin n → Bool) (ha : a ≤ n) :
    (univ.filter fun y => «prefix» y (n-a) = «prefix» x (n-a)).card = 2^a := by
  let extend (z : Fin a → Bool) (i : Fin n) :=
    if h : i.val < n-a then x i else z ⟨i.val-(n-a),by omega⟩
  let tail (y : Fin n → Bool) (j : Fin a) := y ⟨n-a+j.val,by omega⟩
  have left : Function.LeftInverse tail extend := by
    intro z
    funext j
    have h : ¬ n-a+j.val < n-a := by omega
    simp only [tail,extend,dite_eq_right h,Nat.add_sub_cancel_left]
  have he : (univ.filter fun y => «prefix» y (n-a) = «prefix» x (n-a)) =
      univ.image extend := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_image,prefix_eq_iff]
    constructor
    · intro h
      refine ⟨tail y,?_⟩
      funext i
      unfold extend
      split
      · exact (h i ‹_›).symm
      · exact congrArg y (Fin.ext (Nat.add_sub_of_le (le_of_not_gt ‹_›)))
    · rintro ⟨z,rfl⟩ i hi
      simp only [extend,dite_eq_left hi]
  rw [he,card_image_of_injective _ left.injective,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]

/-- Matching the initial prefix suffices for a positive answer. The
unanchored oracle can also accept other guesses. -/
theorem guess_count (x : Fin n → Bool) (ha : a ≤ n) :
    2^a ≤ (univ.filter fun y => oracle x («prefix» y (n-a)) = true).card := by
  rw [← matching_count x ha]
  apply card_le_card
  intro y hy
  obtain ⟨hu,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hu,by rw [he,oracle_prefix]⟩

end Theory.SubstringPrefix
end
end
