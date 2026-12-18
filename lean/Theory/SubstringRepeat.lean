module
public import Theory.SubstringUpper

/-!
# Repeated substrings

The dictionary keeps one copy of each repeated word of length at least L.
Two occurrences may overlap. For a fixed pair of starts, deleting the
later copy is injective because its bits can be recovered from left to right.
Summing over starts and lengths bounds the total size of the dictionaries.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringRepeat

open Finset
open scoped Classical

variable {n L k a b i : ℕ} {x y : Fin n → Bool} {w : List Bool}

/-- An occurrence starting at the zero-based position i. -/
def At (x : Fin n → Bool) (w : List Bool) (i : ℕ) : Prop :=
  i + w.length ≤ n ∧ ∀ j : ℕ, j < w.length → (List.ofFn x)[i+j]? = w[j]?

/-- Two occurrences at distinct positions, possibly overlapping. -/
def Twice (x : Fin n → Bool) (w : List Bool) : Prop :=
  ∃ i j : ℕ, i < j ∧ At x w i ∧ At x w j

/-- Equivalently, the prefix preceding the occurrence has length i. -/
theorem at_iff (x : Fin n → Bool) (w : List Bool) (i : ℕ) :
    At x w i ↔ ∃ a b, List.ofFn x = a++w++b ∧ a.length = i := by
  constructor
  · rintro ⟨fit,read⟩
    have pre : w <+: (List.ofFn x).drop i := by
      apply List.prefix_iff_getElem?.mpr
      intro j hj
      rw [List.getElem?_drop,read j hj,List.getElem?_eq_getElem hj]
    obtain ⟨b,hb⟩ := pre
    refine ⟨(List.ofFn x).take i,b,?_,List.length_take_of_le (by rw [List.length_ofFn]; omega)⟩
    rw [List.append_assoc,hb,List.take_append_drop]
  rintro ⟨a,b,eq,rfl⟩
  have len := congrArg List.length eq
  simp only [List.length_ofFn,List.length_append] at len
  refine ⟨by omega,fun j hj => ?_⟩
  rw [eq,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left hj]

/-- Reading the window at a witness position returns the whole word. -/
theorem At.window (h : At x w i) : ((List.ofFn x).drop i).take w.length = w := by
  obtain ⟨a,b,eq,rfl⟩ := (at_iff x w i).mp h
  rw [eq,List.append_assoc,List.drop_left,List.take_left]

/-- Move the start to an internal factor. -/
theorem At.factor {u v : List Bool} (h : At x (u++w++v) i) : At x w (i+u.length) := by
  obtain ⟨a,b,eq,rfl⟩ := (at_iff x _ i).mp h
  exact (at_iff x _ _).mpr ⟨a++u,v++b,by simpa only [List.append_assoc] using eq,
    List.length_append⟩

/-- The length-k window at a occurs at some different start. -/
def RepeatsAt (x : Fin n → Bool) (k a : ℕ) : Prop :=
  ∃ b : ℕ, b ≠ a ∧ ∃ w : List Bool, w.length = k ∧ At x w a ∧ At x w b

/-- Enumerate lengths and starts, discarding duplicate words. -/
def dict (L : ℕ) (x : Fin n → Bool) : Finset (List Bool) :=
  (Icc L n).biUnion fun k =>
    ((range n).filter (RepeatsAt x k)).image fun i => ((List.ofFn x).drop i).take k

/-- The length threshold and the two occurrence witnesses characterize membership. -/
theorem mem_dict : w ∈ dict L x ↔ L ≤ w.length ∧ Twice x w := by
  simp only [dict,mem_biUnion,mem_Icc,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨k,⟨lo,_⟩,i,⟨_,j,neq,u,rfl,left,right⟩,rfl⟩
    rw [left.window]
    refine ⟨lo,?_⟩
    rcases lt_or_gt_of_ne neq with before|after
    · exact ⟨j,i,before,right,left⟩
    · exact ⟨i,j,after,left,right⟩
  rintro ⟨lo,i,j,lt,left,right⟩
  have fit := right.1
  exact ⟨w.length,⟨lo,by omega⟩,i,⟨by omega,j,lt.ne',w,rfl,left,right⟩,left.window⟩

/-- A word is small if it is short or listed in the dictionary. -/
def small (L : ℕ) (x : Fin n → Bool) (w : List Bool) : Prop :=
  w.length < L ∨ w ∈ dict L x

theorem small_iff : small L x w ↔ w.length < L ∨ Twice x w := by
  by_cases short : w.length < L
  · simp [small,short]
  · simp [small,mem_dict,short,not_lt.mp short]

/-- Every factor of a small word is small. -/
theorem factorial (L : ℕ) (x : Fin n → Bool) (a w b : List Bool) :
    small L x (a++w++b) → small L x w := by
  rw [small_iff,small_iff]
  rintro (short|⟨i,j,lt,left,right⟩)
  · simp only [List.length_append] at short
    exact .inl (by omega)
  · exact .inr ⟨_,_,Nat.add_lt_add_right lt a.length,left.factor,right.factor⟩

/-- Deleting the last bit preserves membership down to the threshold. -/
theorem prefix_closed {u : List Bool} {b : Bool} (h : u ++ [b] ∈ dict L x)
    (hl : L ≤ u.length) : u ∈ dict L x :=
  (factorial L x [] u [b] (.inr h)).resolve_left (not_lt.mpr hl)

/-- A word outside the small family determines the entire preceding prefix. -/
theorem unique (L : ℕ) (x : Fin n → Bool) (a w b c d : List Bool) :
    ¬ small L x w → List.ofFn x = a++w++b → List.ofFn x = c++w++d → a = c := by
  intro large left right
  have one := (at_iff x w a.length).mpr ⟨a,b,left,rfl⟩
  have two := (at_iff x w c.length).mpr ⟨c,d,right,rfl⟩
  have once : ¬ Twice x w := fun h => large (small_iff.mpr (.inr h))
  rcases lt_trichotomy a.length c.length with lt|eq|gt
  · exact (once ⟨_,_,lt,one,two⟩).elim
  · rw [List.append_assoc] at left right
    exact List.append_inj_left (left.symm.trans right) eq
  · exact (once ⟨_,_,gt,two,one⟩).elim

/-! ## Two fixed starts -/

private def Collision (a b k : ℕ) (x : Fin n → Bool) : Prop :=
  ∃ w : List Bool, w.length = k ∧ At x w a ∧ At x w b

private theorem Collision.bits (h : Collision a b k x) :
    ∃ ha : a+k ≤ n, ∃ hb : b+k ≤ n, ∀ j : Fin k,
      x ⟨b+j.val,by omega⟩ = x ⟨a+j.val,by omega⟩ := by
  obtain ⟨w,rfl,⟨ha,left⟩,⟨hb,right⟩⟩ := h
  refine ⟨ha,hb,fun j => ?_⟩
  have same := (right j.val j.isLt).trans (left j.val j.isLt).symm
  rw [List.getElem?_ofFn,dite_eq_left (by omega),
    List.getElem?_ofFn,dite_eq_left (by omega)] at same
  exact Option.some.inj same

/-- Retain the positions strictly before b and those at or after b+k. -/
private def eraseLater (b k : ℕ) (x : Fin n → Bool) (j : Fin (n-k)) : Bool :=
  if j.val < b then x ⟨j.val,by omega⟩ else x ⟨j.val+k,by omega⟩

private theorem recover (lt : a < b) (hx : Collision a b k x) (hy : Collision a b k y)
    (eq : eraseLater b k x = eraseLater b k y) : x = y := by
  obtain ⟨_,fit,left⟩ := hx.bits
  obtain ⟨_,_,right⟩ := hy.bits
  have agree (i : ℕ) (hi : i < n) : x ⟨i,hi⟩ = y ⟨i,hi⟩ := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases before : i < b
      · let j : Fin (n-k) := ⟨i,by omega⟩
        have hj : j.val < b := before
        simpa only [eraseLater,ite_eq_left hj] using congrFun eq j
      by_cases inside : i < b+k
      · -- An overlapping earlier copy may itself be partly deleted.
        -- The corresponding bit is always strictly earlier than i.
        let j : Fin k := ⟨i-b,by omega⟩
        have here : b+j.val = i := Nat.add_sub_of_le (le_of_not_gt before)
        have earlier : a+j.val < i := by omega
        have same := (left j).trans ((ih _ earlier (by omega)).trans (right j).symm)
        simpa only [here] using same
      · let j : Fin (n-k) := ⟨i-k,by omega⟩
        have hj : ¬ j.val < b := by dsimp [j]; omega
        have here : j.val+k = i := Nat.sub_add_cancel (by omega)
        simpa only [eraseLater,ite_eq_right hj,here] using congrFun eq j
  exact funext fun i => agree i.val i.isLt

private theorem collision_card (n k : ℕ) (lt : a < b) :
    (univ.filter (Collision (n := n) a b k)).card ≤ 2^(n-k) := by
  have bound : (univ.filter (Collision (n := n) a b k)).card ≤
      (univ : Finset (Fin (n-k) → Bool)).card := by
    refine card_le_card_of_injOn (eraseLater b k) (fun _ _ => mem_univ _) ?_
    exact fun _ hx _ hy => recover lt (mem_filter.mp hx).2 (mem_filter.mp hy).2
  simpa only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using bound

/-- A fixed nonempty window has at most n possible other starts.
The bound counts full inputs, including those with overlapping copies. -/
theorem fixed (n a k : ℕ) (hk : 1 ≤ k) :
    (univ.filter fun x : Fin n → Bool =>
      ∃ b : ℕ, b ≠ a ∧ ∃ w : List Bool, w.length = k ∧ At x w a ∧ At x w b).card ≤
      n*2^(n-k) := by
  let S (b : ℕ) := univ.filter fun x : Fin n → Bool => b ≠ a ∧ Collision a b k x
  have sub : (univ.filter fun x : Fin n → Bool => RepeatsAt x k a) ⊆
      (range n).biUnion S := by
    intro x hx
    obtain ⟨b,neq,w,len,left,right⟩ := (mem_filter.mp hx).2
    have fit := right.1
    exact mem_biUnion.mpr ⟨b,mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_univ _,neq,w,len,left,right⟩⟩
  have size (b : ℕ) : (S b).card ≤ 2^(n-k) := by
    rcases lt_trichotomy a b with lt|eq|gt
    · refine (card_le_card ?_).trans (collision_card n k lt)
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
    · simp [S,eq]
    · refine (card_le_card ?_).trans (collision_card n k gt)
      intro x hx
      obtain ⟨w,len,left,right⟩ := (mem_filter.mp hx).2.2
      exact mem_filter.mpr ⟨mem_univ _,w,len,right,left⟩
  calc
    _ ≤ ∑ b ∈ range n, (S b).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ range n, 2^(n-k) := sum_le_sum fun b _ => size b
    _ = _ := by simp

/-! ## Sum over the input cube -/

/-- Count repeated windows first by their start, then by their input. -/
private theorem windows (n k : ℕ) (hk : 1 ≤ k) :
    (∑ x : Fin n → Bool, ((range n).filter (RepeatsAt x k)).card) ≤ n^2 * 2^(n-k) := by
  calc
    _ = ∑ a ∈ range n, (univ.filter fun x : Fin n → Bool => RepeatsAt x k a).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ range n, n*2^(n-k) := sum_le_sum fun a _ => fixed n a k hk
    _ = _ := by rw [sum_const,card_range,smul_eq_mul,sq,Nat.mul_assoc]

/-- Reflecting k to L+n-k places the scaled terms inside the geometric
sum through exponent n. This also covers an empty length interval. -/
private theorem geometric (n L : ℕ) :
    2^L * (∑ k ∈ Icc L n, 2^(n-k)) ≤ 2 * 2^n := by
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), 2^j := by
      refine sum_le_sum_of_injOn (fun k => L+(n-k)) ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
      · intro a ha b hb eq
        have := mem_Icc.mp ha
        have := mem_Icc.mp hb
        change L+(n-a) = L+(n-b) at eq
        omega
      · intro j hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        have := mem_Icc.mp hk
        exact mem_range.mpr (by omega)
      · intro k _
        rw [pow_add]
    _ ≤ _ := by
      have sum := geom_sum_mul_add (1 : ℕ) (n+1)
      rw [Nat.mul_one] at sum
      change (∑ j ∈ range (n+1), 2^j) + 1 = 2^(n+1) at sum
      rw [pow_succ] at sum
      omega

/-- The average number of distinct repeated words of length at least L
is at most 2 n² / 2^L. Each such word has a witnessing repeated window. -/
theorem count (n L : ℕ) (hL : 1 ≤ L) :
    2^L * (∑ x : Fin n → Bool, (dict L x).card) ≤ 2 * n^2 * 2^n := by
  have bound : (∑ x : Fin n → Bool, (dict L x).card) ≤
      n^2 * (∑ k ∈ Icc L n, 2^(n-k)) := by
    calc
      _ ≤ ∑ x : Fin n → Bool, ∑ k ∈ Icc L n, ((range n).filter (RepeatsAt x k)).card := by
        refine sum_le_sum fun x _ => ?_
        unfold dict
        exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
      _ ≤ _ := by
        rw [sum_comm,mul_sum]
        exact sum_le_sum fun k hk => windows n k (hL.trans (mem_Icc.mp hk).1)
  apply (Nat.mul_le_mul_left (2^L) bound).trans
  rw [Nat.mul_left_comm,Nat.mul_comm 2 (n^2),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (geometric n L)

end Theory.SubstringRepeat
end
end
