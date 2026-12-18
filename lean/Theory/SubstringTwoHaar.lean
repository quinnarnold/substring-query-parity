module
public import Theory.SubstringPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Haar projections for intervals of bits

Average over the coordinates outside an interval and take the part
odd in each endpoint. Distinct intervals have orthogonal ranges since
one endpoint lies outside the other interval. Thus the sum of outputs
contracts squared norm on arbitrary input vectors.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTwoHaar

open Finset Theory.SubstringPrefix

variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool

/-! ## Conditional expectation on an interval -/

/-- Take the interval from x and all remaining bits from y. -/
def splice (i j : Fin n) (x y : Cube n) : Cube n :=
  fun k => if i ≤ k ∧ k ≤ j then x k else y k

private def exchange (i j : Fin n) (p : Cube n × Cube n) : Cube n × Cube n :=
  (splice i j p.1 p.2, splice i j p.2 p.1)

private theorem exchange_twice (i j : Fin n) : Function.Involutive (exchange i j) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext k <;> by_cases h : i ≤ k ∧ k ≤ j <;> simp [exchange,splice,h]

private theorem flip_twice (i : Fin n) : Function.Involutive (flipBit i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flipBit,h]

private theorem size_ne (n : ℕ) : (Fintype.card (Cube n) : ℝ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α:=Cube n)).ne'

def average (i j : Fin n) (u : Cube n → ℝ) (x : Cube n) : ℝ :=
  (Fintype.card (Cube n) : ℝ)⁻¹ * ∑ y, u (splice i j x y)

private theorem average_fixed (i j : Fin n) (u : Cube n → ℝ)
    (h : ∀ x y, (∀ k : Fin n, i ≤ k → k ≤ j → x k = y k) → u x = u y)
    (x : Cube n) : average i j u x = u x := by
  have e (y) : u (splice i j x y) = u x := h _ _ (by intro k hi hj; simp [splice,hi,hj])
  simp only [average,e,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (size_ne n)]

private theorem average_interval (i j : Fin n) (u : Cube n → ℝ) {x y : Cube n}
    (h : ∀ k : Fin n, i ≤ k → k ≤ j → x k = y k) :
    average i j u x = average i j u y := by
  have e (z) : splice i j x z = splice i j y z := by
    funext k
    by_cases hk : i ≤ k ∧ k ≤ j
    · simp [splice,hk,h k hk.1 hk.2]
    simp [splice,hk]
  simp only [average,e]

/-- Averaging against a function depending only on the interval
preserves the sum of products. Swap the exterior bits. -/
private theorem average_pair (i j : Fin n) (u v : Cube n → ℝ)
    (h : ∀ x y, (∀ k : Fin n, i ≤ k → k ≤ j → x k = y k) → v x = v y) :
    (∑ x, average i j u x * v x) = ∑ x, u x * v x := by
  have swap := Equiv.sum_comp (exchange_twice i j).toPerm (fun p => u p.1 * v p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at swap
  change (∑ x, ∑ y, u (splice i j x y) * v (splice i j x y)) =
    ∑ x, ∑ _ : Cube n, u x * v x at swap
  have eq (x y) : v (splice i j x y) = v x := h _ _ (by intro k hi hj; simp [splice,hi,hj])
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at swap
  simp only [average,mul_assoc,sum_mul,← mul_sum,swap,inv_mul_cancel_left₀ (size_ne n)]


/-! ## Projection and matrix entries -/

private theorem average_matrix (i j : Fin n) (u : Cube n → ℝ) (x : Cube n) :
    (∑ z, average i j (fun y => if y = z then 1 else 0) x * u z) = average i j u x := by
  simp only [average,mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm]
  simp [ite_mul]

/-- Extract the component odd in bit i. -/
def oddPart (i : Fin n) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  (2:ℝ)⁻¹ * (g x - g (flipBit i x))

/-- Orthogonal projection onto the functions of bits i through j
that change sign under each endpoint flip. -/
def P (i j : Fin n) (g : Cube n → ℝ) : Cube n → ℝ :=
  oddPart j (oddPart i (average i j g))

/-- Entries of the projection in the candidate basis. -/
def K (i j : Fin n) (x z : Cube n) : ℝ :=
  P i j (fun y => if y = z then 1 else 0) x

theorem matrix (i j : Fin n) (g : Cube n → ℝ) (x : Cube n) :
    (∑ z, K i j x z * g z) = P i j g x := by
  simp only [K,P,oddPart,mul_assoc,sub_mul,← mul_sum,sum_sub_distrib,average_matrix]

theorem linear (i j : Fin n) (g v : Cube n → ℝ) (a b : ℝ) (x : Cube n) :
    P i j (fun z => a * g z + b * v z) x = a * P i j g x + b * P i j v x := by
  rw [← matrix,← matrix,← matrix,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  ring

theorem action (i j : Fin n) (_hij : i < j) (g : Cube n → ℝ)
    (hg : ∀ x y : Cube n, (∀ k : Fin n, i ≤ k → k ≤ j → x k = y k) → g x = g y)
    (x : Cube n) :
    P i j g x =
      (g x - g (flipBit i x) - g (flipBit j x) + g (flipBit i (flipBit j x))) / 4 := by
  simp only [P,oddPart,average_fixed i j g hg]
  ring

theorem through (i j : Fin n) (g : Cube n → ℝ) (x y : Cube n)
    (h : ∀ k : Fin n, i ≤ k → k ≤ j → x k = y k) :
    P i j g x = P i j g y := by
  have hf (a : Fin n) (s t : Cube n) (he : ∀ k, i ≤ k → k ≤ j → s k = t k) :
      ∀ k, i ≤ k → k ≤ j → flipBit a s k = flipBit a t k := by
    intro k hi hj
    simp only [flipBit,he k hi hj]
  simp only [P,oddPart,average_interval i j g h,average_interval i j g (hf i _ _ h),
    average_interval i j g (hf j _ _ h),average_interval i j g (hf i _ _ (hf j _ _ h))]

private theorem flip_comm (i j : Fin n) (x : Cube n) :
    flipBit i (flipBit j x) = flipBit j (flipBit i x) := by
  funext k
  unfold flipBit
  split_ifs <;> rfl

private theorem oddPart_flip (i : Fin n) (g : Cube n → ℝ) (x : Cube n) :
    oddPart i g (flipBit i x) = -oddPart i g x := by
  rw [oddPart,oddPart,flip_twice i]
  ring

theorem flip_left (i j : Fin n) (g : Cube n → ℝ) (x : Cube n) :
    P i j g (flipBit i x) = -P i j g x := by
  simp only [P,oddPart]
  rw [flip_comm j i x,flip_twice i x,flip_twice i (flipBit j x)]
  ring

theorem flip_right (i j : Fin n) (g : Cube n → ℝ) (x : Cube n) :
    P i j g (flipBit j x) = -P i j g x :=
  oddPart_flip _ _ _

theorem fixed (i j : Fin n) (g : Cube n → ℝ)
    (hg : ∀ x y : Cube n, (∀ k : Fin n, i ≤ k → k ≤ j → x k = y k) → g x = g y)
    (hl : ∀ x, g (flipBit i x) = -g x) (hr : ∀ x, g (flipBit j x) = -g x) :
    P i j g = g := by
  funext x
  simp only [P,oddPart,average_fixed i j g hg,hl,hr]
  ring

theorem idempotent (i j : Fin n) (g : Cube n → ℝ) : P i j (P i j g) = P i j g :=
  fixed i j _ (through i j g) (flip_left i j g) (flip_right i j g)

/-! ## Orthogonality and the norm bound -/

private theorem oddPart_pair (i : Fin n) (g v : Cube n → ℝ)
    (hv : ∀ x, v (flipBit i x) = -v x) :
    (∑ x, oddPart i g x * v x) = ∑ x, g x * v x := by
  have neg : (∑ x, g (flipBit i x) * v x) = -(∑ x, g x * v x) := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (flip_twice i).toPerm
    intro x
    change _ = -(g (flipBit i x) * v (flipBit i x))
    rw [hv,mul_neg,neg_neg]
  simp only [oddPart,mul_assoc,sub_mul,← mul_sum,sum_sub_distrib,neg]
  ring

theorem pairing (i j : Fin n) (g v : Cube n → ℝ) :
    (∑ x, P i j g x * P i j v x) = ∑ x, g x * P i j v x := by
  exact (oddPart_pair j _ _ (flip_right i j v)).trans
    ((oddPart_pair i _ _ (flip_left i j v)).trans (average_pair i j g _ (through i j v)))

theorem symmetric (i j : Fin n) (g v : Cube n → ℝ) :
    (∑ x, P i j g x * v x) = ∑ x, g x * P i j v x := by
  rw [← pairing i j g v]
  calc
    _ = ∑ x, v x * P i j g x := sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = ∑ x, P i j v x * P i j g x := (pairing i j v g).symm
    _ = _ := sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem outside (i j k : Fin n) (g v : Cube n → ℝ)
    (hk : k < i ∨ j < k) (hv : ∀ x, v (flipBit k x) = -v x) :
    (∑ x, P i j g x * v x) = 0 := by
  have eq (x) : P i j g (flipBit k x) = P i j g x := by
    apply through
    intro a ha hb
    have ne : a ≠ k := by omega
    simp [flipBit,ne]
  have neg : (∑ x, P i j g x * v x) = -(∑ x, P i j g x * v x) := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (flip_twice k).toPerm
    intro x
    change _ = -(P i j g (flipBit k x) * v (flipBit k x))
    rw [eq,hv,mul_neg,neg_neg]
  linarith

/-- If left endpoints differ, use the earlier one. Otherwise the
later right endpoint is outside the other interval. -/
theorem orthogonal {i j k m : Fin n} (hne : (i,j) ≠ (k,m)) (g v : Cube n → ℝ) :
    (∑ x, P i j g x * P k m v x) = 0 := by
  rcases lt_trichotomy i k with h | rfl | h
  · exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
      (outside k m i v _ (.inl h) (flip_left i j g))
  · have h : j ≠ m := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne h with hj | hm
    · exact outside i j m g _ (.inr hj) (flip_right i m v)
    · exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
        (outside i m j v _ (.inr hm) (flip_right i j g))
  exact outside i j k g _ (.inl h) (flip_left k m v)

theorem split_norm (i j : Fin n) (g : Cube n → ℝ) :
    (∑ x, (P i j g x)^2) + (∑ x, (g x - P i j g x)^2) = ∑ x, (g x)^2 := by
  have eq : (∑ x, (g x - P i j g x)^2) =
      (∑ x, (g x)^2) - 2 * (∑ x, g x * P i j g x) + (∑ x, (P i j g x)^2) := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [eq,← pairing i j g g]
  simp only [← sq]
  ring

variable {A : Type*} [Fintype A]

theorem orthogonal_sum (l r : A → Fin n) (inj : Function.Injective (fun a => (l a,r a)))
    (g : A → Cube n → ℝ) :
    (∑ x, (∑ a, P (l a) (r a) (g a) x)^2) = ∑ a, ∑ x, (P (l a) (r a) (g a) x)^2 := by
  let q a x := P (l a) (r a) (g a) x
  calc
    _ = ∑ x, ∑ a, ∑ b, q a x * q b x := by
      simp only [q,sq,sum_mul]
      simp only [mul_sum]
    _ = ∑ a, ∑ x, ∑ b, q a x * q b x := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm,sum_eq_single a]
      · simp only [q,sq]
      · exact fun b _ ne => orthogonal (inj.ne ne.symm) _ _
      · exact fun no => (no (mem_univ a)).elim

/-- Retaining the residual in each input register gives the full
squared norm, including on inputs from inconsistent oracle answers. -/
theorem norm_identity (l r : A → Fin n) (inj : Function.Injective (fun a => (l a,r a)))
    (g : A → Cube n → ℝ) :
    (∑ x, (∑ a, P (l a) (r a) (g a) x)^2) +
      (∑ a, ∑ x, (g a x - P (l a) (r a) (g a) x)^2) = ∑ a, ∑ x, (g a x)^2 := by
  rw [orthogonal_sum l r inj g,← sum_add_distrib]
  exact sum_congr rfl fun a _ => split_norm (l a) (r a) (g a)

theorem contract (l r : A → Fin n) (_hlt : ∀ a, l a < r a)
    (inj : Function.Injective (fun a => (l a,r a))) (g : A → Cube n → ℝ) :
    (∑ x, (∑ a, P (l a) (r a) (g a) x)^2) ≤ ∑ a, ∑ x, (g a x)^2 := by
  rw [← norm_identity l r inj g]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))

end Theory.SubstringTwoHaar
end
end
