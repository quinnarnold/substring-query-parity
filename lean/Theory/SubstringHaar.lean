module
public import Theory.SubstringPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Haar projections for a block of prefix queries

The candidate register ranges over the whole Boolean cube. At
level i we average over the suffix after i and take the part odd
under flipping bit i. On a phase query with weight determined by
earlier bits this gives exactly the signed sibling difference.

Different levels have orthogonal ranges. The summed output and
the level-by-level residuals together preserve squared norm on
arbitrary real inputs, including those arising on inconsistent
oracles.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringHaar

open Finset Theory.SubstringPrefix

variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool

/-! ## Averaging over suffixes -/

/-- Keep x through bit i, then use the suffix of y. -/
def splice (i : Fin n) (x y : Cube n) : Cube n :=
  fun k => if k.val < i.val+1 then x k else y k

private def exchange (i : Fin n) (p : Cube n × Cube n) : Cube n × Cube n :=
  (splice i p.1 p.2, splice i p.2 p.1)

private theorem exchange_twice (i : Fin n) : Function.Involutive (exchange i) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext k <;> by_cases h : k.val < i.val+1 <;> simp [exchange,splice,h]

private theorem flip_twice (i : Fin n) : Function.Involutive (flipBit i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flipBit,h]

private theorem size_ne (n : ℕ) : (Fintype.card (Cube n) : ℝ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α:=Cube n)).ne'

def average (i : Fin n) (u : Cube n → ℝ) (x : Cube n) : ℝ :=
  (Fintype.card (Cube n) : ℝ)⁻¹ * ∑ y, u (splice i x y)

private theorem average_fixed (i : Fin n) (u : Cube n → ℝ)
    (h : ∀ x y, (∀ k : Fin n, k.val < i.val+1 → x k = y k) → u x = u y)
    (x : Cube n) : average i u x = u x := by
  have e (y) : u (splice i x y) = u x := h _ _ (by intro k hk; simp [splice,hk])
  simp only [average,e,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (size_ne n)]

private theorem average_prefix (i : Fin n) (u : Cube n → ℝ) {x y : Cube n}
    (h : ∀ k : Fin n, k.val < i.val+1 → x k = y k) :
    average i u x = average i u y := by
  have e (z) : splice i x z = splice i y z := by
    funext k
    by_cases hk : k.val < i.val+1
    · simp [splice,hk,h k hk]
    simp [splice,hk]
  simp only [average,e]

/-- Averaging against a function depending only on the prefix
preserves the sum of products. Swap the two suffixes. -/
private theorem average_pair (i : Fin n) (u v : Cube n → ℝ)
    (h : ∀ x y, (∀ k : Fin n, k.val < i.val+1 → x k = y k) → v x = v y) :
    (∑ x, average i u x * v x) = ∑ x, u x * v x := by
  have swap := Equiv.sum_comp (exchange_twice i).toPerm (fun p => u p.1 * v p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at swap
  change (∑ x, ∑ y, u (splice i x y) * v (splice i x y)) =
    ∑ x, ∑ _ : Cube n, u x * v x at swap
  have eq (x y) : v (splice i x y) = v x := h _ _ (by intro k hk; simp [splice,hk])
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at swap
  simp only [average,mul_assoc,sum_mul,← mul_sum,swap,inv_mul_cancel_left₀ (size_ne n)]


/-! ## Projection and matrix entries -/

/-- Conditional expectation through bit i, followed by the odd part
under the bit flip. -/
def project (i : Fin n) (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (2:ℝ)⁻¹ * (average i u x - average i u (flipBit i x))

/-- Real success matrix. It is fixed before seeing the answers. -/
def P (i : Fin n) (x z : Fin n → Bool) : ℝ :=
  project i (fun y => if y = z then 1 else 0) x

private theorem average_matrix (i : Fin n) (u : Cube n → ℝ) (x : Cube n) :
    (∑ z, average i (fun y => if y = z then 1 else 0) x * u z) = average i u x := by
  simp only [average,mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm]
  simp [ite_mul]

theorem matrix (i : Fin n) (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (∑ z, P i x z * u z) = project i u x := by
  simp only [P,project,mul_assoc,sub_mul,← mul_sum,sum_sub_distrib,average_matrix]

theorem linear (i : Fin n) (u v : (Fin n → Bool) → ℝ) (a b : ℝ) (x : Fin n → Bool) :
    project i (fun z => a * u z + b * v z) x = a * project i u x + b * project i v x := by
  rw [← matrix,← matrix,← matrix, mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  ring

/-- The projected value is unchanged when only the suffix changes. -/
theorem through (i : Fin n) (u : (Fin n → Bool) → ℝ) (x y : Fin n → Bool)
    (h : ∀ k : Fin n, k.val < i.val+1 → x k = y k) :
    project i u x = project i u y := by
  have e : ∀ k : Fin n, k.val < i.val+1 → flipBit i x k = flipBit i y k := by
    intro k hk
    simp only [flipBit,h k hk]
  rw [project,project,average_prefix i u h,average_prefix i u e]

theorem antisymmetric (i : Fin n) (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    project i u (flipBit i x) = -project i u x := by
  rw [project,project,flip_twice i]
  ring

theorem idempotent (i : Fin n) (u : (Fin n → Bool) → ℝ) :
    project i (project i u) = project i u := by
  funext x
  rw [project,average_fixed i _ (through i u),average_fixed i _ (through i u),antisymmetric]
  ring


/-- A phase determined by the bits through i, weighted by a function
of strictly earlier bits. The result has the order sibling minus true
candidate, so negating this output gives the prefix difference. -/
theorem action (i : Fin n) (w : (Fin n → Bool) → ℝ) (p : (Fin n → Bool) → Bool)
    (hw : ∀ x y, (∀ k : Fin n, k.val < i.val → x k = y k) → w x = w y)
    (hp : ∀ x y, (∀ k : Fin n, k.val < i.val+1 → x k = y k) → p x = p y)
    (x : Fin n → Bool) :
    (∑ z, P i x z * (w z * (if p z then (-1:ℝ) else 1))) =
      w x * ((if p (flipBit i x) then 1 else 0) - (if p x then 1 else 0)) := by
  let u (z) := w z * (if p z then (-1:ℝ) else 1)
  have hu (y z : Fin n → Bool) (h : ∀ k : Fin n, k.val < i.val+1 → y k = z k) : u y = u z := by
    simp only [u,hp y z h,hw y z (fun j hj => h j (by omega))]
  have prior : w (flipBit i x) = w x := by
    apply hw
    intro k hk
    have ne : k ≠ i := by omega
    simp [flipBit,ne]
  rw [matrix,project,average_fixed i u hu,average_fixed i u hu]
  unfold u
  rw [prior]
  cases p x <;> cases p (flipBit i x) <;> simp <;> ring


/-! ## Orthogonality and the exact norm identity -/

/-- The residual at a level is orthogonal to every output at that level. -/
theorem pairing (i : Fin n) (u v : (Fin n → Bool) → ℝ) :
    (∑ x, project i u x * project i v x) = ∑ x, u x * project i v x := by
  have neg : (∑ x, average i u (flipBit i x) * project i v x) =
      -(∑ x, average i u x * project i v x) := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (flip_twice i).toPerm
    intro x
    change _ = -(average i u (flipBit i x) * project i v (flipBit i x))
    rw [antisymmetric,mul_neg,neg_neg]
  calc
    _ = (2:ℝ)⁻¹ * ((∑ x, average i u x * project i v x) -
        (∑ x, average i u (flipBit i x) * project i v x)) := by
          rw [← sum_sub_distrib,mul_sum]
          apply sum_congr rfl
          intro x _
          rw [project,mul_assoc,sub_mul]
    _ = _ := by rw [neg,average_pair i u _ (through i v)]; ring

theorem symmetric (i : Fin n) (u v : (Fin n → Bool) → ℝ) :
    (∑ x, project i u x * v x) = ∑ x, u x * project i v x := by
  rw [← pairing i u v]
  calc
    _ = ∑ x, v x * project i u x := sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = ∑ x, project i v x * project i u x := (pairing i v u).symm
    _ = _ := sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem earlier {i j : Fin n} (h : i < j) (u v : Cube n → ℝ) :
    (∑ x, project i u x * project j v x) = 0 := by
  have fixed (x) : project i u (flipBit j x) = project i u x := by
    apply through
    intro k hk
    have ne : k ≠ j := by omega
    simp [flipBit,ne]
  have eq : (∑ x, project i u x * project j v x) =
      -(∑ x, project i u x * project j v x) := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (flip_twice j).toPerm
    intro x
    change _ = -(project i u (flipBit j x) * project j v (flipBit j x))
    rw [fixed,antisymmetric,mul_neg,neg_neg]
  linarith

/-- Ranges at distinct levels are orthogonal by the flip at the
later of the two bits. -/
theorem orthogonal {i j : Fin n} (h : i ≠ j) (u v : (Fin n → Bool) → ℝ) :
    (∑ x, project i u x * project j v x) = 0 := by
  rcases lt_or_gt_of_ne h with a|a
  · exact earlier a u v
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (earlier a v u)

/-- Splitting one input into its projection and residual preserves
the sum of squares without any assumption on the input. -/
theorem split_norm (i : Fin n) (u : (Fin n → Bool) → ℝ) :
    (∑ x, (project i u x)^2) + (∑ x, (u x - project i u x)^2) = ∑ x, (u x)^2 := by
  have eq : (∑ x, (u x - project i u x)^2) =
      (∑ x, (u x)^2) - 2 * (∑ x, u x * project i u x) + (∑ x, (project i u x)^2) := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [eq,← pairing i u u]
  simp only [← sq]
  ring


variable {κ : Type} [Fintype κ]

theorem orthogonal_sum (idx : κ → Fin n) (inj : Function.Injective idx)
    (u : κ → (Fin n → Bool) → ℝ) :
    (∑ x, (∑ j, project (idx j) (u j) x)^2) = ∑ j, ∑ x, (project (idx j) (u j) x)^2 := by
  let q j x := project (idx j) (u j) x
  calc
    _ = ∑ x, ∑ j, ∑ k, q j x * q k x := by
      simp only [q,sq,sum_mul]
      simp only [mul_sum]
    _ = ∑ j, ∑ x, ∑ k, q j x * q k x := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [sum_comm,sum_eq_single j]
      · simp only [q,sq]
      · exact fun k _ ne => orthogonal (inj.ne ne.symm) _ _
      · exact fun no => (no (mem_univ j)).elim

/-- Sum the success components and keep each residual in its own
level register. This exhibits a real isometry with explicit failures. -/
theorem norm_identity (idx : κ → Fin n) (inj : Function.Injective idx)
    (u : κ → (Fin n → Bool) → ℝ) :
    (∑ x, (∑ j, ∑ z, P (idx j) x z * u j z)^2) +
      (∑ j, ∑ x, (u j x - ∑ z, P (idx j) x z * u j z)^2) = ∑ j, ∑ x, (u j x)^2 := by
  simp only [matrix,orthogonal_sum idx inj u]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun j _ => split_norm (idx j) (u j))

/-- Real contraction in the full candidate register. -/
theorem contract (idx : κ → Fin n) (inj : Function.Injective idx)
    (u : κ → (Fin n → Bool) → ℝ) :
    (∑ x, (∑ j, ∑ z, P (idx j) x z * u j z)^2) ≤ ∑ j, ∑ x, (u j x)^2 := by
  rw [← norm_identity idx inj u]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))

end Theory.SubstringHaar
end
end
