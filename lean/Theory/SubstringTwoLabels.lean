module
public import Theory.SubstringRepeat
public import Theory.SubstringTwoBlock

/-!
# Unanchored interval queries around a common core

Every window contains the same interior word. If that word occurs
only once, an occurrence of the window must have the intended start.
Flipping either endpoint or both endpoints then forces rejection.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTwoLabels

open Finset Theory.SubstringParity Theory.SubstringTwoBlock
open Theory.SubstringPrefix (flipBit)
open scoped Classical

variable {n u b t : ℕ} {x z : X n} {i j : Fin n}

/-- The core obtained by removing u bits from each end repeats
at another start, possibly overlapping its original position. -/
def Exceptional (u : ℕ) (x : X n) : Prop :=
  SubstringRepeat.RepeatsAt x (n-2*u) u

theorem exceptional_card (hfit : 2*u < n) :
    (univ.filter (Exceptional (n := n) u)).card ≤ n * 2^(n-(n-2*u)) :=
  SubstringRepeat.fixed n u (n-2*u) (by omega)

/-- Outside the exceptional set, matching the central bits determines
the start of the copy. -/
private theorem unique_start {p : ℕ} (hfit : 2*u < n) (hx : ¬ Exceptional u x)
    (hp : p + (n-2*u) ≤ n)
    (he : ∀ k : Fin (n-2*u), x ⟨p+k.val,by omega⟩ = x ⟨u+k.val,by omega⟩) :
    p = u := by
  by_contra ne
  let f (k : Fin (n-2*u)) := x ⟨u+k.val,by omega⟩
  apply hx
  refine ⟨p,ne,List.ofFn f,List.length_ofFn,?_,?_⟩
  · unfold SubstringRepeat.At
    rw [List.length_ofFn]
    refine ⟨by omega,fun k hk => ?_⟩
    rw [List.getElem?_ofFn,dite_eq_left (by omega),List.getElem?_ofFn,dite_eq_left hk]
  · unfold SubstringRepeat.At
    rw [List.length_ofFn]
    refine ⟨hp,fun k hk => ?_⟩
    rw [List.getElem?_ofFn,dite_eq_left (by omega),List.getElem?_ofFn,dite_eq_left hk]
    exact congrArg some (he ⟨k,hk⟩)

/-- The query contains both endpoints of the candidate interval. -/
def window (i j : Fin n) (x : X n) : Question n :=
  ⟨⟨j.val+1-i.val,by omega⟩,fun k : Fin (j.val+1-i.val) => x ⟨i.val+k.val,by omega⟩⟩

theorem window_eq (h : ∀ k, i ≤ k → k ≤ j → x k = z k) :
    window i j x = window i j z := by
  unfold window
  congr 1
  funext k
  have hk : k.val < j.val+1-i.val := k.isLt
  apply h <;> simp only [Fin.le_def] <;> omega

theorem hit (i j : Fin n) (x : X n) : oracle x (window i j x) = true := by
  unfold oracle
  apply decide_eq_true
  exact ⟨i.val,by simp [window]; omega,fun _ => rfl⟩

/-- A window agreeing on the core can occur only at its own start. -/
theorem aligned (hfit : 2*u < n) (hl : i.val < u) (hr : n-u ≤ j.val)
    (hx : ¬ Exceptional u x)
    (hc : ∀ k : Fin n, u ≤ k.val → k.val < n-u → x k = z k)
    (h : oracle x (window i j z) = true) :
    ∀ k, i ≤ k → k ≤ j → x k = z k := by
  unfold oracle at h
  obtain ⟨p,hp,copy⟩ := of_decide_eq_true h
  change p + (j.val+1-i.val) ≤ n at hp
  change ∀ k : Fin (j.val+1-i.val), x ⟨p+k.val,by omega⟩ = z ⟨i.val+k.val,by omega⟩ at copy
  let d := u-i.val
  have du : i.val+d = u := Nat.add_sub_of_le hl.le
  have same : p+d = u := by
    apply unique_start hfit hx (by omega)
    intro k
    have eq := copy ⟨d+k.val,by omega⟩
    simp only [← Nat.add_assoc,du] at eq
    exact eq.trans (hc _ (by simp) (by simp; omega)).symm
  have start : p = i.val := Nat.add_right_cancel (same.trans du.symm)
  subst p
  intro k hi hj
  have eq := copy ⟨k.val-i.val,by omega⟩
  simpa only [Nat.add_sub_of_le (show i.val ≤ k.val from hi)] using eq

/-- Changing an endpoint while preserving the core rules out every
occurrence, including shifted copies overlapping the original. -/
theorem miss (hfit : 2*u < n) (hl : i.val < u) (hr : n-u ≤ j.val)
    (hx : ¬ Exceptional u x)
    (hc : ∀ k : Fin n, u ≤ k.val → k.val < n-u → x k = z k)
    (ne : x i ≠ z i ∨ x j ≠ z j) : oracle x (window i j z) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := aligned hfit hl hr hx hc h
  exact ne.elim (fun e => e (eq i le_rfl (by omega))) (fun e => e (eq j (by omega) le_rfl))

theorem answers (hfit : 2*u < n) (hl : i.val < u) (hr : n-u ≤ j.val)
    (hx : ¬ Exceptional u x) :
    oracle x (window i j x) = true ∧
    oracle x (window i j (flipBit i x)) = false ∧
    oracle x (window i j (flipBit j x)) = false ∧
    oracle x (window i j (flipBit i (flipBit j x))) = false := by
  have hi (k : Fin n) (hk : u ≤ k.val) : k ≠ i := by omega
  have hj (k : Fin n) (hk : k.val < n-u) : k ≠ j := by omega
  have ne : i ≠ j := by omega
  refine ⟨hit _ _ _,miss hfit hl hr hx ?_ (.inl ?_),miss hfit hl hr hx ?_ (.inr ?_),
    miss hfit hl hr hx ?_ (.inl ?_)⟩
  · intro k h _
    simp [flipBit,hi k h]
  · simp [flipBit]
  · intro k _ h
    simp [flipBit,hj k h]
  · simp [flipBit]
  · intro k h g
    simp [flipBit,hi k h,hj k g]
  · simp [flipBit,ne]

/-- At each step the two indices select the endpoints. The question
is the candidate's contiguous substring between those endpoints. -/
def label (l r : Fin t → A b → Fin n) (x : X n) (a : A b) (j : Fin t) : Question n :=
  window (l j a) (r j a) x

/-- A single choice of labels works on every input with a unique
central word, simultaneously in every round and at every interval. -/
theorem labels (hfit : 2*(t*b) < n) (l r : Fin t → A b → Fin n)
    (hl : ∀ j a, (l j a).val < t*b) (hr : ∀ j a, n-t*b ≤ (r j a).val) :
    ∃ label : X n → A b → Fin t → Question n,
      (∀ (x z : X n) a j, (∀ k, l j a ≤ k → k ≤ r j a → x k = z k) →
        label x a j = label z a j) ∧
      ∀ x : X n, ¬ Exceptional (t*b) x → ∀ j a,
        oracle x (label x a j) = true ∧
        oracle x (label (flipBit (l j a) x) a j) = false ∧
        oracle x (label (flipBit (r j a) x) a j) = false ∧
        oracle x (label (flipBit (l j a) (flipBit (r j a) x)) a j) = false :=
  ⟨label l r,fun _ _ _ _ h => window_eq h,fun _ hx j a => answers hfit (hl j a) (hr j a) hx⟩

end Theory.SubstringTwoLabels
end
end
