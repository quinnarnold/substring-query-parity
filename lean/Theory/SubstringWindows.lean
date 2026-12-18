module
public import Theory.SubstringLayers

/-!
# Windows of the route words

Use m + 1 letters in a wire, including its leading letter. The tape
contains that initial wire and one newly emitted letter per stage.
The prefix of the route up to every layer is a permutation. Thus one
can recover every switch entry from these tapes.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringWindows

open SubstringLayers SubstringProduct SubstringWalsh

abbrev Wire (h m : ℕ) := W h × (Fin m → W h)
abbrev Config (h m n : ℕ) := Setting (L n (Fin m → W h)) h

variable {h m n : ℕ}

/-- Apply the stages with index strictly less than j. -/
def visit (s : Config h m n) (j : ℕ) : Equiv.Perm (Wire h m) :=
  (((List.finRange n).take j).reverse.map (stage (shift h m) s)).prod

theorem visit_zero (s : Config h m n) (x : Wire h m) : visit s 0 x = x := by
  simp [visit]

theorem visit_end (s : Config h m n) (x : Wire h m) :
    visit s n x = route (shift h m) s x := by
  rw [visit, List.take_of_length_le (by simp), route]

theorem visit_succ (s : Config h m n) (j : Fin n) (x : Wire h m) :
    visit s (j.val+1) x = stage (shift h m) s j (visit s j.val x) := by
  have lt : j.val < (List.finRange n).length := by simp
  have get : (List.finRange n)[j.val] = j := by rw [List.getElem_finRange]; rfl
  unfold visit
  rw [List.take_succ_eq_append_getElem lt, get, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons,
    List.prod_cons, Equiv.Perm.mul_apply]

/-- Positions after the final emitted letter are padded with zero. -/
def tape (s : Config h m n) (x : Wire h m) (i : ℕ) : W h :=
  if hi : i < m+1 then word h m x ⟨i,hi⟩ else
    if hj : i-(m+1) < n then
      let j : Fin n := ⟨i-(m+1),hj⟩
      let y := visit s j.val x
      s (j,y.2) y.1
    else 0

theorem initial (s : Config h m n) (x : Wire h m) (i : Fin (m+1)) :
    tape s x i.val = word h m x i := by
  rw [tape, dite_eq_left i.isLt]

theorem appended (s : Config h m n) (x : Wire h m) (j : Fin n) :
    tape s x (j.val+(m+1)) = s (j,(visit s j.val x).2) (visit s j.val x).1 := by
  rw [tape, dite_eq_right (by omega)]
  simp

/-- Every complete window reads the wire at that layer, including the
last layer j = n. This also covers a one-letter wire. -/
theorem window (s : Config h m n) (x : Wire h m) {j : ℕ} (hj : j ≤ n)
    (i : Fin (m+1)) : tape s x (j+i.val) = word h m (visit s j x) i := by
  induction j generalizing i with
  | zero => rw [Nat.zero_add, visit_zero, initial]
  | succ j ih =>
    let k : Fin n := ⟨j,hj⟩
    have step : word h m (visit s (j+1) x) =
        Fin.snoc (visit s j x).2 (s (k,(visit s j x).2) (visit s j x).1) := by
      rw [visit_succ s k]
      exact stage_word s k _ _
    rw [step]
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [Fin.snoc_last, show j+1+(Fin.last m).val = k.val+(m+1) by
        simp [k, Nat.add_assoc, Nat.add_comm 1 m]]
      exact appended s x k
    · rw [Fin.snoc_castSucc, show j+1+a.castSucc.val = j+a.succ.val by
        simp [Nat.add_assoc, Nat.add_comm 1 a.val], ih (by omega)]
      simp only [word, Fin.consEquiv_apply, Fin.cons_succ]

/-- Recover a switch entry by choosing the input whose route reaches
its row at the specified stage. -/
theorem eq_of_tape {s s' : Config h m n}
    (same : ∀ x i, i < n+(m+1) → tape s x i = tape s' x i) : s = s' := by
  funext ⟨j,u⟩
  apply Equiv.ext
  intro b
  obtain ⟨x, reach⟩ := (visit s j.val).surjective (b,u)
  have wire : visit s j.val x = visit s' j.val x := by
    apply (word h m).injective
    funext i
    rw [← window s x j.isLt.le, ← window s' x j.isLt.le]
    exact same x _ (by omega)
  have eq := same x (j.val+(m+1)) (by omega)
  rw [appended, appended, ← wire, reach] at eq
  exact eq

theorem sign_eq_of_tape {s s' : Config h m n}
    (same : ∀ x i, i < n+(m+1) → tape s x i = tape s' x i) : sign s = sign s' := by
  rw [eq_of_tape same]

end Theory.SubstringWindows
end
end
