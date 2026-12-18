module
public import Theory.SubstringTraces
public import Theory.SubstringPayload

/-!
# Reading the exposed raw bits of a record on a terminal class

A wire has m+1 letters here. With either record boundary visible,
a fragment meeting an intermediate field determines its address
before any partial letter is completed.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringRead

open SubstringLayers SubstringWindows SubstringWalsh SubstringPayload SubstringTraces

abbrev Cfg (h m r : ℕ) := Config h m (r*(m+1))
abbrev Endpoints (h m : ℕ) := G h (Fin m → W h)

variable {h m r k p e i a d : ℕ}

def fiber (r : ℕ) (g : Endpoints h m) (s : Cfg h m r) : Prop :=
  route (shift h m) s = g

def Agree (m r k p e : ℕ) (x y : ℕ → W h) : Prop :=
  ∀ i, Hit h m r k p e i → raw x i = raw y i

def Visible (h m r k p e : ℕ) : Prop :=
  ∃ i, Hit h m r k p e i ∧ m ≤ i/h ∧ i/h < r*m

variable {x y z : ℕ → W h}

theorem Agree.refl : Agree m r k p e x x := fun _ _ => rfl

theorem Agree.symm (h : Agree m r k p e x y) : Agree m r k p e y x :=
  fun i hi => (h i hi).symm

theorem Agree.trans (h : Agree m r k p e x y) (h' : Agree m r k p e y z) :
    Agree m r k p e x z :=
  fun i hi => (h i hi).trans (h' i hi)

theorem full {c : ℕ} (hh : 0 < h) (wide : width h m r k ≤ c) :
    Agree m r k 0 c x y ↔ Reads 0 ((r+1)*m) x y := by
  obtain ⟨a,d,t⟩ := clip h m r k hh (Nat.zero_le c)
  rw [t.left rfl, t.right wide] at t
  exact ⟨fun g => t.read g (by omega) (by omega), fun g => t.replay g⟩

variable {s s' : Cfg h m r} {u v : Wire h m} {g : Endpoints h m}

theorem terminal (hs : fiber r g s) (ht : fiber r g s') :
    route (shift h m) s = route (shift h m) s' := hs.trans ht.symm

theorem fixed (hh : 0 < h) (hs : fiber r g s) (ht : fiber r g s')
    (outside : ¬Visible h (m+1) r k p e) :
    Agree (m+1) r k p e (tape s u) (tape s' u) := by
  intro j hj
  have same : tape s u (j/h) = tape s' u (j/h) := by
    by_cases left : j/h < m+1
    · have hr := (reads_window s s' u u (Nat.zero_le _)).mpr
        (by rw [visit_zero,visit_zero])
      exact hr _ (Nat.zero_le _) (by omega)
    have right : r*(m+1) ≤ j/h :=
      Nat.le_of_not_gt fun t => outside ⟨j,hj,le_of_not_gt left,t⟩
    have last := (letter_lt_iff hh).mpr hj.1
    rw [Nat.succ_mul] at last
    have hr := (reads_window s s' u u le_rfl).mpr
      (by rw [visit_end,visit_end,terminal hs ht])
    exact hr _ right last
  simp only [raw,same]

/-- The address is already determined by the visible bits. In particular
we do not spend a factor q to guess a partial letter just to locate the
record. -/
theorem address (hh : 0 < h) (hs : fiber r g s) (ht : fiber r g s')
    (vis : Visible h (m+1) r k p e) (side : p = 0 ∨ width h (m+1) r k ≤ e)
    (same : Agree (m+1) r k p e (tape s u) (tape s' v)) : v = u := by
  obtain ⟨i,hi,l,b⟩ := vis
  obtain ⟨a,d,c⟩ := clip h (m+1) r k hh (show p ≤ e from hi.2.1.trans hi.2.2.le)
  obtain ⟨lo,up⟩ := c.hit _ hi
  have letter (t : ℕ) (lt : a ≤ t) (gt : t < d)
      (lf : t = a → p = 0) (rt : t = d-1 → width h (m+1) r k ≤ e) :
      tape s u t = tape s' v t := by
    apply letter_eq
    intro j
    have div : (t*h+j.val)/h = t := by
      rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    apply same
    apply c.complete <;> rwa [div]
  rcases side with hl|hr
  · have z := c.left hl
    have read : Reads 0 (m+1) (tape s u) (tape s' v) :=
      fun t _ hit => letter t (by omega) (by omega) (fun _ => hl) (by omega)
    exact read.start rfl le_rfl
  · have end' := c.right hr
    rw [Nat.succ_mul] at end'
    have read : Reads (r*(m+1)) (r*(m+1)+(m+1)) (tape s u) (tape s' v) :=
      fun t h1 h2 => letter t (by omega) (by omega) (by omega) (fun _ => hr)
    exact read.finish le_rfl rfl (terminal hs ht)

end Theory.SubstringRead
end
end
