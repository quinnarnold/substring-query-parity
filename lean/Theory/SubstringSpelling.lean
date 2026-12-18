module
public import Theory.SubstringRead
public import Theory.SubstringBook

/-!
# Reading a marked binary record

Agreement of the two
physical strings on a fragment is equivalent to agreement on its raw
data bits. With no complete marker, a visible intermediate bit puts
every observed data bit in the same wire window.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringSpelling

open SubstringPayload SubstringBook SubstringRead SubstringWindows
open SubstringMarkers (marker marker_length)
open SubstringStuff (pos pos_strictMono)
open SubstringWalsh (W)

variable {h m r k i j t p e : ℕ} {x y : ℕ → W h}

/-- Read one unstuffed bit at its actual position in the record. -/
theorem data (hh : 0 < h) (hm : 0 < m) (hk : 2 ≤ k) (x : ℕ → W h)
    (hi : i < (r+1)*(h*m)) :
    (record m r k x)[loc h m k i]? = some (raw x i) := by
  have hb := Nat.mul_pos hh hm
  have hj : i/(h*m) ≤ r := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr hi)
  have rem := Nat.mod_lt i hb
  have offset : (2*k+2) + pos k (i % (h*m)) < field h m k :=
    Nat.add_lt_add_left (pos_strictMono k rem) _
  rw [loc, Nat.add_assoc, field_get hk hj offset,
    List.getElem?_append_right (by rw [marker_length hk]; omega),
    marker_length hk, Nat.add_sub_cancel_left, SubstringStuff.data _ rem]
  rw [Nat.mul_comm (i/(h*m)), Nat.div_add_mod]

/-- Replay a physical position. Its marker, if present, is independent
of the tape. Otherwise the stuffing rule reads at most one raw position. -/
private theorem replay (hk : 2 ≤ k) (same : Agree m r k p e x y)
    (hj : j ≤ r) (ht : t < field h m k)
    (hl : p ≤ j*field h m k+t) (hu : j*field h m k+t < e) :
    (record m r k x)[j*field h m k+t]? = (record m r k y)[j*field h m k+t]? := by
  rw [field_get hk hj ht, field_get hk hj ht]
  rcases lt_or_ge t (marker k j).length with inside | after
  · rw [List.getElem?_append_left inside, List.getElem?_append_left inside]
  rw [List.getElem?_append_right after, List.getElem?_append_right after, marker_length hk]
  apply SubstringStuff.replay
  intro z hz eq
  have bound : j*(h*m)+z < (r+1)*(h*m) := by
    have le := Nat.mul_le_mul_right (h*m) hj
    rw [Nat.succ_mul r]
    omega
  rw [marker_length hk] at after
  have physical : loc h m k (j*(h*m)+z) = j*field h m k+t := by
    rw [loc_field j hz, eq]
    omega
  exact same _ ⟨bound, by rwa [physical], by rwa [physical]⟩

/-- The endpoints p and e are physical coordinates, possibly beyond
the record. Here m counts all letters in the wire. -/
theorem iff_agree (hh : 0 < h) (hm : 0 < m) (hk : 2 ≤ k) :
    (∀ i, i < width h m r k → p ≤ i → i < e →
      (record m r k x)[i]? = (record m r k y)[i]?) ↔ Agree m r k p e x y := by
  constructor
  · intro same i hi
    have he := same _ (loc_lt_width k hi.1) hi.2.1 hi.2.2
    rw [data hh hm hk x hi.1, data hh hm hk y hi.1] at he
    exact Option.some.inj he
  · intro same i hi hl hu
    have hf := field_pos h m k
    have hj : i / field h m k ≤ r := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hf).mpr hi)
    have offset : i/field h m k * field h m k + i % field h m k = i := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hr := replay hk same hj (Nat.mod_lt i hf) (by rwa [offset]) (by rwa [offset])
    rwa [offset] at hr

/-- A fragment that sees any intermediate data but no complete marker
can meet at most one field's data. The relevant marker on either side
of this field is ordinary and lies in the same record. -/
theorem one_field (hh : 0 < h) (hm : 0 < m)
    (vis : Visible h m r k p e)
    (miss : ∀ j, j ≤ r → p ≤ j*field h m k → j*field h m k+(2*k+2) ≤ e → False) :
    ∃ j, 0 < j ∧ j < r ∧ j*field h m k < p ∧
      e < (j+1)*field h m k+(2*k+2) ∧
      ∀ i, Hit h m r k p e i → j*m ≤ i/h ∧ i/h < (j+1)*m := by
  obtain ⟨i,hi,lo,up⟩ := vis
  let j := i/(h*m)
  have hj : 0 < j := by
    unfold j
    rw [← Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le hm).mpr (by simpa using lo)
  have jr : j < r := by
    unfold j
    rw [← Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul hm).mpr up
  have hb := Nat.mul_pos hh hm
  have lower : j*field h m k+(2*k+2) ≤ loc h m k i := (loc_bounds k i hb).1
  have upper : loc h m k i < (j+1)*field h m k := (loc_bounds k i hb).2
  have left := Nat.lt_of_not_ge (fun le => miss j jr.le le (lower.trans hi.2.2.le))
  have right := Nat.lt_of_not_ge (miss (j+1) jr (hi.2.1.trans upper.le))
  refine ⟨j, hj, jr, left, right, ?_⟩
  intro z hz
  have le : j ≤ z/(h*m) := by
    apply Nat.le_of_not_gt
    intro earlier
    have cmp := Nat.mul_le_mul_right (field h m k)
      (show z/(h*m)+1 ≤ j from earlier)
    exact left.not_ge (hz.2.1.trans ((loc_bounds k z hb).2.le.trans cmp))
  have lt : z/(h*m) < j+1 := by
    apply Nat.lt_of_not_ge
    intro later
    have cmp := Nat.mul_le_mul_right (field h m k) later
    have start := (loc_bounds k z hb).1
    exact right.not_ge (((Nat.add_le_add_right cmp _).trans start).trans hz.2.2.le)
  rw [← Nat.div_div_eq_div_mul] at le lt
  exact ⟨(Nat.le_div_iff_mul_le hm).mp le, (Nat.div_lt_iff_lt_mul hm).mp lt⟩

/-- At this point the network wire has m+1 letters. No endpoint
permutation constraint is needed to find a matching input. -/
theorem no_marker (hh : 0 < h) (vis : Visible h (m+1) r k p e)
    (miss : ∀ j, j ≤ r → p ≤ j*field h (m+1) k →
      j*field h (m+1) k+(2*k+2) ≤ e → False) :
    0 < p ∧ e < width h (m+1) r k ∧
    ∀ (s s' : Cfg h m r) (u : Wire h m), ∃ v : Wire h m,
      Agree (m+1) r k p e (tape s u) (tape s' v) := by
  obtain ⟨j,_,jr,left,right,only⟩ := one_field hh (Nat.succ_pos m) vis miss
  refine ⟨Nat.zero_lt_of_lt left, ?_, ?_⟩
  · have le := Nat.mul_le_mul_right (field h (m+1) k) (show j+1 ≤ r from jr)
    have hd : 2*k+2 ≤ field h (m+1) k := Nat.le_add_right _ _
    rw [width, Nat.succ_mul r]
    exact right.trans_le (Nat.add_le_add le hd)
  intro s s' u
  have small : (j+1)*(m+1) ≤ j*(m+1)+(m+1) := by rw [Nat.succ_mul j]
  have bound : (j+1)*(m+1) ≤ r*(m+1)+(m+1) :=
    (Nat.mul_le_mul_right _ (show j+1 ≤ r from jr)).trans (Nat.le_add_right _ _)
  obtain ⟨v, same⟩ := SubstringTraces.short s s' u small bound
  refine ⟨v, ?_⟩
  intro z hz
  obtain ⟨lo,hi⟩ := only z hz
  simp only [raw, same _ lo hi]

end Theory.SubstringSpelling
end
end
