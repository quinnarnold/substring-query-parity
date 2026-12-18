module
public import Theory.SubstringSpelling

/-!
# Recovery from a substring of at least one period

A rotation that carries one period to another must align their reserved
markers. Thus the periods coincide, and every complete record gives the
same tape. Covering the input wires recovers all switch entries.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringRecovery

open SubstringBook SubstringPayload SubstringWindows SubstringRead SubstringRotation
open SubstringMarkers (marker marker_length)
open SubstringWalsh (W)

variable {h m r k M G : ℕ} {X Y : ℕ → ℕ → W h}

/-- Both books place the reserved marker at zero. A rotation giving
another book therefore moves by zero or one full period, modulo length. -/
private theorem align (hk : 2 ≤ k) (cap : r+2 ≤ 2^(k-1)) (hg : 2*k+2 ≤ G)
    (rot : (book m r k M G X).IsRotated (book m r k M G Y)) :
    book m r k M G X = book m r k M G Y := by
  obtain ⟨i,hi,eq⟩ := List.isRotated_iff_mod.mp rot
  have head : marker k (r+1) <+: book m r k M G Y :=
    (List.prefix_append _ _).trans (List.prefix_append _ _)
  have sub : book m r k M G Y <+: (double m r k M G X).drop i := by
    rw [← eq, double, List.rotate_eq_drop_append_take hi, List.drop_append_of_le_length hi]
    exact ⟨(book m r k M G X).drop i, by rw [List.append_assoc,List.take_append_drop]⟩
  have hit := (List.prefix_iff_eq_take.mp (head.trans sub)).symm
  rw [marker_length hk, SubstringBook.marker_iff hk cap hg le_rfl, ite_eq_left rfl] at hit
  rcases hit with zero|full
  · rwa [zero,List.rotate_zero] at eq
  · rw [← book_length hk hg m r M X] at full
    rwa [full,List.rotate_length] at eq

/-- Read every tape position belonging to an address in the book. -/
private theorem read_record (hh : 0 < h) (hm : 0 < m) (hk : 2 ≤ k) (hg : 2*k+2 ≤ G)
    (eq : book m r k M G X = book m r k M G Y) {u : ℕ} (hu : u < M) :
    SubstringTraces.Reads 0 ((r+1)*m) (X u) (Y u) := by
  have both : double m r k M G X = double m r k M G Y := by rw [double,double,eq]
  apply (SubstringRead.full (k := k) hh le_rfl).mp
  apply (SubstringSpelling.iff_agree hh hm hk).mp
  intro i hi _ _
  have twice : u < 2*M := by omega
  have read := record_get (X := X) hk hg twice hi
  rw [both, record_get hk hg twice hi, Nat.mod_eq_of_lt hu] at read
  exact read.symm

/-- Long matches determine a single setting. The two cut bits are
arbitrary, and the address list need only cover the input wires. -/
theorem unique {h m r k M G e : ℕ} (hh : 0 < h) (hk : 2 ≤ k)
    (cap : r+2 ≤ 2^(k-1)) (hg : 2*k+2 ≤ G)
    (A : ℕ → Wire h m) (sur : ∀ u, ∃ t < M, A t = u)
    (s t : Cfg h m r) (c c' : Bool) (w : List Bool)
    (long : G + M * width h (m+1) r k ≤ w.length)
    (first : Matches (output (book (m+1) r k M G (fun i => tape s (A i))) e c) w)
    (second : Matches (output (book (m+1) r k M G (fun i => tape t (A i))) e c') w) :
    s = t := by
  have left := SubstringRotation.long (by rw [book_length hk hg]; exact long) first
  have right := SubstringRotation.long (by rw [book_length hk hg]; exact long) second
  rw [book_length hk hg] at left right
  have eq := align hk cap hg (left.trans right.symm)
  apply eq_of_tape
  intro u i hi
  obtain ⟨j,hj,rfl⟩ := sur u
  exact read_record hh (Nat.succ_pos m) hk hg eq hj i (Nat.zero_le _)
    (by rw [Nat.succ_mul r]; exact hi)

end Theory.SubstringRecovery
end
end
