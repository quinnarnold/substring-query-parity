module
public import Theory.SubstringWindows

/-!
# A single path for a prescribed fragment of a route

The witness selects the fixed edges in the path. Its input need not be
the input matching the fragment in the setting being tested. When a
complete boundary window is visible, the initial address or the public
terminal permutation identifies the input.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTraces

open SubstringLayers SubstringWindows SubstringWalsh SubstringCrux

abbrev Vertex (h m n : ℕ) := Fin n × Wire h m
abbrev Edge (h m n : ℕ) := Vertex h m n × W h

variable {h m n a b d : ℕ}

def src (e : Edge h m n) : Vertex h m n := e.1

def dst (e : Edge h m n) : Option (Vertex h m n) :=
  if hj : e.1.1.val+1 < n then
    some (⟨e.1.1.val+1,hj⟩, shift h m (e.2,e.1.2.2))
  else none

def level (v : Vertex h m n) : ℕ := v.1.val

def label (e : Edge h m n) : L n (Fin m → W h) := (e.1.1,e.1.2.2)

def row (e : Edge h m n) : W h := e.1.2.1

def col (e : Edge h m n) : W h := e.2

def net (s : Config h m n) : Edge h m n → Bool :=
  SubstringProduct.edge label row col s

theorem forward (e : Edge h m n) (v : Vertex h m n) (he : dst e = some v) :
    level (src e) < level v := by
  unfold dst at he
  split at he
  · cases he
    exact Nat.lt_succ_self _
  · contradiction

theorem det (s : Config h m n) (v : Vertex h m n) :
    ∃! i, src i = v ∧ net s i = true := by
  refine ⟨(v,s (v.1,v.2.2) v.2.1), ⟨rfl, ?_⟩, ?_⟩
  · simp [net, SubstringProduct.edge, label, row, col]
  · rintro ⟨v',z⟩ ⟨rfl,hz⟩
    simp [net, SubstringProduct.edge, label, row, col] at hz
    exact congrArg (v', ·) (of_decide_eq_true hz).symm

/-- Equality on the half-open interval [a,b) of letter positions. -/
def Reads (a b : ℕ) (x y : ℕ → W h) : Prop :=
  ∀ i, a ≤ i → i < b → x i = y i

theorem Reads.restrict {x y : ℕ → W h} {c d : ℕ} (r : Reads a b x y)
    (lo : a ≤ c) (hi : d ≤ b) : Reads c d x y :=
  fun i li ri => r i (lo.trans li) (ri.trans_le hi)

theorem reads_window (s s' : Config h m n) (x y : Wire h m) (ha : a ≤ n) :
    Reads a (a+(m+1)) (tape s x) (tape s' y) ↔ visit s a x = visit s' a y := by
  constructor
  · intro r
    apply (word h m).injective
    funext i
    rw [← window s x ha, ← window s' y ha]
    exact r _ (by omega) (by omega)
  · intro hw i lo hi
    let j : Fin (m+1) := ⟨i-a,by omega⟩
    rw [show i = a+j.val by unfold j; simp [lo], window s x ha, window s' y ha, hw]

/-- The initial window determines the address without a fiber restriction. -/
theorem Reads.start {s s' : Config h m n} {x y : Wire h m}
    (r : Reads a b (tape s x) (tape s' y)) (ha : a = 0) (hb : m+1 ≤ b) : y = x := by
  have eq := (reads_window s s' x y (Nat.zero_le n)).mp
    (r.restrict ha.le (by omega))
  simpa only [visit_zero] using eq.symm

/-- A complete terminal window pins the address on a fixed permutation fiber. -/
theorem Reads.finish {s s' : Config h m n} {x y : Wire h m}
    (r : Reads a b (tape s x) (tape s' y)) (ha : a ≤ n) (hb : b = n+(m+1))
    (same : route (shift h m) s = route (shift h m) s') : y = x := by
  have eq := (reads_window s s' x y le_rfl).mp (r.restrict ha hb.ge)
  rw [visit_end, visit_end, same] at eq
  exact (route (shift h m) s').injective eq.symm

theorem Reads.address {s s' : Config h m n} {x y : Wire h m}
    (r : Reads a b (tape s x) (tape s' y))
    (same : route (shift h m) s = route (shift h m) s')
    (boundary : (a = 0 ∧ m+1 ≤ b) ∨ (b = n+(m+1) ∧ a ≤ n)) : y = x := by
  rcases boundary with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact r.start ha hb
  · exact r.finish ha hb same

private def node (s : Config h m n) (x : Wire h m) (j : ℕ) : Option (Vertex h m n) :=
  if hj : j < n then some (⟨j,hj⟩,visit s j x) else none

private def arc (s : Config h m n) (x : Wire h m) (j : Fin n) : Edge h m n :=
  ((j,visit s j.val x), tape s x (j.val+(m+1)))

private theorem arc_src (s : Config h m n) (x : Wire h m) (j : Fin n) :
    some (src (arc s x j)) = node s x j.val := by
  simp [arc, src, node]

private theorem arc_dst (s : Config h m n) (x : Wire h m) (j : Fin n) :
    dst (arc s x j) = node s x (j.val+1) := by
  simp only [dst, arc, node, appended, visit_succ]
  rfl

private theorem active (s s' : Config h m n) (x y : Wire h m) (j : Fin n)
    (at_j : visit s j.val x = visit s' j.val y) :
    net s' (arc s x j) = true ↔
      tape s x (j.val+(m+1)) = tape s' y (j.val+(m+1)) := by
  simp only [net, SubstringProduct.edge, arc, label, row, col, decide_eq_true_eq,
    appended, ← at_j]
  exact eq_comm

private theorem follows (s s' : Config h m n) (x y : Wire h m) (j : Fin n)
    (at_j : visit s j.val x = visit s' j.val y)
    (on : net s' (arc s x j) = true) :
    visit s (j.val+1) x = visit s' (j.val+1) y := by
  have eq := (active s s' x y j at_j).mp on
  rw [appended, appended, ← at_j] at eq
  rw [visit_succ, visit_succ, ← at_j]
  exact congrArg (fun z => shift h m (z,(visit s j.val x).2)) eq

private theorem enabled_cons (s : Config h m n) (e : Edge h m n) (α : Edge h m n → ℕ) :
    Enabled (net s) (atom e + α) ↔ net s e = true ∧ Enabled (net s) α := by
  constructor
  · intro he
    exact ⟨he e (by simp [atom]),fun i hi => he i (by simp [hi])⟩
  · rintro ⟨he,hα⟩ i hi
    by_cases h : e = i
    · exact h ▸ he
    · exact hα i (by simpa [atom,h] using hi)


/-- The path consists of the fixed witness edges with a ≤ j < d. Once
the incoming wire agrees, its enabled edges force the entire fragment. -/
private theorem segment (s : Config h m n) (x : Wire h m) (ha : a ≤ d) (hd : d ≤ n) :
    ∃ α, Path src dst (node s x a) (node s x d) α ∧
      ∀ (s' : Config h m n) (y : Wire h m), visit s a x = visit s' a y →
        (Enabled (net s') α ↔ Reads a (d+(m+1)) (tape s x) (tape s' y)) := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨0, .nil _, fun s' y agree => ?_⟩
    exact ⟨fun _ => (reads_window s s' x y hd).mpr agree,
      fun _ _ ne => False.elim (ne rfl)⟩
  | of_succ a ha ih =>
    let j : Fin n := ⟨a,ha.trans_le hd⟩
    obtain ⟨α, p, iff⟩ := ih
    refine ⟨atom (arc s x j) + α, ?_, fun s' y agree => ?_⟩
    · rw [← arc_src s x j]
      apply Path.cons
      rw [arc_dst]
      exact p
    rw [enabled_cons]
    constructor
    · rintro ⟨on,tail⟩ i lo hi
      by_cases eq : i = a
      · exact (reads_window s s' x y (show a ≤ n by omega)).mpr agree i lo (by omega)
      have next := follows s s' x y j agree on
      exact (iff s' y next).mp tail i (by omega) hi
    · intro r
      have on := (active s s' x y j agree).mpr (r _ (by unfold j; simp) (by
        change a+(m+1) < d+(m+1)
        omega))
      exact ⟨on, (iff s' y (follows s s' x y j agree on)).mpr
        (r.restrict (Nat.le_succ a) le_rfl)⟩

private theorem free_start (s : Config h m n) (x : Wire h m) (ha : a ≤ d) (hd : d ≤ n) :
    ∃ α, Path src dst (node s x a) (node s x d) α ∧
      ∀ s' : Config h m n, Enabled (net s') α ↔
        ∃ y, Reads a (d+(m+1)) (tape s x) (tape s' y) := by
  obtain ⟨α,p,iff⟩ := segment s x ha hd
  refine ⟨α,p,fun s' => ?_⟩
  constructor
  · intro on
    obtain ⟨y,eq⟩ := (visit s' a).surjective (visit s a x)
    exact ⟨y,(iff s' y eq.symm).mp on⟩
  · rintro ⟨y,r⟩
    have agree := (reads_window s s' x y (ha.trans hd)).mp
      (r.restrict le_rfl (Nat.add_le_add_right ha _))
    exact (iff s' y agree).mpr r

/-- Any fragment of at most m+1 letters fits in a single complete window.
The layer is clamped at n for fragments near the right boundary. -/
theorem short (s s' : Config h m n) (x : Wire h m) (small : b ≤ a+(m+1))
    (hb : b ≤ n+(m+1)) : ∃ y, Reads a b (tape s x) (tape s' y) := by
  let j := min a n
  obtain ⟨y, eq⟩ := (visit s' j).surjective (visit s j x)
  have r := (reads_window s s' x y (show j ≤ n from min_le_right _ _)).mpr eq.symm
  exact ⟨y,r.restrict (min_le_left _ _) (by unfold j; omega)⟩

/-- One path, including the empty path for short fragments, represents
all settings realizing the given tape fragment at the specified offset. -/
theorem path (s : Config h m n) (x : Wire h m) (hab : a ≤ b) (hb : b ≤ n+(m+1)) :
    ∃ (u v : Option (Vertex h m n)) (α : Edge h m n → ℕ), Path src dst u v α ∧
      ∀ s' : Config h m n, Enabled (net s') α ↔
        ∃ y, Reads a b (tape s x) (tape s' y) := by
  rcases le_or_gt (b-a) (m+1) with small|large
  · have fits : b ≤ a+(m+1) :=
      (Nat.add_sub_of_le hab).symm.le.trans (Nat.add_le_add_left small a)
    exact ⟨none,none,0,.nil _,fun s' =>
      ⟨fun _ => short s s' x fits hb, fun _ _ ne => False.elim (ne rfl)⟩⟩
  have cut : b-(m+1) ≤ n := by omega
  obtain ⟨α,p,h⟩ := free_start s x (show a ≤ b-(m+1) by omega) cut
  rw [Nat.sub_add_cancel (show m+1 ≤ b by omega)] at h
  exact ⟨_,_,α,p,h⟩

/-- Every prescription of a complete route word can be realized. At each
stage swap the leading letter with the desired next letter in every switch.
The reference setting need not lie in a specified permutation fiber. -/
theorem realize (v : ℕ → W h) :
    ∃ (s : Config h m n) (x : Wire h m), Reads 0 (n+(m+1)) v (tape s x) := by
  classical
  let s : Config h m n := fun p => Equiv.swap (v p.1.val) (v (p.1.val+(m+1)))
  let x := (word h m).symm (fun i => v i.val)
  refine ⟨s,x,?_⟩
  intro i lo hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases small : i < m+1
    · rw [initial s x ⟨i,small⟩]
      simp [x]
    let j : Fin n := ⟨i-(m+1),by omega⟩
    have hi' : i = j.val+(m+1) := by unfold j; simp [not_lt.mp small]
    have lead : v j.val = (visit s j.val x).1 := by
      have head := window s x j.isLt.le 0
      simp only [Fin.val_zero, Nat.add_zero, word, Fin.consEquiv_apply, Fin.cons_zero] at head
      exact (ih j.val (by omega) (by omega) (by omega)).trans head
    rw [hi',appended,← lead]
    exact (Equiv.swap_apply_left _ _).symm

/-- A test for a prescribed string at a fixed offset asks for some input
address, separately for each setting. One path suffices for every length.
For lengths at most the wire length the test always succeeds. -/
theorem windowTest (v : ℕ → W h) (hab : a ≤ b) (hb : b ≤ n+(m+1)) :
    (b ≤ a+(m+1) → ∀ s : Config h m n, ∃ y, Reads a b v (tape s y)) ∧
    ∃ (u w : Option (Vertex h m n)) (α : Edge h m n → ℕ), Path src dst u w α ∧
      ∀ s : Config h m n, Enabled (net s) α ↔ ∃ y, Reads a b v (tape s y) := by
  obtain ⟨s,x,hx⟩ := realize (m := m) (n := n) v
  have eq (s' : Config h m n) (y) :
      Reads a b (tape s x) (tape s' y) ↔ Reads a b v (tape s' y) := by
    unfold Reads
    exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi =>
      by rw [hx i (Nat.zero_le i) (hi.trans_le hb)]
  obtain ⟨u,w,α,p,ok⟩ := path s x hab hb
  refine ⟨?_,u,w,α,p,fun s' => (ok s').trans (exists_congr (eq s'))⟩
  exact fun small s' => (exists_congr (eq s')).mp (short s s' x small hb)

/-- For a complete route, the path has the prescribed start and the
common terminal endpoint, as required for an interval of full records. -/
theorem full (s : Config h m n) (x : Wire h m) (hn : 0 < n) :
    ∃ α, Path src dst (some (⟨0,hn⟩,x) : Option (Vertex h m n)) none α ∧
      ∀ s' : Config h m n, Enabled (net s') α ↔
        ∃ y, Reads 0 (n+(m+1)) (tape s x) (tape s' y) := by
  obtain ⟨α,p,h⟩ := free_start s x (Nat.zero_le n) le_rfl
  exact ⟨α,by simpa [node,hn,visit_zero] using p,h⟩

theorem full_fixed (s : Config h m n) (x : Wire h m) (hn : 0 < n) :
    ∃ α, Path src dst (some (⟨0,hn⟩,x) : Option (Vertex h m n)) none α ∧
      ∀ s' : Config h m n, Enabled (net s') α ↔
        Reads 0 (n+(m+1)) (tape s x) (tape s' x) := by
  obtain ⟨α,p,h⟩ := full s x hn
  refine ⟨α,p,fun s' => (h s').trans ?_⟩
  constructor
  · rintro ⟨y,r⟩
    rwa [r.start rfl (by omega)] at r
  · exact fun r => ⟨x,r⟩

end Theory.SubstringTraces
end
end
