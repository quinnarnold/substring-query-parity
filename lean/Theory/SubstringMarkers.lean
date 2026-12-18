module
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.BigOperators

/-!
# Distinct field markers

A tag is an arbitrary fixed binary encoding of the index. Every run
of k consecutive ones in the stream lies in a marker. The two zero
boundaries of the tag and the first zero of the following marker protect
the data even when a field is empty.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringMarkers

variable {k a b i : ℕ} {y t : List Bool}

def tagEquiv (k : ℕ) : Fin (2^(k-1)) ≃ (Fin (k-1) → Bool) :=
  Fintype.equivOfCardEq (by simp)

def tag (k a : ℕ) : List Bool :=
  List.ofFn (tagEquiv k ⟨a % 2^(k-1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)

@[simp] theorem tag_length (k a : ℕ) : (tag k a).length = k-1 := by
  simp [tag]

theorem tag_inj (ha : a < 2^(k-1)) (hb : b < 2^(k-1)) (e : tag k a = tag k b) :
    a = b := by
  have he := (tagEquiv k).injective (List.ofFn_injective e)
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using congrArg Fin.val he

def marker (k a : ℕ) : List Bool :=
  [false] ++ List.replicate k true ++ [false] ++ tag k a ++ [false]

theorem marker_length (hk : 2 ≤ k) (a : ℕ) : (marker k a).length = 2*k+2 := by
  simp only [marker,List.length_append,List.length_replicate,List.length_singleton,tag_length]
  omega

theorem marker_prefix (hk : 2 ≤ k) (a : ℕ) : [false,true,true] <+: marker k a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 r]
  simp [marker,List.replicate_succ]

theorem marker_inj (ha : a < 2^(k-1)) (hb : b < 2^(k-1))
    (e : marker k a = marker k b) : a = b := by
  exact tag_inj ha hb (List.append_cancel_left (List.append_cancel_right e))

/-- Every complete window of k data bits contains a zero. -/
def Safe (k : ℕ) (w : List Bool) : Prop :=
  ∀ i, i+k ≤ w.length → ∃ j, i ≤ j ∧ j < i+k ∧ w[j]? = some false

def stream (k : ℕ) (blocks : List (ℕ × List Bool)) : List Bool :=
  blocks.flatMap fun z => marker k z.1 ++ z.2

@[simp] theorem stream_nil (k : ℕ) : stream k [] = [] := rfl

theorem stream_cons (k a : ℕ) (y : List Bool) (r : List (ℕ × List Bool)) :
    stream k ((a,y)::r) = marker k a ++ y ++ stream k r := rfl

theorem stream_append (k : ℕ) (l r : List (ℕ × List Bool)) :
    stream k (l ++ r) = stream k l ++ stream k r := List.flatMap_append

theorem safe_zeros (hk : 2 ≤ k) (l : ℕ) : Safe k (List.replicate l false) := by
  intro i hi
  rw [List.length_replicate] at hi
  exact ⟨i,le_rfl,by omega,by rw [List.getElem?_replicate,ite_eq_left (by omega)]⟩

private theorem marker_one (a : ℕ) {j : ℕ} (lo : 1 ≤ j) (hi : j ≤ k) :
    (marker k a)[j]? = some true := by
  rw [marker,List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp; omega),List.getElem?_replicate,
    ite_eq_left (by simp; omega)]

private theorem marker_mid (a k : ℕ) : (marker k a)[k+1]? = some false := by
  rw [marker,List.getElem?_append_left (by simp),
    List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
  simp

private theorem marker_end (hk : 2 ≤ k) (a : ℕ) : (marker k a)[2*k+1]? = some false := by
  have len : ([false] ++ List.replicate k true ++ [false] ++ tag k a).length = 2*k+1 := by
    simp only [List.length_append,List.length_replicate,List.length_singleton,tag_length]
    omega
  rw [marker,List.getElem?_append_right len.le,len,Nat.sub_self]
  rfl

private theorem stream_head (k : ℕ) (blocks : List (ℕ × List Bool)) :
    (stream k blocks)[0]? ≠ some true := by
  cases blocks <;> simp [stream,marker]

/-- A complete marker beginning at i requires this entire run of ones. -/
private theorem run_of_marker {w : List Bool} (hit : (w.drop i).take (2*k+2) = marker k a)
    (j : ℕ) (lo : i < j) (hi : j ≤ i+k) : w[j]? = some true := by
  have e := congrArg (fun l => l[j-i]?) hit
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_sub_of_le lo.le,
    marker_one a (by omega) (by omega)] at e
  exact e

/-- A run starting one position after a strictly interior offset would
cover one of the two marker zeros, a zero in the field, or the first
position of the tail. The tail can be empty or begin with a zero. -/
theorem no_run_inside (hk : 2 ≤ k) (a : ℕ) (safe : Safe k y) (head : t[0]? ≠ some true)
    (pos : 0 < i) (inside : i < (marker k a ++ y).length) :
    ¬ ∀ j, i < j → j ≤ i+k → (marker k a ++ y ++ t)[j]? = some true := by
  rw [List.length_append,marker_length hk] at inside
  intro run
  have markerBit (j : ℕ) (lo : i < j) (hi : j ≤ i+k) (short : j < 2*k+2) :
      (marker k a)[j]? = some true := by
    have e := run j lo hi
    rw [List.getElem?_append_left (by rw [List.length_append,marker_length hk]; omega),
      List.getElem?_append_left (by rw [marker_length hk]; omega)] at e
    exact e
  by_cases before : i < k+1
  · have e := markerBit (k+1) before (by omega) (by omega)
    rw [marker_mid] at e
    contradiction
  by_cases tagPart : i < 2*k+1
  · have e := markerBit (2*k+1) tagPart (by omega) (by omega)
    rw [marker_end hk] at e
    contradiction
  by_cases fits : i+k < 2*k+2+y.length
  · obtain ⟨j,lo,hi,zero⟩ := safe (i+1-(2*k+2)) (by omega)
    have e := run (2*k+2+j) (by omega) (by omega)
    rw [List.getElem?_append_left (by rw [List.length_append,marker_length hk]; omega),
      List.getElem?_append_right (by rw [marker_length hk]; omega),
      marker_length hk,Nat.add_sub_cancel_left,zero] at e
    contradiction
  · have e := run (2*k+2+y.length) inside (by omega)
    rw [List.getElem?_append_right (by rw [List.length_append,marker_length hk]),
      List.length_append,marker_length hk,Nat.sub_self] at e
    exact head e

/-- An arbitrary remainder after the next marker cannot create a new
marker at an offset strictly between the two marker starts. -/
theorem no_marker_inside (hk : 2 ≤ k) (a b c : ℕ) (safe : Safe k y) (t : List Bool)
    (pos : 0 < i) (inside : i < (marker k a ++ y).length) :
    ((marker k a ++ y ++ marker k b ++ t).drop i).take (2*k+2) ≠ marker k c := by
  rw [List.append_assoc (marker k a ++ y)]
  intro hit
  exact no_run_inside hk a safe (t := marker k b ++ t) (by simp [marker]) pos inside
    (run_of_marker hit)

variable {blocks : List (ℕ × List Bool)}

/-- Locating a run does not require a visible tag or distinct labels. -/
theorem run_start (hk : 2 ≤ k) (safe : ∀ z ∈ blocks, Safe k z.2)
    (run : ∀ j, i < j → j ≤ i+k → (stream k blocks)[j]? = some true) :
    ∃ l z r, blocks = l ++ z::r ∧ i = (stream k l).length := by
  induction blocks generalizing i with
  | nil =>
    have e := run (i+1) (by omega) (by omega)
    simp at e
  | cons z bs ih =>
    obtain ⟨a,y⟩ := z
    by_cases zero : i = 0
    · exact ⟨[],(a,y),bs,rfl,zero⟩
    rw [stream_cons] at run
    have off : (marker k a ++ y).length ≤ i := by
      by_contra! inside
      exact no_run_inside hk a (safe (a,y) (by simp)) (stream_head k bs)
        (by omega) inside run
    have tail : ∀ j, i-(marker k a ++ y).length < j →
        j ≤ i-(marker k a ++ y).length+k → (stream k bs)[j]? = some true := by
      intro j lo hi
      have e := run ((marker k a ++ y).length+j) (by omega) (by omega)
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at e
      exact e
    obtain ⟨l,z,r,eq,idx⟩ := ih (fun z hz => safe z (List.mem_cons_of_mem _ hz)) tail
    refine ⟨(a,y)::l,z,r,by rw [eq]; rfl,?_⟩
    rw [stream_cons,List.length_append]
    omega

/-- At a block boundary the complete marker is visible independently
of the two neighboring fields. -/
theorem marker_at (hk : 2 ≤ k) (l : List (ℕ × List Bool)) (a : ℕ) (y : List Bool)
    (r : List (ℕ × List Bool)) :
    ((stream k (l ++ (a,y)::r)).drop (stream k l).length).take (2*k+2) = marker k a := by
  rw [stream_append,List.drop_left,stream_cons,List.append_assoc,← marker_length hk a,
    List.take_left]

/-- A full marker found anywhere in the stream determines a block
boundary and its label. Labels may be reused in different records. -/
theorem marker_start (hk : 2 ≤ k)
    (good : ∀ z ∈ blocks, Safe k z.2 ∧ z.1 < 2^(k-1)) (ha : a < 2^(k-1))
    (hit : ((stream k blocks).drop i).take (2*k+2) = marker k a) :
    ∃ l y r, blocks = l ++ (a,y)::r ∧ i = (stream k l).length := by
  obtain ⟨l,⟨b,y⟩,r,eq,idx⟩ := run_start hk (fun z hz => (good z hz).1) (run_of_marker hit)
  have hb : b < 2^(k-1) := (good (b,y) (by rw [eq]; simp)).2
  rw [eq,idx,marker_at hk] at hit
  have ba := marker_inj hb ha hit
  exact ⟨l,y,r,by rw [← ba]; exact eq,idx⟩

theorem marker_iff (hk : 2 ≤ k)
    (good : ∀ z ∈ blocks, Safe k z.2 ∧ z.1 < 2^(k-1)) (ha : a < 2^(k-1)) :
    ((stream k blocks).drop i).take (2*k+2) = marker k a ↔
      ∃ l y r, blocks = l ++ (a,y)::r ∧ i = (stream k l).length := by
  refine ⟨marker_start hk good ha,?_⟩
  rintro ⟨l,y,r,rfl,rfl⟩
  exact marker_at hk l a y r

/-- The same boundary test on a circle, represented by two consecutive
copies with the starting offset restricted to the first copy. -/
theorem circular_marker_iff (hk : 2 ≤ k)
    (good : ∀ z ∈ blocks, Safe k z.2 ∧ z.1 < 2^(k-1)) (ha : a < 2^(k-1))
    (off : i < (stream k blocks).length) :
    (((stream k blocks ++ stream k blocks).drop i).take (2*k+2) = marker k a) ↔
      ∃ l y r, blocks = l ++ (a,y)::r ∧ i = (stream k l).length := by
  have twice : ∀ z ∈ blocks ++ blocks, Safe k z.2 ∧ z.1 < 2^(k-1) := by
    simpa using good
  rw [← stream_append,marker_iff hk twice ha]
  constructor
  · rintro ⟨l,y,r,eq,idx⟩
    rcases List.append_eq_append_iff.mp eq with ⟨t,e,_⟩ | ⟨t,e,v⟩
    · rw [e,stream_append,List.length_append] at idx
      omega
    · cases t with
      | nil =>
        rw [e,List.append_nil] at off
        omega
      | cons z t =>
        have head := (List.cons.inj v).1
        exact ⟨l,y,t,by rw [head]; exact e,idx⟩
  · rintro ⟨l,y,r,e,idx⟩
    refine ⟨l,y,r ++ blocks,?_,idx⟩
    exact (congrArg (· ++ blocks) e).trans (List.append_assoc _ _ _)

/-- A label used just once provides a unique circular start. The
reserved block may occur anywhere, including either end of the list. -/
theorem reserved_iff (hk : 2 ≤ k) {l r : List (ℕ × List Bool)}
    (good : ∀ z ∈ blocks, Safe k z.2 ∧ z.1 < 2^(k-1))
    (split : blocks = l ++ (a,y)::r) (unique : ∀ z ∈ l ++ r, z.1 ≠ a)
    (off : i < (stream k blocks).length) :
    (((stream k blocks ++ stream k blocks).drop i).take (2*k+2) = marker k a) ↔
      i = (stream k l).length := by
  have ha : a < 2^(k-1) := (good (a,y) (by rw [split]; simp)).2
  rw [circular_marker_iff hk good ha off]
  refine ⟨?_,fun idx => ⟨l,y,r,split,idx⟩⟩
  rintro ⟨l',y',r',e,idx⟩
  rcases List.append_eq_append_iff.mp (split.symm.trans e) with
    ⟨t,le,v⟩ | ⟨t,le,v⟩
  · cases t with
    | nil => simpa only [le,List.append_nil] using idx
    | cons z t =>
      have tail := (List.cons.inj v).2
      exact False.elim (unique (a,y') (by rw [tail]; simp) rfl)
  · cases t with
    | nil => simpa only [le,List.append_nil] using idx
    | cons z t =>
      have head := (List.cons.inj v).1
      exact False.elim (unique (a,y') (by rw [le]; simp [head]) rfl)

end Theory.SubstringMarkers
end
end
