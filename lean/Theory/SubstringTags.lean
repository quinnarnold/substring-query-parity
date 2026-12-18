module
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Theory.SubstringRoutes
public import Theory.SubstringPhase
import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# Internal tagged substring queries

The alphabet here omits the separator. An actual list of tagged letters
can be searched at every offset of a record, with either flag value. All
five one-field and ten multiple-field spans are covered at once. An input
coordinate i occurs at positions i and 4m-i, and an output coordinate j
at m+j and 3m-j. The two boundaries at m and 3m+1 separate input from
non-input tags. Crossing either pins the offset of the entire query.

Indices are zero-based. The word type and the suffix and prefix conventions
agree with those used for the permutation switches.
-/
namespace Theory.SubstringTags

abbrev Bit := SubstringSwitch.Bit
abbrev Word (m : ℕ) := SubstringSwitch.Word m

inductive Tag where
  | A | B | F | C | D
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.A, .B, .F, .C, .D}
  complete i := by cases i <;> simp

abbrev Letter := Tag × Bit
abbrev Query := List Letter

variable {m : ℕ}

/-- Use any default outside a word. All referenced coordinates of an
actual occurrence below are in range. -/
def bit (x : Word m) (i : ℕ) : Bit := if h : i < m then x ⟨i,h⟩ else 0

@[simp] theorem bit_val (x : Word m) (i : Fin m) : bit x i.val = x i := by
  simp [bit]

/-- The record before its separator. Its field lengths are m,m,1,m,m. -/
def letter (t y : Word m) (f : Bit) (i : ℕ) : Letter :=
  if i < m then (.A, bit t i)
  else if i < 2*m then (.B, bit y (i-m))
  else if i = 2*m then (.F, f)
  else if i < 3*m+1 then (.C, bit y (3*m-i))
  else (.D, bit t (4*m-i))

def record (t y : Word m) (f : Bit) : Query :=
  List.ofFn fun i : Fin (4*m+1) => letter t y f i.val

/-- Ordinary list infix, in one of the two constant-flag passes. -/
def Matches (q : Query) (t y : Word m) : Prop :=
  ∃ f : Bit, List.IsInfix q (record t y f)

/-- A witness at one given offset and flag. -/
def At (q : Query) (p : ℕ) (t y : Word m) (f : Bit) : Prop :=
  p+q.length ≤ 4*m+1 ∧ ∀ i (hi : i < q.length), q[i] = letter t y f (p+i)

private theorem get_of_eq {u v : Query} {i : ℕ} (h : u = v)
    (hu : i < u.length) (hv : i < v.length) : u[i] = v[i] := by
  cases h
  rfl

theorem matches_iff (q : Query) (t y : Word m) :
    Matches q t y ↔ ∃ p f, At q p t y f := by
  constructor
  · rintro ⟨f, l, r, e⟩
    have len := congrArg List.length e
    simp only [List.length_append, record, List.length_ofFn] at len
    refine ⟨l.length, f, by omega, ?_⟩
    intro i hi
    have qeq : (l ++ q ++ r)[l.length+i]'(by simp; omega) = q[i] := by
      rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by omega)]
      simp
    have eq := get_of_eq (i := l.length+i) e (by simp; omega)
      (by simp only [record, List.length_ofFn]; omega)
    unfold record at eq
    rw [List.getElem_ofFn] at eq
    exact qeq.symm.trans eq
  · rintro ⟨p,f,hp,h⟩
    refine ⟨f, List.infix_iff_prefix_suffix.mpr
      ⟨(record t y f).drop p, ?_, List.drop_suffix _ _⟩⟩
    have eq : q = ((record t y f).drop p).take q.length := by
      unfold record
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega
      · intro i hi _
        rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        exact h i hi
    rw [eq]
    exact List.take_prefix _ _

variable {q : Query} {p r : ℕ} {x y t v : Word m} {f g : Bit}

private theorem tag_A (t y : Word m) (f : Bit) (i : ℕ) :
    (letter t y f i).1 = .A ↔ i < m := by
  unfold letter
  split_ifs <;> simp_all

private theorem tag_before_D (t y : Word m) (f : Bit) (i : ℕ) :
    (letter t y f i).1 ≠ .D ↔ i < 3*m+1 := by
  unfold letter
  split_ifs <;> simp_all <;> omega

def Addr (w : Letter) : Prop := w.1 = .A ∨ w.1 = .D

private theorem addr_iff (t y : Word m) (f : Bit) (i : ℕ) :
    Addr (letter t y f i) ↔ i < m ∨ 3*m+1 ≤ i := by
  unfold Addr
  rw [tag_A, ← not_lt, ← tag_before_D, not_not]

private theorem change_t (u : Word m) {i : ℕ} (h : ¬Addr (letter t y f i)) :
    letter t y f i = letter u y f i := by
  rw [addr_iff] at h
  unfold letter
  split_ifs <;> first | rfl | omega

private theorem change_y (u : Word m) {i : ℕ} (h : Addr (letter t y f i)) :
    letter t y f i = letter t u f i := by
  rw [addr_iff] at h
  unfold letter
  split_ifs <;> first | rfl | omega

/-- No address letter. The property depends only on the output. -/
theorem replace_input (h : ∀ i (hi : i < q.length), ¬Addr q[i])
    (u : Word m) (w : Matches q t y) : Matches q u y := by
  obtain ⟨p, f, hl, eq⟩ := (matches_iff q t y).mp w
  refine (matches_iff q u y).mpr ⟨p, f, hl, ?_⟩
  intro i hi
  refine (eq i hi).trans (change_t u ?_)
  rw [← eq i hi]
  exact h i hi

/-- Only address letters. The property depends only on the input. -/
theorem replace_output (h : ∀ i (hi : i < q.length), Addr q[i])
    (u : Word m) (w : Matches q t y) : Matches q t u := by
  obtain ⟨p, f, hl, eq⟩ := (matches_iff q t y).mp w
  refine (matches_iff q t u).mpr ⟨p, f, hl, ?_⟩
  intro i hi
  refine (eq i hi).trans (change_y u ?_)
  rw [← eq i hi]
  exact h i hi

/-- The half-open interval [p,e) straddles one of the input boundaries. -/
def Cross (m p e : ℕ) : Prop :=
  (p < m ∧ m < e) ∨ (p < 3*m+1 ∧ 3*m+1 < e)

theorem crossing (h : At q p t y f)
    (left : ∃ (i : ℕ) (hi : i < q.length), Addr q[i])
    (right : ∃ (j : ℕ) (hj : j < q.length), ¬Addr q[j]) :
    Cross m p (p+q.length) := by
  obtain ⟨i, hi, ha⟩ := left
  obtain ⟨j, hj, hb⟩ := right
  rw [h.2 i hi, addr_iff] at ha
  rw [h.2 j hj, addr_iff] at hb
  unfold Cross
  omega

private theorem transition {n b : ℕ} (h₁ : p < b) (h₂ : b < p+n)
    (h : ∀ i, i < n → (p+i < b ↔ r+i < b)) : p = r := by
  have l := h (b-p-1) (by omega)
  have u := h (b-p) (by omega)
  omega

/-- Unknown offsets cannot give extra alternatives once both an address
and a non-address letter occur. This compares different words and flags. -/
theorem unique_offset (cross : Cross m p (p+q.length))
    (h : At q p x y f) (k : At q r t v g) : p = r := by
  rcases cross with ⟨a,b⟩ | ⟨a,b⟩
  · apply transition a b
    intro i hi
    rw [← tag_A x y f, ← tag_A t v g, ← h.2 i hi, ← k.2 i hi]
  · apply transition a b
    intro i hi
    rw [← tag_before_D x y f, ← tag_before_D t v g, ← h.2 i hi, ← k.2 i hi]


/-- The index of the first required address bit, zero-based. -/
def suffixStart (m p e : ℕ) := min p (4*m+1-e)

/-- The number of required initial output bits. -/
def prefixLength (m p e : ℕ) := min m (min (e-m) (3*m+1-p))

theorem cuts {e : ℕ} (h : Cross m p e) (bound : e ≤ 4*m+1) :
    suffixStart m p e < m ∧ 0 < prefixLength m p e ∧ prefixLength m p e ≤ m := by
  unfold suffixStart prefixLength
  unfold Cross at h
  omega

private theorem visible {i : ℕ} (h : At q p x y f) (k : At q p t v g)
    (lo : p ≤ i) (hi : i < p+q.length) : letter t v g i = letter x y f i := by
  have n : i-p < q.length := by omega
  have e := (k.2 (i-p) n).symm.trans (h.2 (i-p) n)
  rwa [Nat.add_sub_of_le lo] at e

theorem at_A (t y : Word m) (f : Bit) (i : Fin m) :
    letter t y f i.val = (.A, t i) := by
  simp [letter, i.isLt]

theorem at_B (t y : Word m) (f : Bit) (i : Fin m) :
    letter t y f (m+i.val) = (.B, y i) := by
  rw [letter, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, bit_val]

theorem at_F (t y : Word m) (f : Bit) :
    letter t y f (2*m) = (.F, f) := by
  rw [letter, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem at_C (t y : Word m) (f : Bit) (i : Fin m) :
    letter t y f (3*m-i.val) = (.C, y i) := by
  rw [letter, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.sub_sub_self (by omega), bit_val]

theorem at_D (t y : Word m) (f : Bit) (i : Fin m) :
    letter t y f (4*m-i.val) = (.D, t i) := by
  rw [letter, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), Nat.sub_sub_self (by omega), bit_val]

/-- A binary field with the indicated tag on each letter. -/
def tagged (c : Tag) (t : Word m) : Query :=
  List.ofFn fun i => (c,t i)

@[simp] theorem length_tagged (c : Tag) (t : Word m) :
    (tagged c t).length = m := by simp [tagged]

private theorem get_tagged {c : Tag} {i : ℕ} {hi : i < (tagged c t).length} :
    (tagged c t)[i] = (c,bit t i) := by
  unfold tagged at hi ⊢
  rw [List.getElem_ofFn]
  have lt : i < m := by simpa using hi
  rw [bit, dite_eq_left lt]

private theorem get_mirror {c : Tag} {i : ℕ} {hi : i < (tagged c t).reverse.length} :
    (tagged c t).reverse[i] = (c,bit t (m-1-i)) := by
  rw [List.getElem_reverse, get_tagged, length_tagged]

/-- The indexed definition agrees with the literal concatenation of
the two forward fields, flag and two reversed fields. -/
theorem record_eq (t y : Word m) (f : Bit) :
    record t y f =
      tagged .A t ++ tagged .B y ++ [(.F,f)] ++
        (tagged .C y).reverse ++ (tagged .D t).reverse := by
  unfold record
  apply List.ext_getElem
  · simp; omega
  intro i hi _
  rw [List.getElem_ofFn]
  unfold letter
  dsimp only
  split_ifs
  · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), get_tagged]
  · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), get_tagged, length_tagged]
  · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_singleton]
  · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), get_mirror]
    simp only [List.length_append, length_tagged, List.length_singleton]
    rw [show m-1-(i-(m+m+1)) = 3*m-i by omega]
  · rw [List.getElem_append_right (by simp; omega), get_mirror]
    simp only [List.length_append, length_tagged, List.length_singleton, List.length_reverse]
    rw [show m-1-(i-(m+m+1+m)) = 4*m-i by omega]

/-- Both copies of an address contribute suffix constraints. Their union
is the longer suffix, even when the two views overlap. -/
theorem suffix_needed (cross : Cross m p (p+q.length))
    (h : At q p x y f) (k : At q p t v g)
    (i : Fin m) (hi : suffixStart m p (p+q.length) ≤ i.val) : t i = x i := by
  unfold Cross at cross
  unfold suffixStart at hi
  by_cases left : p ≤ i.val
  · have eq := visible h k left (by omega)
    rw [at_A, at_A] at eq
    exact congrArg Prod.snd eq
  · have eq := visible (i := 4*m-i.val) h k (by omega) (by omega)
    rw [at_D, at_D] at eq
    exact congrArg Prod.snd eq

/-- Crossing the left boundary exposes a forward prefix, and crossing
the right boundary exposes its mirror image. If both occur all output
bits are exposed. -/
theorem prefix_needed (cross : Cross m p (p+q.length))
    (h : At q p x y f) (k : At q p t v g)
    (i : Fin m) (hi : i.val < prefixLength m p (p+q.length)) : v i = y i := by
  unfold prefixLength at hi
  rcases cross with ⟨l,r⟩ | ⟨l,r⟩
  · have eq := visible (i := m+i.val) h k (by omega) (by omega)
    rw [at_B, at_B] at eq
    exact congrArg Prod.snd eq
  · have eq := visible (i := 3*m-i.val) h k (by omega) (by omega)
    rw [at_C, at_C] at eq
    exact congrArg Prod.snd eq


private theorem addr_agree {i a : ℕ}
    (h : ∀ j : Fin m, a ≤ j.val → t j = x j)
    (lo : a ≤ i) (hi : i < m) : bit x i = bit t i := by
  simp only [bit, dite_eq_left hi]
  exact (h ⟨i,hi⟩ lo).symm

private theorem out_agree {i b : ℕ}
    (h : ∀ j : Fin m, j.val < b → v j = y j)
    (lt : i < b) (hi : i < m) : bit y i = bit v i := by
  simp only [bit, dite_eq_left hi]
  exact (h ⟨i,hi⟩ lt).symm

/-- Conversely, agreement on the prescribed coordinates lets us realize
the same query at the same position with the same flag. -/
theorem replay (h : At q p x y f)
    (hs : ∀ i : Fin m, suffixStart m p (p+q.length) ≤ i.val → t i = x i)
    (hp : ∀ i : Fin m, i.val < prefixLength m p (p+q.length) → v i = y i) :
    At q p t v f := by
  have bound := h.1
  unfold suffixStart at hs
  unfold prefixLength at hp
  refine ⟨bound, ?_⟩
  intro i hi
  rw [h.2 i hi]
  unfold letter
  split_ifs
  · exact congrArg (Prod.mk Tag.A) (addr_agree hs (by omega) (by omega))
  · exact congrArg (Prod.mk Tag.B) (out_agree hp (by omega) (by omega))
  · rfl
  · exact congrArg (Prod.mk Tag.C) (out_agree hp (by omega) (by omega))
  · exact congrArg (Prod.mk Tag.D) (addr_agree hs (by omega) (by omega))

/-- One reference occurrence suffices to describe every matching pair,
even if other pairs might a priori use other offsets or flags. -/
theorem rectangle (cross : Cross m p (p+q.length)) (h : At q p x y f)
    (t v : Word m) :
    Matches q t v ↔
      (∀ i : Fin m, suffixStart m p (p+q.length) ≤ i.val → t i = x i) ∧
      (∀ i : Fin m, i.val < prefixLength m p (p+q.length) → v i = y i) := by
  constructor
  · intro w
    obtain ⟨r, g, k⟩ := (matches_iff q t v).mp w
    obtain rfl := unique_offset cross h k
    exact ⟨suffix_needed cross h k, prefix_needed cross h k⟩
  · rintro ⟨hs,hp⟩
    exact (matches_iff q t v).mpr ⟨p,f,replay h hs hp⟩


/-- Classification of an arbitrary raw query. The first case includes
invalid syntax and inconsistent copies. The next two cases provide a
nonempty relation depending on just one word. In the last case the two
bounds and reference words are fixed before choosing the input-output
pair. The suffix starts at index a and the prefix stops before index b. -/
theorem classify (m : ℕ) (q : Query) :
    (∀ t y : Word m, ¬ Matches q t y) ∨
    (∃ P : Word m → Prop, (∃ t, P t) ∧ ∀ t y, Matches q t y ↔ P t) ∨
    (∃ P : Word m → Prop, (∃ y, P y) ∧ ∀ t y, Matches q t y ↔ P y) ∨
    (∃ (x y : Word m) (a b : ℕ), a < m ∧ 0 < b ∧ b ≤ m ∧
      ∀ t v, Matches q t v ↔
        (∀ i : Fin m, a ≤ i.val → t i = x i) ∧
        (∀ i : Fin m, i.val < b → v i = y i)) := by
  by_cases ex : ∃ x y : Word m, Matches q x y
  · obtain ⟨x,y,w⟩ := ex
    right
    by_cases ha : ∃ (i : ℕ) (hi : i < q.length), Addr q[i]
    · by_cases hb : ∃ (j : ℕ) (hj : j < q.length), ¬Addr q[j]
      · right; right
        obtain ⟨p,f,h⟩ := (matches_iff q x y).mp w
        have cross := crossing h ha hb
        obtain ⟨a,b,c⟩ := cuts cross h.1
        exact ⟨x,y,_,_,a,b,c,rectangle cross h⟩
      · left
        have only : ∀ i (hi : i < q.length), Addr q[i] := by
          intro i hi
          by_contra bad
          exact hb ⟨i,hi,bad⟩
        exact ⟨fun t => Matches q t y, ⟨x,w⟩, fun _ v =>
          ⟨replace_output only y, replace_output only v⟩⟩
    · right; left
      have none : ∀ i (hi : i < q.length), ¬Addr q[i] :=
        fun i hi bad => ha ⟨i,hi,bad⟩
      exact ⟨fun v => Matches q x v, ⟨y,w⟩, fun t _ =>
        ⟨replace_input none x, replace_input none t⟩⟩
  · exact Or.inl (fun t y h => ex ⟨t,y,h⟩)

/-- The ordinary question over all paired records of a permutation. -/
def InPairs (q : Query) (o : Equiv.Perm (Word m)) : Prop :=
  ∃ t, Matches q t (o t)

/-- A one-sided nonempty relation is feasible under every permutation.
Only a single suffix-prefix test can retain dependence on the permutation. -/
theorem on_permutations (m : ℕ) (q : Query) :
    (∀ o : Equiv.Perm (Word m), ¬InPairs q o) ∨
    (∀ o : Equiv.Perm (Word m), InPairs q o) ∨
    (∃ (x y : Word m) (a b : ℕ), a < m ∧ 0 < b ∧ b ≤ m ∧
      ∀ o : Equiv.Perm (Word m), InPairs q o ↔
        ∃ t, (∀ i : Fin m, a ≤ i.val → t i = x i) ∧
          (∀ i : Fin m, i.val < b → o t i = y i)) := by
  rcases classify m q with none | ⟨_,⟨t,ht⟩,h⟩ | ⟨_,⟨y,hy⟩,h⟩ | ⟨x,y,a,b,ha,hb,le,h⟩
  · left
    rintro o ⟨t,w⟩
    exact none t (o t) w
  · exact Or.inr (Or.inl (fun o => ⟨t,(h t (o t)).mpr ht⟩))
  · right; left
    intro o
    obtain ⟨t,rfl⟩ := o.surjective y
    exact ⟨t,(h t (o t)).mpr hy⟩
  · right; right
    exact ⟨x,y,a,b,ha,hb,le,fun o => exists_congr (fun t => h t (o t))⟩


/-- A fixed tagged query with no separator gives a constant or a single
nonempty interval of switch literals. No syntactic assumptions are made
about its sequence of tags, field lengths or reversed bits. -/
theorem on_switches (k : ℕ) (q : Query) :
    (∀ s : SubstringSwitch.Setting k, ¬InPairs q (SubstringSwitch.output s)) ∨
    (∀ s : SubstringSwitch.Setting k, InPairs q (SubstringSwitch.output s)) ∨
    (∃ (x y : Word (k+1)) (a b : ℕ), a < b ∧ b ≤ k+1 ∧
      ∀ s : SubstringSwitch.Setting k, InPairs q (SubstringSwitch.output s) ↔
        ∀ j : Fin (k+1), a ≤ j.val → j.val < b → SubstringSwitch.Enables s x y j) := by
  rcases on_permutations (k+1) q with no | yes | ⟨x,y,a,b,ha,_,hb,h⟩
  · exact Or.inl fun s => no (SubstringSwitch.output s)
  · exact Or.inr (Or.inl fun s => yes (SubstringSwitch.output s))
  · right
    by_cases ab : a < b
    · right
      refine ⟨x,y,a,b,ab,hb,fun s => ?_⟩
      exact (h (SubstringSwitch.output s)).trans (SubstringSwitch.partial_route s x y ha.le hb)
    · left
      intro s
      exact (h (SubstringSwitch.output s)).mpr
        (SubstringSwitch.short_route s x y ha.le (Nat.le_of_not_gt ab))

/-- Translation to the finite-index format of tagged binary completions. -/
theorem at_ofFn {n : ℕ} (w : Fin n → Letter) (p : ℕ) (t y : Word m) (f : Bit) :
    At (List.ofFn w) p t y f ↔
      p+n ≤ 4*m+1 ∧ ∀ i, w i = letter t y f (p+i.val) := by
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨by simpa using hl, fun i => ?_⟩
    have eq := h i.val (by simp)
    rw [List.getElem_ofFn] at eq
    exact eq
  · rintro ⟨hl,h⟩
    refine ⟨by simpa using hl, fun i hi => ?_⟩
    rw [List.getElem_ofFn]
    exact h ⟨i,by simpa using hi⟩


/-! ## Passing between an individual tagged record and the padded stream -/

/-- The stream consists of N records of length 4m+2, followed by as many
separators as needed. None is the separator. The output at every record
is obtained by the same permutation. -/
def Layout (o : Equiv.Perm (Word m)) (N : ℕ) (address : ℕ → Word m)
    (flag : ℕ → Bit) (z : ℕ → Option Letter) : Prop :=
  ∀ j,
    let r := j / (4*m+2)
    let p := j % (4*m+2)
    z j = if r < N ∧ p < 4*m+1 then
      some (letter (address r) (o (address r)) (flag r) p) else none

/-- Every address occurs with each possible flag. The third pass can
depend arbitrarily on the setting. -/
def Covered (N : ℕ) (address : ℕ → Word m) (flag : ℕ → Bit) : Prop :=
  ∀ t f, ∃ r, r < N ∧ address r = t ∧ flag r = f

variable {N L n : ℕ} {o : Equiv.Perm (Word m)} {address : ℕ → Word m}
  {flag : ℕ → Bit} {z : ℕ → Option Letter}

private theorem cell (layout : Layout o N address flag z) (r p : ℕ) (hp : p < 4*m+2) :
    z (r*(4*m+2)+p) = if r < N ∧ p < 4*m+1 then
      some (letter (address r) (o (address r)) (flag r) p) else none := by
  rw [layout, Nat.mul_comm r]
  simp [Nat.mul_add_div (by omega : 0 < 4*m+2), Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp]

/-- Remove the Option wrapper. The default is never used for a word
with no separator. -/
def raw (w : Fin n → Option Letter) : Query :=
  List.ofFn fun i => (w i).getD (.A,0)

private theorem raw_entry (w : Fin n → Option Letter) (noSep : ∀ i, w i ≠ none)
    (i : Fin n) : w i = some ((w i).getD (.A,0)) := by
  cases h : w i with
  | none => exact False.elim (noSep i h)
  | some _ => rfl


/-- A nonempty match cannot reach padding or cross the separator of its
first record. Conversely the two constant passes supply every required
flag. The theorem includes the empty query and any amount of padding. -/
theorem stream_iff (layout : Layout o N address flag z)
    (cover : Covered N address flag) (fits : N*(4*m+2) ≤ L)
    (w : Fin n → Option Letter) (noSep : ∀ i, w i ≠ none) :
    SubstringPhase.Occurs z L w ↔ InPairs (raw w) o := by
  constructor
  · rintro ⟨s,_,chars⟩
    by_cases pos : 0 < n
    · let r := s / (4*m+2)
      let p := s % (4*m+2)
      have hp : p < 4*m+2 := Nat.mod_lt _ (by omega)
      have start : s = r*(4*m+2)+p := by
        rw [Nat.mul_comm r]
        exact (Nat.div_add_mod s (4*m+2)).symm
      have hr : r < N := by
        by_contra bad
        have zero : z s = none := by
          rw [start, cell layout r p hp, ite_eq_right (fun h => bad h.1)]
        have first := chars ⟨0,pos⟩
        exact noSep ⟨0,pos⟩ (first.symm.trans zero)
      have bound : p+n ≤ 4*m+1 := by
        by_contra bad
        let i : Fin n := ⟨4*m+1-p, by omega⟩
        have eq : p+i.val = 4*m+1 := by dsimp [i]; omega
        have zero : z (s+i.val) = none := by
          rw [start, Nat.add_assoc, eq, cell layout _ _ (by omega)]
          simp
        exact noSep i ((chars i).symm.trans zero)
      refine ⟨address r,(matches_iff _ _ _).mpr ⟨p,flag r,?_⟩⟩
      unfold raw
      apply (at_ofFn _ _ _ _ _).mpr
      refine ⟨bound, fun i => ?_⟩
      have eq := (chars i).trans (raw_entry w noSep i)
      rw [start, Nat.add_assoc, cell layout _ _ (by omega),
          ite_eq_left ⟨hr,by omega⟩] at eq
      exact Option.some.inj eq.symm
    · refine ⟨fun _ => 0,(matches_iff _ _ _).mpr ⟨0,0,?_⟩⟩
      unfold raw
      apply (at_ofFn _ _ _ _ _).mpr
      exact ⟨by omega, fun i => False.elim (pos (Nat.zero_lt_of_lt i.isLt))⟩
  · rintro ⟨t,h⟩
    obtain ⟨p,f,e⟩ := (matches_iff _ _ _).mp h
    unfold raw at e
    obtain ⟨bound,letters⟩ := (at_ofFn _ _ _ _ _).mp e
    obtain ⟨r,hr,addr,ff⟩ := cover t f
    have whole : r*(4*m+2)+(4*m+2) ≤ L := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ hr).trans fits
    refine ⟨r*(4*m+2)+p, by omega, fun i => ?_⟩
    rw [Nat.add_assoc, cell layout _ _ (by omega), ite_eq_left ⟨hr,by omega⟩,addr,ff]
    exact (congrArg some (letters i).symm).trans (raw_entry w noSep i).symm


/-! ## One edge monomial for the concrete switching network -/

open SubstringRoutes SubstringCrux

variable {k : ℕ} {addresses : ℕ → Word (k+1)}
  {flags : (Switch k → Bool) → ℕ → Bit}
  {streams : (Switch k → Bool) → ℕ → Option Letter}

/-- In the no-separator case the same singleton or empty collection of
edge products works across all switch settings. The index interval of
the path and its multiplicities are chosen before the setting. -/
theorem internalSingleton
    (layout : ∀ s, Layout (SubstringSwitch.output (setting s)) N addresses (flags s) (streams s))
    (cover : ∀ s, Covered N addresses (flags s)) (fits : N*(4*(k+1)+2) ≤ L)
    (w : Fin n → Option Letter) (noSep : ∀ i, w i ≠ none) (addr : ℕ → Vertex k) :
    ∃ S : Finset (Edge k → ℕ), S.card ≤ 1 ∧ (∀ α ∈ S, Piece src dst addr N α) ∧
      ∀ s, SubstringPhase.Occurs (streams s) L w ↔
        ∃ α ∈ S, Enabled (network label value s) α := by
  classical
  have reduce (s : Switch k → Bool) := stream_iff (layout s) (cover s) fits w noSep
  rcases on_permutations (k+1) (raw w) with no | yes | ⟨x,y,a,b,ha,_,hb,h⟩
  · refine ⟨∅, by simp, by simp, fun s => ?_⟩
    rw [reduce]
    simp [no]
  · have empty : Piece src dst addr N 0 := Or.inl ⟨none, none, .nil _⟩
    refine ⟨{0}, by simp, by simpa using empty, fun s => ?_⟩
    rw [reduce]
    exact ⟨fun _ => ⟨0, Finset.mem_singleton_self _, fun _ bad => False.elim (bad rfl)⟩,
      fun _ => yes _⟩
  · let α := SubstringRoutes.trace x y a b
    have good : Piece src dst addr N α := trace_piece x y addr N hb
    refine ⟨{α}, by simp, by simpa using good, fun s => ?_⟩
    rw [reduce]
    have eq := (h (SubstringSwitch.output (setting s))).trans (fits_iff s x y ha.le hb)
    simpa [α] using eq

/-- The no-separator branch in the precise format required by
`SubstringPhase.TaggedCover`, weakening both singleton bounds to three. -/
theorem internalCover
    (layout : ∀ s, Layout (SubstringSwitch.output (setting s)) N addresses (flags s) (streams s))
    (cover : ∀ s, Covered N addresses (flags s)) (fits : N*(4*(k+1)+2) ≤ L)
    (w : Fin n → Option Letter) (noSep : ∀ i, w i ≠ none) (addr : ℕ → Vertex k) :
    ∃ S : Finset (Edge k → ℕ), S.card ≤ 3 ∧ (∀ α ∈ S, Pieces src dst addr N 3 α) ∧
      ∀ s, SubstringPhase.Occurs (streams s) L w ↔
        ∃ α ∈ S, Enabled (network label value s) α := by
  obtain ⟨S,card,good,eq⟩ := internalSingleton layout cover fits w noSep addr
  refine ⟨S, by omega, ?_, eq⟩
  intro α hα
  exact ⟨[α], by simp, by simpa using good α hα, by simp⟩

end Theory.SubstringTags
