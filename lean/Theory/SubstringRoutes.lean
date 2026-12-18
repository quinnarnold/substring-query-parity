module
public import Theory.SubstringSwitch
public import Theory.SubstringCrux

/-!
# The permutation network as literal edges and paths

This module connects the concrete switch construction to the abstract
path and interval bound. A nonterminal vertex records a stage and
an incoming word. Its two candidate edges are labeled by the two
possible switch values, with a single active edge in every setting.
An interval of consecutive windows gives a fixed path of candidate
edges. Enabling it is exactly the suffix-prefix test.
-/

@[expose] public section

namespace Theory.SubstringRoutes
open Theory.SubstringSwitch
open Theory.SubstringCrux
open Finset

abbrev Switch (k : ℕ) := Fin (k+1) × Word k
abbrev Vertex (k : ℕ) := Fin (k+1) × Word (k+1)
abbrev Edge (k : ℕ) := Vertex k × Bool

variable {k : ℕ}

def toBit (b : Bool) : Bit := if b then 1 else 0
def toBool (z : Bit) : Bool := decide (z ≠ 0)

@[simp] theorem bool_bit : ∀ z : Bit, toBit (toBool z) = z := by decide
@[simp] theorem bit_bool : ∀ b : Bool, toBool (toBit b) = b := by decide

theorem eq_bool_iff (b : Bool) (z : Bit) : b = toBool z ↔ toBit b = z :=
  ⟨by rintro rfl; exact bool_bit z, fun h => by rw [← h,bit_bool]⟩

def setting (s : Switch k → Bool) : Setting k := fun j r => toBit (s (j,r))

def label (e : Edge k) : Switch k := (e.1.1, Fin.tail e.1.2)
def value (e : Edge k) : Bool := e.2
def src (e : Edge k) : Vertex k := e.1
def level (v : Vertex k) : ℕ := v.1.val

def atLevel (j : ℕ) (w : Word (k+1)) : Option (Vertex k) :=
  if h : j < k+1 then some (⟨j,h⟩,w) else none

def dst (e : Edge k) : Option (Vertex k) :=
  atLevel (e.1.1.val+1) (Fin.snoc (Fin.tail e.1.2) (e.1.2 0 + toBit e.2))

/-- Every nonterminal destination lies in a later stage. -/
theorem forward (e : Edge k) (v : Vertex k) (h : dst e = some v) :
    level (src e) < level v := by
  unfold dst atLevel at h
  split at h
  · cases h
    exact Nat.lt_succ_self _
  · contradiction

theorem det (s : Switch k → Bool) (v : Vertex k) :
    ∃! i, src i = v ∧ network label value s i = true := by
  refine ⟨(v,s (v.1, Fin.tail v.2)), ⟨rfl,by simp [network,label,value]⟩, ?_⟩
  rintro ⟨v',b⟩ ⟨rfl,hb⟩
  simp [network,label,value] at hb
  simp [src]
  exact (of_decide_eq_true hb).symm

theorem vertex_card : Fintype.card (Vertex k) = 2 * switchCount k := by
  rw [Fintype.card_prod,Fintype.card_fin, word_card, pow_succ,switchCount]
  exact (Nat.mul_assoc _ _ _).symm.trans (Nat.mul_comm _ _)

theorem switch_cardinality : Fintype.card (Switch k) = switchCount k :=
  switch_card

variable (x y : Word (k+1))

/-- The endpoint at layer j on the proposed sequence of windows.
At layer k+1 all endpoints are represented by `none`. -/
def node (j : ℕ) : Option (Vertex k) := atLevel j (window x y j)

@[simp] theorem node_zero : node x y 0 = some (0,x) := by
  have h : window x y 0 = x := by
    funext i
    simp [window,i.isLt]
  simp [node,atLevel,h]

@[simp] theorem node_end : node x y (k+1) = none := by
  simp [node,atLevel]

def edge (j : Fin (k+1)) : Edge k :=
  ((j,window x y j.val), toBool (y j - x j))

theorem edge_src (j : Fin (k+1)) : some (src (edge x y j)) = node x y j.val := by
  simp [src,edge,node,atLevel,j.isLt]

theorem edge_dst (j : Fin (k+1)) : dst (edge x y j) = node x y (j.val+1) := by
  have hl : window x y j.val 0 = x j := by simp [window,j.isLt]
  simp only [dst,edge,node,window_succ,hl,bool_bit,add_sub_cancel]

theorem edge_enabled (s : Switch k → Bool) (j : Fin (k+1)) :
    network label value s (edge x y j) = true ↔ Enables (setting s) x y j := by
  unfold network
  rw [decide_eq_true_eq]
  exact eq_bool_iff _ _


noncomputable def chain : ℕ → ℕ → Edge k → ℕ
  | 0,_ => 0
  | d+1,a => if h : a < k+1 then atom (edge x y ⟨a,h⟩) + chain d (a+1) else 0

/-- Edge multiplicities of the proposed windows on [a,b).
An empty or backwards interval represents a vacuous constraint. -/
noncomputable def trace (a b : ℕ) : Edge k → ℕ := chain x y (b-a) a

theorem trace_empty {a b : ℕ} (h : b ≤ a) : trace x y a b = 0 := by
  rw [trace,Nat.sub_eq_zero_of_le h,chain]

theorem trace_cons {a b : ℕ} (hab : a < b) (hb : b ≤ k+1) :
    trace x y a b = atom (edge x y ⟨a,hab.trans_le hb⟩) + trace x y (a+1) b := by
  rw [trace,trace,show b-a=b-(a+1)+1 by omega,chain,dite_eq_left (hab.trans_le hb)]

theorem trace_path {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k+1) :
    Path src dst (node x y a) (node x y b) (trace x y a b) := by
  induction hab using Nat.decreasingInduction with
  | self => rw [trace_empty x y le_rfl]; exact .nil _
  | of_succ a hab ih =>
    let j : Fin (k+1) := ⟨a,hab.trans_le hb⟩
    rw [trace_cons x y hab hb,← show some (src (edge x y j)) = node x y a from edge_src x y j]
    apply Path.cons
    rw [edge_dst]
    exact ih

theorem enabled_cons (z : Edge k → Bool) (e : Edge k) (α : Edge k → ℕ) :
    Enabled z (atom e + α) ↔ z e = true ∧ Enabled z α := by
  constructor
  · intro he
    exact ⟨he e (by simp [atom]),fun i hi => he i (by simp [hi])⟩
  · rintro ⟨he,hα⟩ i hi
    by_cases h : e = i
    · exact h ▸ he
    · exact hα i (by simpa [atom,h] using hi)


theorem enabled_trace (s : Switch k → Bool) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k+1) :
    Enabled (network label value s) (trace x y a b) ↔
      ∀ j : Fin (k+1), a ≤ j.val → j.val < b → Enables (setting s) x y j := by
  induction hab using Nat.decreasingInduction with
  | self =>
    rw [trace_empty x y le_rfl]
    exact ⟨fun _ _ _ _ => by omega,fun _ _ h => False.elim (h rfl)⟩
  | of_succ a hab ih =>
    rw [trace_cons x y hab hb,enabled_cons,edge_enabled,ih]
    constructor
    · rintro ⟨h0,h1⟩ j haj hjb
      by_cases h : j.val = a
      · rw [show j = ⟨a,hab.trans_le hb⟩ from Fin.ext h]
        exact h0
      · exact h1 j (by omega) hjb
    · intro he
      exact ⟨he _ le_rfl hab,fun j h h' => he j (by omega) h'⟩

/-- The fixed exponent vector of a suffix-prefix query in the
literal network, including the zero vector for a short query. -/
theorem fits_iff (s : Switch k → Bool) (x y : Word (k+1)) {a b : ℕ}
    (ha : a ≤ k+1) (hb : b ≤ k+1) :
    Fits (setting s) a b x y ↔ Enabled (network label value s) (trace x y a b) := by
  rcases le_total a b with hab | hba
  · rw [partial_route _ x y ha hb,enabled_trace x y s hab hb]
  · rw [trace_empty x y hba]
    exact ⟨fun _ _ h => False.elim (h rfl),fun _ => short_route _ _ _ ha hba⟩

theorem prefix_iff (s : Switch k → Bool) (x y : Word (k+1)) {b : ℕ}
    (hb : b ≤ k+1) :
    Prefix b y (output (setting s) x) ↔ Enabled (network label value s) (trace x y 0 b) := by
  rw [← fits_iff s x y (Nat.zero_le _) hb]
  constructor
  · exact fun hp => ⟨x,fun _ _ => rfl,hp⟩
  · rintro ⟨t,hs,hp⟩
    have he : t = x := funext fun i => hs i (Nat.zero_le _)
    rwa [he] at hp

theorem trace_piece (addr : ℕ → Vertex k) (N : ℕ) {a b : ℕ} (hb : b ≤ k+1) :
    Piece src dst addr N (trace x y a b) := by
  left
  rcases le_total a b with hab | hba
  · exact ⟨_,_,trace_path x y hab hb⟩
  · rw [trace_empty x y hba]
    exact ⟨none, none,.nil _⟩

/-- Address-specific prefix constraints with an explicit terminal
endpoint for full records. The path is chosen before the setting. -/
theorem prefix_path {b : ℕ} (hb : b ≤ k+1) :
    ∃ α v, Path src dst (some (0,x)) v α ∧ (b = k+1 → v = none) ∧
      ∀ s : Switch k → Bool, Prefix b y (output (setting s) x) ↔
        Enabled (network label value s) α := by
  refine ⟨trace x y 0 b,node x y b,?_,?_,fun s => prefix_iff s x y hb⟩
  · simpa only [node_zero] using trace_path x y (Nat.zero_le _) hb
  · rintro rfl
    exact node_end x y


/-- Exact cardinalities in the form needed for the encoded degree bound. -/
theorem vertices : Fintype.card (Vertex k) = (k+1)*2^(k+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,word_card]

theorem switches : (k+1)*2^(k+1) = 2*Fintype.card (Switch k) := by
  rw [switch_cardinality,← vertex_card,vertices]

/-! ## Binary parity as a real character -/

noncomputable def sign (z : Bit) : ℝ := if z = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add (z w : Bit) : sign (z+w) = sign z * sign w := by
  have bit_cases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  have h : (1:Bit) + 1 = 0 := by decide
  rcases bit_cases z with rfl | rfl <;> rcases bit_cases w with rfl | rfl <;> simp [h]

theorem sign_sum {A : Type*} (S : Finset A) (f : A → Bit) :
    sign (∑ i ∈ S, f i) = ∏ i ∈ S, sign (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha,prod_insert ha,sign_add,ih]

theorem sign_toBit (b : Bool) : sign (toBit b) = if b then -1 else 1 := by
  cases b <;> simp [toBit]

theorem sign_switches (s : Switch k → Bool) :
    sign (∑ j, ∑ r, setting s j r) = SubstringCrux.parity s := by
  rw [SubstringCrux.parity,Fintype.prod_prod_type]
  simp_rw [sign_sum,setting,sign_toBit]

/-- Exact character conversion with the fixed sign included. -/
theorem sign_with_offset (s : Switch k → Bool) :
    sign (statistic (setting s)) = sign (switchCount k : Bit) * SubstringCrux.parity s := by
  rw [SubstringSwitch.parity,sign_add,sign_switches]

/-- At word length at least two the fixed sign is positive. -/
theorem sign_statistic (s : Switch k → Bool) (hk : 1 ≤ k) :
    sign (statistic (setting s)) = SubstringCrux.parity s := by
  rw [parity_of_two_le _ hk,sign_switches]

end Theory.SubstringRoutes
