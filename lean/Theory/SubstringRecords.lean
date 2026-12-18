module
public import Theory.SubstringPhase
public import Theory.SubstringTags
public import Theory.SubstringSwitch
import Mathlib.Tactic.SplitIfs

/-! Parsing occurrences that touch a separator in the tagged stream. -/
@[expose] public section
noncomputable section
namespace Theory.SubstringRecords
open Finset Theory.SubstringTags Theory.SubstringPhase Theory.SubstringCrux
open scoped Classical

variable {X E : Type*} {V : Type} {m N L k : ℕ}

/-- Number of symbols per complete record, including the separator. -/
def width (m : ℕ) := 4*m + 2

theorem width_pos (m : ℕ) : 0 < width m := by unfold width; omega

/-- The record at t contains its address and output, a flag, the two
reversed fields and a separator. Everything after the N records is a
separator, with no change in alignment or data across padding lengths. -/
def recordStream (N : ℕ) (address : ℕ → Word m) (output : X → ℕ → Word m)
    (flag : X → ℕ → Bit) (s : X) (j : ℕ) : Option Letter :=
  let t := j / width m
  let p := j % width m
  if t < N ∧ p < 4*m+1 then some (letter (address t) (output s t) (flag s t) p) else none

def baseStream (L N : ℕ) (address : ℕ → Word m) (output : X → ℕ → Word m)
    (flag : X → ℕ → Bit) (s : X) (i : Fin L) : Option Letter :=
  recordStream N address output flag s i.val

variable {address : ℕ → Word m} {output : X → ℕ → Word m} {flag : X → ℕ → Bit}

theorem padded_eq (h : N * width m ≤ L) (address : ℕ → Word m) (output : X → ℕ → Word m)
    (flag : X → ℕ → Bit) (s : X) :
    padded none (baseStream L N address output flag s) = recordStream N address output flag s := by
  funext i
  unfold padded
  split
  · rfl
  · rename_i hi
    have div : N ≤ i / width m := (Nat.le_div_iff_mul_le (width_pos m)).mpr
      (h.trans (Nat.le_of_not_gt hi))
    simp [recordStream, Nat.not_lt_of_ge div]

theorem inside (s : X) (t p : ℕ) (ht : t < N) (hp : p < 4*m+1) :
    recordStream N address output flag s (t*width m+p) =
      some (letter (address t) (output s t) (flag s t) p) := by
  have hw : p < width m := by unfold width; omega
  rw [Nat.mul_comm t]
  simp [recordStream, Nat.mul_add_div (width_pos m), Nat.mod_eq_of_lt hw,
    Nat.div_eq_of_lt hw, ht, hp]

theorem separator (s : X) (t : ℕ) :
    recordStream N address output flag s (t*width m+(4*m+1)) = none := by
  have hw : 4*m+1 < width m := by unfold width; omega
  rw [Nat.mul_comm t]
  simp [recordStream, Nat.mod_eq_of_lt hw]

theorem noSeparator (s : X) {t i : ℕ} (ht : t < N)
    (lo : t*width m ≤ i) (hi : i < t*width m+(4*m+1)) :
    recordStream N address output flag s i ≠ none := by
  have h : i = t*width m + (i-t*width m) := (Nat.add_sub_of_le lo).symm
  rw [h, inside s t _ ht (by omega)]
  simp

/-! ## Positions of a query crossing a separator -/

/-- A variable tag is B, F or C. Separator and address symbols are fixed. -/
def Variable (x : Option Letter) : Prop := ∃ u, x = some u ∧ ¬Addr u

/-- Matching at a given position. The available text length is handled
separately when passing to Occurs. -/
def Hit (N : ℕ) (address : ℕ → Word m) (output : X → ℕ → Word m)
    (flag : X → ℕ → Bit) (w : Fin k → Option Letter) (s : X) (a : ℕ) : Prop :=
  ∀ j, recordStream N address output flag s (a+j.val) = w j

variable {w : Fin k → Option Letter} {s s' : X} {a b t p : ℕ}

private theorem field (u v : Word m) (f : Bit) (i : ℕ) :
    Variable (some (letter u v f i)) ↔ m ≤ i ∧ i < 3*m+1 := by
  simp only [Variable, Option.some.injEq]
  unfold Addr letter
  split_ifs <;> simp <;> omega

private theorem constantAt (i : ℕ) (h : ¬Variable (recordStream N address output flag s i)) :
    recordStream N address output flag s' i = recordStream N address output flag s i := by
  unfold recordStream at *
  dsimp only at *
  split
  · rename_i use
    rw [ite_eq_left use, field] at h
    unfold letter
    split_ifs <;> first | rfl | omega
  · rfl

theorem Hit.fixed (h : Hit N address output flag w s a) (fixed : ∀ j, ¬Variable (w j))
    (s' : X) : Hit N address output flag w s' a := by
  intro j
  have hv : ¬Variable (recordStream N address output flag s (a+j.val)) := by
    rw [h j]
    exact fixed j
  exact (constantAt _ hv).trans (h j)

private theorem anchored (h : Hit N address output flag w s a)
    {x : Fin k} (hv : Variable (w x)) :
    ∃ t p, t < N ∧ m ≤ p ∧ p < 3*m+1 ∧ a+x.val = t*width m+p := by
  rw [← h x] at hv
  unfold recordStream at hv
  dsimp only at hv
  split at hv
  · rename_i use
    rw [field] at hv
    refine ⟨_, _, use.1, hv.1, hv.2, ?_⟩
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  · simp [Variable] at hv

/-- If a separator is visible in a match, the query interval cannot be
strictly inside the data part of any record. -/
private theorem crosses (h : Hit N address output flag w s a)
    (sep : ∃ y, w y = none) (ht : t < N) :
    a < t*width m ∨ t*width m+(4*m+1) < a+k := by
  obtain ⟨y,hy⟩ := sep
  by_contra! inside
  exact noSeparator s ht (by omega : t*width m ≤ a+y.val) (by omega) ((h y).trans hy)

private theorem before (s : X) (ht : 0 < t) :
    recordStream N address output flag s (t*width m-1) = none := by
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.succ_mul, show t*width m+width m-1 = t*width m+(4*m+1) by unfold width; omega]
    exact separator s t

private theorem compareAt {u q : ℕ} {x : Fin k}
    (h : Hit N address output flag w s a) (g : Hit N address output flag w s' b)
    (sep : ∃ y, w y = none)
    (ht : t < N) (hp : p < 3*m+1) (he : a+x.val = t*width m+p)
    (hu : u < N) (hq : q < 3*m+1) (hf : b+x.val = u*width m+q) : q ≤ p := by
  by_contra! hlt
  rcases crosses h sep ht with left | right
  · let j : Fin k := ⟨x.val-p-1, by omega⟩
    have e : a+j.val = t*width m-1 := by dsimp only [j]; omega
    have nn : 0 < t := by
      by_contra! ht
      rw [Nat.eq_zero_of_le_zero ht, zero_mul] at left
      omega
    have eq := (g j).trans (h j).symm
    rw [e, before s nn] at eq
    exact noSeparator s' hu (by dsimp [j]; omega : u*width m ≤ b+j.val)
      (by dsimp [j]; omega) eq
  · let j : Fin k := ⟨x.val+(4*m+1)-q, by omega⟩
    have e : b+j.val = u*width m+(4*m+1) := by dsimp only [j]; omega
    have eq := (h j).trans (g j).symm
    rw [e, separator s' u] at eq
    exact noSeparator s ht (by dsimp [j]; omega : t*width m ≤ a+j.val)
      (by dsimp [j]; omega) eq

/-- The placement of a fixed variable symbol within its record is the
same for all successful matches. The complete address on the visible
side of the separator is then also the same for all such placements. -/
private theorem compareAddress {u : ℕ} {x : Fin k}
    (h : Hit N address output flag w s a) (g : Hit N address output flag w s' b)
    (sep : ∃ y, w y = none)
    (ht : t < N) (hm : m ≤ p) (hp : p < 3*m+1) (he : a+x.val = t*width m+p)
    (hu : u < N) (hf : b+x.val = u*width m+p) : address t = address u := by
  funext i
  rcases crosses h sep ht with left | right
  · let j : Fin k := ⟨x.val-p+i.val, by omega⟩
    have e : a+j.val = t*width m+i.val := by dsimp only [j]; omega
    have f : b+j.val = u*width m+i.val := by dsimp only [j]; omega
    have eq := (h j).trans (g j).symm
    rw [e, f, inside s t _ ht (by omega), inside s' u _ hu (by omega), at_A, at_A] at eq
    exact congrArg Prod.snd (Option.some.inj eq)
  · let j : Fin k := ⟨x.val+(4*m-i.val)-p, by omega⟩
    have e : a+j.val = t*width m+(4*m-i.val) := by dsimp only [j]; omega
    have f : b+j.val = u*width m+(4*m-i.val) := by dsimp only [j]; omega
    have eq := (h j).trans (g j).symm
    rw [e, f, inside s t _ ht (by omega), inside s' u _ hu (by omega), at_D, at_D] at eq
    exact congrArg Prod.snd (Option.some.inj eq)

/-- Candidate starts are fixed across settings. A witness to feasibility
may come from any member of the family. -/
def placements (H N : ℕ) (address : ℕ → Word m) (output : X → ℕ → Word m)
    (flag : X → ℕ → Bit) (w : Fin k → Option Letter) : Finset ℕ :=
  (range (H+1)).filter fun a => a+k ≤ H ∧ ∃ s, Hit N address output flag w s a

/-- If each address occurs at most three times and the query contains a
separator and a variable letter, there are at most three possible starts.
The letter and the separator need not be in the same record. -/
theorem placementCount (H : ℕ) (sep : ∃ y, w y = none) (hv : ∃ x, Variable (w x))
    (copies : ∀ z, ((range N).filter fun t => address t = z).card ≤ 3) :
    (placements H N address output flag w).card ≤ 3 := by
  let P := placements H N address output flag w
  obtain ⟨x, hx⟩ := hv
  by_cases any : P.Nonempty
  · obtain ⟨a, ha⟩ := any
    obtain ⟨s, h⟩ := (mem_filter.mp ha).2.2
    obtain ⟨t, p, ht, hm, hp, he⟩ := anchored h hx
    let f := fun b => (b+x.val)/width m
    have contain (b) (hb : b ∈ P) :
        (f b < N ∧ address (f b) = address t) ∧ b+x.val = f b * width m + p := by
      obtain ⟨s', g⟩ := (mem_filter.mp hb).2.2
      obtain ⟨u, q, hu, _, hq, hf⟩ := anchored g hx
      have eq : q = p := Nat.le_antisymm (compareAt h g sep ht hp he hu hq hf)
        (compareAt g h sep hu hq hf ht hp he)
      subst q
      have value : f b = u := by
        unfold f
        rw [hf, Nat.mul_comm u, Nat.mul_add_div (width_pos m),
          Nat.div_eq_of_lt (by unfold width; omega), Nat.add_zero]
      rw [value]
      exact ⟨⟨hu, (compareAddress h g sep ht hm hp he hu hf).symm⟩, hf⟩
    apply le_trans _ (copies (address t))
    refine card_le_card_of_injOn f (fun b hb => mem_filter.mpr
      ⟨mem_range.mpr (contain b hb).1.1, (contain b hb).1.2⟩) ?_
    intro b hb c hc eq
    have l := (contain b hb).2
    have r := (contain c hc).2
    rw [eq] at l
    omega
  · change P.card ≤ 3
    rw [not_nonempty_iff_eq_empty.mp any]
    simp

/-! ## A successful start exposes only output prefixes -/

/-- If the query starts before record t, the first output copy is
encountered first. Otherwise the query must continue through that
record's separator, so the reversed copy determines the prefix. -/
def cutoff (m a k t : ℕ) : ℕ :=
  if a < t*width m then min m (a+k-(t*width m+m))
  else min m (t*width m+3*m+1-a)

theorem cutoff_le (m a k t : ℕ) : cutoff m a k t ≤ m := by
  unfold cutoff
  split <;> omega

/-- Agreement on the initial b bits. This definition also covers m=0. -/
def Reads (b : ℕ) (y u : Word m) : Prop := ∀ i, i.val < b → u i = y i

private theorem compareLetter (h : Hit N address output flag w s a)
    (g : Hit N address output flag w s' a) (ht : t < N)
    (lo : a ≤ t*width m+p) (hi : t*width m+p < a+k) (hp : p < 4*m+1) :
    letter (address t) (output s' t) (flag s' t) p =
      letter (address t) (output s t) (flag s t) p := by
  let j : Fin k := ⟨t*width m+p-a, by omega⟩
  have eq := (g j).trans (h j).symm
  rw [show a+j.val = t*width m+p from Nat.add_sub_of_le lo,
    inside s' t p ht hp, inside s t p ht hp] at eq
  exact Option.some.inj eq

private theorem prefixNeeded (h : Hit N address output flag w s a)
    (g : Hit N address output flag w s' a) (sep : ∃ y, w y = none) (ht : t < N) :
    Reads (cutoff m a k t) (output s t) (output s' t) := by
  intro i hi
  unfold cutoff at hi
  have c := crosses h sep ht
  split at hi
  · have eq := compareLetter (p := m+i.val) h g ht (by omega) (by omega) (by omega)
    rw [at_B, at_B] at eq
    exact congrArg Prod.snd eq
  · have eq := compareLetter (p := 3*m-i.val) h g ht (by omega) (by omega) (by omega)
    rw [at_C, at_C] at eq
    exact congrArg Prod.snd eq

private theorem sufficientLetter (ht : t < N)
    (hf : ∀ t < N, ∀ s s', output s t = output s' t → flag s t = flag s' t)
    (read : Reads (cutoff m a k t) (output s t) (output s' t))
    (lo : a ≤ t*width m+p) (hi : t*width m+p < a+k) :
    letter (address t) (output s' t) (flag s' t) p =
      letter (address t) (output s t) (flag s t) p := by
  unfold letter
  split_ifs
  · rfl
  · have eq := read ⟨p-m, by omega⟩ (by unfold cutoff; split <;> simp only <;> omega)
    simp [SubstringTags.bit, show p-m < m by omega, eq]
  · have ey : output s' t = output s t := by
      funext i
      exact read i (by unfold cutoff; split <;> omega)
    rw [hf t ht s' s ey]
  · have eq := read ⟨3*m-p, by omega⟩ (by unfold cutoff; split <;> simp only <;> omega)
    simp [SubstringTags.bit, show 3*m-p < m by omega, eq]
  · rfl

/-- Fix one successful setting for this position. A second setting
matches exactly when it agrees with the witness on the indicated output
prefix in every record. The flag may be an arbitrary function of the
record and its full output. -/
theorem prefixIff (h : Hit N address output flag w s a) (sep : ∃ y, w y = none)
    (hf : ∀ t < N, ∀ s s', output s t = output s' t → flag s t = flag s' t) (s' : X) :
    Hit N address output flag w s' a ↔
      ∀ t < N, Reads (cutoff m a k t) (output s t) (output s' t) := by
  refine ⟨fun g _ ht => prefixNeeded h g sep ht, ?_⟩
  intro reads j
  rw [← h j]
  unfold recordStream
  dsimp only
  split
  · rename_i use
    have eq : (a+j.val)/width m * width m + (a+j.val)%width m = a+j.val := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    exact congrArg some (sufficientLetter use.1 hf (reads _ use.1)
      (by rw [eq]; omega) (by rw [eq]; omega))
  · rfl

/-! ## Packaging all visible records into at most three pieces -/

/-- An equality test against an arbitrary prescribed output prefix is a
path from the corresponding input node. Full equality gives a path to
the terminal layer. -/
def PrefixPaths (N : ℕ) (output : X → ℕ → Word m) (edges : X → E → Bool)
    (src : E → V) (dst : E → Option V) (addr : ℕ → V) : Prop :=
  ∀ t < N, ∀ y : Word m, ∀ b ≤ m,
    ∃ α v, Path src dst (some (addr t)) v α ∧ (b = m → v = none) ∧
      ∀ s, Reads b y (output s t) ↔ Enabled (edges s) α

private theorem cutoffOut {t : ℕ}
    (outside : t < a / width m ∨ (a+k) / width m < t) : cutoff m a k t = 0 := by
  unfold cutoff
  rcases outside with lt | gt
  · have ht := (Nat.le_div_iff_mul_le (width_pos m)).mp (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at ht
    have hw : width m = 4*m+2 := rfl
    split <;> omega
  · have ht := (Nat.div_lt_iff_lt_mul (width_pos m)).mp gt
    split <;> omega

private theorem cutoffIn {t : ℕ}
    (lo : a / width m < t) (hi : t < (a+k) / width m) : cutoff m a k t = m := by
  have h := (Nat.div_lt_iff_lt_mul (width_pos m)).mp lo
  have g := (Nat.le_div_iff_mul_le (width_pos m)).mp (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at g
  have hw : width m = 4*m+2 := rfl
  unfold cutoff
  split <;> omega

private theorem enabledAdd {x : E → Bool} {α β : E → ℕ} :
    Enabled x (α+β) ↔ Enabled x α ∧ Enabled x β := by
  simp only [Enabled, Pi.add_apply]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun i hi => h i (by omega)⟩
  · rintro ⟨ha, hb⟩ i hi
    by_cases h : α i = 0
    · exact hb i (by omega)
    · exact ha i h

private theorem enabledSum {x : E → Bool} {p : ℕ → E → ℕ} {T : Finset ℕ} :
    Enabled x (∑ t ∈ T, p t) ↔ ∀ t ∈ T, Enabled x (p t) := by
  induction T using Finset.induction_on with
  | empty => simp [Enabled]
  | @insert t T ht ih =>
    rw [sum_insert ht, enabledAdd, ih, forall_mem_insert]

variable {src : E → V} {dst : E → Option V} {addr : ℕ → V} {edges : X → E → Bool}

private theorem oneRecord (paths : PrefixPaths N output edges src dst addr)
    (a k : ℕ) (s : X) (t : ℕ) :
    ∃ α, (∃ v, Path src dst (some (addr t)) v α) ∧
      (t < N → cutoff m a k t = m → Path src dst (some (addr t)) none α) ∧
      ∀ s', Enabled (edges s') α ↔
        (t < N → Reads (cutoff m a k t) (output s t) (output s' t)) := by
  by_cases ht : t < N
  · obtain ⟨α, v, path, full, ok⟩ := paths t ht (output s t) _ (cutoff_le m a k t)
    refine ⟨α, ⟨v, path⟩, fun _ hh => (full hh) ▸ path, ?_⟩
    intro s'
    simp only [ht, true_implies, ok]
  · exact ⟨0, ⟨_, Path.nil _⟩, fun h => False.elim (ht h),
      fun _ => by simp [ht, Enabled]⟩

/-- A term has either one piece, or two boundary paths and one interval of
complete paths. In a span the two boundary paths may coincide or be empty.
The index records edge multiplicities, including repetitions. -/
inductive RecordTerm (src : E → V) (dst : E → Option V) (addr : ℕ → V) (N : ℕ) :
    (E → ℕ) → Prop where
  | single {α} (piece : Piece src dst addr N α) : RecordTerm src dst addr N α
  | span {α β} {l r : ℕ} (p : ℕ → E → ℕ)
      (left : ∃ u v, Path src dst u v α) (right : ∃ u v, Path src dst u v β)
      (lo : l ≤ r) (hi : r ≤ N)
      (full : ∀ t ∈ Ico l r, Path src dst (some (addr t)) none (p t)) :
      RecordTerm src dst addr N (α + (β + ∑ t ∈ Ico l r, p t))

theorem RecordTerm.empty : RecordTerm src dst addr N 0 :=
  .single (.inl ⟨none,none,.nil _⟩)

theorem RecordTerm.pieces {α} (h : RecordTerm src dst addr N α) :
    Pieces src dst addr N 3 α := by
  cases h with
  | single piece => exact ⟨[_], by simp, by simpa using piece, by simp⟩
  | @span a b l r p left right lo hi full =>
    refine ⟨[a,b,∑ t ∈ Ico l r, p t], le_rfl, ?_, by simp⟩
    intro β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl | rfl
    · exact .inl left
    · exact .inl right
    · exact .inr ⟨l,r,p,lo,hi,full,rfl⟩

/-- At any fixed feasible position the entire query is one edge
monomial. Take the two boundary records individually and all strictly
interior records as one interval. Coincident boundaries are harmless
because repeating an enabled monomial does not change its truth value. -/
theorem positionTerm (h : Hit N address output flag w s a) (sep : ∃ y, w y = none)
    (hf : ∀ t < N, ∀ s s', output s t = output s' t → flag s t = flag s' t)
    (paths : PrefixPaths N output edges src dst addr) :
    ∃ α, RecordTerm src dst addr N α ∧
      ∀ s', Hit N address output flag w s' a ↔ Enabled (edges s') α := by
  let i := a / width m
  let j := (a+k) / width m
  let r := min N j
  let l := min (i+1) r
  have interior (t : ℕ) : t ∈ Ico l r ↔ i < t ∧ t < j ∧ t < N := by
    rw [mem_Ico]
    unfold l r
    omega
  choose p path full ok using oneRecord paths a k s
  let mid := ∑ t ∈ Ico l r, p t
  refine ⟨p i + (p j + mid), ?_, ?_⟩
  · refine .span (l := l) (r := r) p ⟨_,path i⟩ ⟨_,path j⟩
      (min_le_right _ _) (min_le_left _ _) ?_
    intro t ht
    obtain ⟨lo,hi,ht⟩ := (interior t).mp ht
    exact full t ht (cutoffIn lo hi)
  · intro s'
    rw [prefixIff h sep hf, enabledAdd, enabledAdd, ok i, ok j,
      show mid = ∑ t ∈ Ico l r, p t from rfl, enabledSum]
    constructor
    · exact fun u => ⟨u i, u j, fun t _ => (ok t s').mpr (u t)⟩
    · rintro ⟨left, right, middle⟩ t ht
      by_cases eq : t = i
      · subst t; exact left ht
      by_cases eq' : t = j
      · subst t; exact right ht
      by_cases within : i < t ∧ t < j
      · exact (ok t s').mp (middle t ((interior t).mpr ⟨within.1, within.2, ht⟩)) ht
      · have out : t < i ∨ j < t := by omega
        rw [cutoffOut out]
        exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)

/-- Every ordinary tagged query containing a separator has a uniform
representation by at most three monomials of the prescribed form. This
also includes queries lying entirely in the padding and queries longer
than the stream. -/
theorem separatorCover (H : ℕ) (sep : ∃ y, w y = none)
    (copies : ∀ z, ((range N).filter fun t => address t = z).card ≤ 3)
    (hf : ∀ t < N, ∀ s s', output s t = output s' t → flag s t = flag s' t)
    (paths : PrefixPaths N output edges src dst addr) :
    ∃ S : Finset (E → ℕ), S.card ≤ 3 ∧ (∀ α ∈ S, RecordTerm src dst addr N α) ∧
      ∀ s, Occurs (recordStream N address output flag s) H w ↔
        ∃ α ∈ S, Enabled (edges s) α := by
  by_cases variableTag : ∃ x, Variable (w x)
  · let P := placements H N address output flag w
    have each (a : ℕ) : ∃ α, a ∈ P → RecordTerm src dst addr N α ∧
        ∀ s, Hit N address output flag w s a ↔ Enabled (edges s) α := by
      by_cases ha : a ∈ P
      · obtain ⟨s, h⟩ := (mem_filter.mp ha).2.2
        obtain ⟨α, hα⟩ := positionTerm h sep hf paths
        exact ⟨α, fun _ => hα⟩
      · exact ⟨0, fun h => False.elim (ha h)⟩
    choose p hp using each
    refine ⟨P.image p, card_image_le.trans (placementCount H sep variableTag copies), ?_, ?_⟩
    · intro α hα
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hα
      exact (hp _ ha).1
    · intro s
      constructor
      · rintro ⟨a, ha, h⟩
        have hin : a ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), ha, s, h⟩
        exact ⟨p a, mem_image_of_mem p hin, ((hp a hin).2 s).mp h⟩
      · rintro ⟨α, hα, e⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hα
        exact ⟨a, (mem_filter.mp ha).2.1, ((hp a ha).2 s).mpr e⟩
  · push Not at variableTag
    by_cases any : ∃ s, Occurs (recordStream N address output flag s) H w
    · obtain ⟨s, a, ha, h⟩ := any
      have hit : Hit N address output flag w s a := h
      refine ⟨{0}, by simp, ?_, ?_⟩
      · intro α hα
        rw [mem_singleton.mp hα]
        exact .empty
      · intro s'
        exact ⟨fun _ => ⟨0, mem_singleton_self _, by simp [Enabled]⟩,
          fun _ => ⟨a, ha, hit.fixed variableTag s'⟩⟩
    · push Not at any
      exact ⟨∅, by simp, by simp, fun s => by simp [any s]⟩

/-! ## Combining the two branches for the literal switching network -/

open Theory.SubstringRoutes (Switch Vertex label value setting)

/-- Both the ordinary stream and the stream with one additional
separator have the required three-term representation. The address
order need only exhibit each address at most three times, with each
flag available at every address. -/
theorem taggedCover {addresses : ℕ → Word (k+1)} {flags : (Switch k → Bool) → ℕ → Bit}
    (length : N * width (k+1) ≤ L)
    (copies : ∀ z, ((range N).filter fun t => addresses t = z).card ≤ 3)
    (covered : ∀ s, Covered N addresses (flags s))
    (hf : ∀ t < N, ∀ s s', SubstringSwitch.output (setting s) (addresses t) =
      SubstringSwitch.output (setting s') (addresses t) → flags s t = flags s' t) :
    TaggedCover (baseStream L N addresses
      (fun s t => SubstringSwitch.output (setting s) (addresses t)) flags) none
      (network label value)
      (RecordTerm SubstringRoutes.src SubstringRoutes.dst
        (fun t => ((0, addresses t) : Vertex k)) N) := by
  let out := fun (s : Switch k → Bool) t => SubstringSwitch.output (setting s) (addresses t)
  let stream := recordStream N addresses out flags
  let start : ℕ → Vertex k := fun t => (0, addresses t)
  have layout (s) : Layout (SubstringSwitch.output (setting s)) N addresses (flags s)
      (stream s) := fun _ => rfl
  have paths : PrefixPaths N out (network label value)
      SubstringRoutes.src SubstringRoutes.dst start := by
    intro t _ y b hb
    exact SubstringRoutes.prefix_path (addresses t) y hb
  intro H hH n w
  simp_rw [padded_eq length]
  by_cases sep : ∃ i, w i = none
  · exact separatorCover H sep copies hf paths
  · push Not at sep
    have len : N * (4*(k+1)+2) ≤ H := length.trans (by omega)
    obtain ⟨S,count,good,rep⟩ := internalSingleton layout covered len w sep start
    exact ⟨S, by omega, fun α hα => .single (good α hα), rep⟩

end Theory.SubstringRecords
