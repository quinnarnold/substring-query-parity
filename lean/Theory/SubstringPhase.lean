module
public import Theory.SubstringRate

/-! Phase completion for a five-bit code and a truncated separator.

The binary stream has exactly 5L + r available bits. For a given
nonempty word the phase and the first and last letters determine its
entire tagged completion. Whether to include one extra separator in the
tagged search depends only on the word length, the phase and r. -/
@[expose] public section
noncomputable section
namespace Theory.SubstringPhase
open Finset Theory.SubstringCrux
open scoped Classical

variable {A X E : Type*} {L k : ℕ}

/-- Occurrence anywhere in the first n symbols of a stream. -/
def Occurs (x : ℕ → A) (n : ℕ) {ℓ : ℕ} (w : Fin ℓ → A) : Prop :=
  ∃ i : ℕ, i+ℓ ≤ n ∧ ∀ j, x (i+j.val) = w j

/-- One separator is available beyond the base stream when the search
length allows it. Values past that separator are never inspected. -/
def padded (sep : A) (x : Fin L → A) (i : ℕ) : A :=
  if h : i < L then x ⟨i,h⟩ else sep

/-- The binary stream has full letters encoded by code, followed by
zeros. Occurrence will always be tested at length 5L+r. -/
def encoded (code : A → Fin 5 → Bool) (x : Fin L → A) (i : ℕ) : Bool :=
  if h : i/5 < L then code (x ⟨i/5,h⟩) ⟨i%5, by omega⟩ else false

/-- For a word with k+1 bits and phase p, write last for the index of
the last touched letter. Thus last + 1 is the number of touched letters. -/
def last (p : Fin 5) (k : ℕ) := (p.val+k)/5

/-- The number of bits used in the last letter, counting from its start. -/
def used (p : Fin 5) (k : ℕ) := (p.val+k)%5 + 1

def searchLength (L r : ℕ) (p : Fin 5) (k : ℕ) :=
  if used p k ≤ r then L+1 else L

/-- Exact length test for a start at the given phase in letter i. -/
theorem fits (i L r : ℕ) (hr : r < 5) (p : Fin 5) (k : ℕ) :
    5*i + p.val + (k+1) ≤ 5*L+r ↔ i+(last p k+1) ≤ searchLength L r p k := by
  unfold searchLength used last
  split <;> omega

private theorem encodedBit (code : A → Fin 5 → Bool) (sep : A)
    (zero : ∀ i, code sep i = false) (x : Fin L → A) (i j : ℕ) :
    encoded code x (5*i+j) =
      code (padded sep x (i+j/5)) ⟨j%5, by omega⟩ := by
  have div : (5*i+j)/5 = i+j/5 := by omega
  have mod : (5*i+j)%5 = j%5 := by omega
  unfold encoded padded
  simp only [div, mod]
  split <;> simp [zero]

def block (p : Fin 5) (j : Fin (k+1)) : Fin (last p k+1) :=
  ⟨(p.val+j.val)/5, by unfold last; omega⟩

def offset (p : Fin 5) (j : Fin (k+1)) : Fin 5 :=
  ⟨(p.val+j.val)%5, by omega⟩

/-- A tagged word agrees with all the prescribed bits at this phase. -/
def Compatible (code : A → Fin 5 → Bool) (w : Fin (k+1) → Bool) (p : Fin 5)
    (u : Fin (last p k+1) → A) : Prop :=
  ∀ j, code (u (block p j)) (offset p j) = w j

/-- For the phase p, a successful binary search is equivalent to the
occurrence of some compatible tagged word in exactly the permitted text. -/
theorem phaseIff (code : A → Fin 5 → Bool) (sep : A) (zero : ∀ i, code sep i = false)
    (x : Fin L → A) (r : ℕ) (hr : r < 5) (w : Fin (k+1) → Bool) (p : Fin 5) :
    (∃ i, 5*i + p.val + (k+1) ≤ 5*L+r ∧
      ∀ j : Fin (k+1), encoded code x (5*i+p.val+j.val) = w j) ↔
    ∃ u, Compatible code w p u ∧ Occurs (padded sep x) (searchLength L r p k) u := by
  constructor
  · rintro ⟨i, hi, matchBits⟩
    refine ⟨fun a => padded sep x (i+a.val), ?_, i, (fits i L r hr p k).mp hi,
      fun _ => rfl⟩
    intro j
    have h := matchBits j
    rw [Nat.add_assoc, encodedBit code sep zero] at h
    exact h
  · rintro ⟨u, hu, i, hi, matchTags⟩
    refine ⟨i, (fits i L r hr p k).mpr hi, ?_⟩
    intro j
    rw [Nat.add_assoc, encodedBit code sep zero]
    change code (padded sep x (i+(block p j).val)) (offset p j) = w j
    rw [matchTags, hu]

/-- Once the two boundary letters are fixed, every interior letter is
prescribed bit by bit. If the query fits into one letter, the two
endpoints coincide and fixing the first endpoint already suffices. -/
theorem endpoints {code : A → Fin 5 → Bool} (inj : Function.Injective code)
    {w : Fin (k+1) → Bool} {p : Fin 5} {u v : Fin (last p k+1) → A}
    (hu : Compatible code w p u) (hv : Compatible code w p v)
    (first : u 0 = v 0) (final : u (Fin.last _) = v (Fin.last _)) : u = v := by
  funext i
  by_cases h0 : i.val = 0
  · rw [show i = 0 from Fin.ext h0]
    exact first
  by_cases hl : i.val = last p k
  · rw [show i = Fin.last _ from Fin.ext hl]
    exact final
  apply inj
  funext a
  have hi : i.val < (p.val+k)/5 := by
    have le := i.isLt
    unfold last at le hl
    omega
  let j : Fin (k+1) := ⟨5*i.val+a.val-p.val, by omega⟩
  have b : block p j = i := Fin.ext (by simp only [block, j]; omega)
  have t : offset p j = a := Fin.ext (by simp only [offset, j]; omega)
  rw [← b, ← t, hu, hv]

/-- A candidate tagged search consists of a phase and a word. -/
abbrev Candidate (A : Type*) (k : ℕ) := (p : Fin 5) × (Fin (last p k+1) → A)

variable [Fintype A]

/-- This finite family is computed independently of the stream. -/
def searches (code : A → Fin 5 → Bool) (w : Fin (k+1) → Bool) : Finset (Candidate A k) :=
  univ.sigma fun p => univ.filter (Compatible code w p)

theorem searchCount {code : A → Fin 5 → Bool} (inj : Function.Injective code)
    (w : Fin (k+1) → Bool) :
    (searches code w).card ≤ 5*(Fintype.card A * Fintype.card A) := by
  have bound (p : Fin 5) :
      (univ.filter (Compatible code w p)).card ≤ Fintype.card A * Fintype.card A := by
    rw [← Fintype.card_prod, ← card_univ]
    refine card_le_card_of_injOn (fun u => (u 0, u (Fin.last _))) (fun _ _ => mem_univ _) ?_
    intro u hu v hv eq
    exact endpoints inj (mem_filter.mp hu).2 (mem_filter.mp hv).2
      (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  rw [searches, card_sigma]
  apply (sum_le_sum (s := univ) (fun p _ => bound p)).trans
  simp

/-- Exact ordinary occurrence, including matches wholly within the
truncated separator, is equivalent to the union of the tagged searches. -/
theorem searchIff (code : A → Fin 5 → Bool) (sep : A) (zero : ∀ i, code sep i = false)
    (x : Fin L → A) (r : ℕ) (hr : r < 5) (w : Fin (k+1) → Bool) :
    Occurs (encoded code x) (5*L+r) w ↔
      ∃ t ∈ searches code w,
        Occurs (padded sep x) (searchLength L r t.1 k) t.2 := by
  constructor
  · rintro ⟨a, ha, hw⟩
    let p : Fin 5 := ⟨a%5, by omega⟩
    have atPhase : 5*(a/5)+p.val = a := Nat.div_add_mod a 5
    obtain ⟨u, hu, hx⟩ := (phaseIff code sep zero x r hr w p).mp
      ⟨a/5, by rw [atPhase]; exact ha, by rw [atPhase]; exact hw⟩
    exact ⟨⟨p,u⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,hu⟩⟩, hx⟩
  · rintro ⟨⟨p,u⟩, ht, ho⟩
    have hu : Compatible code w p u := (mem_filter.mp (mem_sigma.mp ht).2).2
    obtain ⟨i, hi, hw⟩ := (phaseIff code sep zero x r hr w p).mpr ⟨u, hu, ho⟩
    exact ⟨5*i+p.val, hi, hw⟩

/-! ## Composing the representations uniformly over a family -/

/-- For both possible tagged stream lengths, every nonempty tagged query
is represented across the entire family by at most three good monomials.
The flag deciding which length to use need not depend on the setting. -/
def TaggedCover (x : X → Fin L → A) (sep : A) (edges : X → E → Bool)
    (good : (E → ℕ) → Prop) : Prop :=
  ∀ H, H = L ∨ H = L+1 → ∀ (k : ℕ) (u : Fin (k+1) → A),
    ∃ S : Finset (E → ℕ), S.card ≤ 3 ∧ (∀ α ∈ S, good α) ∧
      ∀ s, Occurs (padded sep (x s)) H u ↔ ∃ α ∈ S, Enabled (edges s) α

/-- A single nonempty binary word uses at most 5·11²·3 good monomials.
The set of monomials is fixed before the hidden stream is chosen. -/
theorem binaryCover {code : A → Fin 5 → Bool} {sep : A}
    (inj : Function.Injective code) (zero : ∀ i, code sep i = false)
    (alphabet : Fintype.card A ≤ 11) (x : X → Fin L → A)
    (r : ℕ) (hr : r < 5) (edges : X → E → Bool) (good : (E → ℕ) → Prop)
    (cover : TaggedCover x sep edges good) (w : Fin (k+1) → Bool) :
    ∃ S : Finset (E → ℕ), S.card ≤ 1815 ∧ (∀ α ∈ S, good α) ∧
      ∀ s, Occurs (encoded code (x s)) (5*L+r) w ↔ ∃ α ∈ S, Enabled (edges s) α := by
  have len (p : Fin 5) : searchLength L r p k = L ∨ searchLength L r p k = L+1 := by
    unfold searchLength
    split <;> simp
  choose terms count valid repr using fun t : Candidate A k =>
    cover _ (len t.1) _ t.2
  refine ⟨(searches code w).biUnion terms, ?_, ?_, ?_⟩
  · apply (card_biUnion_le_card_mul _ terms 3 (fun t _ => count t)).trans
    have bound : (searches code w).card ≤ 5*(11*11) :=
      (searchCount inj w).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul alphabet alphabet))
    exact Nat.mul_le_mul_right 3 bound
  · intro α hα
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp hα
    exact valid _ _ ht
  · intro s
    rw [searchIff code sep zero (x s) r hr w]
    constructor
    · rintro ⟨t, ht, ho⟩
      obtain ⟨α, hα, he⟩ := (repr t s).mp ho
      exact ⟨α, mem_biUnion.mpr ⟨t, ht, hα⟩, he⟩
    · rintro ⟨α, hα, he⟩
      obtain ⟨t, ht, ha⟩ := mem_biUnion.mp hα
      exact ⟨t, ht, (repr t s).mpr ⟨α, ha, he⟩⟩

/-- Empty binary words are always present and use the empty product.
All other words use the same uniform transfer. -/
theorem familyCover {I : Type*} {code : A → Fin 5 → Bool} {sep : A}
    (inj : Function.Injective code) (zero : ∀ i, code sep i = false)
    (alphabet : Fintype.card A ≤ 11) (x : X → Fin L → A)
    (r : ℕ) (hr : r < 5) (edges : X → E → Bool) (good : (E → ℕ) → Prop)
    (empty : good 0) (cover : TaggedCover x sep edges good)
    (length : I → ℕ) (word : (i : I) → Fin (length i) → Bool) :
    ∃ D : I → Finset (E → ℕ), (∀ i, (D i).card ≤ 1815) ∧ (∀ i, ∀ α ∈ D i, good α) ∧
      ∀ s, answers D (fun _ α => α) (edges s) =
        fun i => decide (Occurs (encoded code (x s)) (5*L+r) (word i)) := by
  have each (ℓ : ℕ) (w : Fin ℓ → Bool) :
      ∃ S : Finset (E → ℕ), S.card ≤ 1815 ∧ (∀ α ∈ S, good α) ∧
        ∀ s, Occurs (encoded code (x s)) (5*L+r) w ↔ ∃ α ∈ S, Enabled (edges s) α := by
    cases ℓ with
    | zero =>
      refine ⟨{0}, by simp, by simpa using empty, ?_⟩
      intro s
      constructor
      · exact fun _ => ⟨0, mem_singleton_self _, fun i hi => False.elim (hi rfl)⟩
      · exact fun _ => ⟨0, by simp, fun j => Fin.elim0 j⟩
    | succ k => exact binaryCover inj zero alphabet x r hr edges good cover w
  choose D size valid repr using fun i => each (length i) (word i)
  refine ⟨D, size, valid, ?_⟩
  intro s
  funext i
  simp only [answers, repr i s]

/-- The numerical parity lower bound applied directly to binary
occurrence tests. The remaining representation premise concerns only
*tagged* queries in the two streams. No phase count or binary query
decomposition is assumed. -/
theorem encodedDegree {I W : Type*} {V : Type}
    [Fintype E] [Fintype W] [Fintype I] [Fintype V]
    {code : A → Fin 5 → Bool} {sep : A}
    (inj : Function.Injective code) (zero : ∀ i, code sep i = false)
    (alphabet : Fintype.card A ≤ 11) (x : (W → Bool) → Fin L → A)
    (r : ℕ) (hr : r < 5)
    (m : ℕ) (large : 1680 ≤ 5*L+r) (next : 5*L+r < 15*(4*(m+1)+2)*2^(m+1))
    (switches : m*2^m = 2*Fintype.card W) (vertices : Fintype.card V = m*2^m)
    (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (bounded : ∀ y : I → Bool, |predict S a y| ≤ 2)
    (label : E → W) (value : E → Bool)
    (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (det : ∀ s v, ∃! i, src i = v ∧ network label value s i = true)
    (addr : ℕ → V)
    (cover : TaggedCover x sep (network label value) (Pieces src dst addr (3*2^m) 3))
    (length : I → ℕ) (word : (i : I) → Fin (length i) → Bool)
    (γ : ℝ) (hγ : 0 ≤ γ) (adv : 1 ≤ γ^1440 * (2:ℝ)^(5*L+r))
    (margin : ∀ s, 2*γ ≤ parity s * predict S a
      (fun i => decide (Occurs (encoded code (x s)) (5*L+r) (word i)))) :
    Fintype.card W < 2^18*d ∧ 5*L+r < 10^8*d := by
  have empty : Pieces src dst addr (3*2^m) 3 0 := ⟨[], by simp⟩
  obtain ⟨D, size, valid, repr⟩ :=
    familyCover inj zero alphabet x r hr (network label value) _ empty cover length word
  exact Theory.SubstringRate.explicitPathIntervalBound m _ large next switches vertices
    S a d hd hdeg bounded D (fun _ α => α) size label value src dst level forward det
    addr valid γ hγ adv (fun s => by rw [repr]; exact margin s)

end Theory.SubstringPhase
