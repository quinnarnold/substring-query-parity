Parity and reconstruction from substring queries
================================================

Lean v4.36.0, Mathlib tag v4.36.0
Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Lean source commit 897400814b65f4feef9d9f49e3fc60621e86baad

The commit identifies the local source snapshot used to make this
self-contained package. You need no other repository for these proofs.
The SHA-256 digests of the two entry points are

Theory/Statement.lean
619b321e272b12cff6b2c89e9c0e8c3fe5c15d40ec91121583933782abbd9169
Theory/SubstringPaper.lean
89dfcd3f57dd12932254aaf1f9532e633fcfdcfbacd43828390b44bed0d6b1be

Building the supplement
-----------------------

With Git and elan installed, run the following in the directory containing
lean-toolchain and lakefile.toml (anc/ in the article source archive).

    lake exe cache get
    lake build Theory.SubstringPaper Theory.Statement
    lake env lean Check.lean

The first command obtains the precompiled dependency cache. It can be
omitted when building dependencies from source. The manifest pins Mathlib
and its dependencies. No separately installed copy of this project is
needed. Check.lean should report only the standard axioms propext,
Classical.choice and Quot.sound, or subsets of these.

Reading the formal statements
-----------------------------

Start with Theory/Statement.lean for the degree lower bound on one
screen. The proposition in Theory.SubstringPaper.degreeLowerBound uses
only standard types and operations. It defines questions, occurrence,
parity and polynomial evaluation in place. Theory/SubstringPaper.lean
gives the numbered statements theorem1, theorem2 and theorem3 in the
same namespace. Below we omit the prefix Theory.

Oracle and costs. In SubstringParity, Question pairs a length at most n
with that many bits. The function oracle tests whether a start exists
at which the question matches the hidden word. Positions and witnesses
are not part of the answer. The definition odd gives parity as a real
bit, and atBits evaluates a real polynomial on a Boolean answer array.

In SubstringCosts, degrees uses total degree and enforces both the error
on valid inputs and the range bound on every Boolean array. Reads asks
for a parity decoder from a function's output. The sets deterministic,
randomized and quantum give feasible budgets. Bounds collects all four
minima, their comparisons and the strict lower bounds. Theorem 1 is
SubstringPaper.theorem1 for 0 < a < 1/2. The constants c and threshold
in SubstringReduction are the article's c_a and n_0(a). The declaration
SubstringPaper.threshold_gt proves that this sufficient threshold exceeds
2^36000. SubstringCosts.theorem_one gives the binary bound in Appendix A.
SubstringPaper.constantError gives the error-1/3 case for every n >= 1,
using positive degree for short strings.

Query procedures. In SubstringQuantum, query flips the target by the answer
bit. For the substring oracle this is the occurrence indicator of the query
word, with no position supplied. A Procedure bounds the number of calls
along every branch. Procedure.prob sums probabilities using unnormalized
states. The result Instrument.complete_of_columns derives preservation of
total squared norm from the matrix identity in Appendix B. Conversely,
testing the quadratic form on basis vectors and sums with coefficients 1
and i recovers that identity. Procedure.acceptance gives a probability
polynomial in [0,1] of degree at most twice the budget. SubstringUpper
supplies the binary decision tree and quantum simulation for exact recovery
through reconstruct_correct and quantum_exact.

Proof of the parity bound
-------------------------

In SubstringWindows, Wire h j stores the leading letter and a suffix of j
letters separately. Thus m = j + 1 in the paper. The result window reads
each wire from tape. In SubstringTraces, Reads denotes agreement on a
half-open interval, and short and path test fragments of a reference route.
The theorem realize constructs the reference route by swapping the leading
and desired letters at each stage, so windowTest handles an address that
depends on the setting. SubstringRotation.parity_output gives parity iota
for the word read with cut iota, for each of the two cuts in Section 5. The
class of settings denoted by script S has a common routing permutation.

In SubstringCrux, Pieces counts paths and address intervals with
multiplicities. Enabled requires all edges used. SubstringCases.short gives
the 3q^2 alternatives for short queries (Appendix C).
SubstringPairs.representation combines this with agreement on short answers
and identification by long answers. The article writes M = q^m for the
number of addresses, B = hm for the raw field length, S for the number of
switches, and kappa = n - 2L for the length beyond two periods.

In SubstringCrux, polydisc bounds the multilinear sum, and balanceUnique
identifies enabled flows of equal balances. In SubstringLinear, diff
subtracts the value at zero from the value at a unit vector, and linear
bounds the resulting sum. SubstringDiagonal.estimate sums over profiles.
SubstringHalf.rate deduces the degree bound with parameters provided by
SubstringSizing.at_length (Section 7 and Appendix D). Xi counts the
signed endpoint types. The article uses delta for unit vectors, Gamma
for the coefficients of single setting variables and tau/128 in the
profile count. The results on degree, parity and reconstruction in
SubstringPairs apply to the original occurrence oracle.

Appendix A uses a separate binary encoding. In SubstringSwitch the result
parity_of_two_le identifies the sum of dot products with switch parity for
m >= 2. In this range SubstringWord.word_sign_fin proves equality of the
encoded sign and the switch sign, including the zero padding. The possible
offset at m = 1 comes from the switches. In SubstringRecords, RecordTerm
allows one piece or two paths and one interval. The theorem taggedCover
gives at most three such terms on letters. SubstringPhase.binaryCover adds
a factor 5 times 11 squared on nonempty binary words.
SubstringParity.unanchored gives at most 1815 conjunctions (J_bin),
including the empty query. All terms are fixed before the setting is
chosen. SubstringCrux.pathIntervalBound gives the analytic estimate.
SubstringParity.degree gives n < 10^8 times the degree for n >= 1680
and 1 <= gamma^1440 times 2^n, equivalent here to gamma >= 2^(-n/1440).
The parity and reconstruction theorems in SubstringQuantum give the
corresponding n < 2 times 10^8 times the quantum budget.

Fixed-budget recovery
---------------------

Theorem 2. SubstringPaper.pT takes the supremum of guaranteed success
probabilities over procedures with the given query budget. Theorem
SubstringPaper.theorem2 bounds the absolute error in the log formula by
64 times the budget. It includes the two finite bounds, a procedure
achieving the lower guarantee and the randomized upper bound. The proof
uses SubstringCapacity.reconstruction, SubstringCapacity.ceiling and
SubstringLeaves.bound. In the cost sets quantum id and randomized id,
p - 1/2 specifies success at least p on every word, even for p < 1/2.
The theorem does not require attainment of the supremum.

In SubstringMass, active counts exponents of products of true answers. The
result bound gives the mass estimate. In SubstringRepeat, dict stores
repeated words at or above the cutoff (ell_cut in the article), and small
adds all shorter words. The theorems fixed and count handle two-copy events
and repeated words. SubstringTrie.count and SubstringClass.large give the
forest encoding and the common class. For the factor exponent e in
SubstringFactor, denoted alpha(w) in the article, infix_iff proves the
answer identity and e_add the endpoint relation. The query itself can be a
factor. Only the recursive call must be shorter. SubstringAtlas.atlas
assembles the factor and endpoint representations. SubstringSpan.count and
SubstringCensus.profiles bound the active vectors, and the result
dictionaries in SubstringCensus gives the additional factor 2^(23T).

In SubstringTwoHaar, P (H_I in the article) averages over exterior bits and
takes both odd parts. Theorem contract bounds its norm. The left and right
blocks in Section 4 are I_j^- and I_j^+. In SubstringTwoLabels, Exceptional
tests for a second copy of the center, denoted I_0 in the article. The
result labels checks the four answers on every other input.
SubstringTwoBlock.step and SubstringTwoRun.recover give the gain in one
step and after iteration. SubstringTwoMix.bound and SubstringTwoSize.size
verify the mixture and block sizes.

Small advantages and scope
--------------------------

Theorem 3. SubstringPaper.theorem3 collects the five upper bounds.
In SubstringBudget, L and u are the article's two logarithms
lambda and mu. The randomized and quantum theorems in SubstringGuess
give recovery at success 2 gamma. For predicates, SubstringRandom.randomized
gives a uniform family of trees satisfying Solves, which requires the
depth bound and success on every word. The quantum and polynomial
theorems in SubstringTiny give the quantum and degree bounds. The formal
quantum proofs of these upper bounds test candidate prefixes for
occurrence anywhere and use an extra interference step for predicates.
The paper instead verifies a candidate from fixed-budget recovery.
These are different algorithms for the same inequalities.

Theorem 4 on anchored queries is a paper proof, as are the matching
reconstruction lower bounds from inversion, asymptotic consequences
including the order of p_1, the paired-word predictor, the randomized
recovery examples and the literature comparisons. The checks for the
guarded records in Appendix B are finite computer tests outside Lean, with
no claim about larger sizes. Appendix E includes the dictionary count, the
randomized examples and the inversion. Appendix F supplies the prefix upper
bounds and the extension to bounded unions of intervals. Appendix G lists
the principal checked results.

Checked declarations
--------------------

The short names in the paper are unambiguous suffixes of the names
below. Check.lean requests these 63 reports in order.

Theory.SubstringPaper.theorem1
Theory.SubstringPaper.theorem2
Theory.SubstringPaper.theorem3
Theory.SubstringPaper.threshold_gt
Theory.SubstringPaper.degreeLowerBound
Theory.SubstringPaper.constantError
Theory.SubstringCosts.theorem_one
Theory.SubstringCosts.theorem_eight
Theory.SubstringParity.degree
Theory.SubstringQuantum.parity
Theory.SubstringQuantum.reconstruction
Theory.SubstringQuantum.Procedure.acceptance
Theory.SubstringUpper.reconstruct_correct
Theory.SubstringUpper.quantum_exact
Theory.SubstringSwitch.parity_of_two_le
Theory.SubstringWord.word_sign_fin
Theory.SubstringRecords.taggedCover
Theory.SubstringPhase.binaryCover
Theory.SubstringParity.unanchored
Theory.SubstringCrux.pathIntervalBound
Theory.SubstringCases.short
Theory.SubstringDiagonal.estimate
Theory.SubstringPairs.representation
Theory.SubstringPairs.degree
Theory.SubstringPairs.parity
Theory.SubstringPairs.reconstruction
Theory.SubstringRandom.randomized
Theory.SubstringTiny.quantum
Theory.SubstringTiny.polynomial
Theory.SubstringQuantum.Instrument.complete_of_columns
Theory.SubstringCrux.polydisc
Theory.SubstringCrux.balanceUnique
Theory.SubstringWindows.window
Theory.SubstringTraces.short
Theory.SubstringTraces.path
Theory.SubstringTraces.realize
Theory.SubstringTraces.windowTest
Theory.SubstringRotation.parity_output
Theory.SubstringLinear.linear
Theory.SubstringSizing.at_length
Theory.SubstringHalf.rate
Theory.SubstringGuess.randomized
Theory.SubstringGuess.quantum
Theory.SubstringCapacity.reconstruction
Theory.SubstringCapacity.ceiling
Theory.SubstringClass.large
Theory.SubstringTrie.count
Theory.SubstringRepeat.count
Theory.SubstringRepeat.fixed
Theory.SubstringFactor.infix_iff
Theory.SubstringFactor.e_add
Theory.SubstringAtlas.atlas
Theory.SubstringMass.bound
Theory.SubstringSpan.count
Theory.SubstringCensus.profiles
Theory.SubstringCensus.dictionaries
Theory.SubstringTwoHaar.contract
Theory.SubstringTwoBlock.step
Theory.SubstringTwoRun.recover
Theory.SubstringTwoLabels.labels
Theory.SubstringTwoMix.bound
Theory.SubstringTwoSize.size
Theory.SubstringLeaves.bound
