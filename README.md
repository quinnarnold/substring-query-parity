# Parity and reconstruction from substring queries

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25364395.svg)](https://doi.org/10.5281/zenodo.25364395)

**Quinn Arnold** · Bryant University

[Paper (PDF)](paper.pdf) · [LaTeX source](tex/) · [Lean 4 formalization](lean/)

## Abstract

A substring query asks whether a given word occurs contiguously in a hidden $n$-bit string. We prove that quantum reconstruction with error at most $1/3$ requires $\Omega(n)$ queries, matching the known $O(n)$ upper bound and settling the conjecture of Cleve and coauthors. They stated an $\Omega(n/\log^2 n)$ lower bound for reconstruction, and Bun and Voronova stated the same bound for the bounded approximate degree of parity in the replies. We prove directly that both this degree and the quantum query complexity of parity are $\Theta_a(n)$ even at advantage $2^{-an}$ over guessing, for every fixed $0 < a < 1/2$. For $1\le T\le n$ we determine the optimal worst-case probability $p_T$ of quantum reconstruction with at most $T$ queries up to a factor $2^{O(T)}$, proving $\log_2 p_T=-n+2T\log_2(n/T)+O(T)$. For anchored substring queries, which specify a position, we determine the bounded approximate degree and quantum query complexity of parity at every positive advantage, closing the logarithmic gap at constant error.

## Contents

| Path | Contents |
|---|---|
| `paper.pdf` | The paper |
| `tex/` | LaTeX source (`main.tex`, `refs.bib`, `main.bbl`) |
| `lean/` | Lean 4 formalization of the main theorems, with build notes in `lean/README.txt` |

## Checking the proofs

Theorems 1–3 are formalized in Lean 4. Theorem 4 (anchored substring queries) is proved on paper only; see `lean/README.txt`. The formalization depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [elan](https://github.com/leanprover/elan) installed:

```sh
cd lean
lake exe cache get
lake build Theory.SubstringPaper Theory.Statement
lake env lean Check.lean
```

## How this work was produced

The results were obtained by an autonomous AI research system designed by the author. The final section of the paper describes how they were produced and verified.

## Citation

Cite as: Quinn Arnold, *Parity and reconstruction from substring queries*, Zenodo, 2026, [doi:10.5281/zenodo.25364395](https://doi.org/10.5281/zenodo.25364395). See also [`CITATION.cff`](CITATION.cff) or GitHub's "Cite this repository" button.

```bibtex
@misc{arnold2026substring,
  author       = {Arnold, Quinn},
  title        = {Parity and reconstruction from substring queries},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25364395},
  url          = {https://doi.org/10.5281/zenodo.25364395},
  note         = {Preprint. Code: https://github.com/quinnarnold/substring-query-parity}
}
```

## License

The paper and its LaTeX source (`paper.pdf`, `tex/`) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code (`lean/`) is licensed under the [Apache License 2.0](LICENSE).
