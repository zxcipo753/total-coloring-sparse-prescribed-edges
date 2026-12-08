# Total coloring with prescribed edge colors on sparse graphs

Qian Peng and Peiwei Wu · Preprint, December 9, 2026 · Version 1.0.0

[Read the paper](total-coloring-sparse-prescribed-edges.pdf) · [LaTeX source](manuscript/total-coloring-sparse-prescribed-edges.tex)

For any prescribed proper edge coloring of a graph from a palette of *d* + 1 colors, the incoming load at a vertex counts the neighbors that take the color of their edge to it. We prove a uniform bound of two on this load for graphs of sufficiently large maximum degree *d* under either of two hypotheses. The graph may exclude a fixed clique, including the triangle, or every neighborhood may span at most η∗*d*² edges for an absolute η∗ > 0. The bounds allow arbitrary order, minimum degree, four-cycle density and number of components.

The proper vertex coloring uses the seed palette. Recoloring only the edges in conflict gives a total coloring with at most *d* + 4 colors. For a prescribed seed that globally omits a name the same retention holds with *d* + 3 colors. A Class 1 graph admits such a seed. The ordinary *d* + 3 bound for the full triangle-free Class 2 family remains open here.

## Reproduce the finite checks

Run from the repository root on macOS or Linux with Python 3.8 or later. The verifier uses the standard library and requires assertions to be enabled.

```sh
OMP_NUM_THREADS=1 python3 -B verification/verify_sparse_total_coloring.py
```

The verifier computes rational extension counts and modifier moments, encloses the sampler stopping indices using directed decimal arithmetic, and checks explicit graph constructions. The manuscript proves the asymptotic estimates, the two local-lemma applications and the independent-set inclusion probability for every vertex.

One run with CPython 3.8.10 on arm64 macOS produced the following output, including the elapsed verifier time and peak resident set size.

```text
Reserve slack 12497/190000 | adjusted cost 8457555237/9006010000
Local lemma margins at q = 2^20000
Sampler crossings: 1436 (limit), 1440 (log b = 600)
Final limiting survival in (1.9806e-8, 1.9807e-8)
Regularization: 258 colorings, 86 restricted zero sends
Total colorings: 3 Class 2 lifts, 3 K4-free tripartite covers
Local trials: 6 balls, 24 color permutations
Erasure: 1225 bin pairs, maximum raw load 4
Reserve: 16 subsets and all marginals, minimum ratio 6806/379
Modifiers: 2 recursion depths, 6 vertex energy bounds on K_{2,2,2}
Independent sets: 12 trials, threshold deletion, entropy identity
Odd cycle: 905 legal maximal switches, 1 transfer to a path
Fixed-label tree: 27306 vertices, 4 root transfers
Tree completion: 2 vertex changes and 2 fresh colors
One-class release: 352 vertices, degree 8, 11 candidates
One-class release: 616 vertices, degree 11, 14 candidates
Matching cover: 12 disjoint edges, independence number 10
PASS | 0.84 s | 78.7 MiB peak RSS | OMP_NUM_THREADS=1
```

## Build and integrity

```sh
SOURCE_DATE_EPOCH=1796774400 tectonic -X compile manuscript/total-coloring-sparse-prescribed-edges.tex
cmp manuscript/total-coloring-sparse-prescribed-edges.pdf total-coloring-sparse-prescribed-edges.pdf
shasum -a 256 -c SHA256SUMS.txt
```

The two distributed PDFs are byte-identical. The repository checksum manifest covers the payload and the compressed release. The archive extracts to a single directory containing the payload and its own checksum manifest. Run the same checksum command inside that directory to verify the extracted files.

## Authors and licenses

Qian Peng is the corresponding author, qianpeng@student.unimelb.edu.au. [ORCID](https://orcid.org/0009-0009-2486-2485)  
Peiwei Wu. [ORCID](https://orcid.org/0009-0008-3096-1669)

The manuscript and documentation use CC BY 4.0. The Python verifier uses the MIT License. [License texts](LICENSE) · [Citation metadata](CITATION.cff)
