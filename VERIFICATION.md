# Verification record — v1.0.0

**Scope.** Theorem 1 (both maxima), the threshold, the 27 × 27 result and Proposition 1 have Lean proofs. Theorem 2 has a self-contained mathematical proof plus finite checks. It has **not** been formalized. No test below certifies novelty or substitutes for peer review.

## Reproduce the release checks

Install the pinned Lean 4.36.0 distribution, including `leanchecker`, Python 3.10+ and Node.js 18+. The source trees have no Mathlib, npm or pip dependencies for these checks. In the repository root:

```sh
python verify.py --release
```

The script copies only its listed inputs into a new temporary directory, sets a fresh Lean search path, and builds both modules there. The [run transcript](checks/results.txt) records the versions, input hashes, theorem statements, axiom reports and individual exit codes. Timing and temporary paths are not part of the expected output. If Node or the replay utility is unavailable, `python verify.py` runs both Lean compilations and the Python suite, omitting the separate replays and JavaScript catalogue.

### Formal statements

| Lean declaration | Interpretation |
| --- | --- |
| `GridMax.near`, `GridMax.AllUsed`, `GridMax.Majority` | Orthogonal adjacency with wrap-around; surjective colouring; two distinct same-colour neighbours at every vertex. |
| `GridMax.exact_odd_tori` | Existence at the claimed maximum **and** an upper bound quantified over every label count and colouring. No connectivity or shape assumption is imposed. |
| `GridMax.exact_local` | The same two assertions when each part misses a row and a column. |
| `GridMax.improvement` | Arithmetic comparison with the old expression. Its interpretation as a grid result uses the hypotheses of Theorem 1. |
| `GridMax.code_iff`, `GridMax.exact_bit_capacity` | Injectivity and stability under all bit assignments, and the maximum number of bits for this specific encoding. |
| `Torus27.counterexample`, `Torus27.exact_171` | A concrete label function and one representative per label, checked in the kernel; then the matching upper bound. |
| `TorusSpec.exact` | Main result in array form. Its definition counts matches at the four offsets modulo the lengths and uses the printed product divided by four. |

The [specification audit](Specification.lean) proves that the explicit four-entry score test is equivalent to the distinct-neighbour definition for dimensions at least three. It also proves the arithmetic identity between the two versions of the base term for odd lengths. This guards against a statement mismatch; it deliberately reuses the extremal proof in [OddTori.lean](OddTori.lean).

The main proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`. The stand-alone finite certificate `Torus27.counterexample` has no axiom dependencies. Compilation treats warnings as errors. Each module is replayed separately; a final `leanchecker -v --fresh Specification` replays the import closure, including the main module, from an empty environment. These are additional passes by the Lean kernel, not a different proof assistant.

## Mathematical audit

- **Cutting the torus.** Only a part missing *both* an entire row and an entire column is cut. Other parts need not have the same unused coordinates. A maximizing partition cannot contain a disconnected part, since splitting it preserves every internal neighbour.
- **Singleton lines.** A unique point in an occupied row connects the two sides. Each side loses a single edge; parity of its degree sum implies it contains a cycle. Leaf deletion therefore leaves two nonempty cores, and the removed middle remains connected. This justifies the induction in Lemma 1.
- **Spanning cases.** The case of a part meeting every column uses transposition only in the symmetric bound. It does not assume the transposed grid still has its shorter side first.
- **Boundary cases.** At `q=0` the coarse array is one marked rectangle, not a graph with loops. At `q=1` the two constructions tie. Only for `q>=2` at the specified square sizes does the equality argument in Theorem 2 exclude a spanning part.
- **Counting convention.** Hole positions determine the forced horizontal and vertical pairings. A coarse square lifts uniquely. The phase and intercept factors are counted because coordinates are fixed. The row-word proof of Lemma 4 derives the classical packing description directly; it is not a claim that the packing lemma itself is new.

## Independent finite checks

1. [torus27.csv](torus27.csv) has 729 entries, 171 labels, nine classes of size 9 and 162 of size 4. The histogram of same-label degrees 2, 3, 4 is 684, 36, 9. The release script checks every bit assignment on each site's local set of labels. This tests local stability without enumerating all $2^{171}$ global messages.
2. [audit.py](audit.py) compares the pointwise label rule with rectangle placement and the CSV, rejects a corrupted example, and checks all ordered dimensions 3–81 plus the local odd pairs 5–81. It tests admissible planar subsets in a 5 × 6 box and uses exact cover for six small torus sizes. None of these searches is the proof of the general bound.
3. [checks/packing.py](checks/packing.py) tests all 40,320 normalized hole permutations on the **fine** 27 × 27 array after the two phases are fixed. Only four survive. It also counts cyclic walks in a graph of compatible row-boundary states without assuming a slope pattern.

| Coarse side | Boundary states | Cyclic packings | Fine partitions, including phases |
| ---: | ---: | ---: | ---: |
| 9 | 27 | 36 | 324 |
| 13 | 156 | 52 | 468 |
| 17 | 935 | 102 | 918 |
| 21 | 5,733 | 84 | 756 |
| 25 | 35,700 | 200 | 1,800 |

4. [webcheck.cjs](webcheck.cjs) tests the local HTML's geometric code, compares the initial grid to the CSV and checks all 4,266 listed partitions at these five jump points. For 27 × 27, the independent fine-grid enumeration and the interactive catalogue have the same canonical SHA-256 digest:

```text
84e1c576a3c40f384cea20c7f5049bbddf8e849f011286ee855981792e229132
```

The digest uses row-major order, renames labels by first encounter starting at zero, hashes each array encoded as unsigned little-endian 16-bit values, and then hashes the sorted lowercase hexadecimal hashes joined by LF with no final LF. This is an implementation cross-check, not a proof that no other partitions exist.

## Rebuilding the manuscripts

From the repository root, with Tectonic and Typst:

```sh
tectonic --untrusted paper/odd-tori.tex
typst compile --root . paper/odd-tori-zh.typ
```

The English manuscript has a self-contained bibliography. The Chinese manuscript reads the root CSV and uses Microsoft YaHei, Arial and Libertinus Serif. Typesetting was checked with Tectonic 0.17.0 and Typst 0.15.1. A different font collection or compiler can change line breaks or PDF metadata. The distributed PDFs are the reference copies.

The first version of the problem statement and the later version of the source preprint are cited separately. For the connection to the older thesis the manuscript follows Lu's historical account, not an unverified attribution of priority.
