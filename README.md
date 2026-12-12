# Exact majority C-colourings of odd toroidal grids

**Research preprint · v1.0.0 · 12 December 2026** · [Download PDFs / 下载论文](https://github.com/ZoicYC/odd-tori-majority/releases/tag/v1.0.0)

[English paper (PDF)](paper/odd-tori.pdf) · [中文论文及逐格图 (PDF)](paper/odd-tori-zh.pdf) · [Lean proof](OddTori.lean) · [Statement check](Specification.lean) · [Reproduction notes](VERIFICATION.md)

On a rectangular grid with opposite edges identified, partition all cells into nonempty groups. Every cell must have **at least two of its four orthogonal neighbours in its own group**. How many groups are possible? The paper gives an exact answer for all pairs of odd side lengths at least five.

## Result

Let $5 \le m \le n$ be odd. Put $B=(m-1)(n-1)/4$ and $q=\lfloor(m-3)/12\rfloor$.

$$
M(m,n)=B+\max(1,q), \qquad M_{\mathrm{loc}}(m,n)=B+q.
$$

The second maximum requires **every part** to miss at least one row and at least one column. Missing lines need not be common to all parts.

| Grid | Cross construction | Maximum | Gain |
|:----:|-------------------:|--------:|-----:|
| 25 × 25 | 145 | 145 | 0 |
| **27 × 27** | **170** | **171** | **1** |
| 27 × 35 | 222 | 223 | 1 |
| 39 × 39 | 362 | 364 | 2 |
| 99 × 99 | 2402 | 2409 | 7 |

At 27 × 27, nine 3 × 3 squares and 162 squares of size 2 × 2 cover the torus. The [certificate](torus27.csv) assigns a label to every vertex. The upper bound holds for **arbitrary** parts, not just rectangular tiles.

For the square jump sizes $N=3(4q+1)$ with $q\ge2$, Theorem 2 counts $18(4q+1)\tau(q)$ optimal partitions. Here $\tau$ counts positive divisors. Grid coordinates stay fixed; only colour names are disregarded. There are **324** such partitions at 27 × 27.

Under binary majority updates with ties preserving the old bit, the exact same maximum counts the independently writable, stable bits in a **group-repetition code**. It is not a count of all fixed points.

## What is proved and checked?

| Statement | Evidence |
|---|---|
| Both maxima in Theorem 1, the first breakpoint and Proposition 1 | Mathematical proof and [Lean 4](OddTori.lean), standard library only |
| Explicit modular-array interpretation of the main result | [Specification.lean](Specification.lean): a proved translation, not a second extremal argument |
| 171-colour witness and sharp upper bound | Kernel-checked witness, general bound, [CSV](torus27.csv) and direct computation |
| Rigidity and counting in Theorem 2 | Self-contained mathematical proof, **not formalized in Lean**. [Independent finite checks](checks/packing.py) test the fine and coarse descriptions. |

## Reproduce

Install Python 3.10+ and the [pinned Lean toolchain](lean-toolchain) (Lean 4.36.0). No Mathlib or third-party Python packages are required for the mathematical checks.

```sh
python torus.py --check torus27.csv
python verify.py
```

Check the files against [SHA256SUMS](SHA256SUMS) with `sha256sum -c SHA256SUMS` (GNU coreutils). For the full release suite, including Lean kernel replay from an empty environment and the JavaScript catalogue, use the matching `leanchecker` and Node.js 18+:

```sh
python verify.py --release
```

To generate another witness, use a fresh filename:

```sh
python torus.py 27 35 --out example.csv
python torus.py 11 13 --local
```

Download [torus.html](torus.html) and open the saved file in a browser. No server is needed. Select odd lengths from 5 to 81, inspect neighbours across the seam, compare the two constructions or flip a whole group's bit. The source manuscripts are [LaTeX](paper/odd-tori.tex) and [Typst](paper/odd-tori-zh.typ).

## Context and disclosure

The comparison is with the **torus clause** of [Conjecture 4, version 1, p. 23](https://arxiv.org/pdf/2608.27669v1#page=23). That conjecture was removed from [version 2](https://arxiv.org/pdf/2608.27669v2#page=20). [Lu, §§6–7](https://arxiv.org/pdf/2609.31674v1#page=10) obtained several exact cases and described the remaining odd-by-odd problem. The cylinder counterexample was already known. The coarse packing classification is classical; see [Bohman, Holzman and Natarajan, Lemma 9](https://doi.org/10.37236/2598).

OpenAI Codex generated and checked the mathematical arguments, manuscripts and verification code. **ZoicYC** is the repository maintainer. This is an AI-assisted preprint, not a peer-reviewed publication. Verification of a formal statement is not verification of priority. Please report any error or earlier equivalent result through the repository's issue tracker. See [CITATION.cff](CITATION.cff) for versioned citation metadata.

## 中文说明

这是关于双奇数环面网格多数 C 着色数的预印本。把方格纸的上下、左右分别接起来，每格至少要有两个同组邻居。**27 × 27 最多分成 171 组**，而十字构造只能分成 170 组。短边从 27 开始，每增加 12，最优值与十字构造的差额再增加 1。

[中文稿](paper/odd-tori-zh.pdf)第 2–4 页证明上下界，第 5–6 页证明最优划分计数，附录 A 列出全部 729 个格子的组号。下载 [离线实验页](torus.html) 后可切换 324 种最优划分，并检查平票不变的多数更新。**主定理和稳定存位命题已用 Lean 核验；计数定理有数学证明和有限交叉检查，没有做 Lean 形式化。** 文稿、数学推导与代码由 OpenAI Codex 生成和复核，未经同行评审，不主张已经确认首创性。
