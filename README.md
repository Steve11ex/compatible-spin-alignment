# Compatible-Marginal Spin Alignment (Working Note & Lean 4 Artifacts)

Research manuscript, Lean 4 formal verification suite, and supporting Python verification scripts for:

> **Compatible-marginal spin alignment on three qubits and the uniform pair layer on four qubits**

- **Manuscript PDF:** [`paper/main.pdf`](paper/main.pdf)
- **LaTeX Source:** [`paper/main.tex`](paper/main.tex)
- **Lean 4 Audit Entry:** [`lean/Verify.lean`](lean/Verify.lean)
- **Recorded Audit Log:** [`paper/lean-audit.txt`](paper/lean-audit.txt)

---

## Status & Transparency Notice

This repository contains an **unrefereed working note** and its accompanying **Lean 4 partial formalization**, developed with substantial AI assistance (proof drafting, Lean 4 formalization, and verification scripts).

To keep the claims strictly transparent and reproducible:

1. **Do not confuse the paper proofs with full end-to-end Lean formalization.** The two master theorems (`Theorem 1` for arbitrary 8 subset weights on 3 qubits and `Theorem 2` for the uniform pair layer on 4 qubits) have written proofs in [`paper/main.pdf`](paper/main.pdf), **not** yet end-to-end Lean proofs.
2. **Exact Lean coverage is enforced automatically by [`lean/Verify.lean`](lean/Verify.lean).** It prints the formal `Prop` statements `Manuscript.AllThree` and `Manuscript.UniformFour` without claiming proofs for them, and audits **33 proved `theorem` declarations** with zero `sorry` and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Verification Scope Summary

### 1. Proved End-to-End in Lean 4 (among the 33 audited theorems)

- **All-order permutation-invariant 3-qubit alignment:** `ThreeQubitMajorization.paper_symmetric` / `Manuscript.allThree_bySize`
- **Weighted heterogeneous-$Q$ 3-qubit pair alignment:** `ThreeQubitMajorization.paper_two_body` / `Manuscript.allThree_pairLayer`
- **Three identical qubit replacement channels:** `ThreeQubitMajorization.paper_replacement`
- **Appendix B (exact simplex, parity-block determinant/PSD, cross-term bound for arbitrary rank-one $P$):**
  `simplex_key_lemma`, `det_M_even`, `M_even_posSemidef`, `witnessZ_dominates_B1_rot`, `Appendices.cross_bound`
- **Appendix C (multipartite partial-trace inequalities, overlapping marginals, reference-assisted two depolarizing channels):**
  `lin_audenaert_multipartite`, `ref_assisted_qubit_op_ineq`, `ref_assisted_three_qubit_top_kink`, `Appendices.overlapping_marginals`, `Appendices.rankOne_basis`, `Appendices.reference_two`

### 2. Formalized Statements & Key Ingredients for Theorems 1 & 2

- **Theorem 1 (`Manuscript.AllThree`, `def ... : Prop`):** verified aligned target diagonal (`Manuscript.output3_aligned_diagonal`), exhaustive 4-downset classification (`Manuscript.four_downsets`), fourth-prefix advantage split (`Manuscript.fourth_advantage_split`), and weight-reduction lemmas (`WeightReduction.match_weights`, `matched_order`, `single_excess_unique`, `fourth_prefix_split`).
- **Theorem 2 (`Manuscript.UniformFour`, `def ... : Prop`):** verified spin-flip identity (`Manuscript.spin_four_identity`), three-body PSD remainder (`Manuscript.tripleSum_sub_input_psd`), pair-layer lower bound (`Manuscript.pairSum_lower`), target spectrum and multiplicities `1, 4, 6, 5` (`Manuscript.pairSum_aligned_diagonal`, `Manuscript.pairLevel_multiplicities`), clipped bias tail inequalities (`FourQubitPairs.four_bias_tail`, `four_bias_tail_sharp`), matching positive-part bound (`Manuscript.matching_positive_tail`), and 16-prefix flat certificate (`Manuscript.flat_prefix_certificate`).

### 3. Written in the Paper Only (Open for Future Lean Formalization)

- End-to-end assembly of `Manuscript.AllThree` (asymmetric 8-weight Theorem 1, incl. Lean formalization of Alhejji's two-summand tensor-product majorization theorem).
- End-to-end assembly of `Manuscript.UniformFour` (4-qubit uniform pair layer Theorem 2).
- Heterogeneous retention rates in Corollary 6 and the symmetric 4-qubit triple-layer reduction in Section 5 (Propositions 8 and 9).

See [`lean/README.md`](lean/README.md) and [`paper/lean-audit.txt`](paper/lean-audit.txt) for the full theorem-by-theorem mapping.

---

## Reproducing the Lean 4 Verification

Requires [`elan`](https://github.com/leanprover/elan) (which installs the pinned toolchain `leanprover/lean4:v4.37.0-rc1` automatically from [`lean/lean-toolchain`](lean/lean-toolchain)).

```sh
cd lean
lean --version
lake exe cache get
lake build
lake env lean Verify.lean
```

- Keep [`lean/lake-manifest.json`](lean/lake-manifest.json) unchanged to pin `mathlib4` at `348837d3aa976624060d7c35c183fff587c5a24a`.
- `lake build` compiles the entire `ThreeQubitMajorization` library (`exit 0`).
- `lake env lean Verify.lean` verifies all 33 audited theorems and checks axiom purity (`exit 0`).

---

## Supporting Python Scripts

Located in [`scripts/`](scripts/) (requires Python 3 and `numpy`):

- [`scripts/alignment_weight_cones.py`](scripts/alignment_weight_cones.py) — exact integer check of the shared Ky Fan maximizing coordinate sets on 3 qubits (`87480` prefix checks).
- [`scripts/verify_four_qubit_pairs.py`](scripts/verify_four_qubit_pairs.py) — exact matrix-unit check of the 4-qubit spin-flip and local Pauli identities (`256` + `1024` checks) plus numerical spectrum sanity checks.
- [`scripts/search_compatible_alignment.py`](scripts/search_compatible_alignment.py) — randomized numerical search script for finite cases of Song–Chen Conjecture 2.

```sh
python scripts/alignment_weight_cones.py
python scripts/verify_four_qubit_pairs.py
python scripts/search_compatible_alignment.py --n 3 --d 2 --count 3 --iterations 2
```

---

## Repository Layout

```text
.
├── paper/
│   ├── main.pdf              # Compiled manuscript PDF
│   ├── main.tex              # LaTeX source
│   └── lean-audit.txt        # Recorded output of `lake build` and `lake env lean Verify.lean`
├── lean/
│   ├── lean-toolchain        # Pinned Lean version (v4.37.0-rc1)
│   ├── lakefile.toml         # Lake project configuration
│   ├── lake-manifest.json    # Pinned mathlib4 & transitive dependencies
│   ├── ThreeQubitMajorization.lean
│   ├── Verify.lean           # Axiom & theorem audit script (33 theorems)
│   ├── README.md             # Detailed Lean–paper correspondence (in Chinese)
│   └── ThreeQubitMajorization/
│       └── *.lean            # 15 verified Lean 4 source modules
├── scripts/
│   ├── alignment_weight_cones.py
│   ├── verify_four_qubit_pairs.py
│   └── search_compatible_alignment.py
├── .gitignore
├── LICENSE
└── README.md
```

---

## 简要中文说明

本仓库存放论文手稿《三比特相容边缘自旋对齐与四比特均匀两体层》（*Compatible-marginal spin alignment on three qubits and the uniform pair layer on four qubits*）、配套的 Lean 4 形式化验证工程以及 Python 辅助核验脚本。本项目为作者借助 AI 工具完成证明整理与形式化实验的研究笔记：

- 论文完整手稿位于 [`paper/main.pdf`](paper/main.pdf)；
- Lean 4 当前已端到端形式化并严格通过公理审计（0 `sorry`、仅依赖三条标准公理）的部分包括：对称三比特全阶情形、三两体独立权重情形、等概率替换信道情形、附录 B/C 全部核心定理，以及定理 1、2 的主要结构引理与谱估计（详见 [`lean/README.md`](lean/README.md) 与 [`paper/lean-audit.txt`](paper/lean-audit.txt)）；
- 定理 1（一般 8 权重）与定理 2（四比特均匀两体层）目前在论文中给出了数学证明，尚待完成端到端的 Lean 拼接。

---

## License

- Lean 4 code and Python scripts: [MIT License](LICENSE).
- Manuscript PDF and LaTeX source in `paper/`: CC BY 4.0 (unless otherwise noted).
