# 论文与 Lean 工程对照

本工程对应论文 *Compatible-marginal spin alignment on three qubits and the uniform pair layer on four qubits*（见 `../paper/main.pdf`）。编译器版本为 `leanprover/lean4:v4.37.0-rc1`，mathlib 提交为 `348837d3aa976624060d7c35c183fff587c5a24a`。其余依赖的 Git 提交都在 `lake-manifest.json` 中。

**覆盖范围。论文定理 1、2 与命题 8、9 在正文中有数学证明，推论 6 在正文中有证明。本 Lean 版本尚无定理 1（一般八权重）、定理 2（四比特两体等权）及命题 8、9 的端到端 Lean 证明。** 工程给出定理 1、2 的精确矩阵命题、`paper_replacement` 等权替换信道推论、对称三比特全阶情形与三两体情形的完整 Lean 证明、部分迹/参考系统附录定理（附录 B 与 C），以及用于闭合定理 1、2 的主要结构与谱估计引理。

## 独立复现

在安装 Git 与 Lean 工具链管理器 `elan` 的机器上，于本目录（包含 `lakefile.toml`）执行：

```sh
lean --version
lake exe cache get
lake build
lake env lean Verify.lean
```

- 第一行应显示 `Lean (version 4.37.0-rc1, ...)`。
- 第二行下载 `mathlib` 编译缓存以缩短构建时间；若希望从源码编译依赖可直接执行 `lake build`。
- 请保留 `lake-manifest.json`（运行 `lake update` 会改变依赖版本）。

`Verify.lean` 首先 `#print` 两个主命题的定义（仅核对语句类型，不代表已证），再对以下 33 条已证明的定理逐条运行 `#audit_theorem`：要求其声明类型为 Lean `theorem`，且传递公理依赖仅限于 `{propext, Classical.choice, Quot.sound}`（禁止 `sorryAx`、自定义公理或额外原生计算公理）。完整审计输出见 `../paper/lean-audit.txt`。

## 声明与正文对照

下表中的 `Manuscript`、`WeightReduction`、`FourQubitPairs`、`Appendices` 均以 `ThreeQubitMajorization.` 为命名空间前缀。

### 主文部分（§1–§4）

| 正文位置 | Lean 声明 | 说明 |
|---|---|---|
| 主序等价性 | `spectrumMajorized_iff` | 工程内 `SpectrumMajorized` 与 Ky Fan 前缀和定义的等价性（已证） |
| 定理 1（命题定义） | `Manuscript.AllThree`、`Manuscript.output3` | 完整量词和八个独立权重的实际输出；`AllThree` 为 `def ... : Prop`（未端到端形式化） |
| 定理 1 对齐侧 | `Manuscript.output3_aligned_diagonal` | 在共同固定态特征基中验证八个物理对角元，对任意实数权重成立（已证） |
| 定理 1 已证子情形 | `Manuscript.allThree_bySize`、`Manuscript.allThree_pairLayer`、`paper_symmetric` | 同层等权全部情形与三两体独立权重情形的完整主序证明（已证） |
| 推论 6（等概率情形） | `paper_replacement` | 三个相同量子比特替换信道输出主序（已证；三位置不等概率见正文推论 6） |
| §3 第四个前缀 | `Manuscript.four_downsets`、`Manuscript.fourth_advantage_split` | 四元素向下封闭集合穷尽分类，以及严格超额分解前后四个候选坐标集的最大值保持（已证） |
| 引理 4 与 §3 | `paper_two_body`、`WeightReduction.match_weights`、`matched_order`、`single_excess_unique`、`fourth_prefix_split` | 两体矩阵不等式与权重分解所需的实数及主序结论（已证） |
| 定理 2（命题定义） | `Manuscript.UniformFour`、`Manuscript.pairSum`、`Manuscript.lift4` | 四比特均匀两体主序命题，双方含因子 `1/6`；`UniformFour` 为 `def ... : Prop`（未端到端形式化） |
| 定理 2 目标谱 | `Manuscript.pairSum_aligned_diagonal`、`Manuscript.pairLevel_multiplicities` | 固定态特征基中全部目标对角元及 4 种激发数重数 `1, 4, 6, 5`（已证） |
| 引理 7 算子下界 | `Manuscript.spin_four_identity`、`Manuscript.tripleSum_sub_input_psd`、`Manuscript.pairSum_lower` | 四比特自旋翻转恒等式、三体余项正半定及两体和算子下界（已证） |
| 引理 7 谱估计 | `Manuscript.matching_positive_tail`、`FourQubitPairs.four_bias_tail`、`four_bias_tail_sharp`、`Manuscript.flat_prefix_certificate` | 互补配对正部迹界、区间截断不等式及其等号、由两阈值推导出 16 个前缀证书（已证） |

### 附录部分（Appendix B & C，`Appendices.lean` 等）

| 附录位置 | Lean 声明 | 说明 |
|---|---|---|
| 附录 B.1 | `simplex_key_lemma` | 三比特概率单纯形不等式 |
| 附录 B.2 | `det_M_even`、`M_even_posSemidef` | 宇称块矩阵行列式分解与闭立方体正半定性 |
| 附录 B.3 | `witnessZ_dominates_B1_rot`、`Appendices.cross_bound` | 旋转后算子控制、任意共同秩一投影下的正部迹界与谱主序 |
| 附录 C.1 | `lin_audenaert_multipartite`、`ref_assisted_qubit_op_ineq`、`ref_assisted_three_qubit_top_kink` | 多体部分迹不等式、带参考系统两量子比特算子不等式及三量子比特例 |
| 附录 C.2 | `Appendices.overlapping_marginals` | 任意有限维下两重叠边缘态之和的正部迹界 |
| 附录 C.3 | `Appendices.rankOne_basis`、`Appendices.reference_two` | 秩一密度矩阵谱分解与带无噪参考系统的双去极化信道主序定理 |

## 尚待形式化的衔接

- **定理 1（`Manuscript.AllThree`）**：需在 Lean 中形式化引理 3、5 所用的双张量积主序（Alhejji 2026 Theorem 1.3）及其逐前缀权重分解到 Ky Fan 谱变分界的完整拼接。
- **定理 2（`Manuscript.UniformFour`）**：需在 Lean 中完成一般 $Q$ 展开与共同最大前缀求和、将各互补配对嵌回四比特空间，并将有序本征值单调性及单体偏差截断界连接到实际输入状态。
- **推论 6（不等保持概率）与第 5 节（命题 8、9）**：`paper_replacement` 证明了三个相同概率的替换信道，一般不等概率及四比特三体余项约化见论文正文。
