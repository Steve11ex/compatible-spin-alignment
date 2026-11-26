import ThreeQubitMajorization.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# General-`Q` One-Body Alignment via Exact `4 × 4` Determinant Factorization

This module formalizes Section 4 of the paper:
* **Lemma 4.1 (`det_M_even`, `M_even_posSemidef`)**: the exact determinant factorization
  `det M_even(c₁, c₂, c₃) = (1 - c₁²)(1 - c₂²)(1 - c₃²)(5 + 3 p₂ + q₂ - r₂)`
  and positive semidefiniteness of `M_even(c₁, c₂, c₃)` on `[-1, 1]³`, proved via an exact
  polynomial Sylvester/`LDLᵀ` decomposition of all four leading principal minors.
* **Proposition 4.2 (`B1_posTrace_le_four`)**: local symmetric rotation,
  closed-form PSD witness `Z = ½ (I + c₁ Z₁) ⊗ (I + c₂ Z₂) ⊗ (I + c₃ Z₃)`, parity block
  decomposition `2(Z - B⁽¹⁾ + 2 I₈) ≅ M_even(c) ⊕ M_even(-c) ⪰ 0`, proving
  `Tr((B⁽¹⁾(σ₁, σ₂, σ₃) - 2 I₈)_+) ≤ 4` for arbitrary (even incompatible)
  single-qubit states `σ₁, σ₂, σ₃ ∈ D(ℂ²)`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix Finset Filter Topology

namespace ThreeQubitMajorization

section ExactDeterminantAndPSD

/-- The `4 × 4` even-parity block `M_even(c₁, c₂, c₃)` of Equation (17). -/
noncomputable def M_even_real (c1 c2 c3 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s1 := Real.sqrt (1 - c1 ^ 2)
  let s2 := Real.sqrt (1 - c2 ^ 2)
  let s3 := Real.sqrt (1 - c3 ^ 2)
  let e3 := c1 * c2 * c3
  !![2 - c1 - c2 - c3 + e3, s2 * s3, s1 * s3, s1 * s2;
     s2 * s3, 2 - c1 + c2 + c3 + e3, s1 * s2, s1 * s3;
     s1 * s3, s1 * s2, 2 + c1 - c2 + c3 + e3, s2 * s3;
     s1 * s2, s1 * s3, s2 * s3, 2 + c1 + c2 - c3 + e3]

/-- General `4 × 4` symmetric Klein-four determinant identity. -/
private lemma det_klein4 (d0 d1 d2 d3 a b c : ℝ) :
    Matrix.det !![d0, a, b, c; a, d1, c, b; b, c, d2, a; c, b, a, d3] =
      d0 * d1 * d2 * d3
      - (d0 * d1 + d2 * d3) * a ^ 2
      - (d0 * d2 + d1 * d3) * b ^ 2
      - (d0 * d3 + d1 * d2) * c ^ 2
      + 2 * (d0 + d1 + d2 + d3) * (a * b * c)
      + (a ^ 2 + b ^ 2 + c ^ 2) ^ 2
      - 4 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) := by
  simp [Matrix.det_succ_row_zero, Matrix.det_fin_three, Matrix.det_fin_two, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove]
  ring

/-- Quadratic form expansion of a general Klein-four symmetric `4 × 4` real matrix. -/
private lemma quadForm_klein4 (d0 d1 d2 d3 a b c : ℝ) (x : Fin 4 → ℝ) :
    x ⬝ᵥ (!![d0, a, b, c; a, d1, c, b; b, c, d2, a; c, b, a, d3] *ᵥ x) =
      d0 * x 0 ^ 2 + d1 * x 1 ^ 2 + d2 * x 2 ^ 2 + d3 * x 3 ^ 2 +
      2 * a * (x 0 * x 1 + x 2 * x 3) + 2 * b * (x 0 * x 2 + x 1 * x 3) +
      2 * c * (x 0 * x 3 + x 1 * x 2) := by
  simp [dotProduct, mulVec, Fin.sum_univ_four]
  ring

/-- **Lemma 4.1(a) (Exact `4 × 4` Determinant Factorization)**:
for all `(c₁, c₂, c₃) ∈ [-1, 1]³`,
`det M_even(c₁, c₂, c₃) = (1 - c₁²)(1 - c₂²)(1 - c₃²)(5 + 3 p₂ + q₂ - r₂)`. -/
theorem det_M_even {c1 c2 c3 : ℝ}
    (hc1 : c1 ^ 2 ≤ 1) (hc2 : c2 ^ 2 ≤ 1) (hc3 : c3 ^ 2 ≤ 1) :
    let p2 := c1 ^ 2 + c2 ^ 2 + c3 ^ 2
    let q2 := c1 ^ 2 * c2 ^ 2 + c1 ^ 2 * c3 ^ 2 + c2 ^ 2 * c3 ^ 2
    let r2 := c1 ^ 2 * c2 ^ 2 * c3 ^ 2
    (M_even_real c1 c2 c3).det =
      (1 - c1 ^ 2) * (1 - c2 ^ 2) * (1 - c3 ^ 2) * (5 + 3 * p2 + q2 - r2) := by
  intro p2 q2 r2
  unfold M_even_real
  dsimp only
  rw [det_klein4]
  have hs1 : Real.sqrt (1 - c1 ^ 2) ^ 2 = 1 - c1 ^ 2 := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt (1 - c2 ^ 2) ^ 2 = 1 - c2 ^ 2 := Real.sq_sqrt (by linarith)
  have hs3 : Real.sqrt (1 - c3 ^ 2) ^ 2 = 1 - c3 ^ 2 := Real.sq_sqrt (by linarith)
  have ha2 : (Real.sqrt (1 - c2 ^ 2) * Real.sqrt (1 - c3 ^ 2)) ^ 2 =
      (1 - c2 ^ 2) * (1 - c3 ^ 2) := by rw [mul_pow, hs2, hs3]
  have hb2 : (Real.sqrt (1 - c1 ^ 2) * Real.sqrt (1 - c3 ^ 2)) ^ 2 =
      (1 - c1 ^ 2) * (1 - c3 ^ 2) := by rw [mul_pow, hs1, hs3]
  have hc2' : (Real.sqrt (1 - c1 ^ 2) * Real.sqrt (1 - c2 ^ 2)) ^ 2 =
      (1 - c1 ^ 2) * (1 - c2 ^ 2) := by rw [mul_pow, hs1, hs2]
  have habc : (Real.sqrt (1 - c2 ^ 2) * Real.sqrt (1 - c3 ^ 2)) *
      (Real.sqrt (1 - c1 ^ 2) * Real.sqrt (1 - c3 ^ 2)) *
      (Real.sqrt (1 - c1 ^ 2) * Real.sqrt (1 - c2 ^ 2)) =
      (1 - c1 ^ 2) * (1 - c2 ^ 2) * (1 - c3 ^ 2) := by
    calc _ = Real.sqrt (1 - c1 ^ 2) ^ 2 * Real.sqrt (1 - c2 ^ 2) ^ 2 *
             Real.sqrt (1 - c3 ^ 2) ^ 2 := by ring
      _ = (1 - c1 ^ 2) * (1 - c2 ^ 2) * (1 - c3 ^ 2) := by rw [hs1, hs2, hs3]
  rw [ha2, hb2, hc2', habc]
  dsimp [p2, q2, r2]
  ring

/-- Step-by-step denominator-free Sylvester / `LDLᵀ` quadratic-form positivity. -/
private lemma quadForm_ldl_nonneg {d0 d1 d2 d3 a b c x0 x1 x2 x3 : ℝ}
    (hd0 : 0 < d0)
    (hs11 : 0 < d0 * d1 - a ^ 2)
    (ht22 : 0 < (d0 * d1 - a ^ 2) * (d0 * d2 - b ^ 2) - (d0 * c - a * b) ^ 2)
    (htdet : 0 < ((d0 * d1 - a ^ 2) * (d0 * d2 - b ^ 2) - (d0 * c - a * b) ^ 2) *
                 ((d0 * d1 - a ^ 2) * (d0 * d3 - c ^ 2) - (d0 * b - a * c) ^ 2) -
                 ((d0 * d1 - a ^ 2) * (d0 * a - b * c) - (d0 * c - a * b) * (d0 * b - a * c)) ^ 2) :
    0 ≤ d0 * x0 ^ 2 + d1 * x1 ^ 2 + d2 * x2 ^ 2 + d3 * x3 ^ 2 +
        2 * a * (x0 * x1 + x2 * x3) + 2 * b * (x0 * x2 + x1 * x3) + 2 * c * (x0 * x3 + x1 * x2) := by
  set s11 := d0 * d1 - a ^ 2
  set s12 := d0 * c - a * b
  set s13 := d0 * b - a * c
  set s22 := d0 * d2 - b ^ 2
  set s23 := d0 * a - b * c
  set s33 := d0 * d3 - c ^ 2
  set t22 := s11 * s22 - s12 ^ 2
  set t23 := s11 * s23 - s12 * s13
  set t33 := s11 * s33 - s13 ^ 2
  have h1 : d0 * (d0 * x0 ^ 2 + d1 * x1 ^ 2 + d2 * x2 ^ 2 + d3 * x3 ^ 2 +
      2 * a * (x0 * x1 + x2 * x3) + 2 * b * (x0 * x2 + x1 * x3) + 2 * c * (x0 * x3 + x1 * x2)) =
      (d0 * x0 + a * x1 + b * x2 + c * x3) ^ 2 +
      (s11 * x1 ^ 2 + s22 * x2 ^ 2 + s33 * x3 ^ 2 +
       2 * s12 * x1 * x2 + 2 * s13 * x1 * x3 + 2 * s23 * x2 * x3) := by
    simp only [s11, s12, s13, s22, s23, s33]; ring
  have h2 : s11 * (s11 * x1 ^ 2 + s22 * x2 ^ 2 + s33 * x3 ^ 2 +
      2 * s12 * x1 * x2 + 2 * s13 * x1 * x3 + 2 * s23 * x2 * x3) =
      (s11 * x1 + s12 * x2 + s13 * x3) ^ 2 +
      (t22 * x2 ^ 2 + 2 * t23 * x2 * x3 + t33 * x3 ^ 2) := by
    simp only [t22, t23, t33]; ring
  have h3 : t22 * (t22 * x2 ^ 2 + 2 * t23 * x2 * x3 + t33 * x3 ^ 2) =
      (t22 * x2 + t23 * x3) ^ 2 + (t22 * t33 - t23 ^ 2) * x3 ^ 2 := by ring
  have hq3 : 0 ≤ t22 * x2 ^ 2 + 2 * t23 * x2 * x3 + t33 * x3 ^ 2 := by
    have := sq_nonneg (t22 * x2 + t23 * x3)
    have := sq_nonneg x3
    nlinarith
  have hq2 : 0 ≤ s11 * x1 ^ 2 + s22 * x2 ^ 2 + s33 * x3 ^ 2 +
      2 * s12 * x1 * x2 + 2 * s13 * x1 * x3 + 2 * s23 * x2 * x3 := by
    have := sq_nonneg (s11 * x1 + s12 * x2 + s13 * x3)
    nlinarith
  have := sq_nonneg (d0 * x0 + a * x1 + b * x2 + c * x3)
  nlinarith

/-- Sylvester 4th minor identity: `t22 * t33 - t23² = d0² * s11 * Δ₄`. -/
private lemma sylvester_4x4_id (d0 d1 d2 d3 a b c : ℝ) :
    let s11 := d0 * d1 - a ^ 2
    let s12 := d0 * c - a * b
    let s13 := d0 * b - a * c
    let s22 := d0 * d2 - b ^ 2
    let s23 := d0 * a - b * c
    let s33 := d0 * d3 - c ^ 2
    let t22 := s11 * s22 - s12 ^ 2
    let t23 := s11 * s23 - s12 * s13
    let t33 := s11 * s33 - s13 ^ 2
    let D4 := d0 * d1 * d2 * d3 - (d0 * d1 + d2 * d3) * a ^ 2 - (d0 * d2 + d1 * d3) * b ^ 2 -
      (d0 * d3 + d1 * d2) * c ^ 2 + 2 * (d0 + d1 + d2 + d3) * (a * b * c) +
      (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 4 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2)
    t22 * t33 - t23 ^ 2 = d0 ^ 2 * s11 * D4 := by
  dsimp only
  set s11 := d0 * d1 - a ^ 2
  set s12 := d0 * c - a * b
  set s13 := d0 * b - a * c
  set s22 := d0 * d2 - b ^ 2
  set s23 := d0 * a - b * c
  set s33 := d0 * d3 - c ^ 2
  have hfac : (s11 * s22 - s12 ^ 2) * (s11 * s33 - s13 ^ 2) - (s11 * s23 - s12 * s13) ^ 2 =
      s11 * (s11 * s22 * s33 - s11 * s23 ^ 2 - s22 * s13 ^ 2 - s33 * s12 ^ 2 + 2 * s12 * s13 * s23) := by
    ring
  rw [hfac]
  have hinner : s11 * s22 * s33 - s11 * s23 ^ 2 - s22 * s13 ^ 2 - s33 * s12 ^ 2 + 2 * s12 * s13 * s23 =
      d0 ^ 2 * (d0 * d1 * d2 * d3 - (d0 * d1 + d2 * d3) * a ^ 2 - (d0 * d2 + d1 * d3) * b ^ 2 -
        (d0 * d3 + d1 * d2) * c ^ 2 + 2 * (d0 + d1 + d2 + d3) * (a * b * c) +
        (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 4 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2)) := by
    simp only [s11, s12, s13, s22, s23, s33]; ring
  rw [hinner]; ring

/-- Quadratic form of `M_even_real c1 c2 c3` is nonnegative on the open cube `(-1, 1)³`. -/
lemma M_even_quadForm_nonneg_open {c1 c2 c3 : ℝ}
    (h1l : -1 < c1) (h1u : c1 < 1) (h2l : -1 < c2) (h2u : c2 < 1)
    (h3l : -1 < c3) (h3u : c3 < 1) (x : Fin 4 → ℝ) :
    0 ≤ x ⬝ᵥ (M_even_real c1 c2 c3 *ᵥ x) := by
  have hm1 : 0 < 1 - c1 := by linarith
  have hp1 : 0 < 1 + c1 := by linarith
  have hm2 : 0 < 1 - c2 := by linarith
  have hp2 : 0 < 1 + c2 := by linarith
  have hm3 : 0 < 1 - c3 := by linarith
  have hp3 : 0 < 1 + c3 := by linarith
  have hc1 : 0 < 1 - c1 ^ 2 := by nlinarith
  have hc2 : 0 < 1 - c2 ^ 2 := by nlinarith
  have hc3 : 0 < 1 - c3 ^ 2 := by nlinarith
  let s1 := Real.sqrt (1 - c1 ^ 2)
  let s2 := Real.sqrt (1 - c2 ^ 2)
  let s3 := Real.sqrt (1 - c3 ^ 2)
  let e3 := c1 * c2 * c3
  let d0 := 2 - c1 - c2 - c3 + e3
  let d1 := 2 - c1 + c2 + c3 + e3
  let d2 := 2 + c1 - c2 + c3 + e3
  let d3 := 2 + c1 + c2 - c3 + e3
  let a := s2 * s3
  let b := s1 * s3
  let c := s1 * s2
  have hs1 : s1 ^ 2 = 1 - c1 ^ 2 := Real.sq_sqrt hc1.le
  have hs2 : s2 ^ 2 = 1 - c2 ^ 2 := Real.sq_sqrt hc2.le
  have hs3 : s3 ^ 2 = 1 - c3 ^ 2 := Real.sq_sqrt hc3.le
  have ha2 : a ^ 2 = (1 - c2 ^ 2) * (1 - c3 ^ 2) := by dsimp [a]; rw [mul_pow, hs2, hs3]
  have hb2 : b ^ 2 = (1 - c1 ^ 2) * (1 - c3 ^ 2) := by dsimp [b]; rw [mul_pow, hs1, hs3]
  have hc2' : c ^ 2 = (1 - c1 ^ 2) * (1 - c2 ^ 2) := by dsimp [c]; rw [mul_pow, hs1, hs2]
  have habc : a * b * c = (1 - c1 ^ 2) * (1 - c2 ^ 2) * (1 - c3 ^ 2) := by
    calc a * b * c = s1 ^ 2 * s2 ^ 2 * s3 ^ 2 := by dsimp [a, b, c]; ring
      _ = (1 - c1 ^ 2) * (1 - c2 ^ 2) * (1 - c3 ^ 2) := by rw [hs1, hs2, hs3]
  have hD1_pos : 0 < d0 := by
    have : d0 = (1 - c1) * (1 - c2) + (1 - c3) * (1 - c1 * c2) := by dsimp [d0, e3]; ring
    have h12 : 0 < 1 - c1 * c2 := by nlinarith
    rw [this]; positivity
  have hD2_pos : 0 < d0 * d1 - a ^ 2 := by
    have hfac : d0 * d1 - a ^ 2 =
        (1 - c1) * (1 - c2 * c3) * (2 * (1 - c1) + (1 + c1) * (1 + c2 * c3)) := by
      dsimp [d0, d1, e3]; rw [ha2]; ring
    have h23m : 0 < 1 - c2 * c3 := by nlinarith
    have h23p : 0 < 1 + c2 * c3 := by nlinarith
    rw [hfac]; positivity
  let D3 := d0 * d1 * d2 - d0 * c ^ 2 - d1 * b ^ 2 - d2 * a ^ 2 + 2 * (a * b * c)
  have ht22_eq : (d0 * d1 - a ^ 2) * (d0 * d2 - b ^ 2) - (d0 * c - a * b) ^ 2 = d0 * D3 := by
    dsimp [D3]; ring
  have hD3_pos : 0 < D3 := by
    have hfac : D3 = (1 - c1) * (1 - c2) * (1 + c3) *
        ((1 + c1 * c2) * (1 + c1) * (1 + c2) * (1 - c3) ^ 2 +
         (1 - c3) * (c1 - c2) ^ 2 +
         (1 + c3) * (1 + c1 * c2) ^ 2 +
         2 * (1 - (c1 * c2) ^ 2)) := by
      dsimp [D3, d0, d1, d2, e3]; rw [ha2, hb2, hc2', habc]; ring
    have h12p : 0 < 1 + c1 * c2 := by nlinarith
    have h12sq : 0 < 1 - (c1 * c2) ^ 2 := by nlinarith
    rw [hfac]; positivity
  have ht22_pos : 0 < (d0 * d1 - a ^ 2) * (d0 * d2 - b ^ 2) - (d0 * c - a * b) ^ 2 := by
    rw [ht22_eq]; exact mul_pos hD1_pos hD3_pos
  let D4 := (1 - c1 ^ 2) * (1 - c2 ^ 2) * (1 - c3 ^ 2) *
    (5 + 3 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) +
     (c1 ^ 2 * c2 ^ 2 + c1 ^ 2 * c3 ^ 2 + c2 ^ 2 * c3 ^ 2) -
     c1 ^ 2 * c2 ^ 2 * c3 ^ 2)
  have hD4_eq : D4 =
      d0 * d1 * d2 * d3 - (d0 * d1 + d2 * d3) * a ^ 2 - (d0 * d2 + d1 * d3) * b ^ 2 -
      (d0 * d3 + d1 * d2) * c ^ 2 + 2 * (d0 + d1 + d2 + d3) * (a * b * c) +
      (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 4 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) := by
    dsimp [D4, d0, d1, d2, d3, e3]; rw [ha2, hb2, hc2', habc]; ring
  have hD4_pos : 0 < D4 := by
    dsimp [D4]
    have hfac2 : 0 < 5 + 3 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) +
        (c1 ^ 2 * c2 ^ 2 + c1 ^ 2 * c3 ^ 2 + c2 ^ 2 * c3 ^ 2) -
        c1 ^ 2 * c2 ^ 2 * c3 ^ 2 := by
      have hr : c1 ^ 2 * c2 ^ 2 * c3 ^ 2 ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (by linarith) (sq_nonneg c2) (by linarith)) (sq_nonneg c3) (by linarith)
      have h12 : 0 ≤ c1 ^ 2 * c2 ^ 2 := by positivity
      have h13 : 0 ≤ c1 ^ 2 * c3 ^ 2 := by positivity
      have h23 : 0 ≤ c2 ^ 2 * c3 ^ 2 := by positivity
      linarith [sq_nonneg c1, sq_nonneg c2, sq_nonneg c3]
    positivity
  have ht_det_pos :
      0 < ((d0 * d1 - a ^ 2) * (d0 * d2 - b ^ 2) - (d0 * c - a * b) ^ 2) *
          ((d0 * d1 - a ^ 2) * (d0 * d3 - c ^ 2) - (d0 * b - a * c) ^ 2) -
          ((d0 * d1 - a ^ 2) * (d0 * a - b * c) - (d0 * c - a * b) * (d0 * b - a * c)) ^ 2 := by
    have hsyl := sylvester_4x4_id d0 d1 d2 d3 a b c
    dsimp only at hsyl
    rw [hsyl, ← hD4_eq]
    positivity
  change 0 ≤ x ⬝ᵥ (!![d0, a, b, c; a, d1, c, b; b, c, d2, a; c, b, a, d3] *ᵥ x)
  rw [quadForm_klein4]
  exact quadForm_ldl_nonneg hD1_pos hD2_pos ht22_pos ht_det_pos

/-- Continuity closure to the closed cube `[-1, 1]³`: `xᵀ M_even(c₁, c₂, c₃) x ≥ 0`. -/
lemma M_even_quadForm_nonneg {c1 c2 c3 : ℝ}
    (h1l : -1 ≤ c1) (h1u : c1 ≤ 1) (h2l : -1 ≤ c2) (h2u : c2 ≤ 1)
    (h3l : -1 ≤ c3) (h3u : c3 ≤ 1) (x : Fin 4 → ℝ) :
    0 ≤ x ⬝ᵥ (M_even_real c1 c2 c3 *ᵥ x) := by
  let f : ℝ → ℝ := fun r => x ⬝ᵥ (M_even_real (r * c1) (r * c2) (r * c3) *ᵥ x)
  have hcont : Continuous f := by
    have hfun : f = fun r =>
        (2 - r * c1 - r * c2 - r * c3 + (r * c1) * (r * c2) * (r * c3)) * x 0 ^ 2 +
        (2 - r * c1 + r * c2 + r * c3 + (r * c1) * (r * c2) * (r * c3)) * x 1 ^ 2 +
        (2 + r * c1 - r * c2 + r * c3 + (r * c1) * (r * c2) * (r * c3)) * x 2 ^ 2 +
        (2 + r * c1 + r * c2 - r * c3 + (r * c1) * (r * c2) * (r * c3)) * x 3 ^ 2 +
        2 * (Real.sqrt (1 - (r * c2) ^ 2) * Real.sqrt (1 - (r * c3) ^ 2)) * (x 0 * x 1 + x 2 * x 3) +
        2 * (Real.sqrt (1 - (r * c1) ^ 2) * Real.sqrt (1 - (r * c3) ^ 2)) * (x 0 * x 2 + x 1 * x 3) +
        2 * (Real.sqrt (1 - (r * c1) ^ 2) * Real.sqrt (1 - (r * c2) ^ 2)) * (x 0 * x 3 + x 1 * x 2) := by
      funext r
      exact quadForm_klein4 _ _ _ _ _ _ _ x
    rw [hfun]
    fun_prop
  have htend : Tendsto f (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (f 1)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 ≤ f r := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hIoo] with r hr
    exact M_even_quadForm_nonneg_open
      (by nlinarith [hr.1, hr.2]) (by nlinarith [hr.1, hr.2])
      (by nlinarith [hr.1, hr.2]) (by nlinarith [hr.1, hr.2])
      (by nlinarith [hr.1, hr.2]) (by nlinarith [hr.1, hr.2]) x
  have hlim : 0 ≤ f 1 := ge_of_tendsto htend hev
  simpa [f] using hlim

/-- General helper: a real symmetric matrix with nonnegative real quadratic form lifts to a
complex positive semidefinite matrix. -/
lemma posSemidef_map_ofReal {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (hsymm : ∀ i j, A j i = A i j) (hnn : ∀ x : m → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    (A.map Complex.ofReal).PosSemidef := by
  have hHerm : (A.map Complex.ofReal).IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp [Matrix.conjTranspose_apply, hsymm i j]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun z => ?_⟩
  let xr : m → ℝ := fun i => (z i).re
  let xi : m → ℝ := fun i => (z i).im
  have hquad : star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z) =
      ((xr ⬝ᵥ (A *ᵥ xr) + xi ⬝ᵥ (A *ᵥ xi) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, Complex.re_sum,
        Complex.im_sum, Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_im, RCLike.star_def, xr, xi,
        zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add, Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
    · simp only [dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, Complex.im_sum,
        Complex.re_sum, Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, RCLike.star_def, xr, xi,
        zero_mul, sub_zero, add_zero, neg_mul, Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [add_neg_eq_zero, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm j i]; ring
  rw [hquad]
  exact Complex.nonneg_iff.mpr ⟨by simpa using add_nonneg (hnn xr) (hnn xi), by simp⟩

/-- **Lemma 4.1(b)**: `M_even_real c1 c2 c3` (lifted to `ℂ`) is positive semidefinite for all
`(c₁, c₂, c₃) ∈ [-1, 1]³`. -/
theorem M_even_posSemidef {c1 c2 c3 : ℝ}
    (h1l : -1 ≤ c1) (h1u : c1 ≤ 1) (h2l : -1 ≤ c2) (h2u : c2 ≤ 1)
    (h3l : -1 ≤ c3) (h3u : c3 ≤ 1) :
    ((M_even_real c1 c2 c3).map Complex.ofReal).PosSemidef :=
  posSemidef_map_ofReal (M_even_real c1 c2 c3)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [M_even_real])
    (M_even_quadForm_nonneg h1l h1u h2l h2u h3l h3u)

end ExactDeterminantAndPSD

section Proposition42

/-- Block-diagonal PSD lemma for `Matrix.fromBlocks A 0 0 B`. -/
lemma posSemidef_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have hHerm : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hB.isHermitian.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun z => ?_⟩
  let z1 : m → ℂ := fun i => z (Sum.inl i)
  let z2 : n → ℂ := fun j => z (Sum.inr j)
  have hsplit : star z ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ z) =
      star z1 ⬝ᵥ (A *ᵥ z1) + star z2 ⬝ᵥ (B *ᵥ z2) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, z1, z2]
  rw [hsplit]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg z1) (hB.dotProduct_mulVec_nonneg z2)

/-- The cross-term one-body alignment operator `B⁽¹⁾(σ₁, σ₂, σ₃)` of Equation (16). -/
def B1 (σ1 σ2 σ3 : Matrix Q1 Q1 ℂ) : Matrix Q3 Q3 ℂ :=
  kron3 σ1 proj0 1 + kron3 proj0 σ2 1 +
  kron3 σ1 1 proj0 + kron3 proj0 1 σ3 +
  kron3 1 σ2 proj0 + kron3 1 proj0 σ3

/-- Symmetrically rotated pair of pure states `(P(c,s), Q₀(c,s)) = ((I + cZ ± sX)/2)`. -/
noncomputable def symP (c s : ℝ) : Matrix Q1 Q1 ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + (c : ℂ) • pauliZ + (s : ℂ) • pauliX)

noncomputable def symQ (c s : ℝ) : Matrix Q1 Q1 ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + (c : ℂ) • pauliZ - (s : ℂ) • pauliX)

/-- Rotated `B⁽¹⁾` operator in the symmetric Bloch frame. -/
noncomputable def B1_rot (c1 c2 c3 : ℝ) : Matrix Q3 Q3 ℂ :=
  let s1 := Real.sqrt (1 - c1 ^ 2)
  let s2 := Real.sqrt (1 - c2 ^ 2)
  let s3 := Real.sqrt (1 - c3 ^ 2)
  kron3 (symP c1 s1) (symQ c2 s2) 1 + kron3 (symQ c1 s1) (symP c2 s2) 1 +
  kron3 (symP c1 s1) 1 (symQ c3 s3) + kron3 (symQ c1 s1) 1 (symP c3 s3) +
  kron3 1 (symP c2 s2) (symQ c3 s3) + kron3 1 (symQ c2 s2) (symP c3 s3)

/-- Explicit closed-form PSD witness `Z = ½ (I + c₁ Z₁) ⊗ (I + c₂ Z₂) ⊗ (I + c₃ Z₃)`. -/
noncomputable def witnessZ (c1 c2 c3 : ℝ) : Matrix Q3 Q3 ℂ :=
  ((1 / 2 : ℝ) : ℂ) • kron3 (1 + (c1 : ℂ) • pauliZ) (1 + (c2 : ℂ) • pauliZ) (1 + (c3 : ℂ) • pauliZ)

lemma witnessZ_posSemidef {c1 c2 c3 : ℝ}
    (h1l : -1 ≤ c1) (h1u : c1 ≤ 1) (h2l : -1 ≤ c2) (h2u : c2 ≤ 1)
    (h3l : -1 ≤ c3) (h3u : c3 ≤ 1) : (witnessZ c1 c2 c3).PosSemidef := by
  have h1z : ∀ c : ℝ, -1 ≤ c → c ≤ 1 → (1 + (c : ℂ) • pauliZ).PosSemidef := by
    intro c hl hu
    have heq : (1 : Matrix Q1 Q1 ℂ) + (c : ℂ) • pauliZ =
        diagonal ![((1 + c : ℝ) : ℂ), ((1 - c : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, sub_eq_add_neg]
    rw [heq, posSemidef_diagonal_iff]
    intro i; fin_cases i
    · exact Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
    · exact Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
  have hk : (kron3 (1 + (c1 : ℂ) • pauliZ) (1 + (c2 : ℂ) • pauliZ) (1 + (c3 : ℂ) • pauliZ)).PosSemidef :=
    (h1z c1 h1l h1u).kronecker ((h1z c2 h2l h2u).kronecker (h1z c3 h3l h3u))
  have hsmul : witnessZ c1 c2 c3 = (1 / 2 : ℝ) •
      kron3 (1 + (c1 : ℂ) • pauliZ) (1 + (c2 : ℂ) • pauliZ) (1 + (c3 : ℂ) • pauliZ) := by
    ext i j; simp [witnessZ, Complex.real_smul]
  rw [hsmul]
  exact hk.smul (by norm_num)

lemma witnessZ_trace (c1 c2 c3 : ℝ) : (witnessZ c1 c2 c3).trace = 4 := by
  simp [witnessZ, kron3, Matrix.trace, Matrix.diag_apply, pauliZ, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  ring

/-- Parity permutation equivalence `Fin 4 ⊕ Fin 4 ≃ Q3`:
left block = even parity `(000, 011, 101, 110)`, right block = odd parity `(111, 100, 010, 001)`. -/
def parityEquiv : Fin 4 ⊕ Fin 4 ≃ Q3 where
  toFun
    | Sum.inl 0 => (0, 0, 0)
    | Sum.inl 1 => (0, 1, 1)
    | Sum.inl 2 => (1, 0, 1)
    | Sum.inl 3 => (1, 1, 0)
    | Sum.inr 0 => (1, 1, 1)
    | Sum.inr 1 => (1, 0, 0)
    | Sum.inr 2 => (0, 1, 0)
    | Sum.inr 3 => (0, 0, 1)
  invFun
    | (0, 0, 0) => Sum.inl 0
    | (0, 1, 1) => Sum.inl 1
    | (1, 0, 1) => Sum.inl 2
    | (1, 1, 0) => Sum.inl 3
    | (1, 1, 1) => Sum.inr 0
    | (1, 0, 0) => Sum.inr 1
    | (0, 1, 0) => Sum.inr 2
    | (0, 0, 1) => Sum.inr 3
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨i, j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Exact Pauli formula for `2 (Z - B1_rot + 2 I₈)` proved entrywise in closed form (zero `fin_cases`!). -/
private lemma M_pauli_form (c1 c2 c3 : ℝ) :
    let s1 := Real.sqrt (1 - c1 ^ 2)
    let s2 := Real.sqrt (1 - c2 ^ 2)
    let s3 := Real.sqrt (1 - c3 ^ 2)
    (2 : ℂ) • (witnessZ c1 c2 c3 - (B1_rot c1 c2 c3 - (2 : ℂ) • 1)) =
      (2 : ℂ) • 1 - (c1 : ℂ) • kron3 pauliZ 1 1 - (c2 : ℂ) • kron3 1 pauliZ 1 -
      (c3 : ℂ) • kron3 1 1 pauliZ + ((c1 * c2 * c3 : ℝ) : ℂ) • kron3 pauliZ pauliZ pauliZ +
      ((s1 * s2 : ℝ) : ℂ) • kron3 pauliX pauliX 1 +
      ((s1 * s3 : ℝ) : ℂ) • kron3 pauliX 1 pauliX +
      ((s2 * s3 : ℝ) : ℂ) • kron3 1 pauliX pauliX := by
  intro s1 s2 s3
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  -- Pure algebra in the 6 scalars `I_1, Z_1, X_1, I_2, Z_2, X_2, I_3, Z_3, X_3`!
  simp only [witnessZ, B1_rot, symP, symQ, kron3,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Prod.mk.injEq]
  have h1 : (if i = i' ∧ j = j' ∧ k = k' then (1 : ℂ) else 0) =
      (if i = i' then (1 : ℂ) else 0) * ((if j = j' then (1 : ℂ) else 0) *
      (if k = k' then (1 : ℂ) else 0)) := by
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;> simp [hi, hj, hk]
  rw [h1]
  push_cast
  ring

/-- Exact parity block-diagonalization of `M := 2 (Z - B1_rot + 2 I₈) = M_even(c) ⊕ M_even(-c)`. -/
lemma M_submatrix_parityEquiv (c1 c2 c3 : ℝ) :
    ((2 : ℂ) • (witnessZ c1 c2 c3 - (B1_rot c1 c2 c3 - (2 : ℂ) • 1))).submatrix
      parityEquiv parityEquiv =
    Matrix.fromBlocks
      ((M_even_real c1 c2 c3).map Complex.ofReal) 0
      0 ((M_even_real (-c1) (-c2) (-c3)).map Complex.ofReal) := by
  rw [M_pauli_form]
  have hneg1 : (-c1) ^ 2 = c1 ^ 2 := by ring
  have hneg2 : (-c2) ^ 2 = c2 ^ 2 := by ring
  have hneg3 : (-c3) ^ 2 = c3 ^ 2 := by ring
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
  simp [parityEquiv, M_even_real, hneg1, hneg2, hneg3, kron3, pauliX, pauliZ] <;>
  ring

/-- **Core PSD Domination of Proposition 4.2**:
`Z - (B1_rot - 2 I₈) ⪰ 0` for all `(c₁, c₂, c₃) ∈ [-1, 1]³`. -/
theorem witnessZ_dominates_B1_rot {c1 c2 c3 : ℝ}
    (h1l : -1 ≤ c1) (h1u : c1 ≤ 1) (h2l : -1 ≤ c2) (h2u : c2 ≤ 1)
    (h3l : -1 ≤ c3) (h3u : c3 ≤ 1) :
    (witnessZ c1 c2 c3 - (B1_rot c1 c2 c3 - (2 : ℂ) • 1)).PosSemidef := by
  have hpos_even := M_even_posSemidef (c1 := c1) (c2 := c2) (c3 := c3) h1l h1u h2l h2u h3l h3u
  have hpos_odd := M_even_posSemidef (c1 := -c1) (c2 := -c2) (c3 := -c3)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hblocks := posSemidef_fromBlocks_diag hpos_even hpos_odd
  have hMsub : (((2 : ℂ) • (witnessZ c1 c2 c3 - (B1_rot c1 c2 c3 - (2 : ℂ) • 1))).submatrix
      parityEquiv parityEquiv).PosSemidef := by
    rw [M_submatrix_parityEquiv]; exact hblocks
  have hM : ((2 : ℂ) • (witnessZ c1 c2 c3 - (B1_rot c1 c2 c3 - (2 : ℂ) • 1))).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv parityEquiv).mp hMsub
  have hhalf : witnessZ c1 c2 c3 - (B1_rot c1 c2 c3 - (2 : ℂ) • 1) =
      (1 / 2 : ℝ) • ((2 : ℂ) • (witnessZ c1 c2 c3 - (B1_rot c1 c2 c3 - (2 : ℂ) • 1))) := by
    ext i j; simp [Complex.real_smul]
  rw [hhalf]
  exact hM.smul (by norm_num)

/-- Every pure single-qubit state `|φ⟩⟨φ|` and `|0⟩⟨0|` can be simultaneously rotated by a
`2 × 2` unitary `U` into `(symP c s, symQ c s)` for some `c ∈ [0, 1]`, `s = √(1 - c²)`. -/
lemma exists_unitary_sym_rot (φ : Q1 → ℂ) (hnorm : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1) :
    ∃ (U : Matrix Q1 Q1 ℂ) (c : ℝ),
      0 ≤ c ∧ c ≤ 1 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      U * Matrix.vecMulVec φ (star φ) * Uᴴ = symP c (Real.sqrt (1 - c ^ 2)) ∧
      U * proj0 * Uᴴ = symQ c (Real.sqrt (1 - c ^ 2)) := by
  let r0 : ℝ := ‖φ 0‖
  let r1 : ℝ := ‖φ 1‖
  have hr0_nn : 0 ≤ r0 := norm_nonneg _
  have hr1_nn : 0 ≤ r1 := norm_nonneg _
  have hr_sq : r0 ^ 2 + r1 ^ 2 = 1 := hnorm
  have hr0_le : r0 ≤ 1 := by nlinarith
  let ω0 : ℂ := if h : φ 0 = 0 then 1 else (r0 : ℂ) / φ 0
  let ω1 : ℂ := if h : φ 1 = 0 then 1 else (r1 : ℂ) / φ 1
  have hω0_mul : ω0 * φ 0 = (r0 : ℂ) := by
    dsimp [ω0]; split_ifs with h
    · simp [h, r0]
    · exact div_mul_cancel₀ _ h
  have hω1_mul : ω1 * φ 1 = (r1 : ℂ) := by
    dsimp [ω1]; split_ifs with h
    · simp [h, r1]
    · exact div_mul_cancel₀ _ h
  have hω0n : ω0 * (starRingEnd ℂ) ω0 = 1 := by
    dsimp [ω0]; split_ifs with h
    · simp
    · rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm]
      have hden : φ 0 * (starRingEnd ℂ) (φ 0) = ((r0 : ℂ) * (r0 : ℂ)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hden]
      have hne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      exact div_self (mul_ne_zero hne hne)
  have hω1n : ω1 * (starRingEnd ℂ) ω1 = 1 := by
    dsimp [ω1]; split_ifs with h
    · simp
    · rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm]
      have hden : φ 1 * (starRingEnd ℂ) (φ 1) = ((r1 : ℂ) * (r1 : ℂ)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hden]
      have hne : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      exact div_self (mul_ne_zero hne hne)
  have hω0s : (starRingEnd ℂ) ω0 * ω0 = 1 := by rw [mul_comm]; exact hω0n
  have hω1s : (starRingEnd ℂ) ω1 * ω1 = 1 := by rw [mul_comm]; exact hω1n
  let α : ℝ := Real.sqrt ((1 + r0) / 2)
  let β : ℝ := Real.sqrt ((1 - r0) / 2)
  have hα2 : α ^ 2 = (1 + r0) / 2 := Real.sq_sqrt (by linarith)
  have hβ2 : β ^ 2 = (1 - r0) / 2 := Real.sq_sqrt (by linarith)
  have hαβ : 2 * α * β = r1 := by
    have hsq : (2 * α * β) ^ 2 = r1 ^ 2 := by
      calc (2 * α * β) ^ 2 = 4 * α ^ 2 * β ^ 2 := by ring
        _ = 4 * ((1 + r0) / 2) * ((1 - r0) / 2) := by rw [hα2, hβ2]
        _ = 1 - r0 ^ 2 := by ring
        _ = r1 ^ 2 := by linarith
    have hnn : 0 ≤ 2 * α * β := by positivity
    nlinarith [sq_nonneg (2 * α * β - r1), sq_nonneg (2 * α * β + r1)]
  have hs_eq : Real.sqrt (1 - r0 ^ 2) = r1 := by
    have h1 : 1 - r0 ^ 2 = r1 ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hr1_nn]
  let U : Matrix Q1 Q1 ℂ :=
    !![(α : ℂ) * ω0, (β : ℂ) * ω1;
       (-(β : ℂ)) * ω0, (α : ℂ) * ω1]
  have hsum : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 = 1 := by
    have : α ^ 2 + β ^ 2 = 1 := by linarith
    exact_mod_cast this
  have hαc : (α : ℂ) * (α : ℂ) = 2⁻¹ * (1 + (r0 : ℂ)) := by
    have hR : α * α = (1 + r0) / 2 := by linarith [sq α]
    have hC : ((α * α : ℝ) : ℂ) = (((1 + r0) / 2 : ℝ) : ℂ) := congrArg Complex.ofReal hR
    push_cast at hC
    linear_combination hC
  have hαβc : (α : ℂ) * (β : ℂ) = 2⁻¹ * (r1 : ℂ) := by
    have hR : α * β = r1 / 2 := by linarith
    have hC : ((α * β : ℝ) : ℂ) = ((r1 / 2 : ℝ) : ℂ) := congrArg Complex.ofReal hR
    push_cast at hC
    linear_combination hC
  have hβc : (β : ℂ) * (β : ℂ) = 2⁻¹ * (1 - (r0 : ℂ)) := by
    have hR : β * β = (1 - r0) / 2 := by linarith [sq β]
    have hC : ((β * β : ℝ) : ℂ) = (((1 - r0) / 2 : ℝ) : ℂ) := congrArg Complex.ofReal hR
    push_cast at hC
    linear_combination hC
  refine ⟨U, r0, hr0_nn, hr0_le, ?_, ?_, ?_, ?_⟩
  · -- `Uᴴ * U = 1`
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * hω0s + hsum
    · ring
    · ring
    · linear_combination ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * hω1s + hsum
  · -- `U * Uᴴ = 1`
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination (α : ℂ) ^ 2 * hω0n + (β : ℂ) ^ 2 * hω1n + hsum
    · linear_combination -((α : ℂ) * (β : ℂ)) * hω0n + ((α : ℂ) * (β : ℂ)) * hω1n
    · linear_combination -((α : ℂ) * (β : ℂ)) * hω0n + ((α : ℂ) * (β : ℂ)) * hω1n
    · linear_combination (β : ℂ) ^ 2 * hω0n + (α : ℂ) ^ 2 * hω1n + hsum
  · -- `U * |φ⟩⟨φ| * Uᴴ = symP r0 r1`
    rw [hs_eq]
    have hUφ0 : (α : ℂ) * ω0 * φ 0 + (β : ℂ) * ω1 * φ 1 = (α : ℂ) := by
      have h1 : (α : ℂ) * (ω0 * φ 0) + (β : ℂ) * (ω1 * φ 1) = (α * r0 + β * r1 : ℝ) := by
        rw [hω0_mul, hω1_mul]; push_cast; ring
      have h2 : α * r0 + β * r1 = α := by linear_combination 2 * α * hβ2 - β * hαβ
      calc (α : ℂ) * ω0 * φ 0 + (β : ℂ) * ω1 * φ 1
          = (α : ℂ) * (ω0 * φ 0) + (β : ℂ) * (ω1 * φ 1) := by ring
        _ = (α * r0 + β * r1 : ℝ) := h1
        _ = (α : ℂ) := by rw [h2]
    have hUφ1 : -(β : ℂ) * ω0 * φ 0 + (α : ℂ) * ω1 * φ 1 = (β : ℂ) := by
      have h1 : -(β : ℂ) * (ω0 * φ 0) + (α : ℂ) * (ω1 * φ 1) = (-β * r0 + α * r1 : ℝ) := by
        rw [hω0_mul, hω1_mul]; push_cast; ring
      have h2 : -β * r0 + α * r1 = β := by linear_combination 2 * β * hα2 - α * hαβ
      calc -(β : ℂ) * ω0 * φ 0 + (α : ℂ) * ω1 * φ 1
          = -(β : ℂ) * (ω0 * φ 0) + (α : ℂ) * (ω1 * φ 1) := by ring
        _ = (-β * r0 + α * r1 : ℝ) := h1
        _ = (β : ℂ) := by rw [h2]
    have hUφ : U *ᵥ φ = ![(α : ℂ), (β : ℂ)] := by
      ext i
      fin_cases i
      · simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hUφ0
      · simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hUφ1
    have hfac_eq : U * Matrix.vecMulVec φ (star φ) * Uᴴ =
        Matrix.vecMulVec ![(α : ℂ), (β : ℂ)] ![(α : ℂ), (β : ℂ)] := by
      have hvec : U * Matrix.vecMulVec φ (star φ) * Uᴴ =
          Matrix.vecMulVec (U *ᵥ φ) (star (U *ᵥ φ)) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
          Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul']
        ring
      rw [hvec, hUφ]
      have hst : star ![(α : ℂ), (β : ℂ)] = ![(α : ℂ), (β : ℂ)] := by
        ext i; fin_cases i <;> simp
      rw [hst]
    rw [hfac_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [symP, pauliX, pauliZ, Matrix.vecMulVec_apply]
    · linear_combination hαc
    · linear_combination hαβc
    · linear_combination hαβc
    · linear_combination hβc
  · -- `U * |0⟩⟨0| * Uᴴ = symQ r0 r1`
    rw [hs_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [U, proj0, symQ, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    · linear_combination (α : ℂ) ^ 2 * hω0n + hαc
    · linear_combination ((α : ℂ) * (β : ℂ)) * hω0n + hαβc
    · linear_combination ((α : ℂ) * (β : ℂ)) * hω0n + hαβc
    · linear_combination (β : ℂ) ^ 2 * hω0n + hβc

/-- Helper: `kron3` conjugation identity `(U₁⊗U₂⊗U₃)(A⊗B⊗C)(U₁⊗U₂⊗U₃)ᴴ = (U₁AU₁ᴴ)⊗(U₂BU₂ᴴ)⊗(U₃CU₃ᴴ)`. -/
lemma kron3_conj (U1 U2 U3 A B C : Matrix Q1 Q1 ℂ) :
    kron3 U1 U2 U3 * kron3 A B C * (kron3 U1 U2 U3)ᴴ =
      kron3 (U1 * A * U1ᴴ) (U2 * B * U2ᴴ) (U3 * C * U3ᴴ) := by
  simp only [kron3, conjTranspose_kronecker, ← mul_kronecker_mul]

/-- Helper: `kron3` of unitaries is unitary. -/
lemma kron3_unitary {U1 U2 U3 : Matrix Q1 Q1 ℂ}
    (h1 : U1ᴴ * U1 = 1) (h2 : U2ᴴ * U2 = 1) (h3 : U3ᴴ * U3 = 1) :
    (kron3 U1 U2 U3)ᴴ * kron3 U1 U2 U3 = 1 := by
  simp only [kron3, conjTranspose_kronecker, ← mul_kronecker_mul, h1, h2, h3, one_kronecker_one]

/-- Pure-state case of Proposition 4.2: `Tr((B⁽¹⁾(|φ₁⟩⟨φ₁|, |φ₂⟩⟨φ₂|, |φ₃⟩⟨φ₃|) - 2 I₈)_+) ≤ 4`. -/
lemma B1_posTrace_pure_le_four (φ1 φ2 φ3 : Q1 → ℂ)
    (hn1 : ‖φ1 0‖ ^ 2 + ‖φ1 1‖ ^ 2 = 1)
    (hn2 : ‖φ2 0‖ ^ 2 + ‖φ2 1‖ ^ 2 = 1)
    (hn3 : ‖φ3 0‖ ^ 2 + ‖φ3 1‖ ^ 2 = 1) :
    let P1 := Matrix.vecMulVec φ1 (star φ1)
    let P2 := Matrix.vecMulVec φ2 (star φ2)
    let P3 := Matrix.vecMulVec φ3 (star φ3)
    ∀ (hB : (B1 P1 P2 P3 - (2 : ℂ) • 1).IsHermitian), posTrace hB ≤ 4 := by
  intro P1 P2 P3 hB
  obtain ⟨U1, c1, hc1l, hc1u, hU1l, hU1r, hP1, hQ1⟩ := exists_unitary_sym_rot φ1 hn1
  obtain ⟨U2, c2, hc2l, hc2u, hU2l, hU2r, hP2, hQ2⟩ := exists_unitary_sym_rot φ2 hn2
  obtain ⟨U3, c3, hc3l, hc3u, hU3l, hU3r, hP3, hQ3⟩ := exists_unitary_sym_rot φ3 hn3
  let U := kron3 U1 U2 U3
  have hUl : Uᴴ * U = 1 := kron3_unitary hU1l hU2l hU3l
  have hUr : U * Uᴴ = 1 := by
    simp only [U, kron3, conjTranspose_kronecker, ← mul_kronecker_mul, hU1r, hU2r, hU3r,
      one_kronecker_one]
  have hconj_add : ∀ X Y : Matrix Q3 Q3 ℂ, U * (X + Y) * Uᴴ = U * X * Uᴴ + U * Y * Uᴴ := by
    intro X Y; rw [Matrix.mul_add, Matrix.add_mul]
  have hconj : U * (B1 P1 P2 P3 - (2 : ℂ) • 1) * Uᴴ = B1_rot c1 c2 c3 - (2 : ℂ) • 1 := by
    have hI1 : U1 * 1 * U1ᴴ = 1 := by simp [hU1r]
    have hI2 : U2 * 1 * U2ᴴ = 1 := by simp [hU2r]
    have hI3 : U3 * 1 * U3ᴴ = 1 := by simp [hU3r]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
    have hBconj : U * B1 P1 P2 P3 * Uᴴ = B1_rot c1 c2 c3 := by
      unfold B1 B1_rot
      rw [hconj_add, hconj_add, hconj_add, hconj_add, hconj_add]
      dsimp only [U]
      rw [kron3_conj, kron3_conj, kron3_conj, kron3_conj, kron3_conj, kron3_conj]
      rw [hP1, hP2, hP3, hQ1, hQ2, hQ3, hI1, hI2, hI3]
    rw [hBconj]
  have hBrot : (B1_rot c1 c2 c3 - (2 : ℂ) • 1).IsHermitian := by
    rw [← hconj, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]
  have hZ := witnessZ_posSemidef (by linarith : -1 ≤ c1) hc1u (by linarith : -1 ≤ c2) hc2u
    (by linarith : -1 ≤ c3) hc3u
  have hdom := witnessZ_dominates_B1_rot (by linarith : -1 ≤ c1) hc1u (by linarith : -1 ≤ c2) hc2u
    (by linarith : -1 ≤ c3) hc3u
  have h1 : posTrace hBrot ≤ 4 := by
    have hle := posTrace_le_trace_of_le hBrot hZ hdom
    rw [witnessZ_trace] at hle
    simpa using hle
  have h2 : posTrace hB = posTrace hBrot := by
    have hEq := posTrace_unitary_conj hB hUl
    simpa [hconj] using hEq.symm
  linarith

/-- Spectral convex decomposition of any single-qubit density matrix into two pure states. -/
lemma qubit_density_convex_pure {σ : Matrix Q1 Q1 ℂ} (hσ : IsDensityMatrix σ) :
    ∃ (p : ℝ) (φ ψ : Q1 → ℂ),
      0 ≤ p ∧ p ≤ 1 ∧
      ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1 ∧ ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 ∧
      σ = p • Matrix.vecMulVec φ (star φ) + (1 - p) • Matrix.vecMulVec ψ (star ψ) := by
  have hH := hσ.1.isHermitian
  let p := hH.eigenvalues 0
  let q := hH.eigenvalues 1
  have hp0 : 0 ≤ p := hσ.1.eigenvalues_nonneg 0
  have hq0 : 0 ≤ q := hσ.1.eigenvalues_nonneg 1
  have hpq : p + q = 1 := by
    have htr := re_trace_eq_sum_eigenvalues hH
    rw [hσ.2, Complex.one_re, Fin.sum_univ_two] at htr
    exact htr.symm
  let φ : Q1 → ℂ := ⇑(hH.eigenvectorBasis 0)
  let ψ : Q1 → ℂ := ⇑(hH.eigenvectorBasis 1)
  have hnorm_of : ∀ k : Q1, ‖(hH.eigenvectorBasis k) 0‖ ^ 2 + ‖(hH.eigenvectorBasis k) 1‖ ^ 2 = 1 := by
    intro k
    have hn := hH.eigenvectorBasis.orthonormal.1 k
    have hsq : ‖hH.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    exact hsq
  refine ⟨p, φ, ψ, hp0, by linarith, hnorm_of 0, hnorm_of 1, ?_⟩
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  ext i j
  have hij := congr_fun (congr_fun hspec i) j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Fin.sum_univ_two,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero, ↓reduceIte,
    zero_add, add_zero, Fin.reduceEq] at hij
  have hq_eq : q = 1 - p := by linarith
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.real_smul, φ, ψ]
  rw [hij, ← hq_eq]
  dsimp [p, q]
  ring

/-- Affine expansion of `B1` in a convex combination in slot 1, 2, or 3. -/
private lemma B1_convex1 (p : ℝ) (A A' B C : Matrix Q1 Q1 ℂ) :
    B1 (p • A + (1 - p) • A') B C - (2 : ℂ) • 1 =
      p • (B1 A B C - (2 : ℂ) • 1) + (1 - p) • (B1 A' B C - (2 : ℂ) • 1) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [B1, kron3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

private lemma B1_convex2 (p : ℝ) (A B B' C : Matrix Q1 Q1 ℂ) :
    B1 A (p • B + (1 - p) • B') C - (2 : ℂ) • 1 =
      p • (B1 A B C - (2 : ℂ) • 1) + (1 - p) • (B1 A B' C - (2 : ℂ) • 1) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [B1, kron3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

private lemma B1_convex3 (p : ℝ) (A B C C' : Matrix Q1 Q1 ℂ) :
    B1 A B (p • C + (1 - p) • C') - (2 : ℂ) • 1 =
      p • (B1 A B C - (2 : ℂ) • 1) + (1 - p) • (B1 A B C' - (2 : ℂ) • 1) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [B1, kron3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

lemma B1_isHermitian {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ}
    (h1 : σ1.IsHermitian) (h2 : σ2.IsHermitian) (h3 : σ3.IsHermitian) :
    (B1 σ1 σ2 σ3).IsHermitian := by
  have hQ0_H : proj0.IsHermitian := by
    rw [Matrix.IsHermitian]; ext x y; fin_cases x <;> fin_cases y <;> simp [proj0]
  have hk_H : ∀ A B C : Matrix Q1 Q1 ℂ, A.IsHermitian → B.IsHermitian → C.IsHermitian →
      (kron3 A B C).IsHermitian := fun A B C hA hB hC => by
    rw [Matrix.IsHermitian, kron3, conjTranspose_kronecker, conjTranspose_kronecker,
      hA.eq, hB.eq, hC.eq]
  exact (((((hk_H _ _ _ h1 hQ0_H Matrix.isHermitian_one).add
            (hk_H _ _ _ hQ0_H h2 Matrix.isHermitian_one)).add
            (hk_H _ _ _ h1 Matrix.isHermitian_one hQ0_H)).add
            (hk_H _ _ _ hQ0_H Matrix.isHermitian_one h3)).add
            (hk_H _ _ _ Matrix.isHermitian_one h2 hQ0_H)).add
            (hk_H _ _ _ Matrix.isHermitian_one hQ0_H h3)

/-- Convexity step for `posTrace`. -/
private lemma posTrace_convex_le {M M1 M2 : Matrix Q3 Q3 ℂ} {p c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : M.IsHermitian) (h1 : M1.IsHermitian) (h2 : M2.IsHermitian)
    (heq : M = p • M1 + (1 - p) • M2)
    (hb1 : posTrace h1 ≤ c) (hb2 : posTrace h2 ≤ c) : posTrace hM ≤ c := by
  have hsum := posTrace_add_le (isHermitian_real_smul h1 p) (isHermitian_real_smul h2 (1 - p))
  have hpeq : posTrace hM =
      posTrace ((isHermitian_real_smul h1 p).add (isHermitian_real_smul h2 (1 - p))) := by
    congr 1
  rw [hpeq]
  calc _ ≤ posTrace (isHermitian_real_smul h1 p) + posTrace (isHermitian_real_smul h2 (1 - p)) := hsum
    _ = p * posTrace h1 + (1 - p) * posTrace h2 := by
          rw [posTrace_smul h1 hp0, posTrace_smul h2 (by linarith)]
    _ ≤ p * c + (1 - p) * c := by nlinarith
    _ = c := by ring

/-- **Proposition 4.2(a) (Trace Bound for `B⁽¹⁾`)**: for ALL (not necessarily compatible)
single-qubit density matrices `σ₁, σ₂, σ₃`, `Tr((B⁽¹⁾(σ₁, σ₂, σ₃) - 2 I₈)_+) ≤ 4`. -/
theorem B1_posTrace_le_four {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ}
    (h1 : IsDensityMatrix σ1) (h2 : IsDensityMatrix σ2) (h3 : IsDensityMatrix σ3) :
    ∀ (hB : (B1 σ1 σ2 σ3 - (2 : ℂ) • 1).IsHermitian), posTrace hB ≤ 4 := by
  intro hB
  obtain ⟨p1, φ1a, φ1b, hp1l, hp1u, hn1a, hn1b, hσ1⟩ := qubit_density_convex_pure h1
  obtain ⟨p2, φ2a, φ2b, hp2l, hp2u, hn2a, hn2b, hσ2⟩ := qubit_density_convex_pure h2
  obtain ⟨p3, φ3a, φ3b, hp3l, hp3u, hn3a, hn3b, hσ3⟩ := qubit_density_convex_pure h3
  have hP_H : ∀ v : Q1 → ℂ, (Matrix.vecMulVec v (star v)).IsHermitian := fun v => by
    rw [Matrix.IsHermitian]; ext x y; simp [Matrix.vecMulVec_apply, mul_comm]
  have step3 : ∀ (u1 u2 : Q1 → ℂ), ‖u1 0‖ ^ 2 + ‖u1 1‖ ^ 2 = 1 → ‖u2 0‖ ^ 2 + ‖u2 1‖ ^ 2 = 1 →
      ∀ hH : (B1 (Matrix.vecMulVec u1 (star u1)) (Matrix.vecMulVec u2 (star u2)) σ3 - (2 : ℂ) • 1).IsHermitian,
      posTrace hH ≤ 4 := by
    intro u1 u2 hu1 hu2 hH
    have heq : B1 (Matrix.vecMulVec u1 (star u1)) (Matrix.vecMulVec u2 (star u2)) σ3 - (2 : ℂ) • 1 =
        p3 • (B1 (Matrix.vecMulVec u1 (star u1)) (Matrix.vecMulVec u2 (star u2))
                (Matrix.vecMulVec φ3a (star φ3a)) - (2 : ℂ) • 1) +
        (1 - p3) • (B1 (Matrix.vecMulVec u1 (star u1)) (Matrix.vecMulVec u2 (star u2))
                (Matrix.vecMulVec φ3b (star φ3b)) - (2 : ℂ) • 1) := by
      rw [hσ3, B1_convex3]
    exact posTrace_convex_le hp3l hp3u hH
      ((B1_isHermitian (hP_H u1) (hP_H u2) (hP_H φ3a)).sub (isHermitian_real_smul_one 2))
      ((B1_isHermitian (hP_H u1) (hP_H u2) (hP_H φ3b)).sub (isHermitian_real_smul_one 2))
      heq
      (B1_posTrace_pure_le_four u1 u2 φ3a hu1 hu2 hn3a _)
      (B1_posTrace_pure_le_four u1 u2 φ3b hu1 hu2 hn3b _)
  have step2 : ∀ (u1 : Q1 → ℂ), ‖u1 0‖ ^ 2 + ‖u1 1‖ ^ 2 = 1 →
      ∀ hH : (B1 (Matrix.vecMulVec u1 (star u1)) σ2 σ3 - (2 : ℂ) • 1).IsHermitian,
      posTrace hH ≤ 4 := by
    intro u1 hu1 hH
    have heq : B1 (Matrix.vecMulVec u1 (star u1)) σ2 σ3 - (2 : ℂ) • 1 =
        p2 • (B1 (Matrix.vecMulVec u1 (star u1)) (Matrix.vecMulVec φ2a (star φ2a)) σ3 - (2 : ℂ) • 1) +
        (1 - p2) • (B1 (Matrix.vecMulVec u1 (star u1)) (Matrix.vecMulVec φ2b (star φ2b)) σ3 - (2 : ℂ) • 1) := by
      rw [hσ2, B1_convex2]
    exact posTrace_convex_le hp2l hp2u hH
      ((B1_isHermitian (hP_H u1) (hP_H φ2a) h3.1.isHermitian).sub (isHermitian_real_smul_one 2))
      ((B1_isHermitian (hP_H u1) (hP_H φ2b) h3.1.isHermitian).sub (isHermitian_real_smul_one 2))
      heq (step3 u1 φ2a hu1 hn2a _) (step3 u1 φ2b hu1 hn2b _)
  have heq1 : B1 σ1 σ2 σ3 - (2 : ℂ) • 1 =
      p1 • (B1 (Matrix.vecMulVec φ1a (star φ1a)) σ2 σ3 - (2 : ℂ) • 1) +
      (1 - p1) • (B1 (Matrix.vecMulVec φ1b (star φ1b)) σ2 σ3 - (2 : ℂ) • 1) := by
    rw [hσ1, B1_convex1]
  exact posTrace_convex_le hp1l hp1u hB
    ((B1_isHermitian (hP_H φ1a) h2.1.isHermitian h3.1.isHermitian).sub (isHermitian_real_smul_one 2))
    ((B1_isHermitian (hP_H φ1b) h2.1.isHermitian h3.1.isHermitian).sub (isHermitian_real_smul_one 2))
    heq1 (step2 φ1a hn1a _) (step2 φ1b hn1b _)

end Proposition42

end ThreeQubitMajorization
