import ThreeQubitMajorization.Basic

/-!
# Simplex Key Lemma and Algebraic Core of Theorem 3.2

This module formalizes:
* **Lemma 3.1 (`simplex_key_lemma`)**: the 4-line LP-dual simplex bound
  `U(p) ≤ 7/8 - Q/4` for every probability distribution `p` on `{0,1}³`.
* **Step 1 (`wootters_spin_flip_identity`)**: the exact `8 × 8` complex operator identity
  `X₃(|ψ⟩⟨ψ|) - I₈ = |ψ⟩⟨ψ| + |ψ̃⟩⟨ψ̃| + S₁(|ψ⟩⟨ψ|) - 2 I₈` for every unit vector `ψ ∈ (ℂ²)⊗³`.
* **Step 3 (`inv_S1_quad_lt_one`)**: strict upper bound `∑ p_ξ / s_ξ < 1` for `0 < Q < 1`.
* **Step 4 (`secular_numerator_factor`, `step4_secular_sum_le`, `step4_S_lt_one`)**: exact secular
  cancellation and unified case-free proof of `S(p, u) ≤ U(p') ≤ 7/8 < 1`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix Finset

namespace ThreeQubitMajorization

section SimplexKeyLemma

/-- The simplex functional `U(p)` of Lemma 3.1 (using Lean's convention `x / 0 = 0`). -/
noncomputable def simplexU (p0 a1 a2 a3 x1 x2 x3 r : ℝ) : ℝ :=
  let q1 := a1 + x2 + x3 + r
  let q2 := a2 + x1 + x3 + r
  let q3 := a3 + x1 + x2 + r
  p0 / 2 + a1 / (1 + 2 * q1) + a2 / (1 + 2 * q2) + a3 / (1 + 2 * q3) +
    x3 / (2 * (q1 + q2)) + x2 / (2 * (q1 + q3)) + x1 / (2 * (q2 + q3))

/-- **Lemma 3.1 (Simplex Key Lemma)**: for any probability distribution `(p0, a1, a2, a3, x1, x2, x3, r)`
on `{0,1}³` with `Q = q₁ + q₂ + q₃`, `U(p) ≤ 7/8 - Q/4`. -/
theorem simplex_key_lemma {p0 a1 a2 a3 x1 x2 x3 r : ℝ}
    (hp0 : 0 ≤ p0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hr : 0 ≤ r)
    (hsum : p0 + a1 + a2 + a3 + x1 + x2 + x3 + r = 1) :
    let q1 := a1 + x2 + x3 + r
    let q2 := a2 + x1 + x3 + r
    let q3 := a3 + x1 + x2 + r
    simplexU p0 a1 a2 a3 x1 x2 x3 r ≤ 7 / 8 - (q1 + q2 + q3) / 4 := by
  intro q1 q2 q3
  have hq1_le : q1 ≤ 1 := by dsimp [q1]; linarith
  have hq2_le : q2 ≤ 1 := by dsimp [q2]; linarith
  have hq3_le : q3 ≤ 1 := by dsimp [q3]; linarith
  let w : ℝ → ℝ := fun q => if q = 0 then 0 else 1 / (8 * q)
  have hw_mul : ∀ q : ℝ, q * w q ≤ 1 / 8 := fun q => by
    dsimp [w]; split_ifs with h
    · simp
    · have : q * (1 / (8 * q)) = 1 / 8 := by field_simp
      linarith
  have h1 : ∀ a q : ℝ, 0 ≤ a → a ≤ q → (1 / (1 + 2 * q) - 1 / 4) * a ≤ w q * a := by
    intro a q ha haq
    dsimp [w]; split_ifs with hq0
    · have ha0 : a = 0 := by linarith
      simp [ha0]
    · have hqpos : 0 < q := lt_of_le_of_ne (by linarith) (Ne.symm hq0)
      have hden : 0 < 1 + 2 * q := by linarith
      have hdiff : 1 / (8 * q) - (1 / (1 + 2 * q) - 1 / 4) =
          (1 - 2 * q) ^ 2 / (8 * q * (1 + 2 * q)) := by field_simp; ring
      have hnn : 0 ≤ 1 / (8 * q) - (1 / (1 + 2 * q) - 1 / 4) := by
        rw [hdiff]; positivity
      nlinarith
  have h2 : ∀ x qi qj : ℝ, 0 ≤ x → x ≤ qi → x ≤ qj →
      x / (2 * (qi + qj)) ≤ (w qi + w qj) * x := by
    intro x qi qj hx hxi hxj
    dsimp [w]
    by_cases hqi : qi = 0
    · have hx0 : x = 0 := by linarith
      simp [hx0]
    by_cases hqj : qj = 0
    · have hx0 : x = 0 := by linarith
      simp [hx0]
    simp only [hqi, hqj, ↓reduceIte]
    have hqipos : 0 < qi := lt_of_le_of_ne (by linarith) (Ne.symm hqi)
    have hqjpos : 0 < qj := lt_of_le_of_ne (by linarith) (Ne.symm hqj)
    have hdiff : 1 / (8 * qi) + 1 / (8 * qj) - 1 / (2 * (qi + qj)) =
        (qi - qj) ^ 2 / (8 * qi * qj * (qi + qj)) := by field_simp; ring
    have hnn : 0 ≤ 1 / (8 * qi) + 1 / (8 * qj) - 1 / (2 * (qi + qj)) := by
      rw [hdiff]; positivity
    have heq : x / (2 * (qi + qj)) = (1 / (2 * (qi + qj))) * x := by ring
    rw [heq]; nlinarith
  have h3 : r / 4 ≤ (w q1 + w q2 + w q3) * r := by
    by_cases hr0 : r = 0
    · simp [hr0]
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have h1p : 0 < q1 := by dsimp [q1]; linarith
    have h2p : 0 < q2 := by dsimp [q2]; linarith
    have h3p : 0 < q3 := by dsimp [q3]; linarith
    have hw1 : w q1 = 1 / (8 * q1) := if_neg h1p.ne'
    have hw2 : w q2 = 1 / (8 * q2) := if_neg h2p.ne'
    have hw3 : w q3 = 1 / (8 * q3) := if_neg h3p.ne'
    rw [hw1, hw2, hw3]
    have hcs : 9 ≤ (q1 + q2 + q3) * (1 / q1 + 1 / q2 + 1 / q3) := by
      have hsq : (q1 + q2 + q3) * (1 / q1 + 1 / q2 + 1 / q3) - 9 =
          (q1 - q2) ^ 2 / (q1 * q2) + (q1 - q3) ^ 2 / (q1 * q3) + (q2 - q3) ^ 2 / (q2 * q3) := by
        field_simp; ring
      have hnn : 0 ≤ (q1 + q2 + q3) * (1 / q1 + 1 / q2 + 1 / q3) - 9 := by
        rw [hsq]; positivity
      linarith
    have hQle : q1 + q2 + q3 ≤ 3 := by linarith
    have hsum_inv : 3 ≤ 1 / q1 + 1 / q2 + 1 / q3 := by nlinarith
    have hbound : 1 / 4 ≤ 1 / (8 * q1) + 1 / (8 * q2) + 1 / (8 * q3) := by
      have : 1 / (8 * q1) + 1 / (8 * q2) + 1 / (8 * q3) = (1 / 8) * (1 / q1 + 1 / q2 + 1 / q3) := by
        ring
      linarith
    nlinarith
  have hcomb :
      (1 / (1 + 2 * q1) - 1 / 4) * a1 + (1 / (1 + 2 * q2) - 1 / 4) * a2 +
      (1 / (1 + 2 * q3) - 1 / 4) * a3 +
      x3 / (2 * (q1 + q2)) + x2 / (2 * (q1 + q3)) + x1 / (2 * (q2 + q3)) + r / 4
      ≤ 3 / 8 := by
    have ha1_b := h1 a1 q1 ha1 (by dsimp [q1]; linarith)
    have ha2_b := h1 a2 q2 ha2 (by dsimp [q2]; linarith)
    have ha3_b := h1 a3 q3 ha3 (by dsimp [q3]; linarith)
    have hx3_b := h2 x3 q1 q2 hx3 (by dsimp [q1]; linarith) (by dsimp [q2]; linarith)
    have hx2_b := h2 x2 q1 q3 hx2 (by dsimp [q1]; linarith) (by dsimp [q3]; linarith)
    have hx1_b := h2 x1 q2 q3 hx1 (by dsimp [q2]; linarith) (by dsimp [q3]; linarith)
    have hregroup :
        w q1 * a1 + w q2 * a2 + w q3 * a3 +
        (w q1 + w q2) * x3 + (w q1 + w q3) * x2 + (w q2 + w q3) * x1 +
        (w q1 + w q2 + w q3) * r =
        q1 * w q1 + q2 * w q2 + q3 * w q3 := by
      dsimp [q1, q2, q3]; ring
    linarith [hw_mul q1, hw_mul q2, hw_mul q3]
  unfold simplexU
  have hp0_eq : p0 = 1 - a1 - a2 - a3 - x1 - x2 - x3 - r := by linarith
  have hQ_eq : q1 + q2 + q3 = a1 + a2 + a3 + 2 * (x1 + x2 + x3) + 3 * r := by
    dsimp [q1, q2, q3]; ring
  have halg : 7 / 8 - (q1 + q2 + q3) / 4 - p0 / 2 = 3 / 8 + (a1 + a2 + a3) / 4 - r / 4 := by
    rw [hp0_eq, hQ_eq]; ring
  have ha1_eq : a1 / (1 + 2 * q1) = (1 / (1 + 2 * q1) - 1 / 4) * a1 + a1 / 4 := by ring
  have ha2_eq : a2 / (1 + 2 * q2) = (1 / (1 + 2 * q2) - 1 / 4) * a2 + a2 / 4 := by ring
  have ha3_eq : a3 / (1 + 2 * q3) = (1 / (1 + 2 * q3) - 1 / 4) * a3 + a3 / 4 := by ring
  dsimp only
  linarith

end SimplexKeyLemma

section AlgebraicCoreTheorem32

/-- **Step 1 of Theorem 3.2 (Exact Wootters Spin-Flip Identity)**:
for every normalized three-qubit state vector `ψ : Q3 → ℂ` with `ρ = |ψ⟩⟨ψ|`,
`X₃(ρ) - I₈ = ρ + F(ρ) + S₁(ρ) - 2 I₈`. -/
theorem wootters_spin_flip_identity (ψ : Q3 → ℂ) (hnorm : ∑ ξ : Q3, ψ ξ * star (ψ ξ) = 1) :
    let ρ : Matrix Q3 Q3 ℂ := Matrix.vecMulVec ψ (star ψ)
    X3 ρ - 1 = ρ + spinFlip ρ + S1 ρ - (2 : ℂ) • 1 := by
  intro ρ
  have hnorm' :
      ψ (0, 0, 0) * star (ψ (0, 0, 0)) + ψ (0, 0, 1) * star (ψ (0, 0, 1)) +
      ψ (0, 1, 0) * star (ψ (0, 1, 0)) + ψ (0, 1, 1) * star (ψ (0, 1, 1)) +
      ψ (1, 0, 0) * star (ψ (1, 0, 0)) + ψ (1, 0, 1) * star (ψ (1, 0, 1)) +
      ψ (1, 1, 0) * star (ψ (1, 1, 0)) + ψ (1, 1, 1) * star (ψ (1, 1, 1)) = 1 := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hnorm
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
  simp only [ρ, X3, S1, spinFlip, YYY, kron3, embed1, embed2, embed3, tr1, tr2, tr3,
    rho1, rho2, rho3, pauliY, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one,
    Fin.reduceEq, and_self, and_false, and_true, ↓reduceIte,
    zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
    Complex.I_mul_I] <;>
  (ring_nf; simp only [hI2]) <;>
  first | ring1 | linear_combination -hnorm' | linear_combination hnorm'

/-- **Step 3 of Theorem 3.2**: for `0 < Q < 1`, `∑_ξ p_ξ / s_ξ < 1`, which gives `λ₁(B̃) < 1`. -/
theorem inv_S1_quad_lt_one {p0 a1 a2 a3 x1 x2 x3 r : ℝ}
    (hp0 : 0 ≤ p0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hr : 0 ≤ r)
    (hsum : p0 + a1 + a2 + a3 + x1 + x2 + x3 + r = 1)
    (hq12 : a1 + x2 + x3 + r ≤ a2 + x1 + x3 + r)
    (hq23 : a2 + x1 + x3 + r ≤ a3 + x1 + x2 + r)
    (hpoly : a3 + x1 + x2 + r ≤ (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r))
    (hQpos : 0 < (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r) + (a3 + x1 + x2 + r))
    (hQlt : (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r) + (a3 + x1 + x2 + r) < 1) :
    let q1 := a1 + x2 + x3 + r
    let q2 := a2 + x1 + x3 + r
    let q3 := a3 + x1 + x2 + r
    let Q := q1 + q2 + q3
    p0 / (3 - Q) + a1 / (2 + q1 - q2 - q3) + a2 / (2 + q2 - q1 - q3) + a3 / (2 + q3 - q1 - q2) +
    x3 / (1 + q1 + q2 - q3) + x2 / (1 + q1 + q3 - q2) + x1 / (1 + q2 + q3 - q1) + r / Q < 1 := by
  intro q1 q2 q3 Q
  have hQeq : Q = a1 + a2 + a3 + 2 * (x1 + x2 + x3) + 3 * r := by dsimp [Q, q1, q2, q3]; ring
  have hs0 : 2 < 3 - Q := by linarith
  have hs1 : 1 < 2 + q1 - q2 - q3 := by dsimp [Q, q1, q2, q3] at *; linarith
  have hs2 : 1 < 2 + q2 - q1 - q3 := by dsimp [Q, q1, q2, q3] at *; linarith
  have hs3 : 1 < 2 + q3 - q1 - q2 := by dsimp [Q, q1, q2, q3] at *; linarith
  have hx3_d : 1 ≤ 1 + q1 + q2 - q3 := by dsimp [q1, q2, q3] at *; linarith
  have hx2_d : 1 ≤ 1 + q1 + q3 - q2 := by dsimp [q1, q2, q3] at *; linarith
  have hx1_d : 1 ≤ 1 + q2 + q3 - q1 := by dsimp [q1, q2, q3] at *; linarith
  have hp0w1 : 0 < p0 + a1 + a2 + a3 := by nlinarith
  have hstrict :
      p0 / (3 - Q) + a1 / (2 + q1 - q2 - q3) + a2 / (2 + q2 - q1 - q3) + a3 / (2 + q3 - q1 - q2)
      < p0 / 2 + a1 + a2 + a3 := by
    have h0 : p0 / (3 - Q) ≤ p0 / 2 := div_le_div_of_nonneg_left hp0 (by norm_num) (by linarith)
    have h1 : a1 / (2 + q1 - q2 - q3) ≤ a1 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : a2 / (2 + q2 - q1 - q3) ≤ a2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : a3 / (2 + q3 - q1 - q2) ≤ a3 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    by_cases hp0p : 0 < p0
    · have : p0 / (3 - Q) < p0 / 2 := div_lt_div_of_pos_left hp0p (by norm_num) hs0
      linarith
    by_cases ha1p : 0 < a1
    · have : a1 / (2 + q1 - q2 - q3) < a1 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    by_cases ha2p : 0 < a2
    · have : a2 / (2 + q2 - q1 - q3) < a2 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have ha3p : 0 < a3 := by linarith
    have : a3 / (2 + q3 - q1 - q2) < a3 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hx3_le : x3 / (1 + q1 + q2 - q3) ≤ x3 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hx2_le : x2 / (1 + q1 + q3 - q2) ≤ x2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hx1_le : x1 / (1 + q2 + q3 - q1) ≤ x1 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hmid : p0 / 2 + (a1 + a2 + a3 + x1 + x2 + x3) + r / Q ≤
      1 / 2 + Q / 2 + r * (1 / Q - 2) := by
    have : p0 / 2 + (a1 + a2 + a3 + x1 + x2 + x3) + r / Q -
        (1 / 2 + Q / 2 + r * (1 / Q - 2)) = -(x1 + x2 + x3) / 2 := by
      have hp0e : p0 = 1 - a1 - a2 - a3 - x1 - x2 - x3 - r := by linarith
      rw [hp0e, hQeq]; ring
    linarith
  have hfinal : 1 / 2 + Q / 2 + r * (1 / Q - 2) < 1 := by
    have hr3 : 3 * r ≤ Q := by linarith
    by_cases hQhalf : 1 / 2 ≤ Q
    · have hcoef : 1 / Q - 2 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hQpos]; linarith
      nlinarith
    · push Not at hQhalf
      have hcoef : 0 < 1 / Q - 2 := by
        rw [sub_pos, lt_div_iff₀ hQpos]; linarith
      have h1 : r * (1 / Q - 2) ≤ (Q / 3) * (1 / Q - 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hcoef.le
      have h2 : (Q / 3) * (1 / Q - 2) = 1 / 3 - 2 * Q / 3 := by
        have hQne : Q ≠ 0 := hQpos.ne'
        field_simp
      linarith
  linarith

/-- **Step 4 exact secular numerator factorization**. -/
lemma secular_numerator_factor (Q u b : ℝ) :
    (1 - 2 * Q + u) * (1 - Q + u + b) + u * (Q - u + b) =
    (1 - 2 * Q + 2 * u) * (1 - Q + b) := by
  ring

/-- The reduced secular sum `S(p, u)` in Equation (15) of Theorem 3.2. -/
noncomputable def secularS (p0 a1 a2 a3 x1 x2 x3 r u : ℝ) : ℝ :=
  let q1 := a1 + x2 + x3 + r
  let q2 := a2 + x1 + x3 + r
  let q3 := a3 + x1 + x2 + r
  let Q := q1 + q2 + q3
  p0 * (3 - 2 * Q) / ((2 - u) * (3 - 2 * Q + u)) +
  a1 * (2 - 2 * q2 - 2 * q3) / ((1 + 2 * q1 - u) * (2 - 2 * q2 - 2 * q3 + u)) +
  a2 * (2 - 2 * q1 - 2 * q3) / ((1 + 2 * q2 - u) * (2 - 2 * q1 - 2 * q3 + u)) +
  a3 * (2 - 2 * q1 - 2 * q2) / ((1 + 2 * q3 - u) * (2 - 2 * q1 - 2 * q2 + u)) +
  x3 * (1 - 2 * q3) / ((2 * (q1 + q2) - u) * (1 - 2 * q3 + u)) +
  x2 * (1 - 2 * q2) / ((2 * (q1 + q3) - u) * (1 - 2 * q2 + u)) +
  x1 * (1 - 2 * q1) / ((2 * (q2 + q3) - u) * (1 - 2 * q1 + u))

/-- **Step 4 Part 1**: since `λ₁ > max(Q, 1 - Q) ≥ max(1/2, Q)` holds unconditionally in Step 4,
`∑_{ξ ≠ 111} p_ξ / (λ₁ + b_ξ) ≤ 3/4`, forcing `u ≤ 4 r` from `f(λ₁) = 0`. -/
theorem step4_secular_sum_le {p0 a1 a2 a3 x1 x2 x3 r lam1 : ℝ}
    (hp0 : 0 ≤ p0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hr : 0 ≤ r)
    (hsum : p0 + a1 + a2 + a3 + x1 + x2 + x3 + r = 1)
    (hq12 : a1 + x2 + x3 + r ≤ a2 + x1 + x3 + r)
    (hq23 : a2 + x1 + x3 + r ≤ a3 + x1 + x2 + r)
    (hq3h : a3 + x1 + x2 + r ≤ 1 / 2)
    (hpoly : a3 + x1 + x2 + r ≤ (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r))
    (hQpos : 0 < (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r) + (a3 + x1 + x2 + r))
    (hQlt : (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r) + (a3 + x1 + x2 + r) < 1)
    (hlamQ : (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r) + (a3 + x1 + x2 + r) < lam1)
    (hlamHalf : 1 / 2 < lam1) :
    let q1 := a1 + x2 + x3 + r
    let q2 := a2 + x1 + x3 + r
    let q3 := a3 + x1 + x2 + r
    let Q := q1 + q2 + q3
    p0 / (lam1 + 2 - Q) +
    a1 / (lam1 + 1 + q1 - q2 - q3) + a2 / (lam1 + 1 + q2 - q1 - q3) + a3 / (lam1 + 1 + q3 - q1 - q2) +
    x3 / (lam1 + q1 + q2 - q3) + x2 / (lam1 + q1 + q3 - q2) + x1 / (lam1 + q2 + q3 - q1) ≤ 3 / 4 := by
  intro q1 q2 q3 Q
  let M := max (1 / 2) Q
  let s := M - Q
  have hs0 : 0 ≤ s := by dsimp [s, M]; exact sub_nonneg.mpr (le_max_right _ _)
  have hMlt : M < lam1 := max_lt hlamHalf hlamQ
  have hq12pos : 0 < q1 + q2 := by dsimp [q1, q2, q3, Q] at *; linarith
  have hscale : ∀ p b : ℝ, 0 ≤ p → 0 < Q + b → Q + b ≤ 2 →
      p / (lam1 + b) ≤ (2 / (2 + s)) * (p / (Q + b)) := by
    intro p b hp hQbpos hQble
    have h1 : Q + b + s < lam1 + b := by dsimp [s]; linarith
    have h2 : p / (lam1 + b) ≤ p / (Q + b + s) :=
      div_le_div_of_nonneg_left hp (by linarith) h1.le
    have h3 : p / (Q + b + s) ≤ (2 / (2 + s)) * (p / (Q + b)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (by positivity)]
      have hps : 0 ≤ p * s := mul_nonneg hp hs0
      nlinarith
    exact le_trans h2 h3
  have hU := simplex_key_lemma hp0 ha1 ha2 ha3 hx1 hx2 hx3 hr hsum
  have hsum_le :
      p0 / (lam1 + 2 - Q) +
      a1 / (lam1 + 1 + q1 - q2 - q3) + a2 / (lam1 + 1 + q2 - q1 - q3) + a3 / (lam1 + 1 + q3 - q1 - q2) +
      x3 / (lam1 + q1 + q2 - q3) + x2 / (lam1 + q1 + q3 - q2) + x1 / (lam1 + q2 + q3 - q1)
      ≤ (2 / (2 + s)) * simplexU p0 a1 a2 a3 x1 x2 x3 r := by
    unfold simplexU; dsimp only
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
    have t0 := hscale p0 (2 - Q) hp0 (by ring_nf; norm_num) (by ring_nf; norm_num)
    have t1 := hscale a1 (1 + q1 - q2 - q3) ha1 (by dsimp [Q, q1]; linarith) (by dsimp [Q, q1] at *; linarith)
    have t2 := hscale a2 (1 + q2 - q1 - q3) ha2 (by dsimp [Q, q2]; linarith) (by dsimp [Q, q2] at *; linarith)
    have t3 := hscale a3 (1 + q3 - q1 - q2) ha3 (by dsimp [Q, q3]; linarith) (by dsimp [Q, q3] at *; linarith)
    have tx3 := hscale x3 (q1 + q2 - q3) hx3 (by dsimp [Q, q1, q2, q3] at *; linarith)
      (by dsimp [Q, q1, q2, q3] at *; linarith)
    have tx2 := hscale x2 (q1 + q3 - q2) hx2 (by dsimp [Q, q1, q2, q3] at *; linarith)
      (by dsimp [Q, q1, q2, q3] at *; linarith)
    have tx1 := hscale x1 (q2 + q3 - q1) hx1 (by dsimp [Q, q1, q2, q3] at *; linarith)
      (by dsimp [Q, q1, q2, q3] at *; linarith)
    have e0 : lam1 + (2 - Q) = lam1 + 2 - Q := by ring
    have e0' : Q + (2 - Q) = 2 := by ring
    have e1 : lam1 + (1 + q1 - q2 - q3) = lam1 + 1 + q1 - q2 - q3 := by ring
    have e1' : Q + (1 + q1 - q2 - q3) = 1 + 2 * q1 := by dsimp [Q]; ring
    have e2 : lam1 + (1 + q2 - q1 - q3) = lam1 + 1 + q2 - q1 - q3 := by ring
    have e2' : Q + (1 + q2 - q1 - q3) = 1 + 2 * q2 := by dsimp [Q]; ring
    have e3 : lam1 + (1 + q3 - q1 - q2) = lam1 + 1 + q3 - q1 - q2 := by ring
    have e3' : Q + (1 + q3 - q1 - q2) = 1 + 2 * q3 := by dsimp [Q]; ring
    have ex3 : lam1 + (q1 + q2 - q3) = lam1 + q1 + q2 - q3 := by ring
    have ex3' : Q + (q1 + q2 - q3) = 2 * (q1 + q2) := by dsimp [Q]; ring
    have ex2 : lam1 + (q1 + q3 - q2) = lam1 + q1 + q3 - q2 := by ring
    have ex2' : Q + (q1 + q3 - q2) = 2 * (q1 + q3) := by dsimp [Q]; ring
    have ex1 : lam1 + (q2 + q3 - q1) = lam1 + q2 + q3 - q1 := by ring
    have ex1' : Q + (q2 + q3 - q1) = 2 * (q2 + q3) := by dsimp [Q]; ring
    rw [e0, e0'] at t0; rw [e1, e1'] at t1; rw [e2, e2'] at t2; rw [e3, e3'] at t3
    rw [ex3, ex3'] at tx3; rw [ex2, ex2'] at tx2; rw [ex1, ex1'] at tx1
    linarith
  have hbound : (2 / (2 + s)) * (7 / 8 - Q / 4) ≤ 3 / 4 := by
    by_cases hQh : 1 / 2 ≤ Q
    · have hs_eq : s = 0 := by dsimp [s, M]; rw [max_eq_right hQh]; ring
      have h20 : (2 : ℝ) / (2 + 0) = 1 := by norm_num
      rw [hs_eq, h20, one_mul]; linarith
    · push Not at hQh
      have hs_eq : s = 1 / 2 - Q := by dsimp [s, M]; rw [max_eq_left hQh.le]
      have hQ_eq : 7 / 8 - Q / 4 = (3 + s) / 4 := by rw [hs_eq]; ring
      rw [hQ_eq, div_mul_div_comm, div_le_iff₀ (by positivity)]
      nlinarith
  calc _ ≤ (2 / (2 + s)) * simplexU p0 a1 a2 a3 x1 x2 x3 r := hsum_le
    _ ≤ (2 / (2 + s)) * (7 / 8 - Q / 4) :=
          mul_le_mul_of_nonneg_left hU (div_nonneg (by norm_num) (by linarith))
    _ ≤ 3 / 4 := hbound

/-- **Step 4 Part 2 (`0 < u ≤ 4r`)**: endpoint maximization of concave quadratic denominators
plus mass transfer `p → p'` gives `S(p, u) ≤ U(p') ≤ 7/8 < 1`. -/
theorem step4_S_lt_one {p0 a1 a2 a3 x1 x2 x3 r u : ℝ}
    (hp0 : 0 ≤ p0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hr : 0 < r)
    (hsum : p0 + a1 + a2 + a3 + x1 + x2 + x3 + r = 1)
    (hq12 : a1 + x2 + x3 + r ≤ a2 + x1 + x3 + r)
    (hq23 : a2 + x1 + x3 + r ≤ a3 + x1 + x2 + r)
    (hq3h : a3 + x1 + x2 + r ≤ 1 / 2)
    (hq12_half : (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r) < 1 / 2)
    (hpoly : a3 + x1 + x2 + r ≤ (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r))
    (hQlt : (a1 + x2 + x3 + r) + (a2 + x1 + x3 + r) + (a3 + x1 + x2 + r) < 1)
    (hu0 : 0 < u) (hu4r : u ≤ 4 * r) :
    secularS p0 a1 a2 a3 x1 x2 x3 r u < 1 := by
  let q1 := a1 + x2 + x3 + r
  let q2 := a2 + x1 + x3 + r
  let q3 := a3 + x1 + x2 + r
  let Q := q1 + q2 + q3
  let p0' := p0 + r
  let q1' := q1 - r
  let q2' := q2 - r
  let q3' := q3 - r
  have hr4 : r < 1 / 4 := by linarith
  have h1_2r : 1 / 2 < 1 - 2 * r := by linarith
  have hp0'_le : p0' ≤ 1 := by dsimp [p0']; linarith
  have hq1_le : q1 ≤ 1 / 2 := by dsimp [q1]; linarith
  have hq2_le : q2 ≤ 1 / 2 := by dsimp [q2]; linarith
  have hconcave : ∀ A B : ℝ, 0 < A - 4 * r → 0 < B →
      min (A * B) ((A - 4 * r) * (B + 4 * r)) ≤ (A - u) * (B + u) := by
    intro A B hA hB
    have hdiff : (A - u) * (B + u) -
        ((1 - u / (4 * r)) * (A * B) + (u / (4 * r)) * ((A - 4 * r) * (B + 4 * r))) =
        u * (4 * r - u) := by field_simp; ring
    have h0 : 0 ≤ u / (4 * r) := div_nonneg hu0.le (by linarith)
    have h1 : u / (4 * r) ≤ 1 := (div_le_one (by linarith)).mpr hu4r
    have hge : (1 - u / (4 * r)) * (A * B) + (u / (4 * r)) * ((A - 4 * r) * (B + 4 * r)) ≤
        (A - u) * (B + u) := by nlinarith
    have hmin : min (A * B) ((A - 4 * r) * (B + 4 * r)) ≤
        (1 - u / (4 * r)) * (A * B) + (u / (4 * r)) * ((A - 4 * r) * (B + 4 * r)) := by
      have hm1 := min_le_left (A * B) ((A - 4 * r) * (B + 4 * r))
      have hm2 := min_le_right (A * B) ((A - 4 * r) * (B + 4 * r))
      nlinarith
    exact le_trans hmin hge
  have hend : ∀ p A B R : ℝ, 0 ≤ p → 0 < A - 4 * r → 0 < B →
      p * B / (A * B) ≤ R → p * B / ((A - 4 * r) * (B + 4 * r)) ≤ R →
      p * B / ((A - u) * (B + u)) ≤ R := by
    intro p A B R hp hA4 hB h0 h4
    have hApos : 0 < A := by linarith
    have hm := hconcave A B hA4 hB
    rcases le_total (A * B) ((A - 4 * r) * (B + 4 * r)) with hle | hle
    · rw [min_eq_left hle] at hm
      exact le_trans (div_le_div_of_nonneg_left (mul_nonneg hp hB.le) (mul_pos hApos hB) hm) h0
    · rw [min_eq_right hle] at hm
      exact le_trans (div_le_div_of_nonneg_left (mul_nonneg hp hB.le) (mul_pos hA4 (by linarith)) hm) h4
  -- (1) Weight 0 term
  have t0 : p0 * (3 - 2 * Q) / ((2 - u) * (3 - 2 * Q + u)) ≤ p0' / 2 := by
    apply hend p0 2 (3 - 2 * Q) (p0' / 2) hp0 (by linarith) (by linarith)
    · have hne : 3 - 2 * Q ≠ 0 := by linarith
      have : p0 * (3 - 2 * Q) / (2 * (3 - 2 * Q)) = p0 / 2 := by field_simp
      rw [this]; dsimp [p0']; linarith
    · have hQ3r : 3 * r ≤ Q := by dsimp [Q, q1, q2, q3]; linarith
      have h1 : (3 - 2 * Q) / (3 - 2 * Q + 4 * r) ≤ 3 * (1 - 2 * r) / (3 - 2 * r) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have h2 : p0 * (3 - 2 * Q) / ((2 - 4 * r) * (3 - 2 * Q + 4 * r)) =
          (p0 / (2 * (1 - 2 * r))) * ((3 - 2 * Q) / (3 - 2 * Q + 4 * r)) := by
        rw [div_mul_div_comm]; congr 1; ring
      rw [h2]
      calc (p0 / (2 * (1 - 2 * r))) * ((3 - 2 * Q) / (3 - 2 * Q + 4 * r))
          ≤ (p0 / (2 * (1 - 2 * r))) * (3 * (1 - 2 * r) / (3 - 2 * r)) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg hp0 (by linarith))
        _ = 3 * (p0' - r) / (2 * (3 - 2 * r)) := by
              have hne1 : 1 - 2 * r ≠ 0 := by linarith
              have hne2 : 3 - 2 * r ≠ 0 := by linarith
              dsimp [p0']; field_simp; ring
        _ ≤ p0' / 2 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  -- (2) Weight 1 helper
  have hwt1 : ∀ a qi qj qk : ℝ, 0 ≤ a → r ≤ qi → r ≤ qj → r ≤ qk → qj + qk < 1 →
      a * (2 - 2 * qj - 2 * qk) / ((1 + 2 * qi - u) * (2 - 2 * qj - 2 * qk + u)) ≤
      a / (1 + 2 * (qi - r)) := by
    intro a qi qj qk ha hri hrj hrk hjk
    have hqi' : 0 ≤ qi - r := by linarith
    apply hend a (1 + 2 * qi) (2 - 2 * qj - 2 * qk) (a / (1 + 2 * (qi - r))) ha
      (by linarith) (by linarith)
    · have hne : 2 - 2 * qj - 2 * qk ≠ 0 := by linarith
      have hne2 : 1 + 2 * qi ≠ 0 := by linarith
      have : a * (2 - 2 * qj - 2 * qk) / ((1 + 2 * qi) * (2 - 2 * qj - 2 * qk)) =
          a / (1 + 2 * qi) := by rw [mul_div_mul_right _ _ hne]
      rw [this]
      exact div_le_div_of_nonneg_left ha (by linarith) (by linarith)
    · have h1 : (2 - 2 * qj - 2 * qk) / (2 - 2 * qj - 2 * qk + 4 * r) ≤ 1 - 2 * r := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h2 : a * (2 - 2 * qj - 2 * qk) / ((1 + 2 * qi - 4 * r) * (2 - 2 * qj - 2 * qk + 4 * r)) =
          (a / (1 - 2 * r + 2 * (qi - r))) * ((2 - 2 * qj - 2 * qk) / (2 - 2 * qj - 2 * qk + 4 * r)) := by
        rw [div_mul_div_comm]; congr 1; ring
      rw [h2]
      calc (a / (1 - 2 * r + 2 * (qi - r))) * ((2 - 2 * qj - 2 * qk) / (2 - 2 * qj - 2 * qk + 4 * r))
          ≤ (a / (1 - 2 * r + 2 * (qi - r))) * (1 - 2 * r) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg ha (by linarith))
        _ ≤ a / (1 + 2 * (qi - r)) := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
              have haq : 0 ≤ a * (qi - r) := mul_nonneg ha hqi'
              nlinarith
  have t1 : a1 * (2 - 2 * q2 - 2 * q3) / ((1 + 2 * q1 - u) * (2 - 2 * q2 - 2 * q3 + u)) ≤
      a1 / (1 + 2 * q1') :=
    hwt1 a1 q1 q2 q3 ha1 (by dsimp [q1]; linarith) (by dsimp [q2]; linarith)
      (by dsimp [q3]; linarith) (by dsimp [q1, q2, q3] at *; linarith)
  have t2 : a2 * (2 - 2 * q1 - 2 * q3) / ((1 + 2 * q2 - u) * (2 - 2 * q1 - 2 * q3 + u)) ≤
      a2 / (1 + 2 * q2') :=
    hwt1 a2 q2 q1 q3 ha2 (by dsimp [q2]; linarith) (by dsimp [q1]; linarith)
      (by dsimp [q3]; linarith) (by dsimp [q1, q2, q3] at *; linarith)
  have t3 : a3 * (2 - 2 * q1 - 2 * q2) / ((1 + 2 * q3 - u) * (2 - 2 * q1 - 2 * q2 + u)) ≤
      a3 / (1 + 2 * q3') :=
    hwt1 a3 q3 q1 q2 ha3 (by dsimp [q3]; linarith) (by dsimp [q1]; linarith)
      (by dsimp [q2]; linarith) (by dsimp [q1, q2] at *; linarith)
  -- (3) Weight 2 helper
  have hwt2 : ∀ x qi qj qk : ℝ, 0 ≤ x → x ≤ qi - r → x ≤ qj - r → qk ≤ 1 / 2 →
      x * (1 - 2 * qk) / ((2 * (qi + qj) - u) * (1 - 2 * qk + u)) ≤
      x / (2 * ((qi - r) + (qj - r))) := by
    intro x qi qj qk hx hxi hxj hqk
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hden' : 0 < 2 * ((qi - r) + (qj - r)) := by linarith
    have hden_ge : 2 * ((qi - r) + (qj - r)) ≤ 2 * (qi + qj) - u := by linarith
    have hfrac1 : (1 - 2 * qk) / (1 - 2 * qk + u) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have heq : x * (1 - 2 * qk) / ((2 * (qi + qj) - u) * (1 - 2 * qk + u)) =
        (x / (2 * (qi + qj) - u)) * ((1 - 2 * qk) / (1 - 2 * qk + u)) := by
      rw [div_mul_div_comm]
    rw [heq]
    calc (x / (2 * (qi + qj) - u)) * ((1 - 2 * qk) / (1 - 2 * qk + u))
        ≤ (x / (2 * (qi + qj) - u)) * 1 :=
            mul_le_mul_of_nonneg_left hfrac1 (div_nonneg hx (by linarith))
      _ = x / (2 * (qi + qj) - u) := mul_one _
      _ ≤ x / (2 * ((qi - r) + (qj - r))) := div_le_div_of_nonneg_left hx hden' hden_ge
  have tx3 : x3 * (1 - 2 * q3) / ((2 * (q1 + q2) - u) * (1 - 2 * q3 + u)) ≤
      x3 / (2 * (q1' + q2')) :=
    hwt2 x3 q1 q2 q3 hx3 (by dsimp [q1]; linarith) (by dsimp [q2]; linarith) hq3h
  have tx2 : x2 * (1 - 2 * q2) / ((2 * (q1 + q3) - u) * (1 - 2 * q2 + u)) ≤
      x2 / (2 * (q1' + q3')) :=
    hwt2 x2 q1 q3 q2 hx2 (by dsimp [q1]; linarith) (by dsimp [q3]; linarith) hq2_le
  have tx1 : x1 * (1 - 2 * q1) / ((2 * (q2 + q3) - u) * (1 - 2 * q1 + u)) ≤
      x1 / (2 * (q2' + q3')) :=
    hwt2 x1 q2 q3 q1 hx1 (by dsimp [q2]; linarith) (by dsimp [q3]; linarith) hq1_le
  have hU' := simplex_key_lemma (p0 := p0') (a1 := a1) (a2 := a2) (a3 := a3)
    (x1 := x1) (x2 := x2) (x3 := x3) (r := 0)
    (by dsimp [p0']; linarith) ha1 ha2 ha3 hx1 hx2 hx3 (le_refl 0)
    (by dsimp [p0']; linarith)
  have hS_le_U' : secularS p0 a1 a2 a3 x1 x2 x3 r u ≤ simplexU p0' a1 a2 a3 x1 x2 x3 0 := by
    unfold secularS simplexU
    have eq1 : a1 + x2 + x3 + 0 = q1' := by dsimp [q1', q1]; ring
    have eq2 : a2 + x1 + x3 + 0 = q2' := by dsimp [q2', q2]; ring
    have eq3 : a3 + x1 + x2 + 0 = q3' := by dsimp [q3', q3]; ring
    dsimp only
    rw [eq1, eq2, eq3]
    linarith
  have hQ'_nn : 0 ≤ (a1 + x2 + x3 + 0) + (a2 + x1 + x3 + 0) + (a3 + x1 + x2 + 0) := by linarith
  linarith

end AlgebraicCoreTheorem32

end ThreeQubitMajorization
