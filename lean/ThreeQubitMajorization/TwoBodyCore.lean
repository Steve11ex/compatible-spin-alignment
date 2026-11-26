import ThreeQubitMajorization.Basic
import ThreeQubitMajorization.SimplexKeyLemma

/-!
# Elementary Proof of Theorem 3.2 (Maximally Mixed Three-Qubit Trace Bound & Majorization)

This module formalizes **Theorem 3.2**: for every three-qubit density matrix `ρ`,
* `Tr((X₃(ρ) - I₈)_+) ≤ 2` (`X3_posTrace_le_two`), and
* `X₃(ρ) ≺ X₃(|000⟩⟨000|)` (`X3_majorizes`).

The proof follows Steps 1–4 of the paper, incorporating two lean-inspired simplifications:
1. A direct 8-line Cauchy–Schwarz proof of the qubit polygon inequality `q₃ ≤ q₁ + q₂`
   from orthogonality of the two qubit-3 slices of `|ψ⟩`.
2. Direct eigenvector secular equations (avoiding determinant formulas) combined with the
   unconditional bound `λ₁ > max(Q, 1 - Q) ≥ max(1/2, Q)` in Step 4.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix Finset

namespace ThreeQubitMajorization

lemma isHermitian_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Matrix n n ℂ) :
    (U * A * Uᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

lemma posTrace_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    posTrace hA = posTrace hB := by
  subst h; rfl

lemma kyFanSum_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (k : ℕ) :
    kyFanSum hA k = kyFanSum hB k := by
  subst h; rfl

section Step1SpinFlip

lemma pauliY_hermitian : pauliYᴴ = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_transpose : pauliYᵀ = -pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

lemma pauliY_conj_transpose_eq_one_sub {σ : Matrix Q1 Q1 ℂ} (htr : σ.trace = 1) :
    pauliY * σᵀ * pauliY = 1 - σ := by
  have htr' : σ 0 0 + σ 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using htr
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [pauliY, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
  (ring_nf; simp only [Complex.I_sq]) <;>
  first | ring1 | linear_combination htr'

lemma kron3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix Q1 Q1 ℂ) :
    kron3 A₁ B₁ C₁ * kron3 A₂ B₂ C₂ = kron3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  simp only [kron3, ← Matrix.mul_kronecker_mul]

lemma kron3_conjTranspose (A B C : Matrix Q1 Q1 ℂ) :
    (kron3 A B C)ᴴ = kron3 Aᴴ Bᴴ Cᴴ := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp [kron3, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, mul_assoc]

lemma kron3_transpose (A B C : Matrix Q1 Q1 ℂ) :
    (kron3 A B C)ᵀ = kron3 Aᵀ Bᵀ Cᵀ := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp [kron3, Matrix.transpose_apply, Matrix.kroneckerMap_apply]

lemma kron3_one : kron3 (1 : Matrix Q1 Q1 ℂ) 1 1 = 1 := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp [kron3, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k = k' <;> simp [h1, h2, h3]

lemma YYY_hermitian : YYYᴴ = YYY := by
  rw [YYY, kron3_conjTranspose, pauliY_hermitian]

lemma YYY_sq : YYY * YYY = 1 := by
  rw [YYY, kron3_mul, pauliY_sq, kron3_one]

lemma YYY_transpose : YYYᵀ = -YYY := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [YYY, kron3, Matrix.transpose_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply]
  have h : ∀ a b : Q1, pauliY b a = -pauliY a b := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [pauliY]
  rw [h i i', h j j', h k k']; ring

lemma spinFlip_isHermitian {M : Matrix Q3 Q3 ℂ} (hM : M.IsHermitian) :
    (spinFlip M).IsHermitian := by
  rw [Matrix.IsHermitian, spinFlip, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    YYY_hermitian, Matrix.mul_assoc]
  have hMT : (Mᵀ)ᴴ = Mᵀ := by
    ext i j
    have h := congr_fun (congr_fun hM j) i
    simpa [Matrix.conjTranspose_apply] using h
  rw [hMT]

lemma posTrace_spinFlip {M : Matrix Q3 Q3 ℂ} (hM : M.IsHermitian) :
    posTrace (spinFlip_isHermitian hM) = posTrace hM := by
  have hMT : (Mᵀ).IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    have h := congr_fun (congr_fun hM j) i
    simpa [Matrix.conjTranspose_apply] using h
  have hUU : YYYᴴ * YYY = 1 := by rw [YYY_hermitian, YYY_sq]
  have hUUs : YYY * YYYᴴ = 1 := by rw [YYY_hermitian, YYY_sq]
  have hEq : spinFlip M = YYY * Mᵀ * YYYᴴ := by rw [spinFlip, YYY_hermitian]
  have h1 := posTrace_unitary_conj hMT hUU
  have h2 := posTrace_congr (spinFlip_isHermitian hM) (isHermitian_conj_unitary hMT YYY) hEq
  rw [h2, h1, posTrace_transpose hM]

lemma spinFlip_invol (M : Matrix Q3 Q3 ℂ) : spinFlip (spinFlip M) = M := by
  simp only [spinFlip, Matrix.transpose_mul, Matrix.transpose_transpose, YYY_transpose,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  calc YYY * (YYY * (M * YYY)) * YYY
      = (YYY * YYY) * M * (YYY * YYY) := by simp [Matrix.mul_assoc]
    _ = M := by rw [YYY_sq, Matrix.one_mul, Matrix.mul_one]

lemma spinFlip_add (A B : Matrix Q3 Q3 ℂ) : spinFlip (A + B) = spinFlip A + spinFlip B := by
  simp [spinFlip, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

lemma spinFlip_sub (A B : Matrix Q3 Q3 ℂ) : spinFlip (A - B) = spinFlip A - spinFlip B := by
  simp [spinFlip, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma spinFlip_one : spinFlip (1 : Matrix Q3 Q3 ℂ) = 1 := by
  simp [spinFlip, YYY_sq]

lemma spinFlip_smul (c : ℂ) (M : Matrix Q3 Q3 ℂ) : spinFlip (c • M) = c • spinFlip M := by
  simp [spinFlip]

lemma spinFlip_kron3 (A B C : Matrix Q1 Q1 ℂ) :
    spinFlip (kron3 A B C) = kron3 (pauliY * Aᵀ * pauliY) (pauliY * Bᵀ * pauliY) (pauliY * Cᵀ * pauliY) := by
  simp only [spinFlip, YYY, kron3_transpose, kron3_mul]

lemma rho1_trace {ρ : Matrix Q3 Q3 ℂ} (htr : ρ.trace = 1) : (rho1 ρ).trace = 1 := by
  simpa [Matrix.trace, Matrix.diag_apply, rho1, Fintype.sum_prod_type] using htr

lemma rho2_trace {ρ : Matrix Q3 Q3 ℂ} (htr : ρ.trace = 1) : (rho2 ρ).trace = 1 := by
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag_apply, rho2, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma rho3_trace {ρ : Matrix Q3 Q3 ℂ} (htr : ρ.trace = 1) : (rho3 ρ).trace = 1 := by
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag_apply, rho3, Matrix.of_apply, Fintype.sum_prod_type]
  trans ∑ i : Q1, ∑ k : Q1, ∑ j : Q1, ρ (i, j, k) (i, j, k)
  · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma spinFlip_S1 {ρ : Matrix Q3 Q3 ℂ} (htr : ρ.trace = 1) :
    spinFlip (S1 ρ) = (3 : ℂ) • 1 - S1 ρ := by
  have h1 : pauliY * (1 : Matrix Q1 Q1 ℂ)ᵀ * pauliY = 1 := by simp [pauliY_sq]
  have hr1 := pauliY_conj_transpose_eq_one_sub (rho1_trace htr)
  have hr2 := pauliY_conj_transpose_eq_one_sub (rho2_trace htr)
  have hr3 := pauliY_conj_transpose_eq_one_sub (rho3_trace htr)
  rw [S1, spinFlip_add, spinFlip_add, spinFlip_kron3, spinFlip_kron3, spinFlip_kron3,
    h1, hr1, hr2, hr3]
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp [S1, kron3, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
  simp [hi, hj, hk] <;> ring

lemma isHermitian_vecMulVec_self {n : Type*} [Fintype n] [DecidableEq n] (ψ : n → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

lemma posSemidef_vecMulVec_self {n : Type*} [Fintype n] [DecidableEq n] (ψ : n → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_vecMulVec_self ψ, fun z => ?_⟩
  have h : star z ⬝ᵥ (Matrix.vecMulVec ψ (star ψ) *ᵥ z) =
      star (star ψ ⬝ᵥ z) * (star ψ ⬝ᵥ z) := by
    simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, RCLike.star_def, mul_comm, Complex.mul_conj]
  exact Complex.nonneg_iff.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩

lemma posTrace_vecMulVec_unit {n : Type*} [Fintype n] [DecidableEq n] (ψ : n → ℂ)
    (hnorm : ∑ ξ : n, ψ ξ * star (ψ ξ) = 1) :
    posTrace (isHermitian_vecMulVec_self ψ) = 1 := by
  have hpsd := posSemidef_vecMulVec_self ψ
  have htr : (Matrix.vecMulVec ψ (star ψ)).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using hnorm
  have hpos : posTrace hpsd.isHermitian = Complex.re (Matrix.vecMulVec ψ (star ψ)).trace := by
    rw [posTrace, re_trace_eq_sum_eigenvalues hpsd.isHermitian]
    exact Finset.sum_congr rfl fun i _ => max_eq_left (hpsd.eigenvalues_nonneg i)
  rw [hpos, htr, Complex.one_re]

lemma isHermitian_tr1 {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.IsHermitian) : (tr1 ρ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext ⟨j, k⟩ ⟨j', k'⟩
  simp only [tr1, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congr_fun (congr_fun hρ (i, j, k)) (i, j', k')
  simpa [Matrix.conjTranspose_apply] using h

lemma isHermitian_tr2 {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.IsHermitian) : (tr2 ρ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [tr2, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congr_fun (congr_fun hρ (i, j, k)) (i', j, k')
  simpa [Matrix.conjTranspose_apply] using h

lemma isHermitian_tr3 {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.IsHermitian) : (tr3 ρ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [tr3, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun hρ (i, j, k)) (i', j', k)
  simpa [Matrix.conjTranspose_apply] using h

lemma isHermitian_rho1 {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.IsHermitian) : (rho1 ρ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i i'
  simp only [rho1, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun hρ (i, j, k)) (i', j, k)
  simpa [Matrix.conjTranspose_apply] using h

lemma isHermitian_rho2 {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.IsHermitian) : (rho2 ρ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext j j'
  simp only [rho2, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun hρ (i, j, k)) (i, j', k)
  simpa [Matrix.conjTranspose_apply] using h

lemma isHermitian_rho3 {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.IsHermitian) : (rho3 ρ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext k k'
  simp only [rho3, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := congr_fun (congr_fun hρ (i, j, k)) (i, j, k')
  simpa [Matrix.conjTranspose_apply] using h

lemma isHermitian_X3 {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.IsHermitian) : (X3 ρ).IsHermitian := by
  have h1 : (embed1 1 (tr1 ρ)).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    simp only [embed1, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      star_mul']
    have ht := congr_fun (congr_fun (isHermitian_tr1 hρ) (j, k)) (j', k')
    simp only [Matrix.conjTranspose_apply] at ht
    by_cases hi : i = i' <;> simp [hi, Ne.symm, ht]
  have h2 : (embed2 (tr2 ρ) 1).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    simp only [embed2, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, star_mul']
    have ht := congr_fun (congr_fun (isHermitian_tr2 hρ) (i, k)) (i', k')
    simp only [Matrix.conjTranspose_apply] at ht
    by_cases hj : j = j' <;> simp [hj, Ne.symm, ht]
  have h3 : (embed3 (tr3 ρ) 1).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    simp only [embed3, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, star_mul']
    have ht := congr_fun (congr_fun (isHermitian_tr3 hρ) (i, j)) (i', j')
    simp only [Matrix.conjTranspose_apply] at ht
    by_cases hk : k = k' <;> simp [hk, Ne.symm, ht]
  exact (h1.add h2).add h3

lemma isHermitian_S1 {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.IsHermitian) : (S1 ρ).IsHermitian := by
  have h1 : (kron3 (rho1 ρ) 1 1).IsHermitian := by
    rw [Matrix.IsHermitian, kron3_conjTranspose, isHermitian_rho1 hρ, Matrix.conjTranspose_one]
  have h2 : (kron3 1 (rho2 ρ) 1).IsHermitian := by
    rw [Matrix.IsHermitian, kron3_conjTranspose, isHermitian_rho2 hρ, Matrix.conjTranspose_one]
  have h3 : (kron3 1 1 (rho3 ρ)).IsHermitian := by
    rw [Matrix.IsHermitian, kron3_conjTranspose, isHermitian_rho3 hρ, Matrix.conjTranspose_one]
  exact (h1.add h2).add h3

/-- **Step 1 Reduction**: `Tr((X₃(|ψ⟩⟨ψ|) - I₈)_+) ≤ 1 + Tr((I₈ - S₁(|ψ⟩⟨ψ|) + |ψ⟩⟨ψ|)_+)`. -/
theorem step1_spin_flip_reduce (ψ : Q3 → ℂ) (hnorm : ∑ ξ : Q3, ψ ξ * star (ψ ξ) = 1) :
    let ρ := Matrix.vecMulVec ψ (star ψ)
    posTrace ((isHermitian_X3 (isHermitian_vecMulVec_self ψ)).sub Matrix.isHermitian_one) ≤
      1 + posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ))).add
            (isHermitian_vecMulVec_self ψ)) := by
  intro ρ
  have hρH : ρ.IsHermitian := isHermitian_vecMulVec_self ψ
  have hρtr : ρ.trace = 1 := by
    simpa [ρ, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using hnorm
  have hwid := wootters_spin_flip_identity ψ hnorm
  have hB1 : (spinFlip ρ + S1 ρ - (2 : ℂ) • 1).IsHermitian := by
    have h2 : ((2 : ℂ) • (1 : Matrix Q3 Q3 ℂ)).IsHermitian := by
      simpa [Complex.real_smul] using isHermitian_real_smul (Matrix.isHermitian_one (n := Q3)) (2 : ℝ)
    exact ((spinFlip_isHermitian hρH).add (isHermitian_S1 hρH)).sub h2
  have hEq : X3 ρ - 1 = ρ + (spinFlip ρ + S1 ρ - (2 : ℂ) • 1) := by
    rw [hwid]; abel
  have hsplit : posTrace ((isHermitian_X3 hρH).sub Matrix.isHermitian_one) ≤
      posTrace hρH + posTrace hB1 := by
    have h := posTrace_add_le hρH hB1
    convert h using 1
    congr 1
  have hflip : spinFlip (spinFlip ρ + S1 ρ - (2 : ℂ) • 1) = 1 - S1 ρ + ρ := by
    rw [spinFlip_sub, spinFlip_add, spinFlip_invol, spinFlip_S1 hρtr, spinFlip_smul, spinFlip_one]
    ext i j; simp; ring
  have hpt_flip : posTrace hB1 =
      posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 hρH)).add hρH) := by
    rw [← posTrace_spinFlip hB1]
    congr 1
  rw [posTrace_vecMulVec_unit ψ hnorm, hpt_flip] at hsplit
  exact hsplit

end Step1SpinFlip

section Step2LocalAndPolygon

lemma rho1_posSemidef {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.PosSemidef) : (rho1 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rho1 hρ.isHermitian, fun x => ?_⟩
  have h : star x ⬝ᵥ (rho1 ρ *ᵥ x) =
      ∑ j : Q1, ∑ k : Q1,
        star (fun p : Q3 => if p.2 = (j, k) then x p.1 else 0) ⬝ᵥ
          (ρ *ᵥ fun p : Q3 => if p.2 = (j, k) then x p.1 else 0) := by
    simp only [dotProduct, mulVec, rho1, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
    have hinner : ∀ j k : Q1,
        (∑ i : Q1, ∑ j1 : Q1, ∑ k1 : Q1,
          star (if (j1, k1) = (j, k) then x i else 0) *
            ∑ i' : Q1, ∑ j2 : Q1, ∑ k2 : Q1,
              ρ (i, j1, k1) (i', j2, k2) * (if (j2, k2) = (j, k) then x i' else 0)) =
        ∑ i : Q1, ∑ i' : Q1, star (x i) * ρ (i, j, k) (i', j, k) * x i' := by
      intro j k
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single k]
            · simp [mul_assoc]
            · intro k2 _ hne; simp [hne]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          · intro j2 _ hne; simp [hne]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k1 _ hne; simp [hne]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j1 _ hne; simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner]
    trans ∑ i : Q1, ∑ i' : Q1, ∑ j : Q1, ∑ k : Q1, star (x i) * ρ (i, j, k) (i', j, k) * x i'
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i' _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i' _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

lemma rho2_posSemidef {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.PosSemidef) : (rho2 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rho2 hρ.isHermitian, fun x => ?_⟩
  have h : star x ⬝ᵥ (rho2 ρ *ᵥ x) =
      ∑ i : Q1, ∑ k : Q1,
        star (fun p : Q3 => if p.1 = i ∧ p.2.2 = k then x p.2.1 else 0) ⬝ᵥ
          (ρ *ᵥ fun p : Q3 => if p.1 = i ∧ p.2.2 = k then x p.2.1 else 0) := by
    simp only [dotProduct, mulVec, rho2, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
    have hinner : ∀ i k : Q1,
        (∑ i1 : Q1, ∑ j : Q1, ∑ k1 : Q1,
          star (if i1 = i ∧ k1 = k then x j else 0) *
            ∑ i2 : Q1, ∑ j' : Q1, ∑ k2 : Q1,
              ρ (i1, j, k1) (i2, j', k2) * (if i2 = i ∧ k2 = k then x j' else 0)) =
        ∑ j : Q1, ∑ j' : Q1, star (x j) * ρ (i, j, k) (i, j', k) * x j' := by
      intro i k
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single k]
        · simp only [and_self, ↓reduceIte, Finset.mul_sum]
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_eq_single k]
            · simp [mul_assoc]
            · intro k2 _ hne; simp [hne]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          · intro i2 _ hne; simp [hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k1 _ hne; simp [hne]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro i1 _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    trans ∑ j : Q1, ∑ j' : Q1, ∑ i : Q1, ∑ k : Q1, star (x j) * ρ (i, j, k) (i, j', k) * x j'
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j' _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j' _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

lemma rho3_posSemidef {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.PosSemidef) : (rho3 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rho3 hρ.isHermitian, fun x => ?_⟩
  have h : star x ⬝ᵥ (rho3 ρ *ᵥ x) =
      ∑ i : Q1, ∑ j : Q1,
        star (fun p : Q3 => if p.1 = i ∧ p.2.1 = j then x p.2.2 else 0) ⬝ᵥ
          (ρ *ᵥ fun p : Q3 => if p.1 = i ∧ p.2.1 = j then x p.2.2 else 0) := by
    simp only [dotProduct, mulVec, rho3, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
    have hinner : ∀ i j : Q1,
        (∑ i1 : Q1, ∑ j1 : Q1, ∑ k : Q1,
          star (if i1 = i ∧ j1 = j then x k else 0) *
            ∑ i2 : Q1, ∑ j2 : Q1, ∑ k' : Q1,
              ρ (i1, j1, k) (i2, j2, k') * (if i2 = i ∧ j2 = j then x k' else 0)) =
        ∑ k : Q1, ∑ k' : Q1, star (x k) * ρ (i, j, k) (i, j, k') * x k' := by
      intro i j
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [and_self, ↓reduceIte, Finset.mul_sum]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · refine Finset.sum_congr rfl fun k' _ => by simp [mul_assoc]
            · intro j2 _ hne; simp [hne]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro i2 _ hne; simp [hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro j1 _ hne; simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro i1 _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    trans ∑ k : Q1, ∑ k' : Q1, ∑ i : Q1, ∑ j : Q1, star (x k) * ρ (i, j, k) (i, j, k') * x k'
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun k' _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun k' _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

/-- Any single-qubit density matrix can be unitarily diagonalized as `diag(1 - q, q)` with
`0 ≤ q ≤ 1/2`. -/
lemma qubit_diag_unitary {σ : Matrix Q1 Q1 ℂ} (hσ : IsDensityMatrix σ) :
    ∃ (U : Matrix Q1 Q1 ℂ) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 / 2 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      U * σ * Uᴴ = diagonal ![(1 - q : ℂ), (q : ℂ)] := by
  let hH := hσ.1.isHermitian
  let V : Matrix Q1 Q1 ℂ := hH.eigenvectorUnitary
  have hVV : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hVVs : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag : Vᴴ * σ * V = diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    simpa [V, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have h0 : 0 ≤ hH.eigenvalues 0 := hσ.1.eigenvalues_nonneg 0
  have h1 : 0 ≤ hH.eigenvalues 1 := hσ.1.eigenvalues_nonneg 1
  have hsum : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have ht := re_trace_eq_sum_eigenvalues hH
    rw [hσ.2, Complex.one_re, Fin.sum_univ_two] at ht
    linarith
  by_cases hle : hH.eigenvalues 1 ≤ hH.eigenvalues 0
  · refine ⟨Vᴴ, hH.eigenvalues 1, h1, by linarith, by simpa using hVVs, by simpa using hVV, ?_⟩
    rw [Matrix.conjTranspose_conjTranspose, hdiag]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
    have : hH.eigenvalues 0 = 1 - hH.eigenvalues 1 := by linarith
    rw [this]; push_cast; rfl
  · push Not at hle
    have hXH : pauliXᴴ = pauliX := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
    have hX2 : pauliX * pauliX = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨pauliX * Vᴴ, hH.eigenvalues 0, h0, by linarith, ?_, ?_, ?_⟩
    · calc (pauliX * Vᴴ)ᴴ * (pauliX * Vᴴ)
          = V * (pauliX * pauliX) * Vᴴ := by simp [Matrix.conjTranspose_mul, hXH, Matrix.mul_assoc]
        _ = 1 := by rw [hX2, Matrix.mul_one, hVVs]
    · calc (pauliX * Vᴴ) * (pauliX * Vᴴ)ᴴ
          = pauliX * (Vᴴ * V) * pauliX := by simp [Matrix.conjTranspose_mul, hXH, Matrix.mul_assoc]
        _ = 1 := by rw [hVV, Matrix.mul_one, hX2]
    · calc (pauliX * Vᴴ) * σ * (pauliX * Vᴴ)ᴴ
          = pauliX * (Vᴴ * σ * V) * pauliX := by simp [Matrix.conjTranspose_mul, hXH, Matrix.mul_assoc]
        _ = pauliX * diagonal (fun i => (hH.eigenvalues i : ℂ)) * pauliX := by rw [hdiag]
        _ = diagonal ![(1 - hH.eigenvalues 0 : ℂ), (hH.eigenvalues 0 : ℂ)] := by
              ext i j
              fin_cases i <;> fin_cases j <;>
              simp [pauliX, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
              have : hH.eigenvalues 1 = 1 - hH.eigenvalues 0 := by linarith
              rw [this]; push_cast; rfl

/-- Local unitary equivariance of `rho1`, `rho2`, `rho3`, and `S1`. -/
lemma rho1_local_conj (U₁ U₂ U₃ : Matrix Q1 Q1 ℂ)
    (h2 : U₂ᴴ * U₂ = 1) (h3 : U₃ᴴ * U₃ = 1) (ρ : Matrix Q3 Q3 ℂ) :
    rho1 (kron3 U₁ U₂ U₃ * ρ * (kron3 U₁ U₂ U₃)ᴴ) = U₁ * rho1 ρ * U₁ᴴ := by
  have h2s : ∀ j j', ∑ b : Q1, star (U₂ b j) * U₂ b j' = if j = j' then 1 else 0 := fun j j' => by
    have h := congr_fun (congr_fun h2 j) j'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h3s : ∀ k k', ∑ c : Q1, star (U₃ c k) * U₃ c k' = if k = k' then 1 else 0 := fun k k' => by
    have h := congr_fun (congr_fun h3 k) k'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  ext a a'
  simp only [rho1, kron3, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul']
  calc ∑ b : Q1, ∑ c : Q1,
        ∑ i' : Q1, ∑ j' : Q1, ∑ k' : Q1,
          (∑ i : Q1, ∑ j : Q1, ∑ k : Q1,
            U₁ a i * (U₂ b j * U₃ c k) * ρ (i, j, k) (i', j', k')) *
          (star (U₁ a' i') * (star (U₂ b j') * star (U₃ c k')))
      = ∑ i' : Q1, ∑ i : Q1, ∑ j' : Q1, ∑ j : Q1, ∑ k' : Q1, ∑ k : Q1,
          U₁ a i * ρ (i, j, k) (i', j', k') * star (U₁ a' i') *
          (∑ b : Q1, star (U₂ b j') * U₂ b j) * (∑ c : Q1, star (U₃ c k') * U₃ c k) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            -- Both sides are finite sums over `Q1^8`; expand completely by `Fin.sum_univ_two` and `ring`.
            simp only [Fin.sum_univ_two]; ring
    _ = ∑ i' : Q1, ∑ i : Q1, ∑ j' : Q1, ∑ k' : Q1,
          U₁ a i * ρ (i, j', k') (i', j', k') * star (U₁ a' i') := by
            refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_eq_single j']
            · refine Finset.sum_congr rfl fun k' _ => ?_
              rw [Finset.sum_eq_single k']
              · rw [h2s j' j', h3s k' k']; simp
              · intro k _ hne; rw [h3s k' k, if_neg (Ne.symm hne), mul_zero]
              · intro hk; exact absurd (Finset.mem_univ k') hk
            · intro j _ hne
              refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
              rw [h2s j' j, if_neg (Ne.symm hne)]; simp
            · intro hj; exact absurd (Finset.mem_univ j') hj
    _ = ∑ i' : Q1, (∑ i : Q1, U₁ a i * ∑ j : Q1, ∑ k : Q1, ρ (i, j, k) (i', j, k)) *
          star (U₁ a' i') := by
            simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring

lemma rho2_local_conj (U₁ U₂ U₃ : Matrix Q1 Q1 ℂ)
    (h1 : U₁ᴴ * U₁ = 1) (h3 : U₃ᴴ * U₃ = 1) (ρ : Matrix Q3 Q3 ℂ) :
    rho2 (kron3 U₁ U₂ U₃ * ρ * (kron3 U₁ U₂ U₃)ᴴ) = U₂ * rho2 ρ * U₂ᴴ := by
  have h1s : ∀ i i', ∑ a : Q1, star (U₁ a i) * U₁ a i' = if i = i' then 1 else 0 := fun i i' => by
    have h := congr_fun (congr_fun h1 i) i'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h3s : ∀ k k', ∑ c : Q1, star (U₃ c k) * U₃ c k' = if k = k' then 1 else 0 := fun k k' => by
    have h := congr_fun (congr_fun h3 k) k'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  ext b b'
  simp only [rho2, kron3, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul']
  calc ∑ a : Q1, ∑ c : Q1,
        ∑ i' : Q1, ∑ j' : Q1, ∑ k' : Q1,
          (∑ i : Q1, ∑ j : Q1, ∑ k : Q1,
            U₁ a i * (U₂ b j * U₃ c k) * ρ (i, j, k) (i', j', k')) *
          (star (U₁ a i') * (star (U₂ b' j') * star (U₃ c k')))
      = ∑ j' : Q1, ∑ j : Q1, ∑ i' : Q1, ∑ i : Q1, ∑ k' : Q1, ∑ k : Q1,
          U₂ b j * ρ (i, j, k) (i', j', k') * star (U₂ b' j') *
          (∑ a : Q1, star (U₁ a i') * U₁ a i) * (∑ c : Q1, star (U₃ c k') * U₃ c k) := by
            simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring
    _ = ∑ j' : Q1, ∑ j : Q1, ∑ i' : Q1, ∑ k' : Q1,
          U₂ b j * ρ (i', j, k') (i', j', k') * star (U₂ b' j') := by
            refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.sum_eq_single i']
            · refine Finset.sum_congr rfl fun k' _ => ?_
              rw [Finset.sum_eq_single k']
              · rw [h1s i' i', h3s k' k']; simp
              · intro k _ hne; rw [h3s k' k, if_neg (Ne.symm hne), mul_zero]
              · intro hk; exact absurd (Finset.mem_univ k') hk
            · intro i _ hne
              refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
              rw [h1s i' i, if_neg (Ne.symm hne)]; simp
            · intro hi; exact absurd (Finset.mem_univ i') hi
    _ = ∑ j' : Q1, (∑ j : Q1, U₂ b j * ∑ i : Q1, ∑ k : Q1, ρ (i, j, k) (i, j', k)) *
          star (U₂ b' j') := by
            simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring

lemma rho3_local_conj (U₁ U₂ U₃ : Matrix Q1 Q1 ℂ)
    (h1 : U₁ᴴ * U₁ = 1) (h2 : U₂ᴴ * U₂ = 1) (ρ : Matrix Q3 Q3 ℂ) :
    rho3 (kron3 U₁ U₂ U₃ * ρ * (kron3 U₁ U₂ U₃)ᴴ) = U₃ * rho3 ρ * U₃ᴴ := by
  have h1s : ∀ i i', ∑ a : Q1, star (U₁ a i) * U₁ a i' = if i = i' then 1 else 0 := fun i i' => by
    have h := congr_fun (congr_fun h1 i) i'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h2s : ∀ j j', ∑ b : Q1, star (U₂ b j) * U₂ b j' = if j = j' then 1 else 0 := fun j j' => by
    have h := congr_fun (congr_fun h2 j) j'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  ext c c'
  simp only [rho3, kron3, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul']
  calc ∑ a : Q1, ∑ b : Q1,
        ∑ i' : Q1, ∑ j' : Q1, ∑ k' : Q1,
          (∑ i : Q1, ∑ j : Q1, ∑ k : Q1,
            U₁ a i * (U₂ b j * U₃ c k) * ρ (i, j, k) (i', j', k')) *
          (star (U₁ a i') * (star (U₂ b j') * star (U₃ c' k')))
      = ∑ k' : Q1, ∑ k : Q1, ∑ i' : Q1, ∑ i : Q1, ∑ j' : Q1, ∑ j : Q1,
          U₃ c k * ρ (i, j, k) (i', j', k') * star (U₃ c' k') *
          (∑ a : Q1, star (U₁ a i') * U₁ a i) * (∑ b : Q1, star (U₂ b j') * U₂ b j) := by
            simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring
    _ = ∑ k' : Q1, ∑ k : Q1, ∑ i' : Q1, ∑ j' : Q1,
          U₃ c k * ρ (i', j', k) (i', j', k') * star (U₃ c' k') := by
            refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.sum_eq_single i']
            · refine Finset.sum_congr rfl fun j' _ => ?_
              rw [Finset.sum_eq_single j']
              · rw [h1s i' i', h2s j' j']; simp
              · intro j _ hne; rw [h2s j' j, if_neg (Ne.symm hne), mul_zero]
              · intro hj; exact absurd (Finset.mem_univ j') hj
            · intro i _ hne
              refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun j _ => ?_
              rw [h1s i' i, if_neg (Ne.symm hne)]; simp
            · intro hi; exact absurd (Finset.mem_univ i') hi
    _ = ∑ k' : Q1, (∑ k : Q1, U₃ c k * ∑ i : Q1, ∑ j : Q1, ρ (i, j, k) (i, j, k')) *
          star (U₃ c' k') := by
            simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring

lemma S1_local_conj (U₁ U₂ U₃ : Matrix Q1 Q1 ℂ)
    (h1 : U₁ᴴ * U₁ = 1) (h1s : U₁ * U₁ᴴ = 1)
    (h2 : U₂ᴴ * U₂ = 1) (h2s : U₂ * U₂ᴴ = 1)
    (h3 : U₃ᴴ * U₃ = 1) (h3s : U₃ * U₃ᴴ = 1) (ρ : Matrix Q3 Q3 ℂ) :
    S1 (kron3 U₁ U₂ U₃ * ρ * (kron3 U₁ U₂ U₃)ᴴ) =
      kron3 U₁ U₂ U₃ * S1 ρ * (kron3 U₁ U₂ U₃)ᴴ := by
  rw [S1, rho1_local_conj U₁ U₂ U₃ h2 h3, rho2_local_conj U₁ U₂ U₃ h1 h3,
    rho3_local_conj U₁ U₂ U₃ h1 h2]
  rw [S1, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    kron3_conjTranspose, kron3_mul, kron3_mul, kron3_mul, kron3_mul, kron3_mul, kron3_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, h1s, h2s, h3s]

/-- **Polygon inequality `q₃ ≤ q₁ + q₂`** (8-line elementary Cauchy–Schwarz proof from
orthogonality of the qubit-3 slices of `|ψ⟩`). -/
theorem polygon_ineq_from_diag (ψ : Q3 → ℂ)
    (hnorm : ∑ ξ : Q3, ψ ξ * star (ψ ξ) = 1)
    {q1 q2 q3 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq3h : q3 ≤ 1 / 2)
    (hr1 : rho1 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q1 : ℂ), (q1 : ℂ)])
    (hr2 : rho2 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q2 : ℂ), (q2 : ℂ)])
    (hr3 : rho3 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q3 : ℂ), (q3 : ℂ)]) :
    q3 ≤ q1 + q2 := by
  by_cases hq3_0 : q3 = 0
  · linarith
  have hq3_pos : 0 < q3 := lt_of_le_of_ne hq3 (Ne.symm hq3_0)
  let p : Q3 → ℝ := fun ξ => ‖ψ ξ‖ ^ 2
  have hp_re : ∀ ξ, (ψ ξ * star (ψ ξ)).re = p ξ := fun ξ => by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hp_sum : ∑ ξ : Q3, p ξ = 1 := by
    have h := congrArg Complex.re hnorm
    rw [Complex.re_sum, Complex.one_re] at h
    convert h using 1; exact Finset.sum_congr rfl fun ξ _ => (hp_re ξ).symm
  have hq1_eq : q1 = p (1, 0, 0) + p (1, 0, 1) + p (1, 1, 0) + p (1, 1, 1) := by
    have h := congrArg Complex.re (congr_fun (congr_fun hr1 1) 1)
    simp only [rho1, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re,
      Fin.sum_univ_two, Complex.add_re] at h
    simp only [hp_re] at h; linarith
  have hq2_eq : q2 = p (0, 1, 0) + p (0, 1, 1) + p (1, 1, 0) + p (1, 1, 1) := by
    have h := congrArg Complex.re (congr_fun (congr_fun hr2 1) 1)
    simp only [rho2, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re,
      Fin.sum_univ_two, Complex.add_re] at h
    simp only [hp_re] at h; linarith
  have hq3_00 : 1 - q3 = p (0, 0, 0) + p (0, 1, 0) + p (1, 0, 0) + p (1, 1, 0) := by
    have h := congrArg Complex.re (congr_fun (congr_fun hr3 0) 0)
    simp only [rho3, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Fin.sum_univ_two, Complex.add_re] at h
    simp only [hp_re] at h; linarith
  have hq3_11 : q3 = p (0, 0, 1) + p (0, 1, 1) + p (1, 0, 1) + p (1, 1, 1) := by
    have h := congrArg Complex.re (congr_fun (congr_fun hr3 1) 1)
    simp only [rho3, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re,
      Fin.sum_univ_two, Complex.add_re] at h
    simp only [hp_re] at h; linarith
  have horth : ψ (0, 0, 0) * star (ψ (0, 0, 1)) =
      -(ψ (0, 1, 0) * star (ψ (0, 1, 1)) + ψ (1, 0, 0) * star (ψ (1, 0, 1)) +
        ψ (1, 1, 0) * star (ψ (1, 1, 1))) := by
    have h := congr_fun (congr_fun hr3 0) 1
    simp only [rho3, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Q1) ≠ 1), Fin.sum_univ_two] at h
    linear_combination h
  -- Cauchy-Schwarz on the 3 remaining components `(0,1), (1,0), (1,1)`
  have hcs : p (0, 0, 0) * p (0, 0, 1) ≤
      (p (0, 1, 0) + p (1, 0, 0) + p (1, 1, 0)) * (p (0, 1, 1) + p (1, 0, 1) + p (1, 1, 1)) := by
    have hlhs : ‖ψ (0, 0, 0) * star (ψ (0, 0, 1))‖ = ‖ψ (0, 0, 0)‖ * ‖ψ (0, 0, 1)‖ := by
      rw [norm_mul, norm_star]
    have htri : ‖ψ (0, 0, 0)‖ * ‖ψ (0, 0, 1)‖ ≤
        ‖ψ (0, 1, 0)‖ * ‖ψ (0, 1, 1)‖ + ‖ψ (1, 0, 0)‖ * ‖ψ (1, 0, 1)‖ +
        ‖ψ (1, 1, 0)‖ * ‖ψ (1, 1, 1)‖ := by
      rw [← hlhs, horth, norm_neg]
      calc ‖ψ (0, 1, 0) * star (ψ (0, 1, 1)) + ψ (1, 0, 0) * star (ψ (1, 0, 1)) +
              ψ (1, 1, 0) * star (ψ (1, 1, 1))‖
          ≤ ‖ψ (0, 1, 0) * star (ψ (0, 1, 1)) + ψ (1, 0, 0) * star (ψ (1, 0, 1))‖ +
            ‖ψ (1, 1, 0) * star (ψ (1, 1, 1))‖ := norm_add_le _ _
        _ ≤ ‖ψ (0, 1, 0) * star (ψ (0, 1, 1))‖ + ‖ψ (1, 0, 0) * star (ψ (1, 0, 1))‖ +
            ‖ψ (1, 1, 0) * star (ψ (1, 1, 1))‖ := by gcongr; exact norm_add_le _ _
        _ = _ := by simp only [norm_mul, norm_star]
    have hnn : 0 ≤ ‖ψ (0, 0, 0)‖ * ‖ψ (0, 0, 1)‖ := by positivity
    have hsq1 : p (0, 0, 0) * p (0, 0, 1) ≤
        (‖ψ (0, 1, 0)‖ * ‖ψ (0, 1, 1)‖ + ‖ψ (1, 0, 0)‖ * ‖ψ (1, 0, 1)‖ +
         ‖ψ (1, 1, 0)‖ * ‖ψ (1, 1, 1)‖) ^ 2 := by
      have : p (0, 0, 0) * p (0, 0, 1) = (‖ψ (0, 0, 0)‖ * ‖ψ (0, 0, 1)‖) ^ 2 := by dsimp [p]; ring
      rw [this]; nlinarith
    have hsq2 : (‖ψ (0, 1, 0)‖ * ‖ψ (0, 1, 1)‖ + ‖ψ (1, 0, 0)‖ * ‖ψ (1, 0, 1)‖ +
         ‖ψ (1, 1, 0)‖ * ‖ψ (1, 1, 1)‖) ^ 2 ≤
        (p (0, 1, 0) + p (1, 0, 0) + p (1, 1, 0)) * (p (0, 1, 1) + p (1, 0, 1) + p (1, 1, 1)) := by
      dsimp [p]
      nlinarith [sq_nonneg (‖ψ (0, 1, 0)‖ * ‖ψ (1, 0, 1)‖ - ‖ψ (1, 0, 0)‖ * ‖ψ (0, 1, 1)‖),
                 sq_nonneg (‖ψ (0, 1, 0)‖ * ‖ψ (1, 1, 1)‖ - ‖ψ (1, 1, 0)‖ * ‖ψ (0, 1, 1)‖),
                 sq_nonneg (‖ψ (1, 0, 0)‖ * ‖ψ (1, 1, 1)‖ - ‖ψ (1, 1, 0)‖ * ‖ψ (1, 0, 1)‖)]
    exact le_trans hsq1 hsq2
  have hbound : q3 * (p (0, 0, 0) + p (0, 0, 1)) ≤ q3 * (1 - q3) := by
    have h1 : p (0, 1, 0) + p (1, 0, 0) + p (1, 1, 0) = 1 - q3 - p (0, 0, 0) := by linarith
    have h2 : p (0, 1, 1) + p (1, 0, 1) + p (1, 1, 1) = q3 - p (0, 0, 1) := by linarith
    rw [h1, h2] at hcs
    have hp001_nn : 0 ≤ p (0, 0, 1) := sq_nonneg _
    nlinarith
  have hp00_le : p (0, 0, 0) + p (0, 0, 1) ≤ 1 - q3 := by nlinarith
  have hp_sum' : p (0, 0, 0) + p (0, 0, 1) + p (0, 1, 0) + p (0, 1, 1) +
      p (1, 0, 0) + p (1, 0, 1) + p (1, 1, 0) + p (1, 1, 1) = 1 := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hp_sum
  have hp110 : 0 ≤ p (1, 1, 0) := sq_nonneg _
  have hp111 : 0 ≤ p (1, 1, 1) := sq_nonneg _
  linarith

end Step2LocalAndPolygon

section Step3And4RankOnePerturbation

/-- The diagonal entries `a_ξ` of `I₈ - S₁` for sorted marginals `(q₁, q₂, q₃)`. -/
def diagA (q1 q2 q3 : ℝ) : Q3 → ℝ
  | (0, 0, 0) => -(2 - q1 - q2 - q3)
  | (1, 0, 0) => -(1 + q1 - q2 - q3)
  | (0, 1, 0) => -(1 + q2 - q1 - q3)
  | (0, 0, 1) => -(1 + q3 - q1 - q2)
  | (1, 1, 0) => -(q1 + q2 - q3)
  | (1, 0, 1) => -(q1 + q3 - q2)
  | (0, 1, 1) => -(q2 + q3 - q1)
  | (1, 1, 1) => 1 - q1 - q2 - q3

/-- Elementary linear-combination helper: for any 2 vectors `w₀, w₁` and any linear functional `L`,
there exists a nonzero combination `c₀ w₀ + c₁ w₁` in `ker L`. -/
private lemma exists_nonzero_ker1 {m : Type*} (w0 w1 : m → ℂ) (L : (m → ℂ) → ℂ)
    (hL : ∀ c0 c1 : ℂ, L (c0 • w0 + c1 • w1) = c0 * L w0 + c1 * L w1) :
    ∃ c0 c1 : ℂ, (c0 ≠ 0 ∨ c1 ≠ 0) ∧ L (c0 • w0 + c1 • w1) = 0 := by
  by_cases h0 : L w0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    rw [hL, h0]; ring
  · refine ⟨L w1, -L w0, Or.inr (neg_ne_zero.mpr h0), ?_⟩
    rw [hL]; ring

/-- Elementary linear-combination helper: for any 3 vectors `w₀, w₁, w₂` and any 2 linear
functionals `L₁, L₂`, there exists a nonzero combination `c₀ w₀ + c₁ w₁ + c₂ w₂` in `ker L₁ ∩ ker L₂`. -/
private lemma exists_nonzero_ker2 {m : Type*} (w0 w1 w2 : m → ℂ) (L1 L2 : (m → ℂ) → ℂ)
    (hL1 : ∀ c0 c1 c2 : ℂ, L1 (c0 • w0 + c1 • w1 + c2 • w2) = c0 * L1 w0 + c1 * L1 w1 + c2 * L1 w2)
    (hL2 : ∀ c0 c1 c2 : ℂ, L2 (c0 • w0 + c1 • w1 + c2 • w2) = c0 * L2 w0 + c1 * L2 w1 + c2 * L2 w2) :
    ∃ c0 c1 c2 : ℂ, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      L1 (c0 • w0 + c1 • w1 + c2 • w2) = 0 ∧
      L2 (c0 • w0 + c1 • w1 + c2 • w2) = 0 := by
  let a0 := L1 w0; let a1 := L1 w1; let a2 := L1 w2
  let b0 := L2 w0; let b1 := L2 w1; let b2 := L2 w2
  by_cases hc : a1 * b2 - a2 * b1 ≠ 0 ∨ a2 * b0 - a0 * b2 ≠ 0 ∨ a0 * b1 - a1 * b0 ≠ 0
  · refine ⟨a1 * b2 - a2 * b1, a2 * b0 - a0 * b2, a0 * b1 - a1 * b0, hc, ?_, ?_⟩
    · rw [hL1]; dsimp [a0, a1, a2, b0, b1, b2]; ring
    · rw [hL2]; dsimp [a0, a1, a2, b0, b1, b2]; ring
  · push Not at hc
    rcases hc with ⟨h01, h02, h03⟩
    -- All 2×2 minors vanish, so `(a0, a1, a2)` and `(b0, b1, b2)` are linearly dependent
    by_cases ha0 : a0 ≠ 0
    · refine ⟨-a1, a0, 0, Or.inr (Or.inl ha0), ?_, ?_⟩
      · rw [hL1]; dsimp [a0, a1]; ring
      · rw [hL2]; dsimp [a0, a1, b0, b1] at h03 ⊢; linear_combination h03
    by_cases ha1 : a1 ≠ 0
    · refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hL1]; simp [show L1 w0 = 0 from not_not.mp ha0]
      · have hb0 : b0 = 0 := by
          have : a1 * b0 = 0 := by
            have : a0 = 0 := not_not.mp ha0
            linear_combination -h03 + b1 * this
          exact (mul_eq_zero.mp this).resolve_left ha1
        rw [hL2]; simp [b0, hb0]
    by_cases ha2 : a2 ≠ 0
    · refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hL1]; simp [show L1 w0 = 0 from not_not.mp ha0]
      · have hb0 : b0 = 0 := by
          have : a2 * b0 = 0 := by
            have : a0 = 0 := not_not.mp ha0
            linear_combination h02 + b2 * this
          exact (mul_eq_zero.mp this).resolve_left ha2
        rw [hL2]; simp [b0, hb0]
    -- All `a_i = 0`, so `L1 ≡ 0`; solve `L2 = 0` using `w0, w1`
    have ha0' : a0 = 0 := not_not.mp ha0
    have ha1' : a1 = 0 := not_not.mp ha1
    have ha2' : a2 = 0 := not_not.mp ha2
    by_cases hb0 : b0 = 0
    · refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hL1]; simp [a0, ha0']
      · rw [hL2]; simp [b0, hb0]
    · refine ⟨b1, -b0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hb0)), ?_, ?_⟩
      · rw [hL1]; simp [a0, a1, ha0', ha1']
      · rw [hL2]; dsimp [b0, b1]; ring

/-- Helper: Cauchy–Schwarz upper bound for rank-one perturbations of diagonal matrices:
if `∀ ξ, 0 < d ξ` and `∑ ξ, p ξ / d ξ ≤ 1` (resp. `< 1`), then `|⟨v, z⟩|² ≤ (∑ p/d)(∑ d |z|²)`. -/
private lemma rank1_diag_cs {m : Type*} [Fintype m] (d p : m → ℝ) (v z : m → ℂ)
    (hd : ∀ ξ, 0 < d ξ) (hp : ∀ ξ, ‖v ξ‖ ^ 2 = p ξ) :
    ‖star v ⬝ᵥ z‖ ^ 2 ≤ (∑ ξ, p ξ / d ξ) * (∑ ξ, d ξ * ‖z ξ‖ ^ 2) := by
  have htri : ‖star v ⬝ᵥ z‖ ≤ ∑ ξ, (‖v ξ‖ / Real.sqrt (d ξ)) * (Real.sqrt (d ξ) * ‖z ξ‖) := by
    calc ‖star v ⬝ᵥ z‖
        ≤ ∑ ξ, ‖star (v ξ) * z ξ‖ := norm_sum_le _ _
      _ = ∑ ξ, (‖v ξ‖ / Real.sqrt (d ξ)) * (Real.sqrt (d ξ) * ‖z ξ‖) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [norm_mul, norm_star]
            have hne : Real.sqrt (d ξ) ≠ 0 := (Real.sqrt_pos.mpr (hd ξ)).ne'
            field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset m)
    (fun ξ => ‖v ξ‖ / Real.sqrt (d ξ)) (fun ξ => Real.sqrt (d ξ) * ‖z ξ‖)
  have h1 : (∑ ξ, (‖v ξ‖ / Real.sqrt (d ξ)) ^ 2) = ∑ ξ, p ξ / d ξ := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [div_pow, Real.sq_sqrt (hd ξ).le, hp ξ]
  have h2 : (∑ ξ, (Real.sqrt (d ξ) * ‖z ξ‖) ^ 2) = ∑ ξ, d ξ * ‖z ξ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_pow, Real.sq_sqrt (hd ξ).le]
  rw [h1, h2] at hcs
  have hnn : 0 ≤ ‖star v ⬝ᵥ z‖ := norm_nonneg _
  exact le_trans (by nlinarith) hcs

/-- Helper: Ky Fan 2-sum of a real diagonal matrix whose entry `d i₀` is largest and all
other entries are `≤ m ≤ d i₀` is bounded above by `d i₀ + m`. -/
private lemma kyFanSum_diagonal_two_le {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (i₀ : n) (m : ℝ)
    (hcard : 2 ≤ Fintype.card n)
    (hrest : ∀ i, i ≠ i₀ → d i ≤ m) (hgap : m ≤ d i₀) :
    kyFanSum (isHermitian_diagonal_real d) 2 ≤ d i₀ + m := by
  let hA := isHermitian_diagonal_real d
  have hP0 := topProj_posSemidef hA 2
  have hP1 := one_sub_topProj_posSemidef hA 2
  have hPtr := re_trace_topProj hA 2 hcard
  rw [← re_trace_topProj_mul hA 2]
  generalize topProj hA 2 = P at hP0 hP1 hPtr ⊢
  have htr_eq : Complex.re (P * diagonal (fun ξ => (d ξ : ℂ))).trace =
      ∑ ξ : n, Complex.re (P ξ ξ) * d ξ := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, Finset.sum_ite_eq']
  rw [htr_eq]
  have hd0 : ∀ ξ, 0 ≤ Complex.re (P ξ ξ) := fun ξ =>
    (Complex.nonneg_iff.mp (hP0.diag_nonneg (i := ξ))).1
  have hd1 : ∀ ξ, Complex.re (P ξ ξ) ≤ 1 := fun ξ => by
    have h := (Complex.nonneg_iff.mp (hP1.diag_nonneg (i := ξ))).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
    linarith
  have hdsum : ∑ ξ : n, Complex.re (P ξ ξ) = 2 := by
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using hPtr
  have hsplit : ∑ ξ : n, Complex.re (P ξ ξ) * d ξ =
      Complex.re (P i₀ i₀) * d i₀ +
      ∑ ξ ∈ Finset.univ.erase i₀, Complex.re (P ξ ξ) * d ξ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest_le : ∑ ξ ∈ Finset.univ.erase i₀, Complex.re (P ξ ξ) * d ξ ≤
      (2 - Complex.re (P i₀ i₀)) * m := by
    have hsum_rest : ∑ ξ ∈ Finset.univ.erase i₀, Complex.re (P ξ ξ) = 2 - Complex.re (P i₀ i₀) := by
      have := Finset.add_sum_erase Finset.univ (fun ξ => Complex.re (P ξ ξ)) (Finset.mem_univ i₀)
      linarith
    rw [← hsum_rest, Finset.sum_mul]
    exact Finset.sum_le_sum fun ξ hξ =>
      mul_le_mul_of_nonneg_left (hrest ξ (Finset.ne_of_mem_erase hξ)) (hd0 ξ)
  have hd1_i0 : Complex.re (P i₀ i₀) ≤ 1 := hd1 i₀
  have hlin : Complex.re (P i₀ i₀) * d i₀ + (2 - Complex.re (P i₀ i₀)) * m =
      d i₀ + m - (1 - Complex.re (P i₀ i₀)) * (d i₀ - m) := by ring
  have hnn : 0 ≤ (1 - Complex.re (P i₀ i₀)) * (d i₀ - m) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Helper: Rayleigh quotient of `diag(d) + |v⟩⟨v|`. -/
private lemma quad_diag_add_rank1 {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (v z : m → ℂ) :
    (star z ⬝ᵥ ((diagonal (fun ξ => (d ξ : ℂ)) + Matrix.vecMulVec v (star v)) *ᵥ z)).re =
      (∑ ξ : m, d ξ * ‖z ξ‖ ^ 2) + ‖star v ⬝ᵥ z‖ ^ 2 := by
  have h1 : star z ⬝ᵥ ((diagonal (fun ξ => (d ξ : ℂ)) + Matrix.vecMulVec v (star v)) *ᵥ z) =
      (∑ ξ : m, (d ξ : ℂ) * (star (z ξ) * z ξ)) + star (star v ⬝ᵥ z) * (star v ⬝ᵥ z) := by
    rw [Matrix.add_mulVec, dotProduct_add]
    have hd : star z ⬝ᵥ (diagonal (fun ξ => (d ξ : ℂ)) *ᵥ z) =
        ∑ ξ : m, (d ξ : ℂ) * (star (z ξ) * z ξ) := by
      simp only [dotProduct, mulVec, Matrix.diagonal_apply, Pi.star_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun ξ _ => by ring
    have hr : star z ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ z) =
        star (star v ⬝ᵥ z) * (star v ⬝ᵥ z) := by
      simp only [RCLike.star_def, dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => by ring
    rw [hd, hr]
  rw [h1, Complex.add_re, Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [RCLike.star_def, mul_comm (starRingEnd ℂ (z ξ)), Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Helper: if `M' = diag(d') + |v⟩⟨v|` on `Q3` has `d' ≤ 0`, `0 < Q`, and `Q • I - M' ⪰ 0`,
then `Tr(M'_+) ≤ Q`. -/
private lemma posTrace_nonpos_diag_add_rank1_le (d' : Q3 → ℝ) (v : Q3 → ℂ) (Q : ℝ)
    (hQ : 0 < Q) (hd_nonpos : ∀ ξ : Q3, d' ξ ≤ 0)
    (hM'_H : (diagonal (fun ξ => (d' ξ : ℂ)) + Matrix.vecMulVec v (star v)).IsHermitian)
    (hM'_leQ : ((Q : ℂ) • (1 : Matrix Q3 Q3 ℂ) -
      (diagonal (fun ξ => (d' ξ : ℂ)) + Matrix.vecMulVec v (star v))).PosSemidef) :
    posTrace hM'_H ≤ Q := by
  let M' : Matrix Q3 Q3 ℂ := diagonal (fun ξ => (d' ξ : ℂ)) + Matrix.vecMulVec v (star v)
  let lam' : Fin 8 → ℝ := fun k => hM'_H.eigenvalues₀ (Fin.cast (by decide) k)
  let w' : Fin 8 → Q3 → ℂ := fun k =>
    ⇑(hM'_H.eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) k)))
  have hlam'_anti : Antitone lam' := fun i j hij => hM'_H.eigenvalues₀_antitone hij
  have hw'_eig : ∀ k : Fin 8, M' *ᵥ w' k = (lam' k : ℂ) • w' k := fun k => by
    have h := hM'_H.mulVec_eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) k))
    have heig : hM'_H.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) k)) = lam' k := by
      unfold Matrix.IsHermitian.eigenvalues lam'; rw [Equiv.symm_apply_apply]
    simpa [M', w', heig, Complex.real_smul] using h
  have hw'_orth : ∀ k l : Fin 8, star (w' k) ⬝ᵥ w' l = if k = l then 1 else 0 := fun k l => by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    have h := hM'_H.eigenvectorBasis.orthonormal
    let ek := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) k)
    let el := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) l)
    by_cases hkl : k = l
    · subst hkl; simp [inner_self_eq_norm_sq_to_K]
    · have hne : ek ≠ el := fun hc => hkl (Fin.ext (by
        have := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))).injective hc
        exact congrArg Fin.val this))
      simp [hkl, h.2 hne]
  have hlam'0_leQ : lam' 0 ≤ Q := by
    have hnn := hM'_leQ.re_dotProduct_nonneg (w' 0)
    have hmul : ((Q : ℂ) • (1 : Matrix Q3 Q3 ℂ) - M') *ᵥ w' 0 = ((Q - lam' 0 : ℝ) : ℂ) • w' 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw'_eig 0]
      ext ξ; simp; ring
    change 0 ≤ RCLike.re (star (w' 0) ⬝ᵥ (((Q : ℂ) • (1 : Matrix Q3 Q3 ℂ) - M') *ᵥ w' 0)) at hnn
    rw [hmul, dotProduct_smul, hw'_orth 0 0, ite_eq_left rfl, smul_eq_mul, mul_one] at hnn
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hnn; linarith
  have hlam'1_le0 : lam' 1 ≤ 0 := by
    obtain ⟨c0, c1, hne, hL⟩ := exists_nonzero_ker1 (w' 0) (w' 1) (fun z => star v ⬝ᵥ z)
      (fun c0 c1 => by simp [dotProduct_add, dotProduct_smul, smul_eq_mul])
    let z : Q3 → ℂ := c0 • w' 0 + c1 • w' 1
    have hnorm_pos : 0 < ‖c0‖ ^ 2 + ‖c1‖ ^ 2 := by
      rcases hne with h | h
      · have : 0 < ‖c0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h); positivity
      · have : 0 < ‖c1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h); positivity
    have hMz : (star z ⬝ᵥ (M' *ᵥ z)).re = lam' 0 * ‖c0‖ ^ 2 + lam' 1 * ‖c1‖ ^ 2 := by
      have hdot : star z ⬝ᵥ (M' *ᵥ z) =
          (lam' 0 : ℂ) * (star c0 * c0) + (lam' 1 : ℂ) * (star c1 * c1) := by
        simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, hw'_eig, star_add, star_smul,
          add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw'_orth]
        norm_num; ring
      rw [hdot, Complex.add_re]
      simp only [RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]; ring
    have hle : (star z ⬝ᵥ (M' *ᵥ z)).re ≤ 0 := by
      have hq := quad_diag_add_rank1 d' v z
      change (star z ⬝ᵥ (M' *ᵥ z)).re = _ at hq
      rw [hq, show star v ⬝ᵥ z = 0 from hL, norm_zero, zero_pow two_ne_zero, add_zero]
      exact Finset.sum_nonpos fun ξ _ => mul_nonpos_of_nonpos_of_nonneg (hd_nonpos ξ) (sq_nonneg _)
    have hge : lam' 1 * (‖c0‖ ^ 2 + ‖c1‖ ^ 2) ≤ (star z ⬝ᵥ (M' *ᵥ z)).re := by
      rw [hMz]
      have h01 : lam' 1 ≤ lam' 0 := hlam'_anti (by decide)
      have h0 : lam' 1 * ‖c0‖ ^ 2 ≤ lam' 0 * ‖c0‖ ^ 2 := mul_le_mul_of_nonneg_right h01 (sq_nonneg _)
      linarith only [h0]
    exact nonpos_of_mul_nonpos_left (le_trans hge hle) hnorm_pos
  rw [posTrace, sum_eigenvalues_eq_sum_eigenvalues₀ hM'_H (fun x => max x 0)]
  have hcard : Fintype.card Q3 = 8 := by decide
  have hsum8 : (∑ i : Fin (Fintype.card Q3), max (hM'_H.eigenvalues₀ i) 0) =
      ∑ k : Fin 8, max (lam' k) 0 := by
    refine Fintype.sum_equiv (finCongr hcard) _ _ fun i => ?_
    dsimp [lam']; congr 2
  rw [hsum8, Fin.sum_univ_eight]
  have h1 : max (lam' 1) 0 = 0 := max_eq_right hlam'1_le0
  have h2 : max (lam' 2) 0 = 0 := max_eq_right (le_trans (hlam'_anti (by decide)) hlam'1_le0)
  have h3 : max (lam' 3) 0 = 0 := max_eq_right (le_trans (hlam'_anti (by decide)) hlam'1_le0)
  have h4 : max (lam' 4) 0 = 0 := max_eq_right (le_trans (hlam'_anti (by decide)) hlam'1_le0)
  have h5 : max (lam' 5) 0 = 0 := max_eq_right (le_trans (hlam'_anti (by decide)) hlam'1_le0)
  have h6 : max (lam' 6) 0 = 0 := max_eq_right (le_trans (hlam'_anti (by decide)) hlam'1_le0)
  have h7 : max (lam' 7) 0 = 0 := max_eq_right (le_trans (hlam'_anti (by decide)) hlam'1_le0)
  rw [h1, h2, h3, h4, h5, h6, h7]
  have : max (lam' 0) 0 ≤ Q := max_le hlam'0_leQ hQ.le
  linarith

set_option maxHeartbeats 800000 in
/-- **Core Spectral Theorem (Steps 3–4 of Theorem 3.2)**:
For any probability distribution `p` on `{0,1}³` whose marginals satisfy
`0 ≤ q₁ ≤ q₂ ≤ q₃ ≤ 1/2` and `q₃ ≤ q₁ + q₂`, the rank-one perturbation
`M = diag(a_ξ) + |v⟩⟨v|` (`v_ξ = √p_ξ`) satisfies `Tr(M_+) ≤ 1`. -/
theorem rank1_diag_posTrace_le_one (p : Q3 → ℝ)
    (hp_nn : ∀ ξ, 0 ≤ p ξ) (hp_sum : ∑ ξ : Q3, p ξ = 1)
    (hq12 : (p (1,0,0) + p (1,0,1) + p (1,1,0) + p (1,1,1)) ≤
            (p (0,1,0) + p (0,1,1) + p (1,1,0) + p (1,1,1)))
    (hq23 : (p (0,1,0) + p (0,1,1) + p (1,1,0) + p (1,1,1)) ≤
            (p (0,0,1) + p (0,1,1) + p (1,0,1) + p (1,1,1)))
    (hq3h : (p (0,0,1) + p (0,1,1) + p (1,0,1) + p (1,1,1)) ≤ 1 / 2)
    (hpoly : (p (0,0,1) + p (0,1,1) + p (1,0,1) + p (1,1,1)) ≤
             (p (1,0,0) + p (1,0,1) + p (1,1,0) + p (1,1,1)) +
             (p (0,1,0) + p (0,1,1) + p (1,1,0) + p (1,1,1))) :
    let q1 := p (1,0,0) + p (1,0,1) + p (1,1,0) + p (1,1,1)
    let q2 := p (0,1,0) + p (0,1,1) + p (1,1,0) + p (1,1,1)
    let q3 := p (0,0,1) + p (0,1,1) + p (1,0,1) + p (1,1,1)
    let v : Q3 → ℂ := fun ξ => (Real.sqrt (p ξ) : ℂ)
    let M : Matrix Q3 Q3 ℂ := diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) + Matrix.vecMulVec v (star v)
    ∀ (hM : M.IsHermitian), posTrace hM ≤ 1 := by
  intro q1 q2 q3 v M hM
  let p0 := p (0,0,0); let a1 := p (1,0,0); let a2 := p (0,1,0); let a3 := p (0,0,1)
  let x3 := p (1,1,0); let x2 := p (1,0,1); let x1 := p (0,1,1); let r := p (1,1,1)
  let Q := q1 + q2 + q3
  have hp_sum' : p0 + a1 + a2 + a3 + x1 + x2 + x3 + r = 1 := by
    have h := hp_sum
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    dsimp [p0, a1, a2, a3, x1, x2, x3, r]; linarith
  have hp0 : 0 ≤ p0 := hp_nn _; have ha1 : 0 ≤ a1 := hp_nn _
  have ha2 : 0 ≤ a2 := hp_nn _; have ha3 : 0 ≤ a3 := hp_nn _
  have hx1 : 0 ≤ x1 := hp_nn _; have hx2 : 0 ≤ x2 := hp_nn _
  have hx3 : 0 ≤ x3 := hp_nn _; have hr_nn : 0 ≤ r := hp_nn _
  have hq1_eq : q1 = a1 + x2 + x3 + r := by dsimp [q1, a1, x2, x3, r]
  have hq2_eq : q2 = a2 + x1 + x3 + r := by dsimp [q2, a2, x1, x3, r]
  have hq3_eq : q3 = a3 + x1 + x2 + r := by dsimp [q3, a3, x1, x2, r]
  have hq1_nn : 0 ≤ q1 := by linarith
  have hq2_nn : 0 ≤ q2 := by linarith
  have hq3_nn : 0 ≤ q3 := by linarith
  have hv_norm : ∑ ξ : Q3, v ξ * star (v ξ) = 1 := by
    have h1 : ∀ ξ, v ξ * star (v ξ) = (p ξ : ℂ) := fun ξ => by
      simp only [v, RCLike.star_def, Complex.conj_ofReal]
      have : Real.sqrt (p ξ) * Real.sqrt (p ξ) = p ξ := Real.mul_self_sqrt (hp_nn ξ)
      exact_mod_cast this
    simp_rw [h1]; exact_mod_cast hp_sum
  have hv_norm_sq : ∀ ξ, ‖v ξ‖ ^ 2 = p ξ := fun ξ => by
    simp only [v, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (hp_nn ξ)
  -- `diagA ξ ≤ 0` for all `ξ ≠ (1,1,1)`
  have ha_nonpos : ∀ ξ : Q3, ξ ≠ (1, 1, 1) → diagA q1 q2 q3 ξ ≤ 0 := by
    rintro ⟨i, j, k⟩ hne
    fin_cases i <;> fin_cases j <;> fin_cases k
    · dsimp [diagA]; linarith
    · dsimp [diagA]; linarith
    · dsimp [diagA]; linarith
    · dsimp [diagA]; linarith
    · dsimp [diagA]; linarith
    · dsimp [diagA]; linarith
    · dsimp [diagA]; linarith
    · exact absurd rfl hne
  -- Case 1: `Q ≥ 1`
  by_cases hQ1 : 1 ≤ Q
  · have hA_le0 : ∀ ξ : Q3, diagA q1 q2 q3 ξ ≤ 0 := fun ξ => by
      by_cases h : ξ = (1, 1, 1)
      · subst h; dsimp [diagA]; linarith
      · exact ha_nonpos ξ h
    have hdiff : (Matrix.vecMulVec v (star v) - M).PosSemidef := by
      have hEq : Matrix.vecMulVec v (star v) - M = diagonal (fun ξ => ((-diagA q1 q2 q3 ξ : ℝ) : ℂ)) := by
        dsimp [M]; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hEq, posSemidef_diagonal_iff]
      intro ξ; exact Complex.nonneg_iff.mpr ⟨by simp; linarith [hA_le0 ξ], by simp⟩
    have hle := posTrace_mono hM (isHermitian_vecMulVec_self v) hdiff
    rw [posTrace_vecMulVec_unit v hv_norm] at hle
    exact hle
  push Not at hQ1
  -- Case 2: `Q = 0`
  by_cases hQ0 : Q = 0
  · have hq10 : q1 = 0 := by linarith
    have hq20 : q2 = 0 := by linarith
    have hq30 : q3 = 0 := by linarith
    have hp0_1 : p (0, 0, 0) = 1 := by linarith
    have hp_rest : ∀ ξ : Q3, ξ ≠ (0, 0, 0) → p ξ = 0 := by
      rintro ⟨i, j, k⟩ hne
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one] at hne ⊢
      · exact absurd rfl hne
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
    let d0 : Q3 → ℝ := fun ξ => if ξ = (0, 0, 0) then -1 else diagA 0 0 0 ξ
    have hM_diag : M = diagonal (fun ξ => (d0 ξ : ℂ)) := by
      ext ξ ξ'
      by_cases h : ξ = ξ'
      · subst h
        by_cases h0 : ξ = (0, 0, 0)
        · subst h0
          simp only [M, d0, diagA, v, hp0_1, hq10, hq20, hq30, Matrix.add_apply,
            Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, Pi.star_apply, Real.sqrt_one,
            ↓reduceIte]
          norm_num
        · simp only [M, d0, v, hp_rest ξ h0, hq10, hq20, hq30, Matrix.add_apply,
            Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, Pi.star_apply, Real.sqrt_zero,
            h0, ↓reduceIte]
          simp
      · simp only [M, v, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, Matrix.vecMulVec_apply,
          Pi.star_apply, zero_add]
        by_cases h0 : ξ = (0, 0, 0)
        · have h0' : ξ' ≠ (0, 0, 0) := fun hc => h (h0.trans hc.symm)
          simp [hp_rest ξ' h0']
        · simp [hp_rest ξ h0]
    have hd_pos : posTrace (isHermitian_diagonal_real d0) ≤ 1 := by
      let ind : Q3 → ℝ := fun ξ => if ξ = (1, 1, 1) then 1 else 0
      have hle : (diagonal (fun ξ => (ind ξ : ℂ)) - diagonal (fun ξ => (d0 ξ : ℂ))).PosSemidef := by
        have : diagonal (fun ξ => (ind ξ : ℂ)) - diagonal (fun ξ => (d0 ξ : ℂ)) =
            diagonal (fun ξ => ((ind ξ - d0 ξ : ℝ) : ℂ)) := by
          ext i j; by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        rw [this, posSemidef_diagonal_iff]
        rintro ⟨i, j, k⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
        exact Complex.nonneg_iff.mpr ⟨by dsimp [ind, d0, diagA]; norm_num, by simp⟩
      have h1 := posTrace_mono (isHermitian_diagonal_real d0) (isHermitian_diagonal_real ind) hle
      have h2 : posTrace (isHermitian_diagonal_real ind) = 1 := by
        have hpsd : (diagonal (fun ξ => (ind ξ : ℂ))).PosSemidef := by
          rw [posSemidef_diagonal_iff]; intro ξ; dsimp [ind]; split_ifs <;> simp
        have htr : Complex.re (diagonal (fun ξ => (ind ξ : ℂ))).trace = 1 := by
          rw [Matrix.trace_diagonal, Complex.re_sum]
          simp [ind, Finset.sum_ite_eq']
        have hp : posTrace hpsd.isHermitian = Complex.re (diagonal (fun ξ => (ind ξ : ℂ))).trace := by
          rw [posTrace, re_trace_eq_sum_eigenvalues hpsd.isHermitian]
          exact Finset.sum_congr rfl fun i _ => max_eq_left (hpsd.eigenvalues_nonneg i)
        rw [← htr]; exact hp
      exact le_trans h1 h2.le
    have hM_pt : posTrace hM = posTrace (isHermitian_diagonal_real d0) := by congr 1
    rw [hM_pt]; exact hd_pos
  -- Wait: in Case 2 we only needed `posTrace hM ≤ 1`; let's keep it cleanly!
  -- Now Case 3: `0 < Q < 1`
  have hQ_pos : 0 < Q := lt_of_le_of_ne (by linarith) (Ne.symm hQ0)
  -- Sorted eigenvalues `lam : Fin 8 → ℝ` and corresponding orthonormal eigenvectors `w : Fin 8 → Q3 → ℂ`
  let e8 : Fin 8 ≃ Q3 := Fintype.equivOfCardEq (by decide : Fintype.card (Fin 8) = Fintype.card Q3)
  let lam : Fin 8 → ℝ := fun k => hM.eigenvalues₀ (Fin.cast (by decide) k)
  let w : Fin 8 → Q3 → ℂ := fun k => ⇑(hM.eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) k)))
  have hlam_anti : Antitone lam := fun i j hij => hM.eigenvalues₀_antitone hij
  have hw_eig : ∀ k : Fin 8, M *ᵥ w k = (lam k : ℂ) • w k := fun k => by
    have h := hM.mulVec_eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) k))
    have heig : hM.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) k)) = lam k := by
      unfold Matrix.IsHermitian.eigenvalues lam
      rw [Equiv.symm_apply_apply]
    simpa [w, heig, Complex.real_smul] using h
  have hw_orth : ∀ k l : Fin 8, star (w k) ⬝ᵥ w l = if k = l then 1 else 0 := fun k l => by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    have h := hM.eigenvectorBasis.orthonormal
    let ek := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) k)
    let el := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))) (Fin.cast (by decide) l)
    by_cases hkl : k = l
    · subst hkl; simp [inner_self_eq_norm_sq_to_K, h.1 ek]
    · have hne : ek ≠ el := fun hc => hkl (Fin.ext (by
        have := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))).injective hc
        exact congrArg Fin.val this))
      simp [hkl, h.2 hne]
  -- Helper: Rayleigh quotient of `M`
  have hquad_M : ∀ z : Q3 → ℂ, (star z ⬝ᵥ (M *ᵥ z)).re =
      (∑ ξ : Q3, diagA q1 q2 q3 ξ * ‖z ξ‖ ^ 2) + ‖star v ⬝ᵥ z‖ ^ 2 := by
    intro z
    have h1 : star z ⬝ᵥ (M *ᵥ z) =
        (∑ ξ : Q3, (diagA q1 q2 q3 ξ : ℂ) * (star (z ξ) * z ξ)) +
        star (star v ⬝ᵥ z) * (star v ⬝ᵥ z) := by
      dsimp [M]
      rw [Matrix.add_mulVec, dotProduct_add]
      congr 1
      · simp only [dotProduct, mulVec, Matrix.diagonal_apply, Pi.star_apply, RCLike.star_def,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun ξ _ => by ring
      · simp only [RCLike.star_def, dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => by ring
    rw [h1, Complex.add_re, Complex.re_sum]
    congr 1
    · refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [RCLike.star_def, mul_comm (starRingEnd ℂ (z ξ)), Complex.mul_conj, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  -- (A) Strict upper bound `lam 0 < 1` via `inv_S1_quad_lt_one`
  have hlam0_lt1 : lam 0 < 1 := by
    let s : Q3 → ℝ := fun ξ => 1 - diagA q1 q2 q3 ξ
    have hs_pos : ∀ ξ : Q3, 0 < s ξ := by
      rintro ⟨i, j, k⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> (dsimp [s, diagA]; linarith)
    have hinv_lt : ∑ ξ : Q3, p ξ / s ξ < 1 := by
      have h := inv_S1_quad_lt_one hp0 ha1 ha2 ha3 hx1 hx2 hx3 hr_nn hp_sum'
        (by dsimp [a1, a2, x1, x2, x3, r]; linarith)
        (by dsimp [a2, a3, x1, x2, x3, r]; linarith)
        (by dsimp [a1, a2, a3, x1, x2, x3, r]; linarith)
        (by dsimp [a1, a2, a3, x1, x2, x3, r]; linarith)
        (by dsimp [a1, a2, a3, x1, x2, x3, r]; linarith)
      have heq : ∑ ξ : Q3, p ξ / s ξ =
          p0 / (3 - Q) + a1 / (2 + q1 - q2 - q3) + a2 / (2 + q2 - q1 - q3) + a3 / (2 + q3 - q1 - q2) +
          x3 / (1 + q1 + q2 - q3) + x2 / (1 + q1 + q3 - q2) + x1 / (1 + q2 + q3 - q1) + r / Q := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, s, diagA]
        dsimp [p0, a1, a2, a3, x1, x2, x3, r, Q]
        ring
      rw [heq]; simpa [← hq1_eq, ← hq2_eq, ← hq3_eq] using h
    have hnorm0 : ∑ ξ : Q3, ‖w 0 ξ‖ ^ 2 = 1 := by
      have h := congrArg Complex.re (hw_orth 0 0)
      rw [if_pos rfl, Complex.one_re] at h
      simp only [dotProduct, Pi.star_apply, Complex.re_sum] at h
      convert h using 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hsum_s_pos : 0 < ∑ ξ : Q3, s ξ * ‖w 0 ξ‖ ^ 2 := by
      have hmin : ∀ ξ : Q3, Q ≤ s ξ := by
        rintro ⟨i, j, k⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> (dsimp [s, diagA]; linarith)
      have hge : Q * ∑ ξ : Q3, ‖w 0 ξ‖ ^ 2 ≤ ∑ ξ : Q3, s ξ * ‖w 0 ξ‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (hmin ξ) (sq_nonneg _)
      rw [hnorm0, mul_one] at hge; linarith
    have hcs := rank1_diag_cs s p v (w 0) hs_pos hv_norm_sq
    have hray : lam 0 = (∑ ξ : Q3, diagA q1 q2 q3 ξ * ‖w 0 ξ‖ ^ 2) + ‖star v ⬝ᵥ w 0‖ ^ 2 := by
      rw [← hquad_M (w 0), hw_eig 0, dotProduct_smul, hw_orth 0 0, if_pos rfl, smul_eq_mul, mul_one]
      simp
    have hdiff : 1 - lam 0 = (∑ ξ : Q3, s ξ * ‖w 0 ξ‖ ^ 2) - ‖star v ⬝ᵥ w 0‖ ^ 2 := by
      have h1 : ∑ ξ : Q3, s ξ * ‖w 0 ξ‖ ^ 2 = 1 - ∑ ξ : Q3, diagA q1 q2 q3 ξ * ‖w 0 ξ‖ ^ 2 := by
        calc ∑ ξ : Q3, s ξ * ‖w 0 ξ‖ ^ 2
            = ∑ ξ : Q3, (‖w 0 ξ‖ ^ 2 - diagA q1 q2 q3 ξ * ‖w 0 ξ‖ ^ 2) := by
                refine Finset.sum_congr rfl fun ξ _ => by dsimp [s]; ring
          _ = 1 - ∑ ξ : Q3, diagA q1 q2 q3 ξ * ‖w 0 ξ‖ ^ 2 := by
                rw [Finset.sum_sub_distrib, hnorm0]
      linarith
    nlinarith
  -- (B) Interlacing `lam 2 ≤ 0` and `lam 1 ≤ 1 - Q`
  have hlam2_le0 : lam 2 ≤ 0 := by
    let L1 : (Q3 → ℂ) → ℂ := fun z => z (1, 1, 1)
    let L2 : (Q3 → ℂ) → ℂ := fun z => star v ⬝ᵥ z
    obtain ⟨c0, c1, c2, hne, hL1, hL2⟩ := exists_nonzero_ker2 (w 0) (w 1) (w 2) L1 L2
      (fun c0 c1 c2 => by simp [L1])
      (fun c0 c1 c2 => by simp [L2, dotProduct_add, dotProduct_smul, smul_eq_mul])
    let z : Q3 → ℂ := c0 • w 0 + c1 • w 1 + c2 • w 2
    have hnorm_z : (star z ⬝ᵥ z).re = ‖c0‖ ^ 2 + ‖c1‖ ^ 2 + ‖c2‖ ^ 2 := by
      have hdot : star z ⬝ᵥ z = star c0 * c0 + star c1 * c1 + star c2 * c2 := by
        simp only [z, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hw_orth]
        norm_num; ring
      rw [hdot, Complex.add_re, Complex.add_re]
      simp only [RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hnorm_pos : 0 < ‖c0‖ ^ 2 + ‖c1‖ ^ 2 + ‖c2‖ ^ 2 := by
      rcases hne with h | h | h
      · have : 0 < ‖c0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h); positivity
      · have : 0 < ‖c1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h); positivity
      · have : 0 < ‖c2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h); positivity
    have hMz : (star z ⬝ᵥ (M *ᵥ z)).re =
        lam 0 * ‖c0‖ ^ 2 + lam 1 * ‖c1‖ ^ 2 + lam 2 * ‖c2‖ ^ 2 := by
      have hdot : star z ⬝ᵥ (M *ᵥ z) =
          (lam 0 : ℂ) * (star c0 * c0) + (lam 1 : ℂ) * (star c1 * c1) + (lam 2 : ℂ) * (star c2 * c2) := by
        simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, hw_eig, star_add, star_smul,
          add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw_orth]
        norm_num; ring
      rw [hdot, Complex.add_re, Complex.add_re]
      simp only [RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
      ring
    have hge : lam 2 * (‖c0‖ ^ 2 + ‖c1‖ ^ 2 + ‖c2‖ ^ 2) ≤ (star z ⬝ᵥ (M *ᵥ z)).re := by
      rw [hMz]
      have h02 : lam 2 ≤ lam 0 := hlam_anti (by decide)
      have h12 : lam 2 ≤ lam 1 := hlam_anti (by decide)
      have h0 : lam 2 * ‖c0‖ ^ 2 ≤ lam 0 * ‖c0‖ ^ 2 := mul_le_mul_of_nonneg_right h02 (sq_nonneg _)
      have h1 : lam 2 * ‖c1‖ ^ 2 ≤ lam 1 * ‖c1‖ ^ 2 := mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
      linarith
    have hle : (star z ⬝ᵥ (M *ᵥ z)).re ≤ 0 := by
      rw [hquad_M z]
      have hv0 : star v ⬝ᵥ z = 0 := hL2
      rw [hv0, norm_zero, zero_pow two_ne_zero, add_zero]
      refine Finset.sum_nonpos fun ξ _ => ?_
      by_cases h111 : ξ = (1, 1, 1)
      · subst h111; have hz1 : z (1, 1, 1) = 0 := hL1; simp [hz1]
      · exact mul_nonpos_of_nonpos_of_nonneg (ha_nonpos ξ h111) (sq_nonneg _)
    exact nonpos_of_mul_nonpos_left (le_trans hge hle) hnorm_pos
  have hlam1_le : lam 1 ≤ 1 - Q := by
    let L : (Q3 → ℂ) → ℂ := fun z => star v ⬝ᵥ z
    obtain ⟨c0, c1, hne, hL⟩ := exists_nonzero_ker1 (w 0) (w 1) L
      (fun c0 c1 => by simp [L, dotProduct_add, dotProduct_smul, smul_eq_mul])
    let z : Q3 → ℂ := c0 • w 0 + c1 • w 1
    have hnorm_pos : 0 < ‖c0‖ ^ 2 + ‖c1‖ ^ 2 := by
      rcases hne with h | h
      · have : 0 < ‖c0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h); positivity
      · have : 0 < ‖c1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h); positivity
    have hsum_z : ∑ ξ : Q3, ‖z ξ‖ ^ 2 = ‖c0‖ ^ 2 + ‖c1‖ ^ 2 := by
      have hdot : star z ⬝ᵥ z = star c0 * c0 + star c1 * c1 := by
        simp only [z, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hw_orth]
        norm_num; ring
      have hre := congrArg Complex.re hdot
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.add_re] at hre
      convert hre using 1
      · refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · simp only [RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
    have hMz : (star z ⬝ᵥ (M *ᵥ z)).re = lam 0 * ‖c0‖ ^ 2 + lam 1 * ‖c1‖ ^ 2 := by
      have hdot : star z ⬝ᵥ (M *ᵥ z) =
          (lam 0 : ℂ) * (star c0 * c0) + (lam 1 : ℂ) * (star c1 * c1) := by
        simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, hw_eig, star_add, star_smul,
          add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw_orth]
        norm_num; ring
      rw [hdot, Complex.add_re]
      simp only [RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
      ring
    have hge : lam 1 * (‖c0‖ ^ 2 + ‖c1‖ ^ 2) ≤ (star z ⬝ᵥ (M *ᵥ z)).re := by
      rw [hMz]
      have h01 : lam 1 ≤ lam 0 := hlam_anti (by decide)
      have h0 : lam 1 * ‖c0‖ ^ 2 ≤ lam 0 * ‖c0‖ ^ 2 := mul_le_mul_of_nonneg_right h01 (sq_nonneg _)
      linarith
    have hle : (star z ⬝ᵥ (M *ᵥ z)).re ≤ (1 - Q) * (‖c0‖ ^ 2 + ‖c1‖ ^ 2) := by
      rw [hquad_M z, show star v ⬝ᵥ z = 0 from hL, norm_zero, zero_pow two_ne_zero, add_zero,
        ← hsum_z, Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases h111 : ξ = (1, 1, 1)
      · subst h111; dsimp [diagA, Q]; linarith
      · linarith [ha_nonpos ξ h111]
    exact le_of_mul_le_mul_right (le_trans hge hle) hnorm_pos
  -- Express `posTrace hM = max (lam 0) 0 + max (lam 1) 0`
  have hpos_two : posTrace hM = max (lam 0) 0 + max (lam 1) 0 := by
    rw [posTrace, sum_eigenvalues_eq_sum_eigenvalues₀ hM (fun x => max x 0)]
    have hcard : Fintype.card Q3 = 8 := by decide
    have hsum8 : (∑ i : Fin (Fintype.card Q3), max (hM.eigenvalues₀ i) 0) =
        ∑ k : Fin 8, max (lam k) 0 := by
      refine Fintype.sum_equiv (finCongr hcard) _ _ fun i => ?_
      dsimp [lam]; congr 2
    rw [hsum8, Fin.sum_univ_eight]
    have h2 : max (lam 2) 0 = 0 := max_eq_right hlam2_le0
    have h3 : max (lam 3) 0 = 0 := max_eq_right (le_trans (hlam_anti (by decide)) hlam2_le0)
    have h4 : max (lam 4) 0 = 0 := max_eq_right (le_trans (hlam_anti (by decide)) hlam2_le0)
    have h5 : max (lam 5) 0 = 0 := max_eq_right (le_trans (hlam_anti (by decide)) hlam2_le0)
    have h6 : max (lam 6) 0 = 0 := max_eq_right (le_trans (hlam_anti (by decide)) hlam2_le0)
    have h7 : max (lam 7) 0 = 0 := max_eq_right (le_trans (hlam_anti (by decide)) hlam2_le0)
    rw [h2, h3, h4, h5, h6, h7]; ring
  rw [hpos_two]
  -- Lower bound `lam 0 ≥ 1 - Q + r` (Rayleigh quotient at `e_{111}`)
  have hlam0_ge : 1 - Q + r ≤ lam 0 := by
    let e111 : Q3 → ℂ := fun ξ => if ξ = (1, 1, 1) then 1 else 0
    have hray : (star e111 ⬝ᵥ (M *ᵥ e111)).re = 1 - Q + r := by
      rw [hquad_M e111]
      have hs1 : ∑ ξ : Q3, diagA q1 q2 q3 ξ * ‖e111 ξ‖ ^ 2 = 1 - Q := by
        rw [Finset.sum_eq_single (1, 1, 1)]
        · simp [e111, diagA, Q]; ring
        · intro ξ _ hne; simp [e111, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : ‖star v ⬝ᵥ e111‖ ^ 2 = r := by
        have : star v ⬝ᵥ e111 = star (v (1, 1, 1)) := by
          simp only [dotProduct, Pi.star_apply, e111, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [this, norm_star, hv_norm_sq]
      rw [hs1, hs2]
    have hle : (star e111 ⬝ᵥ (M *ᵥ e111)).re ≤ lam 0 := by
      let P := Matrix.vecMulVec e111 (star e111)
      have hP0 : P.PosSemidef := posSemidef_vecMulVec_self e111
      have hP1 : (1 - P).PosSemidef := by
        have hEq : 1 - P = diagonal (fun ξ : Q3 => if ξ = (1, 1, 1) then (0 : ℂ) else 1) := by
          ext i j
          by_cases hij : i = j
          · subst hij; by_cases h : i = (1, 1, 1) <;> simp [P, e111, Matrix.vecMulVec_apply, Pi.star_apply, h]
          · rw [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
            by_cases h1 : i = (1, 1, 1)
            · by_cases h2 : j = (1, 1, 1)
              · exact absurd (h1.trans h2.symm) hij
              · simp [P, e111, Matrix.vecMulVec_apply, Pi.star_apply, h1, h2]
            · simp [P, e111, Matrix.vecMulVec_apply, Pi.star_apply, h1]
        rw [hEq, posSemidef_diagonal_iff]; intro ξ; split_ifs <;> simp
      have hPtr : Complex.re P.trace = 1 := by
        have : P.trace = 1 := by
          simp [P, e111, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
        rw [this, Complex.one_re]
      have hkf := re_trace_mul_le_kyFanSum hM hP0 hP1 (by decide : 1 ≤ Fintype.card Q3) hPtr
      have hkf1 : kyFanSum hM 1 = lam 0 := by
        rw [kyFanSum, Finset.sum_eq_single (0 : Fin (Fintype.card Q3))]
        · simp [lam]
        · intro i _ hi
          have hi' : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
          have : ¬ (i.val < 1) := by omega
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have htr : Complex.re (P * M).trace = (star e111 ⬝ᵥ (M *ᵥ e111)).re := by
        have : (P * M).trace = star e111 ⬝ᵥ (M *ᵥ e111) := by
          simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
            dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [this]
      rw [htr, hkf1] at hkf
      exact hkf
    linarith
  have hlam0_pos : 0 < lam 0 := by linarith
  -- Boundary case 3a: `lam 1 ≤ 0`
  by_cases hlam1_le0 : lam 1 ≤ 0
  · rw [max_eq_left hlam0_pos.le, max_eq_right hlam1_le0, add_zero]; exact hlam0_lt1.le
  push Not at hlam1_le0
  rw [max_eq_left hlam0_pos.le, max_eq_left hlam1_le0.le]
  -- Boundary case 3b: `lam 0 ≤ Q`
  by_cases hlam0_Q : lam 0 ≤ Q
  · linarith
  push Not at hlam0_Q
  -- Boundary case 3c: `q1 + q2 ≥ 1/2`
  by_cases hq12_half : 1 / 2 ≤ q1 + q2
  · have hkfM : kyFanSum hM 2 = lam 0 + lam 1 := by
      rw [kyFanSum]
      have hcard : Fintype.card Q3 = 8 := by decide
      have hsum8 : (∑ i : Fin (Fintype.card Q3), if i.val < 2 then hM.eigenvalues₀ i else 0) =
          ∑ k : Fin 8, if k.val < 2 then lam k else 0 := by
        refine Fintype.sum_equiv (finCongr hcard) _ _ fun i => ?_
        dsimp [lam]; congr 1
      rw [hsum8, Fin.sum_univ_eight]; norm_num
    have hkf_add := kyFanSum_add_le (isHermitian_diagonal_real (diagA q1 q2 q3))
      (isHermitian_vecMulVec_self v) 2
    have hkf_v : kyFanSum (isHermitian_vecMulVec_self v) 2 ≤ 1 := by
      have hpsd := posSemidef_vecMulVec_self v
      have htr : Complex.re (Matrix.vecMulVec v (star v)).trace = 1 := by
        have : (Matrix.vecMulVec v (star v)).trace = 1 := by
          simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using hv_norm
        rw [this, Complex.one_re]
      rw [kyFanSum, ← htr, re_trace_eq_sum_eigenvalues₀]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_refl _
      · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Q3))
        have heig : hpsd.isHermitian.eigenvalues (e i) = hpsd.isHermitian.eigenvalues₀ i := by
          unfold Matrix.IsHermitian.eigenvalues; rw [Equiv.symm_apply_apply]
        rw [← heig]; exact hpsd.eigenvalues_nonneg (e i)
    have hkf_A : kyFanSum (isHermitian_diagonal_real (diagA q1 q2 q3)) 2 ≤
        (1 - Q) + (q3 - q1 - q2) := by
      have ha_rest : ∀ ξ : Q3, ξ ≠ (1, 1, 1) → diagA q1 q2 q3 ξ ≤ q3 - q1 - q2 := by
        rintro ⟨i, j, k⟩ hne
        fin_cases i <;> fin_cases j <;> fin_cases k
        · dsimp [diagA]; linarith only [hq1_nn, hq2_nn, hq3_nn, hq12, hq23, hq3h, hpoly]
        · dsimp [diagA]; linarith only [hq1_nn, hq2_nn, hq3_nn, hq12, hq23, hq3h, hpoly]
        · dsimp [diagA]; linarith only [hq1_nn, hq2_nn, hq3_nn, hq12, hq23, hq3h, hpoly]
        · dsimp [diagA]; linarith only [hq1_nn, hq2_nn, hq3_nn, hq12, hq23, hq3h, hpoly]
        · dsimp [diagA]; linarith only [hq1_nn, hq2_nn, hq3_nn, hq12, hq23, hq3h, hpoly]
        · dsimp [diagA]; linarith only [hq1_nn, hq2_nn, hq3_nn, hq12, hq23, hq3h, hpoly]
        · dsimp [diagA]; linarith only [hq1_nn, hq2_nn, hq3_nn, hq12, hq23, hq3h, hpoly]
        · exact absurd rfl hne
      have hd111 : diagA q1 q2 q3 (1, 1, 1) = 1 - Q := by dsimp [diagA, Q]; ring
      have hgap : q3 - q1 - q2 ≤ diagA q1 q2 q3 (1, 1, 1) := by rw [hd111]; dsimp [Q]; linarith only [hq3h]
      have h := kyFanSum_diagonal_two_le (diagA q1 q2 q3) (1, 1, 1) (q3 - q1 - q2)
        (by decide : 2 ≤ Fintype.card Q3) ha_rest hgap
      rwa [hd111] at h
    have hkf_eq : kyFanSum hM 2 = kyFanSum ((isHermitian_diagonal_real (diagA q1 q2 q3)).add
        (isHermitian_vecMulVec_self v)) 2 := kyFanSum_congr hM _ rfl 2
    rw [hkf_eq] at hkfM
    dsimp [Q] at hkf_A
    linarith only [hkfM, hkf_add, hkf_v, hkf_A, hq12_half]
  push Not at hq12_half
  -- Boundary case 3d: `r = 0`
  by_cases hr0 : r = 0
  · have hv111 : v (1, 1, 1) = 0 := by simp [v, r, hr0]
    let d' : Q3 → ℝ := fun ξ => if ξ = (1, 1, 1) then 0 else diagA q1 q2 q3 ξ
    let M' : Matrix Q3 Q3 ℂ := diagonal (fun ξ => (d' ξ : ℂ)) + Matrix.vecMulVec v (star v)
    let R111 : Matrix Q3 Q3 ℂ := diagonal (fun ξ => if ξ = (1, 1, 1) then ((1 - Q : ℝ) : ℂ) else 0)
    have hM_split : M = R111 + M' := by
      ext ξ ξ'
      by_cases h : ξ = ξ'
      · subst h; by_cases h1 : ξ = (1, 1, 1)
        · subst h1; simp [M, R111, M', d', diagA, Q]; ring
        · simp [M, R111, M', d', h1]
      · simp [M, R111, M', h]
    have hR111_H : R111.IsHermitian := by
      have : R111 = diagonal (fun ξ => ((if ξ = (1, 1, 1) then 1 - Q else 0 : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [R111, hij]; split_ifs <;> simp
      rw [this]; exact isHermitian_diagonal_real _
    have hM'_H : M'.IsHermitian :=
      (isHermitian_diagonal_real d').add (isHermitian_vecMulVec_self v)
    have hR111_pt : posTrace hR111_H = 1 - Q := by
      have hpsd : R111.PosSemidef := by
        rw [posSemidef_diagonal_iff]; intro ξ; split_ifs
        · exact Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
        · simp
      have htr : Complex.re R111.trace = 1 - Q := by
        rw [Matrix.trace_diagonal, Complex.re_sum]
        rw [Finset.sum_eq_single (1, 1, 1)]
        · simp
        · intro ξ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hp : posTrace hpsd.isHermitian = Complex.re R111.trace := by
        rw [posTrace, re_trace_eq_sum_eigenvalues hpsd.isHermitian]
        exact Finset.sum_congr rfl fun i _ => max_eq_left (hpsd.eigenvalues_nonneg i)
      rw [← htr]; exact hp
    -- Show `M' ≤ Q • 1` via Cauchy-Schwarz + `simplex_key_lemma`, AND `λ₁(M') ≤ 0`!
    have hM'_leQ : ((Q : ℂ) • (1 : Matrix Q3 Q3 ℂ) - M').PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(isHermitian_real_smul (Matrix.isHermitian_one (n := Q3)) Q).sub hM'_H, fun z => ?_⟩
      let dq : Q3 → ℝ := fun ξ => Q - d' ξ
      have hdq_pos : ∀ ξ : Q3, 0 < dq ξ := by
        rintro ⟨i, j, k⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          (dsimp [dq, d', diagA, Q]; linarith only [hq1_nn, hq2_nn, hq3_nn, hq12, hq23, hq3h, hpoly, hQ_pos])
      have hU := simplex_key_lemma hp0 ha1 ha2 ha3 hx1 hx2 hx3 hr_nn hp_sum'
      have hsum_dq : ∑ ξ : Q3, p ξ / dq ξ ≤ 7 / 8 := by
        have heq : ∑ ξ : Q3, p ξ / dq ξ = simplexU p0 a1 a2 a3 x1 x2 x3 r := by
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two, dq, d', diagA, simplexU]
          have h111 : p (1, 1, 1) = 0 := hr0
          conv_lhs => rw [h111, zero_div, add_zero]
          dsimp [Q]
          have e1 : q1 + q2 + q3 - -(2 - q1 - q2 - q3) = 2 := by ring
          have e2 : q1 + q2 + q3 - -(1 + q1 - q2 - q3) = 1 + 2 * (a1 + x2 + x3 + r) := by rw [← hq1_eq]; ring
          have e3 : q1 + q2 + q3 - -(1 + q2 - q1 - q3) = 1 + 2 * (a2 + x1 + x3 + r) := by rw [← hq2_eq]; ring
          have e4 : q1 + q2 + q3 - -(1 + q3 - q1 - q2) = 1 + 2 * (a3 + x1 + x2 + r) := by rw [← hq3_eq]; ring
          have e5 : q1 + q2 + q3 - -(q1 + q2 - q3) = 2 * ((a1 + x2 + x3 + r) + (a2 + x1 + x3 + r)) := by
            rw [← hq1_eq, ← hq2_eq]; ring
          have e6 : q1 + q2 + q3 - -(q1 + q3 - q2) = 2 * ((a1 + x2 + x3 + r) + (a3 + x1 + x2 + r)) := by
            rw [← hq1_eq, ← hq3_eq]; ring
          have e7 : q1 + q2 + q3 - -(q2 + q3 - q1) = 2 * ((a2 + x1 + x3 + r) + (a3 + x1 + x2 + r)) := by
            rw [← hq2_eq, ← hq3_eq]; ring
          rw [e1, e2, e3, e4, e5, e6, e7]
          dsimp [p0, a1, a2, a3, x1, x2, x3, r]
          ring
        rw [heq]; linarith
      have hcs := rank1_diag_cs dq p v z hdq_pos hv_norm_sq
      have hre : (star z ⬝ᵥ (((Q : ℂ) • (1 : Matrix Q3 Q3 ℂ) - M') *ᵥ z)).re =
          (∑ ξ : Q3, dq ξ * ‖z ξ‖ ^ 2) - ‖star v ⬝ᵥ z‖ ^ 2 := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
        have h1 : (star z ⬝ᵥ (((Q : ℂ) • (1 : Matrix Q3 Q3 ℂ)) *ᵥ z)).re = ∑ ξ : Q3, Q * ‖z ξ‖ ^ 2 := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
            Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [Pi.star_apply, RCLike.star_def, mul_comm (starRingEnd ℂ (z ξ)), Complex.mul_conj,
            ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have h2 := quad_diag_add_rank1 d' v z
        change (star z ⬝ᵥ (M' *ᵥ z)).re = (∑ ξ : Q3, d' ξ * ‖z ξ‖ ^ 2) + ‖star v ⬝ᵥ z‖ ^ 2 at h2
        rw [h1, h2]
        have hdiff : ∑ ξ : Q3, Q * ‖z ξ‖ ^ 2 - ∑ ξ : Q3, d' ξ * ‖z ξ‖ ^ 2 =
            ∑ ξ : Q3, dq ξ * ‖z ξ‖ ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ξ _ => by dsimp [dq]; ring
        linarith
      have him : (star z ⬝ᵥ (((Q : ℂ) • (1 : Matrix Q3 Q3 ℂ) - M') *ᵥ z)).im = 0 := by
        let A : Matrix Q3 Q3 ℂ := (Q : ℂ) • (1 : Matrix Q3 Q3 ℂ) - M'
        have hH : Aᴴ = A := ((isHermitian_real_smul (Matrix.isHermitian_one (n := Q3)) Q).sub hM'_H).eq
        have hst : star (star z ⬝ᵥ (A *ᵥ z)) = star z ⬝ᵥ (A *ᵥ z) := by
          calc star (star z ⬝ᵥ (A *ᵥ z))
              = ∑ x, ∑ y, z x * star (A x y) * star (z y) := by
                  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ y, ∑ x, star (z y) * A y x * z x := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
                  have hij := congr_fun (congr_fun hH y) x
                  simp only [Matrix.conjTranspose_apply] at hij
                  rw [hij]; ring
            _ = star z ⬝ᵥ (A *ᵥ z) := by
                  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
        have him' := congrArg Complex.im hst
        simp only [RCLike.star_def, Complex.conj_im] at him'
        linarith
      have hsum_nn : 0 ≤ ∑ ξ : Q3, dq ξ * ‖z ξ‖ ^ 2 :=
        Finset.sum_nonneg fun ξ _ => mul_nonneg (hdq_pos ξ).le (sq_nonneg _)
      have hle_z : ‖star v ⬝ᵥ z‖ ^ 2 ≤ (7 / 8) * ∑ ξ : Q3, dq ξ * ‖z ξ‖ ^ 2 :=
        le_trans hcs (mul_le_mul_of_nonneg_right hsum_dq hsum_nn)
      exact Complex.nonneg_iff.mpr ⟨by rw [hre]; linarith only [hsum_nn, hle_z], him.symm⟩
    -- `M'` has at most one positive eigenvalue (`lam' 1 ≤ 0`) and `lam' 0 ≤ Q`
    have hM'_pt : posTrace hM'_H ≤ Q :=
      posTrace_nonpos_diag_add_rank1_le d' v Q hQ_pos
        (fun ξ => by by_cases h111 : ξ = (1, 1, 1) <;> simp [d', h111, ha_nonpos])
        hM'_H hM'_leQ
    have hpt_add : posTrace hM ≤ posTrace hR111_H + posTrace hM'_H := by
      rw [posTrace_congr hM (hR111_H.add hM'_H) hM_split]
      exact posTrace_add_le hR111_H hM'_H
    rw [hpos_two, max_eq_left hlam0_pos.le, max_eq_left hlam1_le0.le] at hpt_add
    linarith
  -- Step 4: Active regime (`0 < Q < 1`, `q1 + q2 < 1/2`, `r > 0`, `Q < lam 0 < 1`, `0 < lam 1 ≤ 1 - Q`)
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
  have hlam1_lt : lam 1 < 1 - Q := by
    apply lt_of_le_of_ne hlam1_le
    intro heq
    have hv111_ne : v (1, 1, 1) ≠ 0 := by
      simp only [v, ne_eq, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
      exact not_le.mpr hr_pos
    have h111 := congr_fun (hw_eig 1) (1, 1, 1)
    simp only [M, Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq] at h111
    have hdiag111 : (diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) *ᵥ w 1) (1, 1, 1) =
        ((1 - Q : ℝ) : ℂ) * w 1 (1, 1, 1) := by
      simp only [mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, diagA, Q]
      congr 1; push_cast; ring
    have hrank111 : (Matrix.vecMulVec v (star v) *ᵥ w 1) (1, 1, 1) = v (1, 1, 1) * (star v ⬝ᵥ w 1) := by
      simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => by ring
    rw [hdiag111, hrank111] at h111
    have hvw0 : star v ⬝ᵥ w 1 = 0 := by
      have : v (1, 1, 1) * (star v ⬝ᵥ w 1) = 0 := by linear_combination h111
      exact (mul_eq_zero.mp this).resolve_left hv111_ne
    have hw_rest : ∀ ξ : Q3, ξ ≠ (1, 1, 1) → w 1 ξ = 0 := by
      intro ξ hne
      have hξ := congr_fun (hw_eig 1) ξ
      simp only [M, Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq] at hξ
      have hd : (diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) *ᵥ w 1) ξ =
          (diagA q1 q2 q3 ξ : ℂ) * w 1 ξ := by
        simp [mulVec, dotProduct, Matrix.diagonal_apply]
      have hrk : (Matrix.vecMulVec v (star v) *ᵥ w 1) ξ = v ξ * (star v ⬝ᵥ w 1) := by
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ' _ => by ring
      rw [hd, hrk, hvw0, mul_zero, add_zero] at hξ
      have hne_d : ((diagA q1 q2 q3 ξ - (1 - Q) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [ha_nonpos ξ hne])
      have hmul0 : ((diagA q1 q2 q3 ξ - (1 - Q) : ℝ) : ℂ) * w 1 ξ = 0 := by
        push_cast at hξ ⊢; linear_combination hξ
      exact (mul_eq_zero.mp hmul0).resolve_left hne_d
    have hw111 : w 1 (1, 1, 1) = 0 := by
      have hdot : star v ⬝ᵥ w 1 = star (v (1, 1, 1)) * w 1 (1, 1, 1) := by
        rw [dotProduct, Finset.sum_eq_single (1, 1, 1)]
        · simp
        · intro ξ _ hne; simp [hw_rest ξ hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot] at hvw0
      exact (mul_eq_zero.mp hvw0).resolve_left (star_ne_zero.mpr hv111_ne)
    have hw_zero : w 1 = 0 := by
      ext ξ; by_cases h : ξ = (1, 1, 1)
      · subst h; exact hw111
      · exact hw_rest ξ h
    have h1 := hw_orth 1 1
    rw [hw_zero, if_pos rfl] at h1
    simp at h1
  -- Secular equation `f(lam k) = 0` directly from eigenvector equation `M *ᵥ w k = lam k • w k`
  let f : ℝ → ℝ := fun t => 1 - ∑ ξ : Q3, p ξ / (t - diagA q1 q2 q3 ξ)
  have hsecular : ∀ k : Fin 8, (∀ ξ : Q3, lam k ≠ diagA q1 q2 q3 ξ) → f (lam k) = 0 := by
    intro k hne_all
    have hcoord : ∀ ξ : Q3, w k ξ = (star v ⬝ᵥ w k) * v ξ / ((lam k - diagA q1 q2 q3 ξ : ℝ) : ℂ) := by
      intro ξ
      have hξ := congr_fun (hw_eig k) ξ
      simp only [M, Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hξ
      have hd : (diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) *ᵥ w k) ξ =
          (diagA q1 q2 q3 ξ : ℂ) * w k ξ := by
        simp [mulVec, dotProduct, Matrix.diagonal_apply]
      have hrk : (Matrix.vecMulVec v (star v) *ᵥ w k) ξ = v ξ * (star v ⬝ᵥ w k) := by
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ' _ => by ring
      rw [hd, hrk] at hξ
      have hden : ((lam k - diagA q1 q2 q3 ξ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hne_all ξ))
      rw [eq_div_iff hden]; push_cast; linear_combination -hξ
    have hvw_ne : star v ⬝ᵥ w k ≠ 0 := by
      intro h0
      have hw0 : w k = 0 := by ext ξ; rw [hcoord ξ, h0, zero_mul, zero_div]; rfl
      have h1 := hw_orth k k; rw [hw0, if_pos rfl] at h1; simp at h1
    have hsumC : star v ⬝ᵥ w k = (star v ⬝ᵥ w k) *
        ((∑ ξ : Q3, p ξ / (lam k - diagA q1 q2 q3 ξ) : ℝ) : ℂ) := by
      conv_lhs => rw [dotProduct]
      simp_rw [hcoord, Pi.star_apply]
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hv2 : star (v ξ) * v ξ = (p ξ : ℂ) := by
        rw [mul_comm]
        simp only [v, RCLike.star_def, Complex.conj_ofReal]
        exact_mod_cast Real.mul_self_sqrt (hp_nn ξ)
      rw [← mul_div_assoc, ← mul_assoc, mul_comm (star (v ξ)) (star v ⬝ᵥ w k), mul_assoc, hv2,
        mul_div_assoc]
    have hsum1C : ((∑ ξ : Q3, p ξ / (lam k - diagA q1 q2 q3 ξ) : ℝ) : ℂ) = 1 :=
      mul_left_cancel₀ hvw_ne (by simpa using hsumC.symm)
    have hsum1 : ∑ ξ : Q3, p ξ / (lam k - diagA q1 q2 q3 ξ) = 1 := by exact_mod_cast hsum1C
    dsimp [f]; linarith
  have hf_lam0 : f (lam 0) = 0 := hsecular 0 fun ξ => by
    by_cases h : ξ = (1, 1, 1)
    · subst h; dsimp [diagA, Q]; linarith
    · linarith [ha_nonpos ξ h]
  have hf_lam1 : f (lam 1) = 0 := hsecular 1 fun ξ => by
    by_cases h : ξ = (1, 1, 1)
    · subst h; dsimp [diagA, Q]; linarith
    · linarith [ha_nonpos ξ h]
  -- Unconditional `lam 0 > max(Q, 1 - Q) ≥ max(1/2, Q)` gives `u ≤ 4r`
  let u : ℝ := lam 0 - (1 - Q)
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_ltQ : u < Q := by dsimp [u]; linarith
  have hlam0_half : 1 / 2 < lam 0 := by linarith
  have hsec_le : p0 / (lam 0 + 2 - Q) +
      a1 / (lam 0 + 1 + q1 - q2 - q3) + a2 / (lam 0 + 1 + q2 - q1 - q3) +
      a3 / (lam 0 + 1 + q3 - q1 - q2) +
      x3 / (lam 0 + q1 + q2 - q3) + x2 / (lam 0 + q1 + q3 - q2) +
      x1 / (lam 0 + q2 + q3 - q1) ≤ 3 / 4 := by
    have h := step4_secular_sum_le hp0 ha1 ha2 ha3 hx1 hx2 hx3 hr_nn hp_sum'
      (by rw [← hq1_eq, ← hq2_eq]; exact hq12)
      (by rw [← hq2_eq, ← hq3_eq]; exact hq23)
      (by rw [← hq3_eq]; exact hq3h)
      (by rw [← hq1_eq, ← hq2_eq, ← hq3_eq]; exact hpoly)
      (by rw [← hq1_eq, ← hq2_eq, ← hq3_eq]; exact hQ_pos)
      (by rw [← hq1_eq, ← hq2_eq, ← hq3_eq]; exact hQ1)
      (by rw [← hq1_eq, ← hq2_eq, ← hq3_eq]; exact hlam0_Q)
      hlam0_half
    simpa [← hq1_eq, ← hq2_eq, ← hq3_eq] using h
  -- Expand `f (lam 0) = 0` explicitly
  have hf_expand : ∀ t : ℝ, f t =
      1 - r / (t - (1 - Q)) -
      (p0 / (t + 2 - Q) +
       a1 / (t + 1 + q1 - q2 - q3) + a2 / (t + 1 + q2 - q1 - q3) + a3 / (t + 1 + q3 - q1 - q2) +
       x3 / (t + q1 + q2 - q3) + x2 / (t + q1 + q3 - q2) + x1 / (t + q2 + q3 - q1)) := by
    intro t
    dsimp [f]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, diagA]
    dsimp [p0, a1, a2, a3, x1, x2, x3, r, Q]
    have e0 : t - -(2 - q1 - q2 - q3) = t + 2 - (q1 + q2 + q3) := by ring
    have e1 : t - -(1 + q1 - q2 - q3) = t + 1 + q1 - q2 - q3 := by ring
    have e2 : t - -(1 + q2 - q1 - q3) = t + 1 + q2 - q1 - q3 := by ring
    have e3 : t - -(1 + q3 - q1 - q2) = t + 1 + q3 - q1 - q2 := by ring
    have ex3 : t - -(q1 + q2 - q3) = t + q1 + q2 - q3 := by ring
    have ex2 : t - -(q1 + q3 - q2) = t + q1 + q3 - q2 := by ring
    have ex1 : t - -(q2 + q3 - q1) = t + q2 + q3 - q1 := by ring
    have er : t - (1 - q1 - q2 - q3) = t - (1 - (q1 + q2 + q3)) := by ring
    rw [e0, e1, e2, e3, ex3, ex2, ex1, er]; ring
  have hr_eq_u : r = u * (1 -
      (p0 / (lam 0 + 2 - Q) +
       a1 / (lam 0 + 1 + q1 - q2 - q3) + a2 / (lam 0 + 1 + q2 - q1 - q3) +
       a3 / (lam 0 + 1 + q3 - q1 - q2) +
       x3 / (lam 0 + q1 + q2 - q3) + x2 / (lam 0 + q1 + q3 - q2) +
       x1 / (lam 0 + q2 + q3 - q1))) := by
    rw [hf_expand (lam 0)] at hf_lam0
    have hru : r / u = 1 -
        (p0 / (lam 0 + 2 - Q) +
         a1 / (lam 0 + 1 + q1 - q2 - q3) + a2 / (lam 0 + 1 + q2 - q1 - q3) +
         a3 / (lam 0 + 1 + q3 - q1 - q2) +
         x3 / (lam 0 + q1 + q2 - q3) + x2 / (lam 0 + q1 + q3 - q2) +
         x1 / (lam 0 + q2 + q3 - q1)) := by
      dsimp [u]; linarith
    rw [← hru, mul_div_cancel₀ _ hu_pos.ne']
  have hu_le4r : u ≤ 4 * r := by
    have hmul : u * (1 / 4) ≤ r := by
      rw [hr_eq_u]
      exact mul_le_mul_of_nonneg_left (by linarith only [hsec_le]) hu_pos.le
    linarith only [hmul]
  -- Compute `f (1 - lam 0)` using `secular_numerator_factor` and `step4_S_lt_one`
  have hf_1mlam0_pos : 0 < f (1 - lam 0) := by
    have hden1 : 0 < 1 - 2 * Q + u := by dsimp [u]; linarith
    have hden2 : 0 < 1 - 2 * Q + 2 * u := by dsimp [u]; linarith
    have hS_lt : secularS p0 a1 a2 a3 x1 x2 x3 r u < 1 := by
      have h := step4_S_lt_one hp0 ha1 ha2 ha3 hx1 hx2 hx3 hr_pos hp_sum'
        (by rw [← hq1_eq, ← hq2_eq]; exact hq12)
        (by rw [← hq2_eq, ← hq3_eq]; exact hq23)
        (by rw [← hq3_eq]; exact hq3h)
        (by rw [← hq1_eq, ← hq2_eq]; exact hq12_half)
        (by rw [← hq1_eq, ← hq2_eq, ← hq3_eq]; exact hpoly)
        (by rw [← hq1_eq, ← hq2_eq, ← hq3_eq]; exact hQ1)
        hu_pos hu_le4r
      exact h
    -- Helper combining `p / (Q - u + b) + (u / (1 - 2Q + u)) * (p / (1 - Q + u + b))`
    have hcomb : ∀ c b : ℝ, 0 < Q - u + b → 0 < 1 - Q + u + b →
        c / (Q - u + b) + (u / (1 - 2 * Q + u)) * (c / (1 - Q + u + b)) =
        ((1 - 2 * Q + 2 * u) / (1 - 2 * Q + u)) *
          (c * (1 - Q + b) / ((Q - u + b) * (1 - Q + u + b))) := by
      have hgen : ∀ Q' u' c b : ℝ, 0 < 1 - 2 * Q' + u' → 0 < Q' - u' + b → 0 < 1 - Q' + u' + b →
          c / (Q' - u' + b) + (u' / (1 - 2 * Q' + u')) * (c / (1 - Q' + u' + b)) =
          ((1 - 2 * Q' + 2 * u') / (1 - 2 * Q' + u')) *
            (c * (1 - Q' + b) / ((Q' - u' + b) * (1 - Q' + u' + b))) := by
        intro Q' u' c b h1' h2' h3'
        have hfac := secular_numerator_factor Q' u' b
        rw [div_mul_div_comm, div_mul_div_comm,
          div_add_div _ _ h2'.ne' (mul_ne_zero h1'.ne' h3'.ne'),
          div_eq_div_iff (mul_ne_zero h2'.ne' (mul_ne_zero h1'.ne' h3'.ne'))
            (mul_ne_zero h1'.ne' (mul_ne_zero h2'.ne' h3'.ne'))]
        linear_combination (c * (1 - 2 * Q' + u') * (Q' - u' + b) * (1 - Q' + u' + b)) * hfac
      exact fun c b hb1 hb2 => hgen Q u c b hden1 hb1 hb2
    have hf_eq : f (1 - lam 0) =
        ((1 - 2 * Q + 2 * u) / (1 - 2 * Q + u)) * (1 - secularS p0 a1 a2 a3 x1 x2 x3 r u) := by
      rw [hf_expand (1 - lam 0)]
      have h1ml : 1 - lam 0 - (1 - Q) = -(1 - 2 * Q + u) := by dsimp [u]; ring
      have hlam_eq : lam 0 = 1 - Q + u := by dsimp [u]; ring
      have h1ml_eq : 1 - lam 0 = Q - u := by dsimp [u]; ring
      conv_lhs => rw [h1ml, div_neg, sub_neg_eq_add, hr_eq_u, h1ml_eq, hlam_eq]
      have hS_unfold : secularS p0 a1 a2 a3 x1 x2 x3 r u =
          p0 * (1 - Q + (2 - Q)) / ((Q - u + (2 - Q)) * (1 - Q + u + (2 - Q))) +
          a1 * (1 - Q + (1 + q1 - q2 - q3)) / ((Q - u + (1 + q1 - q2 - q3)) * (1 - Q + u + (1 + q1 - q2 - q3))) +
          a2 * (1 - Q + (1 + q2 - q1 - q3)) / ((Q - u + (1 + q2 - q1 - q3)) * (1 - Q + u + (1 + q2 - q1 - q3))) +
          a3 * (1 - Q + (1 + q3 - q1 - q2)) / ((Q - u + (1 + q3 - q1 - q2)) * (1 - Q + u + (1 + q3 - q1 - q2))) +
          x3 * (1 - Q + (q1 + q2 - q3)) / ((Q - u + (q1 + q2 - q3)) * (1 - Q + u + (q1 + q2 - q3))) +
          x2 * (1 - Q + (q1 + q3 - q2)) / ((Q - u + (q1 + q3 - q2)) * (1 - Q + u + (q1 + q3 - q2))) +
          x1 * (1 - Q + (q2 + q3 - q1)) / ((Q - u + (q2 + q3 - q1)) * (1 - Q + u + (q2 + q3 - q1))) := by
        unfold secularS
        simp only [← hq1_eq, ← hq2_eq, ← hq3_eq]
        have hdiv : ∀ c a1 a2 b1 b2 : ℝ, a1 = a2 → b1 = b2 → c * a1 / b1 = c * a2 / b2 := by
          rintro c _ _ _ _ rfl rfl; rfl
        have t0 := hdiv p0 (3 - 2 * (q1 + q2 + q3)) (1 - Q + (2 - Q))
          ((2 - u) * (3 - 2 * (q1 + q2 + q3) + u)) ((Q - u + (2 - Q)) * (1 - Q + u + (2 - Q)))
          (by dsimp [Q]; ring) (by dsimp [Q]; ring)
        have t1 := hdiv a1 (2 - 2 * q2 - 2 * q3) (1 - Q + (1 + q1 - q2 - q3))
          ((1 + 2 * q1 - u) * (2 - 2 * q2 - 2 * q3 + u))
          ((Q - u + (1 + q1 - q2 - q3)) * (1 - Q + u + (1 + q1 - q2 - q3)))
          (by dsimp [Q]; ring) (by dsimp [Q]; ring)
        have t2 := hdiv a2 (2 - 2 * q1 - 2 * q3) (1 - Q + (1 + q2 - q1 - q3))
          ((1 + 2 * q2 - u) * (2 - 2 * q1 - 2 * q3 + u))
          ((Q - u + (1 + q2 - q1 - q3)) * (1 - Q + u + (1 + q2 - q1 - q3)))
          (by dsimp [Q]; ring) (by dsimp [Q]; ring)
        have t3 := hdiv a3 (2 - 2 * q1 - 2 * q2) (1 - Q + (1 + q3 - q1 - q2))
          ((1 + 2 * q3 - u) * (2 - 2 * q1 - 2 * q2 + u))
          ((Q - u + (1 + q3 - q1 - q2)) * (1 - Q + u + (1 + q3 - q1 - q2)))
          (by dsimp [Q]; ring) (by dsimp [Q]; ring)
        have tx3 := hdiv x3 (1 - 2 * q3) (1 - Q + (q1 + q2 - q3))
          ((2 * (q1 + q2) - u) * (1 - 2 * q3 + u))
          ((Q - u + (q1 + q2 - q3)) * (1 - Q + u + (q1 + q2 - q3)))
          (by dsimp [Q]; ring) (by dsimp [Q]; ring)
        have tx2 := hdiv x2 (1 - 2 * q2) (1 - Q + (q1 + q3 - q2))
          ((2 * (q1 + q3) - u) * (1 - 2 * q2 + u))
          ((Q - u + (q1 + q3 - q2)) * (1 - Q + u + (q1 + q3 - q2)))
          (by dsimp [Q]; ring) (by dsimp [Q]; ring)
        have tx1 := hdiv x1 (1 - 2 * q1) (1 - Q + (q2 + q3 - q1))
          ((2 * (q2 + q3) - u) * (1 - 2 * q1 + u))
          ((Q - u + (q2 + q3 - q1)) * (1 - Q + u + (q2 + q3 - q1)))
          (by dsimp [Q]; ring) (by dsimp [Q]; ring)
        rw [t0, t1, t2, t3, tx3, tx2, tx1]
      -- Apply `hcomb` to each of the 7 terms
      have c0 := hcomb p0 (2 - Q) (by linarith) (by linarith)
      have c1 := hcomb a1 (1 + q1 - q2 - q3) (by dsimp [Q]; linarith) (by dsimp [Q]; linarith)
      have c2 := hcomb a2 (1 + q2 - q1 - q3) (by dsimp [Q]; linarith) (by dsimp [Q]; linarith)
      have c3 := hcomb a3 (1 + q3 - q1 - q2) (by dsimp [Q]; linarith) (by dsimp [Q]; linarith)
      have cx3 := hcomb x3 (q1 + q2 - q3) (by dsimp [Q]; linarith) (by dsimp [Q]; linarith)
      have cx2 := hcomb x2 (q1 + q3 - q2) (by dsimp [Q]; linarith) (by dsimp [Q]; linarith)
      have cx1 := hcomb x1 (q2 + q3 - q1) (by dsimp [Q]; linarith) (by dsimp [Q]; linarith)
      have hstep : 1 + u / (1 - 2 * Q + u) = (1 - 2 * Q + 2 * u) / (1 - 2 * Q + u) := by
        have h1 : 1 - 2 * Q + u ≠ 0 := hden1.ne'
        field_simp; ring
      -- Rewrite the denominators in `f (1 - lam 0)` to match `c0..cx1`
      rw [hS_unfold]
      have eq_rhs :
          ((1 - 2 * Q + 2 * u) / (1 - 2 * Q + u)) *
            (1 - (p0 * (1 - Q + (2 - Q)) / ((Q - u + (2 - Q)) * (1 - Q + u + (2 - Q))) +
                  a1 * (1 - Q + (1 + q1 - q2 - q3)) / ((Q - u + (1 + q1 - q2 - q3)) * (1 - Q + u + (1 + q1 - q2 - q3))) +
                  a2 * (1 - Q + (1 + q2 - q1 - q3)) / ((Q - u + (1 + q2 - q1 - q3)) * (1 - Q + u + (1 + q2 - q1 - q3))) +
                  a3 * (1 - Q + (1 + q3 - q1 - q2)) / ((Q - u + (1 + q3 - q1 - q2)) * (1 - Q + u + (1 + q3 - q1 - q2))) +
                  x3 * (1 - Q + (q1 + q2 - q3)) / ((Q - u + (q1 + q2 - q3)) * (1 - Q + u + (q1 + q2 - q3))) +
                  x2 * (1 - Q + (q1 + q3 - q2)) / ((Q - u + (q1 + q3 - q2)) * (1 - Q + u + (q1 + q3 - q2))) +
                  x1 * (1 - Q + (q2 + q3 - q1)) / ((Q - u + (q2 + q3 - q1)) * (1 - Q + u + (q2 + q3 - q1))))) =
          (1 + u / (1 - 2 * Q + u)) -
            ((p0 / (Q - u + (2 - Q)) + u / (1 - 2 * Q + u) * (p0 / (1 - Q + u + (2 - Q)))) +
             (a1 / (Q - u + (1 + q1 - q2 - q3)) + u / (1 - 2 * Q + u) * (a1 / (1 - Q + u + (1 + q1 - q2 - q3)))) +
             (a2 / (Q - u + (1 + q2 - q1 - q3)) + u / (1 - 2 * Q + u) * (a2 / (1 - Q + u + (1 + q2 - q1 - q3)))) +
             (a3 / (Q - u + (1 + q3 - q1 - q2)) + u / (1 - 2 * Q + u) * (a3 / (1 - Q + u + (1 + q3 - q1 - q2)))) +
             (x3 / (Q - u + (q1 + q2 - q3)) + u / (1 - 2 * Q + u) * (x3 / (1 - Q + u + (q1 + q2 - q3)))) +
             (x2 / (Q - u + (q1 + q3 - q2)) + u / (1 - 2 * Q + u) * (x2 / (1 - Q + u + (q1 + q3 - q2)))) +
             (x1 / (Q - u + (q2 + q3 - q1)) + u / (1 - 2 * Q + u) * (x1 / (1 - Q + u + (q2 + q3 - q1))))) := by
        rw [c0, c1, c2, c3, cx3, cx2, cx1, hstep]; ring
      rw [eq_rhs]
      have a0a : Q - u + 2 - Q = Q - u + (2 - Q) := by ring
      have a0b : 1 - Q + u + 2 - Q = 1 - Q + u + (2 - Q) := by ring
      have a1a : Q - u + 1 + q1 - q2 - q3 = Q - u + (1 + q1 - q2 - q3) := by ring
      have a1b : 1 - Q + u + 1 + q1 - q2 - q3 = 1 - Q + u + (1 + q1 - q2 - q3) := by ring
      have a2a : Q - u + 1 + q2 - q1 - q3 = Q - u + (1 + q2 - q1 - q3) := by ring
      have a2b : 1 - Q + u + 1 + q2 - q1 - q3 = 1 - Q + u + (1 + q2 - q1 - q3) := by ring
      have a3a : Q - u + 1 + q3 - q1 - q2 = Q - u + (1 + q3 - q1 - q2) := by ring
      have a3b : 1 - Q + u + 1 + q3 - q1 - q2 = 1 - Q + u + (1 + q3 - q1 - q2) := by ring
      have x3a : Q - u + q1 + q2 - q3 = Q - u + (q1 + q2 - q3) := by ring
      have x3b : 1 - Q + u + q1 + q2 - q3 = 1 - Q + u + (q1 + q2 - q3) := by ring
      have x2a : Q - u + q1 + q3 - q2 = Q - u + (q1 + q3 - q2) := by ring
      have x2b : 1 - Q + u + q1 + q3 - q2 = 1 - Q + u + (q1 + q3 - q2) := by ring
      have x1a : Q - u + q2 + q3 - q1 = Q - u + (q2 + q3 - q1) := by ring
      have x1b : 1 - Q + u + q2 + q3 - q1 = 1 - Q + u + (q2 + q3 - q1) := by ring
      rw [a0a, a0b, a1a, a1b, a2a, a2b, a3a, a3b, x3a, x3b, x2a, x2b, x1a, x1b]
      ring
    rw [hf_eq]
    exact mul_pos (div_pos hden2 hden1) (by linarith)
  -- Strict monotonicity of `f` on `(0, 1 - Q)` forces `lam 1 < 1 - lam 0`!
  by_contra hnot
  push Not at hnot
  have ht1_pos : 0 < 1 - lam 0 := by linarith
  have ht1_lt : 1 - lam 0 < 1 - Q := by linarith
  have hmono : f (1 - lam 0) ≤ f (lam 1) := by
    dsimp [f]
    have hsum_le : ∑ ξ : Q3, p ξ / (lam 1 - diagA q1 q2 q3 ξ) ≤
        ∑ ξ : Q3, p ξ / (1 - lam 0 - diagA q1 q2 q3 ξ) := by
      refine Finset.sum_le_sum fun ξ _ => ?_
      by_cases h111 : ξ = (1, 1, 1)
      · subst h111
        have hneg1 : lam 1 - diagA q1 q2 q3 (1, 1, 1) < 0 := by dsimp [diagA, Q]; linarith
        have hneg2 : 1 - lam 0 - diagA q1 q2 q3 (1, 1, 1) < 0 := by dsimp [diagA, Q]; linarith
        -- Since `1 - lam 0 ≤ lam 1 < 1 - Q`, `0 < (1 - Q) - lam 1 ≤ (1 - Q) - (1 - lam 0)`,
        -- so `-r / ((1-Q) - lam 1) ≤ -r / ((1-Q) - (1 - lam 0))`!
        have hpos1 : 0 < diagA q1 q2 q3 (1, 1, 1) - lam 1 := by linarith
        have hpos2 : diagA q1 q2 q3 (1, 1, 1) - lam 1 ≤ diagA q1 q2 q3 (1, 1, 1) - (1 - lam 0) := by
          linarith
        have hdiv := div_le_div_of_nonneg_left (hp_nn (1, 1, 1)) hpos1 hpos2
        have eq1 : p (1, 1, 1) / (lam 1 - diagA q1 q2 q3 (1, 1, 1)) =
            -(p (1, 1, 1) / (diagA q1 q2 q3 (1, 1, 1) - lam 1)) := by
          rw [← div_neg]; congr 1; ring
        have eq2 : p (1, 1, 1) / (1 - lam 0 - diagA q1 q2 q3 (1, 1, 1)) =
            -(p (1, 1, 1) / (diagA q1 q2 q3 (1, 1, 1) - (1 - lam 0))) := by
          rw [← div_neg]; congr 1; ring
        rw [eq1, eq2]; linarith
      · have hpos : 0 < 1 - lam 0 - diagA q1 q2 q3 ξ := by linarith [ha_nonpos ξ h111]
        exact div_le_div_of_nonneg_left (hp_nn ξ) hpos (by linarith)
    linarith
  linarith

end Step3And4RankOnePerturbation

section PureToGeneralTheorem32

/-- Swap permutation on qubits `(1, 2)` and `(2, 3)`. -/
def swap12Equiv : Q3 ≃ Q3 where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swap23Equiv : Q3 ≃ Q3 where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def permMat (e : Q3 ≃ Q3) : Matrix Q3 Q3 ℂ :=
  Matrix.of fun x y => if e y = x then 1 else 0

lemma permMat_unitary (e : Q3 ≃ Q3) :
    (permMat e)ᴴ * permMat e = 1 ∧ permMat e * (permMat e)ᴴ = 1 := by
  constructor
  · ext x y
    simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (e x)]
    · by_cases h : x = y
      · subst h; simp
      · simp [h, e.injective.ne (Ne.symm h)]
    · intro z _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext x y
    simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (e.symm x)]
    · by_cases h : x = y
      · subst h; simp
      · simp [h]
    · intro z _ hne
      have : e z ≠ x := fun hc => hne (by rw [← hc, e.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_conj_apply (e : Q3 ≃ Q3) (M : Matrix Q3 Q3 ℂ) (x y : Q3) :
    (permMat e * M * (permMat e)ᴴ) x y = M (e.symm x) (e.symm y) := by
  simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rw [Finset.sum_eq_single (e.symm x)]
    · simp
    · intro z _ hne
      have : e z ≠ x := fun hc => hne (by rw [← hc, e.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hne
    have : e z ≠ y := fun hc => hne (by rw [← hc, e.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_vecMulVec (e : Q3 ≃ Q3) (ψ : Q3 → ℂ) :
    permMat e * Matrix.vecMulVec ψ (star ψ) * (permMat e)ᴴ =
      Matrix.vecMulVec (ψ ∘ e.symm) (star (ψ ∘ e.symm)) := by
  ext x y; rw [permMat_conj_apply]; simp [Matrix.vecMulVec_apply]

lemma S1_swap12 (ρ : Matrix Q3 Q3 ℂ) :
    S1 (permMat swap12Equiv * ρ * (permMat swap12Equiv)ᴴ) =
      permMat swap12Equiv * S1 ρ * (permMat swap12Equiv)ᴴ := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  rw [permMat_conj_apply]
  simp only [S1, rho1, rho2, rho3, kron3, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply, permMat_conj_apply, swap12Equiv, Equiv.coe_fn_symm_mk]
  simp only [Fin.sum_univ_two]; ring

lemma S1_swap23 (ρ : Matrix Q3 Q3 ℂ) :
    S1 (permMat swap23Equiv * ρ * (permMat swap23Equiv)ᴴ) =
      permMat swap23Equiv * S1 ρ * (permMat swap23Equiv)ᴴ := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  rw [permMat_conj_apply]
  simp only [S1, rho1, rho2, rho3, kron3, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply, permMat_conj_apply, swap23Equiv, Equiv.coe_fn_symm_mk]
  simp only [Fin.sum_univ_two]; ring

/-- Pure-state bound `Tr((I₈ - S₁(|ψ⟩⟨ψ|) + |ψ⟩⟨ψ|)_+) ≤ 1` when marginals are diagonal and
sorted `0 ≤ q₁ ≤ q₂ ≤ q₃ ≤ 1/2`. -/
private lemma pure_Btilde_le_one_sorted (ψ : Q3 → ℂ)
    (hnorm : ∑ ξ : Q3, ψ ξ * star (ψ ξ) = 1)
    {q1 q2 q3 : ℝ} (hq1 : 0 ≤ q1) (hq12 : q1 ≤ q2) (hq23 : q2 ≤ q3) (hq3h : q3 ≤ 1 / 2)
    (hr1 : rho1 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q1 : ℂ), (q1 : ℂ)])
    (hr2 : rho2 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q2 : ℂ), (q2 : ℂ)])
    (hr3 : rho3 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q3 : ℂ), (q3 : ℂ)]) :
    let ρ := Matrix.vecMulVec ψ (star ψ)
    posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ))).add
      (isHermitian_vecMulVec_self ψ)) ≤ 1 := by
  intro ρ
  have hq2_nn : 0 ≤ q2 := le_trans hq1 hq12
  have hq3_nn : 0 ≤ q3 := le_trans hq2_nn hq23
  have hpoly := polygon_ineq_from_diag ψ hnorm hq1 hq2_nn hq3_nn hq3h hr1 hr2 hr3
  let p : Q3 → ℝ := fun ξ => ‖ψ ξ‖ ^ 2
  have hp_nn : ∀ ξ, 0 ≤ p ξ := fun ξ => sq_nonneg _
  have hp_re : ∀ ξ, (ψ ξ * star (ψ ξ)).re = p ξ := fun ξ => by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hp_sum : ∑ ξ : Q3, p ξ = 1 := by
    have h := congrArg Complex.re hnorm
    rw [Complex.re_sum, Complex.one_re] at h
    convert h using 1; exact Finset.sum_congr rfl fun ξ _ => (hp_re ξ).symm
  have hq1_eq : q1 = p (1, 0, 0) + p (1, 0, 1) + p (1, 1, 0) + p (1, 1, 1) := by
    have h := congrArg Complex.re (congr_fun (congr_fun hr1 1) 1)
    simp only [rho1, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re,
      Fin.sum_univ_two, Complex.add_re] at h
    simp only [hp_re] at h; linarith
  have hq2_eq : q2 = p (0, 1, 0) + p (0, 1, 1) + p (1, 1, 0) + p (1, 1, 1) := by
    have h := congrArg Complex.re (congr_fun (congr_fun hr2 1) 1)
    simp only [rho2, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re,
      Fin.sum_univ_two, Complex.add_re] at h
    simp only [hp_re] at h; linarith
  have hq3_eq : q3 = p (0, 0, 1) + p (0, 1, 1) + p (1, 0, 1) + p (1, 1, 1) := by
    have h := congrArg Complex.re (congr_fun (congr_fun hr3 1) 1)
    simp only [rho3, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re,
      Fin.sum_univ_two, Complex.add_re] at h
    simp only [hp_re] at h; linarith
  -- Identify `1 - S1 ρ = diagonal (diagA q1 q2 q3)`
  have hA_eq : 1 - S1 ρ = diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) := by
    rw [S1, hr1, hr2, hr3]
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
    simp [kron3, diagA, Matrix.kroneckerMap_apply] <;> ring
  -- Diagonal phase-removal unitary `D` mapping `ψ ↦ v`
  let ω : Q3 → ℂ := fun ξ => if ψ ξ = 0 then 1 else star (ψ ξ) / (‖ψ ξ‖ : ℂ)
  have hω_unit : ∀ ξ, ω ξ * star (ω ξ) = 1 := fun ξ => by
    dsimp [ω]; split_ifs with h
    · simp
    · simp only [RCLike.star_def, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      rw [div_mul_div_comm]
      have hnum : (starRingEnd ℂ) (ψ ξ) * ψ ξ = ((‖ψ ξ‖ : ℂ) * (‖ψ ξ‖ : ℂ)) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hnum]
      have hne : (‖ψ ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      exact div_self (mul_ne_zero hne hne)
  have hω_mul : ∀ ξ, ω ξ * ψ ξ = (Real.sqrt (p ξ) : ℂ) := fun ξ => by
    dsimp [ω, p]
    rw [Real.sqrt_sq (norm_nonneg _)]
    split_ifs with h
    · simp [h]
    · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne : (‖ψ ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      push_cast; rw [sq, mul_div_cancel_right₀ _ hne]
  let D : Matrix Q3 Q3 ℂ := diagonal ω
  have hDH : Dᴴ = diagonal (star ω) := diagonal_conjTranspose ω
  have hDD : Dᴴ * D = 1 := by
    rw [hDH, diagonal_mul_diagonal]
    ext ξ ξ'; by_cases h : ξ = ξ'
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      rw [mul_comm]; exact hω_unit ξ
    · simp [h]
  have hDDs : D * Dᴴ = 1 := by
    rw [hDH, diagonal_mul_diagonal]
    ext ξ ξ'; by_cases h : ξ = ξ'
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      exact hω_unit ξ
    · simp [h]
  let v : Q3 → ℂ := fun ξ => (Real.sqrt (p ξ) : ℂ)
  have hconj : D * (1 - S1 ρ + ρ) * Dᴴ =
      diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) + Matrix.vecMulVec v (star v) := by
    have h1 : D * diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) * Dᴴ =
        diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) := by
      rw [hDH, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext ξ ξ'; by_cases h : ξ = ξ'
      · subst h
        simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
        have hu := hω_unit ξ
        linear_combination (diagA q1 q2 q3 ξ : ℂ) * hu
      · simp [h]
    have h2 : D * ρ * Dᴴ = Matrix.vecMulVec v (star v) := by
      ext ξ ξ'
      simp only [D, hDH, ρ, v, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have h1' := hω_mul ξ
      have h2' : star (ψ ξ') * star (ω ξ') = star (Real.sqrt (p ξ') : ℂ) := by
        rw [← star_mul, hω_mul ξ']
      calc ω ξ * (ψ ξ * star (ψ ξ')) * star (ω ξ')
          = (ω ξ * ψ ξ) * (star (ψ ξ') * star (ω ξ')) := by ring
        _ = (Real.sqrt (p ξ) : ℂ) * star (Real.sqrt (p ξ') : ℂ) := by rw [h1', h2']
    rw [hA_eq, Matrix.mul_add, Matrix.add_mul, h1, h2]
  have hpt_eq := posTrace_unitary_conj
    ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ))).add
      (isHermitian_vecMulVec_self ψ)) hDD
  rw [← hpt_eq]
  have hM_H : (diagonal (fun ξ => (diagA q1 q2 q3 ξ : ℂ)) + Matrix.vecMulVec v (star v)).IsHermitian :=
    (isHermitian_diagonal_real _).add (isHermitian_vecMulVec_self v)
  have hEq_pt := posTrace_congr (isHermitian_conj_unitary
      ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ))).add
        (isHermitian_vecMulVec_self ψ)) D) hM_H hconj
  rw [hEq_pt]
  have hres := rank1_diag_posTrace_le_one p hp_nn hp_sum
    (by rw [← hq1_eq, ← hq2_eq]; exact hq12)
    (by rw [← hq2_eq, ← hq3_eq]; exact hq23)
    (by rw [← hq3_eq]; exact hq3h)
    (by rw [← hq1_eq, ← hq2_eq, ← hq3_eq]; exact hpoly)
  have hres' : posTrace hM_H ≤ 1 := by
    have hM_eq : (diagonal fun ξ => (diagA q1 q2 q3 ξ : ℂ)) + Matrix.vecMulVec v (star v) =
        (diagonal fun ξ => (diagA (p (1,0,0) + p (1,0,1) + p (1,1,0) + p (1,1,1))
          (p (0,1,0) + p (0,1,1) + p (1,1,0) + p (1,1,1))
          (p (0,0,1) + p (0,1,1) + p (1,0,1) + p (1,1,1)) ξ : ℂ)) +
        Matrix.vecMulVec (fun ξ => (Real.sqrt (p ξ) : ℂ)) (star (fun ξ => (Real.sqrt (p ξ) : ℂ))) := by
      simp only [← hq1_eq, ← hq2_eq, ← hq3_eq]; rfl
    rw [posTrace_congr hM_H (by rw [← hM_eq]; exact hM_H) hM_eq]
    exact hres _
  exact hres'

/-- Helper: sort any 3 diagonal marginals into `q1 ≤ q2 ≤ q3` using at most 3 qubit swaps. -/
private lemma pure_Btilde_le_one_diag (ψ : Q3 → ℂ)
    (hnorm : ∑ ξ : Q3, ψ ξ * star (ψ ξ) = 1)
    {q1 q2 q3 : ℝ} (hq1 : 0 ≤ q1) (hq1h : q1 ≤ 1 / 2)
    (hq2 : 0 ≤ q2) (hq2h : q2 ≤ 1 / 2) (hq3 : 0 ≤ q3) (hq3h : q3 ≤ 1 / 2)
    (hr1 : rho1 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q1 : ℂ), (q1 : ℂ)])
    (hr2 : rho2 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q2 : ℂ), (q2 : ℂ)])
    (hr3 : rho3 (Matrix.vecMulVec ψ (star ψ)) = diagonal ![(1 - q3 : ℂ), (q3 : ℂ)]) :
    posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ))).add
      (isHermitian_vecMulVec_self ψ)) ≤ 1 := by
  have hswap12 : ∀ (φ : Q3 → ℂ) (a b c : ℝ),
      (∑ ξ, φ ξ * star (φ ξ) = 1) →
      rho1 (Matrix.vecMulVec φ (star φ)) = diagonal ![(1 - a : ℂ), (a : ℂ)] →
      rho2 (Matrix.vecMulVec φ (star φ)) = diagonal ![(1 - b : ℂ), (b : ℂ)] →
      rho3 (Matrix.vecMulVec φ (star φ)) = diagonal ![(1 - c : ℂ), (c : ℂ)] →
      let φ' := φ ∘ swap12Equiv.symm
      (∑ ξ, φ' ξ * star (φ' ξ) = 1) ∧
      rho1 (Matrix.vecMulVec φ' (star φ')) = diagonal ![(1 - b : ℂ), (b : ℂ)] ∧
      rho2 (Matrix.vecMulVec φ' (star φ')) = diagonal ![(1 - a : ℂ), (a : ℂ)] ∧
      rho3 (Matrix.vecMulVec φ' (star φ')) = diagonal ![(1 - c : ℂ), (c : ℂ)] ∧
      posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self φ))).add
        (isHermitian_vecMulVec_self φ)) =
      posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self φ'))).add
        (isHermitian_vecMulVec_self φ')) := by
    intro φ a b c hn h1 h2 h3 φ'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (Fintype.sum_equiv swap12Equiv.symm
        (fun ξ => φ' ξ * star (φ' ξ)) (fun ξ => φ ξ * star (φ ξ)) fun _ => rfl).trans hn
    · rw [← h2]; ext i i'; simp [φ', rho1, rho2, Matrix.vecMulVec_apply, swap12Equiv]
    · rw [← h1]; ext j j'; simp [φ', rho1, rho2, Matrix.vecMulVec_apply, swap12Equiv]
    · rw [← h3]; ext k k'; simp [φ', rho3, Matrix.vecMulVec_apply, swap12Equiv, Fin.sum_univ_two]; ring
    · obtain ⟨hUU, hUUs⟩ := permMat_unitary swap12Equiv
      have hpt := posTrace_unitary_conj
        ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self φ))).add
          (isHermitian_vecMulVec_self φ)) hUU
      have hEq : permMat swap12Equiv *
          (1 - S1 (Matrix.vecMulVec φ (star φ)) + Matrix.vecMulVec φ (star φ)) *
          (permMat swap12Equiv)ᴴ =
          1 - S1 (Matrix.vecMulVec φ' (star φ')) + Matrix.vecMulVec φ' (star φ') := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUs,
          ← S1_swap12, permMat_vecMulVec]
      exact hpt.symm.trans (posTrace_congr _ _ hEq)
  have hswap23 : ∀ (φ : Q3 → ℂ) (a b c : ℝ),
      (∑ ξ, φ ξ * star (φ ξ) = 1) →
      rho1 (Matrix.vecMulVec φ (star φ)) = diagonal ![(1 - a : ℂ), (a : ℂ)] →
      rho2 (Matrix.vecMulVec φ (star φ)) = diagonal ![(1 - b : ℂ), (b : ℂ)] →
      rho3 (Matrix.vecMulVec φ (star φ)) = diagonal ![(1 - c : ℂ), (c : ℂ)] →
      let φ' := φ ∘ swap23Equiv.symm
      (∑ ξ, φ' ξ * star (φ' ξ) = 1) ∧
      rho1 (Matrix.vecMulVec φ' (star φ')) = diagonal ![(1 - a : ℂ), (a : ℂ)] ∧
      rho2 (Matrix.vecMulVec φ' (star φ')) = diagonal ![(1 - c : ℂ), (c : ℂ)] ∧
      rho3 (Matrix.vecMulVec φ' (star φ')) = diagonal ![(1 - b : ℂ), (b : ℂ)] ∧
      posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self φ))).add
        (isHermitian_vecMulVec_self φ)) =
      posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self φ'))).add
        (isHermitian_vecMulVec_self φ')) := by
    intro φ a b c hn h1 h2 h3 φ'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (Fintype.sum_equiv swap23Equiv.symm
        (fun ξ => φ' ξ * star (φ' ξ)) (fun ξ => φ ξ * star (φ ξ)) fun _ => rfl).trans hn
    · rw [← h1]; ext i i'; simp [φ', rho1, Matrix.vecMulVec_apply, swap23Equiv, Fin.sum_univ_two]; ring
    · rw [← h3]; ext j j'; simp [φ', rho2, rho3, Matrix.vecMulVec_apply, swap23Equiv]
    · rw [← h2]; ext k k'; simp [φ', rho2, rho3, Matrix.vecMulVec_apply, swap23Equiv]
    · obtain ⟨hUU, hUUs⟩ := permMat_unitary swap23Equiv
      have hpt := posTrace_unitary_conj
        ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self φ))).add
          (isHermitian_vecMulVec_self φ)) hUU
      have hEq : permMat swap23Equiv *
          (1 - S1 (Matrix.vecMulVec φ (star φ)) + Matrix.vecMulVec φ (star φ)) *
          (permMat swap23Equiv)ᴴ =
          1 - S1 (Matrix.vecMulVec φ' (star φ')) + Matrix.vecMulVec φ' (star φ') := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUs,
          ← S1_swap23, permMat_vecMulVec]
      exact hpt.symm.trans (posTrace_congr _ _ hEq)
  -- Case split on the 6 orderings of `(q1, q2, q3)`
  rcases le_total q1 q2 with h12 | h21
  · rcases le_total q2 q3 with h23 | h32
    · exact pure_Btilde_le_one_sorted ψ hnorm hq1 h12 h23 hq3h hr1 hr2 hr3
    · obtain ⟨hn1, r1, r2, r3, e1⟩ := hswap23 ψ q1 q2 q3 hnorm hr1 hr2 hr3
      rw [e1]
      rcases le_total q1 q3 with h13 | h31
      · exact pure_Btilde_le_one_sorted _ hn1 hq1 h13 h32 hq2h r1 r2 r3
      · obtain ⟨hn2, r1', r2', r3', e2⟩ := hswap12 _ q1 q3 q2 hn1 r1 r2 r3
        rw [e2]
        exact pure_Btilde_le_one_sorted _ hn2 hq3 h31 h12 hq2h r1' r2' r3'
  · obtain ⟨hn1, r1, r2, r3, e1⟩ := hswap12 ψ q1 q2 q3 hnorm hr1 hr2 hr3
    rw [e1]
    rcases le_total q1 q3 with h13 | h31
    · exact pure_Btilde_le_one_sorted _ hn1 hq2 h21 h13 hq3h r1 r2 r3
    · obtain ⟨hn2, r1', r2', r3', e2⟩ := hswap23 _ q2 q1 q3 hn1 r1 r2 r3
      rw [e2]
      rcases le_total q2 q3 with h23 | h32
      · exact pure_Btilde_le_one_sorted _ hn2 hq2 h23 h31 hq1h r1' r2' r3'
      · obtain ⟨hn3, r1'', r2'', r3'', e3⟩ := hswap12 _ q2 q3 q1 hn2 r1' r2' r3'
        rw [e3]
        exact pure_Btilde_le_one_sorted _ hn3 hq3 h32 h21 hq1h r1'' r2'' r3''

/-- Pure-state case of **Theorem 3.2**: `Tr((X₃(|ψ⟩⟨ψ|) - I₈)_+) ≤ 2`. -/
theorem X3_posTrace_pure_le_two (ψ : Q3 → ℂ) (hnorm : ∑ ξ : Q3, ψ ξ * star (ψ ξ) = 1) :
    posTrace ((isHermitian_X3 (isHermitian_vecMulVec_self ψ)).sub Matrix.isHermitian_one) ≤ 2 := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hρ_psd : ρ.PosSemidef := posSemidef_vecMulVec_self ψ
  have hρ_tr : ρ.trace = 1 := by
    simpa [ρ, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using hnorm
  obtain ⟨U1, q1, hq1, hq1h, hU1, hU1s, hr1⟩ :=
    qubit_diag_unitary ⟨rho1_posSemidef hρ_psd, rho1_trace hρ_tr⟩
  obtain ⟨U2, q2, hq2, hq2h, hU2, hU2s, hr2⟩ :=
    qubit_diag_unitary ⟨rho2_posSemidef hρ_psd, rho2_trace hρ_tr⟩
  obtain ⟨U3, q3, hq3, hq3h, hU3, hU3s, hr3⟩ :=
    qubit_diag_unitary ⟨rho3_posSemidef hρ_psd, rho3_trace hρ_tr⟩
  let U : Matrix Q3 Q3 ℂ := kron3 U1 U2 U3
  have hUU : Uᴴ * U = 1 := by dsimp only [U]; rw [kron3_conjTranspose, kron3_mul, hU1, hU2, hU3, kron3_one]
  have hUUs : U * Uᴴ = 1 := by dsimp only [U]; rw [kron3_conjTranspose, kron3_mul, hU1s, hU2s, hU3s, kron3_one]
  let ψ' : Q3 → ℂ := U *ᵥ ψ
  have hρ'_eq : U * ρ * Uᴴ = Matrix.vecMulVec ψ' (star ψ') := by
    ext x y
    simp only [ρ, ψ', Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hnorm' : ∑ ξ : Q3, ψ' ξ * star (ψ' ξ) = 1 := by
    have htr : (Matrix.vecMulVec ψ' (star ψ')).trace = 1 := by
      rw [← hρ'_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hρ_tr]
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using htr
  have hr1' : rho1 (Matrix.vecMulVec ψ' (star ψ')) = diagonal ![(1 - q1 : ℂ), (q1 : ℂ)] := by
    rw [← hρ'_eq, rho1_local_conj U1 U2 U3 hU2 hU3, hr1]
  have hr2' : rho2 (Matrix.vecMulVec ψ' (star ψ')) = diagonal ![(1 - q2 : ℂ), (q2 : ℂ)] := by
    rw [← hρ'_eq, rho2_local_conj U1 U2 U3 hU1 hU3, hr2]
  have hr3' : rho3 (Matrix.vecMulVec ψ' (star ψ')) = diagonal ![(1 - q3 : ℂ), (q3 : ℂ)] := by
    rw [← hρ'_eq, rho3_local_conj U1 U2 U3 hU1 hU2, hr3]
  have hB_le : posTrace ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ))).add
      (isHermitian_vecMulVec_self ψ)) ≤ 1 := by
    have hpt := posTrace_unitary_conj
      ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ))).add
        (isHermitian_vecMulVec_self ψ)) hUU
    rw [← hpt]
    have hEq : U * (1 - S1 ρ + ρ) * Uᴴ = 1 - S1 (Matrix.vecMulVec ψ' (star ψ')) +
        Matrix.vecMulVec ψ' (star ψ') := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUs,
        ← S1_local_conj U1 U2 U3 hU1 hU1s hU2 hU2s hU3 hU3s, hρ'_eq]
    have hpt2 := posTrace_congr (isHermitian_conj_unitary
        ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ))).add
          (isHermitian_vecMulVec_self ψ)) U)
        ((Matrix.isHermitian_one.sub (isHermitian_S1 (isHermitian_vecMulVec_self ψ'))).add
          (isHermitian_vecMulVec_self ψ')) hEq
    rw [hpt2]
    exact pure_Btilde_le_one_diag ψ' hnorm' hq1 hq1h hq2 hq2h hq3 hq3h hr1' hr2' hr3'
  linarith [step1_spin_flip_reduce ψ hnorm]

/-- **Theorem 3.2 (Trace Bound)**: for every three-qubit density matrix `ρ`,
`Tr((X₃(ρ) - I₈)_+) ≤ 2`. -/
theorem X3_posTrace_le_two {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    posTrace ((isHermitian_X3 hρ.1.isHermitian).sub Matrix.isHermitian_one) ≤ 2 := by
  let hH := hρ.1.isHermitian
  let p : Q3 → ℝ := hH.eigenvalues
  have hp_nn : ∀ a, 0 ≤ p a := fun a => hρ.1.eigenvalues_nonneg a
  have hp_sum : ∑ a : Q3, p a = 1 := by
    have h := re_trace_eq_sum_eigenvalues hH; rw [hρ.2, Complex.one_re] at h; exact h.symm
  let ψ : Q3 → Q3 → ℂ := fun a => ⇑(hH.eigenvectorBasis a)
  have hψ_norm : ∀ a, ∑ ξ : Q3, ψ a ξ * star (ψ a ξ) = 1 := fun a => by
    have h1 := hH.eigenvectorBasis.orthonormal.1 a
    have h2 : star (ψ a) ⬝ᵥ ψ a = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, h1]
      simp
    simpa [dotProduct, Pi.star_apply, mul_comm] using h2
  have hρ_eq : ρ = ∑ a : Q3, p a • Matrix.vecMulVec (ψ a) (star (ψ a)) := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext x y
    have hxy := congr_fun (congr_fun hspec x) y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hxy
    rw [hxy]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.real_smul, ψ, p]
    refine Finset.sum_congr rfl fun a _ => by ring
  let M : Q3 → Matrix Q3 Q3 ℂ := fun a => X3 (Matrix.vecMulVec (ψ a) (star (ψ a))) - 1
  have hM_H : ∀ a, (M a).IsHermitian := fun a =>
    (isHermitian_X3 (isHermitian_vecMulVec_self (ψ a))).sub Matrix.isHermitian_one
  have hdecomp : X3 ρ - 1 = ∑ a : Q3, p a • M a := by
    rw [hρ_eq]
    have hpc : (∑ a : Q3, (p a : ℂ)) = 1 := by exact_mod_cast hp_sum
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    simp only [M, X3, embed1, embed2, embed3, tr1, tr2, tr3, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have h1 : (if i = i' then (1 : ℂ) else 0) * ∑ i0 : Q1, ∑ a : Q3,
        (p a : ℂ) * Matrix.vecMulVec (ψ a) (star (ψ a)) (i0, j, k) (i0, j', k') =
        ∑ a : Q3, (p a : ℂ) * ((if i = i' then 1 else 0) *
          ∑ i0 : Q1, Matrix.vecMulVec (ψ a) (star (ψ a)) (i0, j, k) (i0, j', k')) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i0 _ => by ring
    have h2 : (∑ j0 : Q1, ∑ a : Q3,
        (p a : ℂ) * Matrix.vecMulVec (ψ a) (star (ψ a)) (i, j0, k) (i', j0, k')) *
        (if j = j' then (1 : ℂ) else 0) =
        ∑ a : Q3, (p a : ℂ) * ((∑ j0 : Q1, Matrix.vecMulVec (ψ a) (star (ψ a)) (i, j0, k) (i', j0, k')) *
          (if j = j' then 1 else 0)) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j0 _ => by ring
    have h3 : (∑ k0 : Q1, ∑ a : Q3,
        (p a : ℂ) * Matrix.vecMulVec (ψ a) (star (ψ a)) (i, j, k0) (i', j', k0)) *
        (if k = k' then (1 : ℂ) else 0) =
        ∑ a : Q3, (p a : ℂ) * ((∑ k0 : Q1, Matrix.vecMulVec (ψ a) (star (ψ a)) (i, j, k0) (i', j', k0)) *
          (if k = k' then 1 else 0)) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k0 _ => by ring
    have h4 : (if (i, j, k) = (i', j', k') then (1 : ℂ) else 0) =
        ∑ a : Q3, (p a : ℂ) * (if (i, j, k) = (i', j', k') then 1 else 0) := by
      rw [← Finset.sum_mul, hpc, one_mul]
    conv_lhs => rw [h1, h2, h3, h4]
  have hpt_eq : posTrace ((isHermitian_X3 hρ.1.isHermitian).sub Matrix.isHermitian_one) =
      posTrace (isHermitian_sum (Finset.univ : Finset Q3) (fun a => p a • M a)
        fun a _ => isHermitian_real_smul (hM_H a) _) := by congr 1
  rw [hpt_eq]
  calc _ ≤ ∑ a : Q3, posTrace (isHermitian_real_smul (hM_H a) (p a)) :=
            posTrace_sum_le Finset.univ (fun a => p a • M a) fun a => isHermitian_real_smul (hM_H a) _
    _ = ∑ a : Q3, p a * posTrace (hM_H a) :=
            Finset.sum_congr rfl fun a _ => posTrace_smul (hM_H a) (hp_nn a)
    _ ≤ ∑ a : Q3, p a * 2 :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (X3_posTrace_pure_le_two (ψ a) (hψ_norm a)) (hp_nn a)
    _ = 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Auxiliary PSD and operator-norm bounds for `X₃(ρ)`. -/
lemma tr1_posSemidef {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.PosSemidef) : (tr1 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_tr1 hρ.isHermitian, fun x => ?_⟩
  have h : star x ⬝ᵥ (tr1 ρ *ᵥ x) =
      ∑ i : Q1, star (fun p : Q3 => if p.1 = i then x p.2 else 0) ⬝ᵥ
        (ρ *ᵥ fun p : Q3 => if p.1 = i then x p.2 else 0) := by
    simp only [dotProduct, mulVec, tr1, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
    have hin : ∀ i : Q1,
        (∑ i1 : Q1, ∑ j : Q1, ∑ k : Q1, star (if i1 = i then x (j, k) else 0) *
          ∑ i2 : Q1, ∑ j' : Q1, ∑ k' : Q1, ρ (i1, j, k) (i2, j', k') * (if i2 = i then x (j', k') else 0)) =
        ∑ j : Q1, ∑ k : Q1, ∑ j' : Q1, ∑ k' : Q1, star (x (j, k)) * ρ (i, j, k) (i, j', k') * x (j', k') := by
      intro i
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k' _ => by simp [mul_assoc]
        · intro i2 _ hne; simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro i1 _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hin]
    simp only [Finset.mul_sum, Finset.sum_mul, Fin.sum_univ_two]; ring
  rw [h]; exact Finset.sum_nonneg fun i _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

lemma tr2_posSemidef {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.PosSemidef) : (tr2 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_tr2 hρ.isHermitian, fun x => ?_⟩
  have h : star x ⬝ᵥ (tr2 ρ *ᵥ x) =
      ∑ j : Q1, star (fun p : Q3 => if p.2.1 = j then x (p.1, p.2.2) else 0) ⬝ᵥ
        (ρ *ᵥ fun p : Q3 => if p.2.1 = j then x (p.1, p.2.2) else 0) := by
    simp only [dotProduct, mulVec, tr2, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
    have hin : ∀ j : Q1,
        (∑ i : Q1, ∑ j1 : Q1, ∑ k : Q1, star (if j1 = j then x (i, k) else 0) *
          ∑ i' : Q1, ∑ j2 : Q1, ∑ k' : Q1, ρ (i, j1, k) (i', j2, k') * (if j2 = j then x (i', k') else 0)) =
        ∑ i : Q1, ∑ k : Q1, ∑ i' : Q1, ∑ k' : Q1, star (x (i, k)) * ρ (i, j, k) (i', j, k') * x (i', k') := by
      intro j
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k' _ => by simp [mul_assoc]
        · intro j2 _ hne; simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro j1 _ hne; simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hin]
    simp only [Finset.mul_sum, Finset.sum_mul, Fin.sum_univ_two]; ring
  rw [h]; exact Finset.sum_nonneg fun j _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

lemma tr3_posSemidef {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.PosSemidef) : (tr3 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_tr3 hρ.isHermitian, fun x => ?_⟩
  have h : star x ⬝ᵥ (tr3 ρ *ᵥ x) =
      ∑ k : Q1, star (fun p : Q3 => if p.2.2 = k then x (p.1, p.2.1) else 0) ⬝ᵥ
        (ρ *ᵥ fun p : Q3 => if p.2.2 = k then x (p.1, p.2.1) else 0) := by
    simp only [dotProduct, mulVec, tr3, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
    have hin : ∀ k : Q1,
        (∑ i : Q1, ∑ j : Q1, ∑ k1 : Q1, star (if k1 = k then x (i, j) else 0) *
          ∑ i' : Q1, ∑ j' : Q1, ∑ k2 : Q1, ρ (i, j, k1) (i', j', k2) * (if k2 = k then x (i', j') else 0)) =
        ∑ i : Q1, ∑ j : Q1, ∑ i' : Q1, ∑ j' : Q1, star (x (i, j)) * ρ (i, j, k) (i', j', k) * x (i', j') := by
      intro k
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_eq_single k]
        · simp [mul_assoc]
        · intro k2 _ hne; simp [hne]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro k1 _ hne; simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hin]
    simp only [Finset.mul_sum, Finset.sum_mul, Fin.sum_univ_two]; ring
  rw [h]; exact Finset.sum_nonneg fun k _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

lemma density_le_one {n : Type*} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}
    (hσ : IsDensityMatrix σ) : (1 - σ).PosSemidef := by
  let hH := hσ.1.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hUUs : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : σ = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hsum : ∑ i : n, hH.eigenvalues i = 1 := by
    have h := re_trace_eq_sum_eigenvalues hH; rw [hσ.2, Complex.one_re] at h; exact h.symm
  have hle1 : ∀ i : n, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hσ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hEq : 1 - σ = U * diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * Uᴴ := by simp [hUUs]
    calc 1 - σ = U * (1 : Matrix n n ℂ) * Uᴴ - U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
            rw [← h1, ← hspec]
      _ = U * (1 - diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [hEq]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [posSemidef_diagonal_iff]
  intro i; exact Complex.nonneg_iff.mpr ⟨by simp; linarith [hle1 i], by simp⟩

lemma embed1_posSemidef {A : Matrix Q1 Q1 ℂ} {B : Matrix Q2 Q2 ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (embed1 A B).PosSemidef :=
  hA.kronecker hB

lemma embed2_posSemidef {B : Matrix Q2 Q2 ℂ} {A : Matrix Q1 Q1 ℂ}
    (hB : B.PosSemidef) (hA : A.PosSemidef) : (embed2 B A).PosSemidef := by
  have h : embed2 B A = permMat swap12Equiv * embed1 A B * (permMat swap12Equiv)ᴴ := by
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    rw [permMat_conj_apply]
    simp [embed2, embed1, swap12Equiv, Matrix.kroneckerMap_apply, mul_comm]
  rw [h]
  exact (embed1_posSemidef hA hB).mul_mul_conjTranspose_same (permMat swap12Equiv)

lemma embed3_posSemidef {B : Matrix Q2 Q2 ℂ} {A : Matrix Q1 Q1 ℂ}
    (hB : B.PosSemidef) (hA : A.PosSemidef) : (embed3 B A).PosSemidef := by
  have h : embed3 B A = permMat swap23Equiv * embed2 B A * (permMat swap23Equiv)ᴴ := by
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    rw [permMat_conj_apply]
    simp [embed3, embed2, swap23Equiv]
  rw [h]
  exact (embed2_posSemidef hB hA).mul_mul_conjTranspose_same (permMat swap23Equiv)

lemma X3_posSemidef {ρ : Matrix Q3 Q3 ℂ} (hρ : ρ.PosSemidef) : (X3 ρ).PosSemidef :=
  ((embed1_posSemidef Matrix.PosSemidef.one (tr1_posSemidef hρ)).add
    (embed2_posSemidef (tr2_posSemidef hρ) Matrix.PosSemidef.one)).add
    (embed3_posSemidef (tr3_posSemidef hρ) Matrix.PosSemidef.one)

lemma three_sub_X3_posSemidef {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    ((3 : ℂ) • (1 : Matrix Q3 Q3 ℂ) - X3 ρ).PosSemidef := by
  have htr1 : (tr1 ρ).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, tr1, Fintype.sum_prod_type] using
      (by rw [← hρ.2]; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; ring)
  have htr2 : (tr2 ρ).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, tr2, Fintype.sum_prod_type] using
      (by rw [← hρ.2]; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; ring)
  have htr3 : (tr3 ρ).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, tr3, Fintype.sum_prod_type] using
      (by rw [← hρ.2]; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two])
  have h1 : (embed1 1 (1 - tr1 ρ)).PosSemidef :=
    embed1_posSemidef Matrix.PosSemidef.one (density_le_one ⟨tr1_posSemidef hρ.1, htr1⟩)
  have h2 : (embed2 (1 - tr2 ρ) 1).PosSemidef :=
    embed2_posSemidef (density_le_one ⟨tr2_posSemidef hρ.1, htr2⟩) Matrix.PosSemidef.one
  have h3 : (embed3 (1 - tr3 ρ) 1).PosSemidef :=
    embed3_posSemidef (density_le_one ⟨tr3_posSemidef hρ.1, htr3⟩) Matrix.PosSemidef.one
  have hEq : (3 : ℂ) • (1 : Matrix Q3 Q3 ℂ) - X3 ρ =
      embed1 1 (1 - tr1 ρ) + embed2 (1 - tr2 ρ) 1 + embed3 (1 - tr3 ρ) 1 := by
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    simp only [X3, embed1, embed2, embed3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
    simp [hi, hj, hk] <;> ring
  rw [hEq]; exact (h1.add h2).add h3

lemma X3_trace {ρ : Matrix Q3 Q3 ℂ} (htr : ρ.trace = 1) : (X3 ρ).trace = 6 := by
  have htr' : ∑ i : Q1, ∑ j : Q1, ∑ k : Q1, ρ (i, j, k) (i, j, k) = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using htr
  simp only [Matrix.trace, Matrix.diag_apply, X3, embed1, embed2, embed3, tr1, tr2, tr3,
    Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at htr' ⊢
  simp only [↓reduceIte, one_mul, mul_one]
  linear_combination 6 * htr'

/-- Explicit diagonal form of `X₃(|000⟩⟨000|)`. -/
def X3_diag0 : Q3 → ℝ
  | (0, 0, 0) => 3
  | (1, 0, 0) => 1
  | (0, 1, 0) => 1
  | (0, 0, 1) => 1
  | (1, 1, 0) => 0
  | (1, 0, 1) => 0
  | (0, 1, 1) => 0
  | (1, 1, 1) => 0

lemma X3_proj000_eq_diagonal : X3 proj000 = diagonal (fun ξ => (X3_diag0 ξ : ℂ)) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
  simp [X3, proj000, kron3, proj0, embed1, embed2, embed3, tr1, tr2, tr3, X3_diag0,
    Fin.sum_univ_two] <;> norm_num

lemma proj000_isDensityMatrix : IsDensityMatrix proj000 := by
  have hdiag : proj000 = diagonal (fun ξ : Q3 => if ξ = (0, 0, 0) then (1 : ℂ) else 0) := by
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
    simp [proj000, kron3, proj0]
  refine ⟨?_, ?_⟩
  · rw [hdiag, posSemidef_diagonal_iff]; intro ξ; split_ifs <;> simp
  · rw [hdiag, Matrix.trace_diagonal, Finset.sum_ite_eq']; simp

/-- **Theorem 3.2 (Majorization)**: for every three-qubit density matrix `ρ`,
`X₃(ρ) ≺ X₃(|000⟩⟨000|)`. -/
theorem X3_majorizes {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    Majorizes (isHermitian_X3 hρ.1.isHermitian) (isHermitian_X3 proj000_isDensityMatrix.1.isHermitian) := by
  have hA0 : (X3 ρ).PosSemidef := X3_posSemidef hρ.1
  have hB0 : (X3 proj000).PosSemidef := X3_posSemidef proj000_isDensityMatrix.1
  have hAM : ((3 : ℂ) • (1 : Matrix Q3 Q3 ℂ) - X3 ρ).PosSemidef := three_sub_X3_posSemidef hρ
  have htr : Complex.re (X3 ρ).trace = Complex.re (X3 proj000).trace := by
    rw [X3_trace hρ.2, X3_trace proj000_isDensityMatrix.2]
  -- Explicit descending ordering `σ : Fin 8 ≃ Q3` for `X3_diag0`
  let listQ3 : Fin 8 → Q3
    | 0 => (0, 0, 0)
    | 1 => (1, 0, 0)
    | 2 => (0, 1, 0)
    | 3 => (0, 0, 1)
    | 4 => (1, 1, 0)
    | 5 => (1, 0, 1)
    | 6 => (0, 1, 1)
    | 7 => (1, 1, 1)
  let invQ3 : Q3 → Fin 8
    | (0, 0, 0) => 0
    | (1, 0, 0) => 1
    | (0, 1, 0) => 2
    | (0, 0, 1) => 3
    | (1, 1, 0) => 4
    | (1, 0, 1) => 5
    | (0, 1, 1) => 6
    | (1, 1, 1) => 7
  let σ8 : Fin 8 ≃ Q3 :=
    { toFun := listQ3
      invFun := invQ3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨i, j, k⟩ => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl }
  let σ : Fin (Fintype.card Q3) ≃ Q3 := (finCongr (by decide : Fintype.card Q3 = 8)).trans σ8
  have hanti : Antitone (X3_diag0 ∘ σ) := by
    intro i j hij
    have hi : i.val < 8 := by simpa using i.isLt
    have hj : j.val < 8 := by simpa using j.isLt
    have hle : i.val ≤ j.val := hij
    have : ∀ a b : Fin 8, a ≤ b → X3_diag0 (listQ3 b) ≤ X3_diag0 (listQ3 a) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [listQ3, X3_diag0] <;> omega
    exact this (finCongr (by decide : Fintype.card Q3 = 8) i)
               (finCongr (by decide : Fintype.card Q3 = 8) j) hle
  -- Every eigenvalue of `X3 proj000` equals `X3_diag0 (σ i)` and lies in `{0, 1, 3}`
  have hBeig : ∀ i : Fin (Fintype.card Q3),
      hB0.isHermitian.eigenvalues₀ i = X3_diag0 (σ i) := by
    have hD := isHermitian_diagonal_real X3_diag0
    have hkf : ∀ k : ℕ, kyFanSum hB0.isHermitian k = kyFanSum hD k := fun k => by
      congr 1; exact X3_proj000_eq_diagonal
    have hkf_diag := fun k => kyFanSum_diagonal_antitone X3_diag0 σ hanti k
    intro i
    have h1 := hkf (i.val + 1)
    have h2 := hkf i.val
    rw [hkf_diag (i.val + 1)] at h1
    rw [hkf_diag i.val] at h2
    have hdiff_B : kyFanSum hB0.isHermitian (i.val + 1) - kyFanSum hB0.isHermitian i.val =
        hB0.isHermitian.eigenvalues₀ i := by
      rw [kyFanSum, kyFanSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        have hlt : j.val ≠ i.val := fun hc => hne (Fin.ext hc)
        by_cases h : j.val < i.val
        · have h' : j.val < i.val + 1 := by omega
          simp [h, h']
        · have h' : ¬ (j.val < i.val + 1) := by omega
          simp [h, h']
      · intro h; exact absurd (Finset.mem_univ i) h
    have hdiff_D : (∑ j : Fin (Fintype.card Q3), if j.val < i.val + 1 then X3_diag0 (σ j) else 0) -
        (∑ j : Fin (Fintype.card Q3), if j.val < i.val then X3_diag0 (σ j) else 0) =
        X3_diag0 (σ i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        have hlt : j.val ≠ i.val := fun hc => hne (Fin.ext hc)
        by_cases h : j.val < i.val
        · have h' : j.val < i.val + 1 := by omega
          simp [h, h']
        · have h' : ¬ (j.val < i.val + 1) := by omega
          simp [h, h']
      · intro h; exact absurd (Finset.mem_univ i) h
    linarith
  have hBspec : ∀ i : Fin (Fintype.card Q3),
      hB0.isHermitian.eigenvalues₀ i = 0 ∨
      hB0.isHermitian.eigenvalues₀ i = 1 ∨
      hB0.isHermitian.eigenvalues₀ i = 3 := by
    intro i; rw [hBeig i]
    rcases σ i with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [X3_diag0]
  have hBpos : posTrace (isHermitian_sub_real_one hB0.isHermitian 1) = 2 := by
    rw [posTrace_sub_scalar_eq hB0.isHermitian 1]
    simp_rw [hBeig]
    have h1 : (∑ i : Fin (Fintype.card Q3), max (X3_diag0 (σ i) - 1) 0) =
        ∑ ξ : Q3, max (X3_diag0 ξ - 1) 0 := Fintype.sum_equiv σ _ _ fun _ => rfl
    rw [h1]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, X3_diag0]
    norm_num
  have hkink : posTrace (isHermitian_sub_real_one hA0.isHermitian 1) ≤
      posTrace (isHermitian_sub_real_one hB0.isHermitian 1) := by
    rw [hBpos]
    have hEq : posTrace (isHermitian_sub_real_one hA0.isHermitian 1) =
        posTrace ((isHermitian_X3 hρ.1.isHermitian).sub Matrix.isHermitian_one) := by
      congr 1; simp
    rw [hEq]; exact X3_posTrace_le_two hρ
  exact majorizes_of_single_kink hA0 hB0 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
    hAM htr hBspec hkink

end PureToGeneralTheorem32

end ThreeQubitMajorization
