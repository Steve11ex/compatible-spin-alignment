import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Preliminaries, Spectral Majorization, and Three-Qubit Channel Operators

This module formalizes Section 2 of *Exact Output Majorization for Three Uses of General
Qubit Replacement Channels and Compatibility-Constrained Spin Alignment*:
* Variational principles for positive-part trace `posTrace` and Ky Fan partial sums `kyFanSum`;
* Lemma 2.1: Co-monotonic Ky Fan additivity, Hardy–Littlewood–Pólya single-kink criterion,
  positive-trace subadditivity, convexity, unitary invariance, and transpose invariance;
* Three-qubit Hilbert space `Q3 := Fin 2 × Fin 2 × Fin 2`, Pauli matrices, partial traces,
  spin-alignment operators `T0, T1, T2, X3, S1`, and general qubit replacement channels `R_{q,Q}`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix Finset

namespace ThreeQubitMajorization

section SpectralMajorization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive-part trace `Tr(A_+) = ∑_i max(λ_i(A), 0)` of a Hermitian matrix. -/
noncomputable def posTrace {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : n, max (hA.eigenvalues i) 0

/-- The `k`-th Ky Fan partial sum `∑_{i < k} λ_i^↓(A)` of a Hermitian matrix. -/
noncomputable def kyFanSum {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card n), if i.val < k then hA.eigenvalues₀ i else 0

/-- Spectral majorization `λ^↓(A) ≺ λ^↓(B)` between two Hermitian matrices of the same size. -/
def Majorizes {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) : Prop :=
  (∀ k : ℕ, kyFanSum hA k ≤ kyFanSum hB k) ∧ Complex.re A.trace = Complex.re B.trace

/-- Helper: sum over `n` of a function of `hA.eigenvalues` equals sum over `Fin (card n)` of `hA.eigenvalues₀`. -/
lemma sum_eigenvalues_eq_sum_eigenvalues₀ {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : n, f (hA.eigenvalues i) = ∑ i : Fin (Fintype.card n), f (hA.eigenvalues₀ i) := by
  unfold Matrix.IsHermitian.eigenvalues
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ => rfl

lemma posTrace_eq_sum_eigenvalues₀ {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    posTrace hA = ∑ i : Fin (Fintype.card n), max (hA.eigenvalues₀ i) 0 :=
  sum_eigenvalues_eq_sum_eigenvalues₀ hA (fun x => max x 0)

lemma re_trace_eq_sum_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Complex.re A.trace = ∑ i : n, hA.eigenvalues i := by
  rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

lemma re_trace_eq_sum_eigenvalues₀ {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Complex.re A.trace = ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i := by
  rw [re_trace_eq_sum_eigenvalues hA]
  exact sum_eigenvalues_eq_sum_eigenvalues₀ hA id

lemma kyFanSum_full {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) (hk : Fintype.card n ≤ k) :
    kyFanSum hA k = Complex.re A.trace := by
  rw [kyFanSum, re_trace_eq_sum_eigenvalues₀ hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [lt_of_lt_of_le i.isLt hk]

lemma kyFanSum_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) : kyFanSum hA 0 = 0 := by
  simp [kyFanSum]

omit [Fintype n] [DecidableEq n] in
lemma isHermitian_real_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

omit [Fintype n] in
lemma isHermitian_real_smul_one (t : ℝ) : (((t : ℂ) • (1 : Matrix n n ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

omit [Fintype n] in
lemma isHermitian_sub_real_one {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (A - (t : ℂ) • (1 : Matrix n n ℂ)).IsHermitian :=
  hA.sub (isHermitian_real_smul_one t)

omit [Fintype n] [DecidableEq n] in
lemma isHermitian_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ)
    (hA : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

/-- `posTrace` equals `re A.trace` for positive semidefinite matrices. -/
lemma posTrace_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    posTrace hA.isHermitian = Complex.re A.trace := by
  rw [posTrace, re_trace_eq_sum_eigenvalues hA.isHermitian]
  refine Finset.sum_congr rfl fun i _ => max_eq_left (hA.eigenvalues_nonneg i)

lemma posTrace_nonneg {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 ≤ posTrace hA :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Key diagonalization trace identity: for any matrix `P`,
`re Tr(P * A) = ∑ i, re ((Uᴴ P U) i i) * λ_i(A)`. -/
lemma re_trace_mul_eq_sum_diag {A : Matrix n n ℂ} (hA : A.IsHermitian) (P : Matrix n n ℂ) :
    let U : Matrix n n ℂ := hA.eigenvectorUnitary
    Complex.re (P * A).trace = ∑ i : n, Complex.re ((Uᴴ * P * U) i i) * hA.eigenvalues i := by
  intro U
  have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.spectral_theorem
  have htr : (P * A).trace = ((Uᴴ * P * U) * diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
    conv_lhs => rw [hspec]
    have h1 : P * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) =
        (P * U * diagonal (fun i => (hA.eigenvalues i : ℂ))) * Uᴴ := by
      simp [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diag_apply, Matrix.mul_diagonal]

/-- Projection onto the nonnegative eigenspace of a Hermitian matrix `A`. -/
noncomputable def posProj {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  U * diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0) * Uᴴ

lemma posProj_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) : (posProj hA).PosSemidef := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hD : (diagonal (fun i : n => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0)).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i; split_ifs <;> simp
  simpa [posProj, U] using hD.mul_mul_conjTranspose_same U

lemma one_sub_posProj_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (1 - posProj hA).PosSemidef := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hD : (diagonal (fun i : n => if 0 ≤ hA.eigenvalues i then (0 : ℂ) else 1)).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i; split_ifs <;> simp
  have hEq : 1 - posProj hA =
      U * diagonal (fun i : n => if 0 ≤ hA.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
    have h1 : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * Uᴴ := by simp [hUU]
    dsimp only [posProj]
    change (1 : Matrix n n ℂ) - U * diagonal _ * Uᴴ = _
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [hEq]
  exact hD.mul_mul_conjTranspose_same U

lemma re_trace_posProj_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Complex.re (posProj hA * A).trace = posTrace hA := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [re_trace_mul_eq_sum_diag hA (posProj hA)]
  have hconj : Uᴴ * posProj hA * U =
      diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0) := by
    dsimp only [posProj]
    change Uᴴ * (U * diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0) * Uᴴ) * U = _
    calc Uᴴ * (U * diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0) * (Uᴴ * U) := by
            simp [Matrix.mul_assoc]
      _ = diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0) := by simp [hUU]
  change ∑ i : n, Complex.re ((Uᴴ * posProj hA * U) i i) * hA.eigenvalues i = posTrace hA
  rw [hconj, posTrace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diagonal_apply_eq]
  split_ifs with h
  · simp [max_eq_left h]
  · push Not at h
    simp [max_eq_right h.le]

/-- **Variational upper bound for `posTrace`**: for every `0 ≤ P ≤ 1`, `re Tr(P A) ≤ Tr(A_+)`. -/
lemma re_trace_mul_le_posTrace {A P : Matrix n n ℂ} (hA : A.IsHermitian)
    (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef) :
    Complex.re (P * A).trace ≤ posTrace hA := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [re_trace_mul_eq_sum_diag hA P, posTrace]
  change ∑ i : n, Complex.re ((Uᴴ * P * U) i i) * hA.eigenvalues i ≤ _
  have hQ0 : (Uᴴ * P * U).PosSemidef := hP0.conjTranspose_mul_mul_same U
  have hQ1 : (1 - Uᴴ * P * U).PosSemidef := by
    have hEq : 1 - Uᴴ * P * U = Uᴴ * (1 - P) * U := by
      simp [Matrix.mul_sub, Matrix.sub_mul, hUU]
    rw [hEq]
    exact hP1.conjTranspose_mul_mul_same U
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ Complex.re ((Uᴴ * P * U) i i) :=
    (Complex.nonneg_iff.mp (hQ0.diag_nonneg (i := i))).1
  have h1 : Complex.re ((Uᴴ * P * U) i i) ≤ 1 := by
    have hd := (Complex.nonneg_iff.mp (hQ1.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hd
    linarith
  by_cases hlam : 0 ≤ hA.eigenvalues i
  · rw [max_eq_left hlam]; nlinarith
  · push Not at hlam; rw [max_eq_right hlam.le]; nlinarith

/-- **Lemma 2.1(3) (Subadditivity of positive trace)**: `Tr((M + N)_+) ≤ Tr(M_+) + Tr(N_+)`. -/
theorem posTrace_add_le {M N : Matrix n n ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    posTrace (hM.add hN) ≤ posTrace hM + posTrace hN := by
  let P := posProj (hM.add hN)
  have hP0 := posProj_posSemidef (hM.add hN)
  have hP1 := one_sub_posProj_posSemidef (hM.add hN)
  calc posTrace (hM.add hN)
      = Complex.re (P * (M + N)).trace := (re_trace_posProj_mul (hM.add hN)).symm
    _ = Complex.re (P * M).trace + Complex.re (P * N).trace := by
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    _ ≤ posTrace hM + posTrace hN :=
        add_le_add (re_trace_mul_le_posTrace hM hP0 hP1) (re_trace_mul_le_posTrace hN hP0 hP1)

/-- Monotonicity of `posTrace` in the Loewner order: `A ≤ B → Tr(A_+) ≤ Tr(B_+)`. -/
theorem posTrace_mono {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (B - A).PosSemidef) : posTrace hA ≤ posTrace hB := by
  let P := posProj hA
  have hP0 : P.PosSemidef := posProj_posSemidef hA
  have hP1 : (1 - P).PosSemidef := one_sub_posProj_posSemidef hA
  have hdiff : 0 ≤ Complex.re (P * (B - A)).trace := by
    have h1 : 0 ≤ (P * (B - A)).trace := by
      obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP0.nonneg
      rw [hX, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm Xᴴ]
      exact (hAB.mul_mul_conjTranspose_same X).trace_nonneg
    exact (Complex.nonneg_iff.mp h1).1
  have hle : Complex.re (P * A).trace ≤ Complex.re (P * B).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hdiff
    linarith
  calc posTrace hA = Complex.re (P * A).trace := (re_trace_posProj_mul hA).symm
    _ ≤ Complex.re (P * B).trace := hle
    _ ≤ posTrace hB := re_trace_mul_le_posTrace hB hP0 hP1

/-- PSD domination shortcut: if `A ≤ Z` with `Z ≥ 0`, then `Tr(A_+) ≤ re Tr(Z)`. -/
theorem posTrace_le_trace_of_le {A Z : Matrix n n ℂ} (hA : A.IsHermitian)
    (hZ : Z.PosSemidef) (hAZ : (Z - A).PosSemidef) :
    posTrace hA ≤ Complex.re Z.trace := by
  rw [← posTrace_of_posSemidef hZ]
  exact posTrace_mono hA hZ.isHermitian hAZ

/-- Positive homogeneity of `posTrace`: `c ≥ 0 → Tr((c • A)_+) = c * Tr(A_+)`. -/
lemma posTrace_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    posTrace (isHermitian_real_smul hA c) = c * posTrace hA := by
  have hsmul : c • A = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]
  have hle1 : posTrace (isHermitian_real_smul hA c) ≤ c * posTrace hA := by
    let P := posProj (isHermitian_real_smul hA c)
    have hP0 := posProj_posSemidef (isHermitian_real_smul hA c)
    have hP1 := one_sub_posProj_posSemidef (isHermitian_real_smul hA c)
    calc posTrace (isHermitian_real_smul hA c)
        = Complex.re (P * (c • A)).trace := (re_trace_posProj_mul (isHermitian_real_smul hA c)).symm
      _ = c * Complex.re (P * A).trace := by
            rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]; simp
      _ ≤ c * posTrace hA := mul_le_mul_of_nonneg_left (re_trace_mul_le_posTrace hA hP0 hP1) hc
  have hle2 : c * posTrace hA ≤ posTrace (isHermitian_real_smul hA c) := by
    let P := posProj hA
    have hP0 := posProj_posSemidef hA
    have hP1 := one_sub_posProj_posSemidef hA
    calc c * posTrace hA
        = c * Complex.re (P * A).trace := by rw [re_trace_posProj_mul hA]
      _ = Complex.re (P * (c • A)).trace := by
            rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]; simp
      _ ≤ posTrace (isHermitian_real_smul hA c) :=
            re_trace_mul_le_posTrace (isHermitian_real_smul hA c) hP0 hP1
  exact le_antisymm hle1 hle2

/-- Subadditivity of `posTrace` over finite sums. -/
theorem posTrace_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ)
    (hA : ∀ i, (A i).IsHermitian) :
    posTrace (isHermitian_sum s A fun i _ => hA i) ≤ ∑ i ∈ s, posTrace (hA i) := by
  let hS := isHermitian_sum s A fun i _ => hA i
  let P := posProj hS
  have hP0 := posProj_posSemidef hS
  have hP1 := one_sub_posProj_posSemidef hS
  calc posTrace hS
      = Complex.re (P * ∑ i ∈ s, A i).trace := (re_trace_posProj_mul hS).symm
    _ = ∑ i ∈ s, Complex.re (P * A i).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    _ ≤ ∑ i ∈ s, posTrace (hA i) :=
        Finset.sum_le_sum fun i _ => re_trace_mul_le_posTrace (hA i) hP0 hP1

/-- Equal characteristic polynomials imply identical ordered eigenvalues `eigenvalues₀`. -/
lemma eigenvalues₀_eq_of_charpoly_eq {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcp : A.charpoly = B.charpoly) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have h := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr hcp
  funext i
  have := congr_fun h (Fintype.equivOfCardEq (Fintype.card_fin _) i)
  simpa [Matrix.IsHermitian.eigenvalues] using this

/-- Unitary conjugation preserves `charpoly` and `posTrace`. -/
lemma charpoly_unitary_conj {A U : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma posTrace_unitary_conj {A U : Matrix n n ℂ} (hA : A.IsHermitian) (hU : Uᴴ * U = 1) :
    let hUAU : (U * A * Uᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
    posTrace hUAU = posTrace hA := by
  intro hUAU
  rw [posTrace_eq_sum_eigenvalues₀, posTrace_eq_sum_eigenvalues₀]
  rw [eigenvalues₀_eq_of_charpoly_eq hUAU hA (charpoly_unitary_conj hU)]

lemma posTrace_transpose {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    let hAT : Aᵀ.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      have hji := congr_fun (congr_fun hA.eq j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hji
    posTrace hAT = posTrace hA := by
  intro hAT
  rw [posTrace_eq_sum_eigenvalues₀, posTrace_eq_sum_eigenvalues₀]
  rw [eigenvalues₀_eq_of_charpoly_eq hAT hA (Matrix.charpoly_transpose A)]

/-- Shifting a Hermitian matrix by `-t • 1` shifts every eigenvalue by `-t`. -/
lemma posTrace_sub_scalar_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    posTrace (isHermitian_sub_real_one hA t) =
      ∑ i : Fin (Fintype.card n), max (hA.eigenvalues₀ i - t) 0 := by
  let B := A - (t : ℂ) • (1 : Matrix n n ℂ)
  let hB := isHermitian_sub_real_one hA t
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUUs : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.spectral_theorem
  have hBspec : B = U * diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ)) * Uᴴ := by
    dsimp [B]
    have hdiag_t : diagonal (fun _ : n => (t : ℂ)) = (t : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have h1 : (t : ℂ) • (1 : Matrix n n ℂ) = U * diagonal (fun _ : n => (t : ℂ)) * Uᴴ := by
      rw [hdiag_t, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUs]
    calc A - (t : ℂ) • (1 : Matrix n n ℂ)
        = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ -
          U * diagonal (fun _ : n => (t : ℂ)) * Uᴴ := by rw [← hspec, ← h1]
      _ = U * (diagonal (fun i => (hA.eigenvalues i : ℂ)) - diagonal (fun _ : n => (t : ℂ))) * Uᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [diagonal_apply_ne _ hij]
  have hle1 : posTrace hB ≤ ∑ i : n, max (hA.eigenvalues i - t) 0 := by
    let P := posProj hB
    have hP0 := posProj_posSemidef hB
    have hP1 := one_sub_posProj_posSemidef hB
    have hQ0 : (Uᴴ * P * U).PosSemidef := hP0.conjTranspose_mul_mul_same U
    have hQ1 : (1 - Uᴴ * P * U).PosSemidef := by
      have hEq : 1 - Uᴴ * P * U = Uᴴ * (1 - P) * U := by
        simp [Matrix.mul_sub, Matrix.sub_mul, hUU]
      rw [hEq]; exact hP1.conjTranspose_mul_mul_same U
    have htr : Complex.re (P * B).trace =
        ∑ i : n, Complex.re ((Uᴴ * P * U) i i) * (hA.eigenvalues i - t) := by
      conv_lhs => rw [hBspec]
      have h1 : P * (U * diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ)) * Uᴴ) =
          (P * U * diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ))) * Uᴴ := by
        simp [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : Uᴴ * (P * U * diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ))) =
          (Uᴴ * P * U) * diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ)) := by
        simp [Matrix.mul_assoc]
      rw [h2, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diag_apply, Matrix.mul_diagonal]
    rw [← re_trace_posProj_mul hB, htr]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ Complex.re ((Uᴴ * P * U) i i) :=
      (Complex.nonneg_iff.mp (hQ0.diag_nonneg (i := i))).1
    have h1 : Complex.re ((Uᴴ * P * U) i i) ≤ 1 := by
      have hd := (Complex.nonneg_iff.mp (hQ1.diag_nonneg (i := i))).1
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hd
      linarith
    by_cases hlam : 0 ≤ hA.eigenvalues i - t
    · rw [max_eq_left hlam]; nlinarith
    · push Not at hlam; rw [max_eq_right hlam.le]; nlinarith
  have hle2 : ∑ i : n, max (hA.eigenvalues i - t) 0 ≤ posTrace hB := by
    let Dp : Matrix n n ℂ := diagonal (fun i => if 0 ≤ hA.eigenvalues i - t then (1 : ℂ) else 0)
    let P := U * Dp * Uᴴ
    have hP0 : P.PosSemidef := by
      have hD0 : Dp.PosSemidef := by
        rw [posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
      exact hD0.mul_mul_conjTranspose_same U
    have hP1 : (1 - P).PosSemidef := by
      have hD1 : (diagonal (fun i : n => if 0 ≤ hA.eigenvalues i - t then (0 : ℂ) else 1)).PosSemidef := by
        rw [posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
      have hEq : 1 - P =
          U * diagonal (fun i : n => if 0 ≤ hA.eigenvalues i - t then (0 : ℂ) else 1) * Uᴴ := by
        have h1 : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * Uᴴ := by simp [hUUs]
        dsimp only [P]
        rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Dp, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
          split_ifs <;> simp
        · simp [Dp, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
      rw [hEq]; exact hD1.mul_mul_conjTranspose_same U
    have htr : Complex.re (P * B).trace = ∑ i : n, max (hA.eigenvalues i - t) 0 := by
      let Dm : Matrix n n ℂ := diagonal (fun i => ((max (hA.eigenvalues i - t) 0 : ℝ) : ℂ))
      have hPB : P * B = U * Dm * Uᴴ := by
        dsimp only [P]; rw [hBspec]
        have hmul : U * Dp * Uᴴ * (U * diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ)) * Uᴴ) =
            U * (Dp * (Uᴴ * U) * diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ))) * Uᴴ := by
          simp [Matrix.mul_assoc]
        rw [hmul, hUU, Matrix.mul_one]
        congr 2
        dsimp only [Dp, Dm]
        rw [diagonal_mul_diagonal]
        congr 1; funext i
        split_ifs with h
        · simp [max_eq_left h]
        · push Not at h; simp [max_eq_right h.le]
      rw [hPB, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      dsimp only [Dm]
      rw [Matrix.trace_diagonal, Complex.re_sum]
      simp
    rw [← htr]
    exact re_trace_mul_le_posTrace hB hP0 hP1
  rw [← sum_eigenvalues_eq_sum_eigenvalues₀ hA (fun x => max (x - t) 0)]
  exact le_antisymm hle1 hle2

/-! ### Ky Fan Maximum Principle and Lemma 2.1 -/

/-- Projection onto the top `k` eigenvectors of `A` (in non-increasing eigenvalue order). -/
noncomputable def topProj {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  U * diagonal (fun i => if (e i).val < k then (1 : ℂ) else 0) * Uᴴ

lemma topProj_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (topProj hA k).PosSemidef := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have hD : (diagonal (fun i : n => if (e i).val < k then (1 : ℂ) else 0)).PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
  simpa [topProj, U, e] using hD.mul_mul_conjTranspose_same U

lemma one_sub_topProj_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (1 - topProj hA k).PosSemidef := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hD : (diagonal (fun i : n => if (e i).val < k then (0 : ℂ) else 1)).PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
  have hEq : 1 - topProj hA k =
      U * diagonal (fun i : n => if (e i).val < k then (0 : ℂ) else 1) * Uᴴ := by
    have h1 : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * Uᴴ := by simp [hUU]
    dsimp only [topProj]
    change (1 : Matrix n n ℂ) - U * diagonal (fun i => if (e i).val < k then (1 : ℂ) else 0) * Uᴴ = _
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [hEq]; exact hD.mul_mul_conjTranspose_same U

lemma re_trace_topProj {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) (hk : k ≤ Fintype.card n) :
    Complex.re (topProj hA k).trace = (k : ℝ) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have htr : (topProj hA k).trace = ∑ i : n, if (e i).val < k then (1 : ℂ) else 0 := by
    dsimp only [topProj]
    change (U * diagonal (fun i => if (e i).val < k then (1 : ℂ) else 0) * Uᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.re_sum]
  have h1 : (∑ i : n, Complex.re (if (e i).val < k then (1 : ℂ) else 0)) =
      ∑ j : Fin (Fintype.card n), if j.val < k then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    split_ifs <;> simp
  rw [h1]
  have hcard : (Finset.univ.filter fun j : Fin (Fintype.card n) => j.val < k).card = k := by
    have hbij : Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k) =
        Finset.image (Fin.castLE hk) Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
      · rintro ⟨m, rfl⟩; exact m.isLt
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
  rw [Finset.sum_boole, hcard]

lemma re_trace_topProj_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    Complex.re (topProj hA k * A).trace = kyFanSum hA k := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [re_trace_mul_eq_sum_diag hA (topProj hA k)]
  have hconj : Uᴴ * topProj hA k * U =
      diagonal (fun i => if (e i).val < k then (1 : ℂ) else 0) := by
    dsimp only [topProj]
    change Uᴴ * (U * diagonal (fun i => if (e i).val < k then (1 : ℂ) else 0) * Uᴴ) * U = _
    calc Uᴴ * (U * diagonal (fun i => if (e i).val < k then (1 : ℂ) else 0) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun i => if (e i).val < k then (1 : ℂ) else 0) * (Uᴴ * U) := by
            simp [Matrix.mul_assoc]
      _ = diagonal (fun i => if (e i).val < k then (1 : ℂ) else 0) := by simp [hUU]
  change ∑ i : n, Complex.re ((Uᴴ * topProj hA k * U) i i) * hA.eigenvalues i = kyFanSum hA k
  rw [hconj, kyFanSum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [diagonal_apply_eq, Matrix.IsHermitian.eigenvalues, e]
  split_ifs <;> simp

/-- **Ky Fan Maximum Principle**: for any `0 ≤ P ≤ 1` with `re Tr(P) = k ≤ card n`,
`re Tr(P A) ≤ ∑_{i < k} λ_i^↓(A)`. -/
theorem re_trace_mul_le_kyFanSum {A P : Matrix n n ℂ} (hA : A.IsHermitian)
    (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef) {k : ℕ} (hk : k ≤ Fintype.card n)
    (hPtr : Complex.re P.trace = (k : ℝ)) :
    Complex.re (P * A).trace ≤ kyFanSum hA k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hPzero : P = 0 := by
      have htr0 : P.trace = 0 := by
        have hnn := Complex.nonneg_iff.mp hP0.trace_nonneg
        apply Complex.ext
        · simpa using hPtr
        · simpa using hnn.2.symm
      exact hP0.trace_eq_zero_iff.mp htr0
    simp [hPzero, kyFanSum_zero]
  · let U : Matrix n n ℂ := hA.eigenvectorUnitary
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
    have hUU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hQ0 : (Uᴴ * P * U).PosSemidef := hP0.conjTranspose_mul_mul_same U
    have hQ1 : (1 - Uᴴ * P * U).PosSemidef := by
      have hEq : 1 - Uᴴ * P * U = Uᴴ * (1 - P) * U := by
        simp [Matrix.mul_sub, Matrix.sub_mul, hUU]
      rw [hEq]; exact hP1.conjTranspose_mul_mul_same U
    let q : Fin (Fintype.card n) → ℝ := fun j => Complex.re ((Uᴴ * P * U) (e.symm j) (e.symm j))
    have hq0 : ∀ j, 0 ≤ q j := fun j => (Complex.nonneg_iff.mp (hQ0.diag_nonneg (i := e.symm j))).1
    have hq1 : ∀ j, q j ≤ 1 := fun j => by
      have hd := (Complex.nonneg_iff.mp (hQ1.diag_nonneg (i := e.symm j))).1
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hd
      linarith
    have hqsum : ∑ j : Fin (Fintype.card n), q j = (k : ℝ) := by
      have htrQ : (Uᴴ * P * U).trace = P.trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          (by simpa [U, Matrix.star_eq_conjTranspose] using
            Unitary.coe_mul_star_self hA.eigenvectorUnitary : U * Uᴴ = 1), Matrix.one_mul]
      rw [← hPtr, ← htrQ, Matrix.trace, Complex.re_sum]
      exact Fintype.sum_equiv e.symm _ _ fun j => by simp [q, Matrix.diag_apply]
    have htrPA : Complex.re (P * A).trace = ∑ j : Fin (Fintype.card n), q j * hA.eigenvalues₀ j := by
      rw [re_trace_mul_eq_sum_diag hA P]
      change ∑ i : n, Complex.re ((Uᴴ * P * U) i i) * hA.eigenvalues i = _
      exact Fintype.sum_equiv e _ _ fun i => by
        simp [q, Matrix.IsHermitian.eigenvalues, e]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    let j0 : Fin (Fintype.card n) := ⟨k - 1, by omega⟩
    let t : ℝ := hA.eigenvalues₀ j0
    have hcard : (∑ j : Fin (Fintype.card n), if j.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
      have hbij : Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k) =
          Finset.image (Fin.castLE hk) Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
        · rintro ⟨m, rfl⟩; exact m.isLt
      rw [Finset.sum_boole, hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hk),
        Finset.card_fin]
    have hdiff : ∑ j : Fin (Fintype.card n), q j * hA.eigenvalues₀ j - kyFanSum hA k =
        ∑ j : Fin (Fintype.card n),
          (q j - if j.val < k then (1 : ℝ) else 0) * (hA.eigenvalues₀ j - t) := by
      have hzero : ∑ j : Fin (Fintype.card n),
          (q j - if j.val < k then (1 : ℝ) else 0) * t = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hqsum, hcard, sub_self, zero_mul]
      rw [kyFanSum, ← Finset.sum_sub_distrib]
      have h1 : ∀ j : Fin (Fintype.card n),
          q j * hA.eigenvalues₀ j - (if j.val < k then hA.eigenvalues₀ j else 0) =
          (q j - if j.val < k then (1 : ℝ) else 0) * (hA.eigenvalues₀ j - t) +
          (q j - if j.val < k then (1 : ℝ) else 0) * t := by
        intro j; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, hzero, add_zero]
    rw [htrPA, ← sub_nonpos, hdiff]
    refine Finset.sum_nonpos fun j _ => ?_
    split_ifs with hj
    · have hjle : j ≤ j0 := by show j.val ≤ k - 1; omega
      have hlam : t ≤ hA.eigenvalues₀ j := hA.eigenvalues₀_antitone hjle
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hq1 j]) (by linarith)
    · have hjge : j0 ≤ j := by show k - 1 ≤ j.val; omega
      have hlam : hA.eigenvalues₀ j ≤ t := hA.eigenvalues₀_antitone hjge
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hq0 j]) (by linarith)

/-- Ky Fan subadditivity for sums of Hermitian matrices. -/
theorem kyFanSum_add_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    kyFanSum (hA.add hB) k ≤ kyFanSum hA k + kyFanSum hB k := by
  by_cases hk : k ≤ Fintype.card n
  · let P := topProj (hA.add hB) k
    have hP0 := topProj_posSemidef (hA.add hB) k
    have hP1 := one_sub_topProj_posSemidef (hA.add hB) k
    have hPtr := re_trace_topProj (hA.add hB) k hk
    calc kyFanSum (hA.add hB) k
        = Complex.re (P * (A + B)).trace := (re_trace_topProj_mul (hA.add hB) k).symm
      _ = Complex.re (P * A).trace + Complex.re (P * B).trace := by
            rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      _ ≤ kyFanSum hA k + kyFanSum hB k :=
            add_le_add (re_trace_mul_le_kyFanSum hA hP0 hP1 hk hPtr)
                       (re_trace_mul_le_kyFanSum hB hP0 hP1 hk hPtr)
  · push Not at hk
    rw [kyFanSum_full (hA.add hB) k hk.le, kyFanSum_full hA k hk.le, kyFanSum_full hB k hk.le,
      Matrix.trace_add, Complex.add_re]

/-- Positive scalar scaling of `kyFanSum`. -/
lemma kyFanSum_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    kyFanSum (isHermitian_real_smul hA c) k = c * kyFanSum hA k := by
  have hsmul : c • A = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]
  by_cases hk : k ≤ Fintype.card n
  · apply le_antisymm
    · let P := topProj (isHermitian_real_smul hA c) k
      have hP0 := topProj_posSemidef (isHermitian_real_smul hA c) k
      have hP1 := one_sub_topProj_posSemidef (isHermitian_real_smul hA c) k
      have hPtr := re_trace_topProj (isHermitian_real_smul hA c) k hk
      calc kyFanSum (isHermitian_real_smul hA c) k
          = Complex.re (P * (c • A)).trace := (re_trace_topProj_mul _ k).symm
        _ = c * Complex.re (P * A).trace := by
              rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]; simp
        _ ≤ c * kyFanSum hA k :=
              mul_le_mul_of_nonneg_left (re_trace_mul_le_kyFanSum hA hP0 hP1 hk hPtr) hc
    · let P := topProj hA k
      have hP0 := topProj_posSemidef hA k
      have hP1 := one_sub_topProj_posSemidef hA k
      have hPtr := re_trace_topProj hA k hk
      calc c * kyFanSum hA k
          = c * Complex.re (P * A).trace := by rw [re_trace_topProj_mul hA k]
        _ = Complex.re (P * (c • A)).trace := by
              rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]; simp
        _ ≤ kyFanSum (isHermitian_real_smul hA c) k :=
              re_trace_mul_le_kyFanSum (isHermitian_real_smul hA c) hP0 hP1 hk hPtr
  · push Not at hk
    rw [kyFanSum_full _ k hk.le, kyFanSum_full hA k hk.le, hsmul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re]
    simp

omit [Fintype n] in
/-- Helper: a real diagonal matrix is Hermitian. -/
lemma isHermitian_diagonal_real (d : n → ℝ) :
    (diagonal (fun i => (d i : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, diagonal_conjTranspose]
  ext i j; by_cases h : i = j <;> simp [h]

/-- For a diagonal real matrix sorted in non-increasing order along an equivalence
`σ : Fin (card n) ≃ n`, its `k`-th Ky Fan sum equals `∑_{i < k} d (σ i)`. -/
lemma kyFanSum_diagonal_antitone (d : n → ℝ) (σ : Fin (Fintype.card n) ≃ n)
    (hanti : Antitone (d ∘ σ)) (k : ℕ) :
    kyFanSum (isHermitian_diagonal_real d) k =
      ∑ i : Fin (Fintype.card n), if i.val < k then d (σ i) else 0 := by
  let D : Matrix n n ℂ := diagonal (fun i => (d i : ℂ))
  let hD := isHermitian_diagonal_real d
  have h1 : ∀ i : Fin (Fintype.card n), hD.eigenvalues₀ i = d (σ i) := by
    have hsort := hD.sort_roots_charpoly_eq_eigenvalues₀
    have hcp : D.charpoly = ∏ j : Fin (Fintype.card n), (Polynomial.X - Polynomial.C ((d (σ j) : ℂ))) := by
      dsimp [D]
      rw [Matrix.charpoly_diagonal]
      exact (Fintype.prod_equiv σ _ _ fun _ => rfl).symm
    have hroots : D.charpoly.roots =
        Multiset.map (fun j : Fin (Fintype.card n) => (d (σ j) : ℂ)) Finset.univ.val := by
      rw [hcp, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have hre : (D.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn (d ∘ σ) := by
      rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn]
      have hfn : (Complex.re ∘ fun j : Fin (Fintype.card n) => (d (σ j) : ℂ)) = d ∘ σ := by
        funext j; simp
      rw [hfn, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hanti.sortedGE_ofFn
    have hlist : List.ofFn hD.eigenvalues₀ = List.ofFn (d ∘ σ) := by
      rw [← hsort, ← hre]; rfl
    have heq : hD.eigenvalues₀ = d ∘ σ := List.ofFn_injective hlist
    intro i; exact congr_fun heq i
  simp_rw [kyFanSum, h1]

/-- **Lemma 2.1(1) (Co-monotonic Ky Fan additivity for two diagonal targets)**:
if `B₁, B₂` are diagonal with real entries non-increasing along a common ordering `σ`,
and `A₁ ≺ B₁`, `A₂ ≺ B₂`, then `A₁ + A₂ ≺ B₁ + B₂`. -/
theorem majorizes_add_diagonal_comonotonic {A₁ A₂ : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (d₁ d₂ : n → ℝ) (σ : Fin (Fintype.card n) ≃ n)
    (hanti₁ : Antitone (d₁ ∘ σ)) (hanti₂ : Antitone (d₂ ∘ σ))
    (hm₁ : Majorizes hA₁ (isHermitian_diagonal_real d₁))
    (hm₂ : Majorizes hA₂ (isHermitian_diagonal_real d₂)) :
    Majorizes (hA₁.add hA₂) (isHermitian_diagonal_real (d₁ + d₂)) := by
  have hDsum : diagonal (fun i => (d₁ i : ℂ)) + diagonal (fun i => (d₂ i : ℂ)) =
      diagonal (fun i => (((d₁ + d₂) i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hanti12 : Antitone ((d₁ + d₂) ∘ σ) := fun i j hij =>
    add_le_add (hanti₁ hij) (hanti₂ hij)
  constructor
  · intro k
    calc kyFanSum (hA₁.add hA₂) k
        ≤ kyFanSum hA₁ k + kyFanSum hA₂ k := kyFanSum_add_le hA₁ hA₂ k
      _ ≤ kyFanSum (isHermitian_diagonal_real d₁) k + kyFanSum (isHermitian_diagonal_real d₂) k :=
            add_le_add (hm₁.1 k) (hm₂.1 k)
      _ = (∑ i : Fin (Fintype.card n), if i.val < k then d₁ (σ i) else 0) +
          (∑ i : Fin (Fintype.card n), if i.val < k then d₂ (σ i) else 0) := by
            rw [kyFanSum_diagonal_antitone d₁ σ hanti₁ k, kyFanSum_diagonal_antitone d₂ σ hanti₂ k]
      _ = ∑ i : Fin (Fintype.card n), if i.val < k then (d₁ + d₂) (σ i) else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
      _ = kyFanSum (isHermitian_diagonal_real (d₁ + d₂)) k :=
            (kyFanSum_diagonal_antitone (d₁ + d₂) σ hanti12 k).symm
  · rw [← hDsum, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, hm₁.2, hm₂.2]

/-- Positive scaling preserves `Majorizes`. -/
theorem majorizes_smul {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hm : Majorizes hA hB) {c : ℝ} (hc : 0 ≤ c) :
    Majorizes (isHermitian_real_smul hA c) (isHermitian_real_smul hB c) := by
  have hsmulA : c • A = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]
  have hsmulB : c • B = (c : ℂ) • B := by ext i j; simp [Complex.real_smul]
  constructor
  · intro k
    rw [kyFanSum_smul hA hc k, kyFanSum_smul hB hc k]
    exact mul_le_mul_of_nonneg_left (hm.1 k) hc
  · rw [hsmulA, hsmulB, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_re]
    simp [hm.2]

/-- **Hardy–Littlewood–Pólya Equivalence**: if `Tr((A - t I)_+) ≤ Tr((B - t I)_+)` for all `t ∈ ℝ`
and `re Tr(A) = re Tr(B)`, then `A ≺ B`. -/
theorem majorizes_of_forall_posTrace_le {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htr : Complex.re A.trace = Complex.re B.trace)
    (hpos : ∀ t : ℝ, posTrace (isHermitian_sub_real_one hA t) ≤
                     posTrace (isHermitian_sub_real_one hB t)) :
    Majorizes hA hB := by
  refine ⟨fun k => ?_, htr⟩
  by_cases hk0 : k = 0
  · subst hk0; simp [kyFanSum_zero]
  by_cases hk : Fintype.card n ≤ k
  · rw [kyFanSum_full hA k hk, kyFanSum_full hB k hk, htr]
  push Not at hk
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let j0 : Fin (Fintype.card n) := ⟨k - 1, by omega⟩
  let t : ℝ := hB.eigenvalues₀ j0
  have hcard : (∑ i : Fin (Fintype.card n), if i.val < k then t else 0) = (k : ℝ) * t := by
    have hbij : Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k) =
        Finset.image (Fin.castLE hk.le) Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
      · rintro ⟨m, rfl⟩; exact m.isLt
    rw [← Finset.sum_filter, hbij, Finset.sum_const,
      Finset.card_image_of_injective _ (Fin.castLE_injective hk.le), Finset.card_fin, nsmul_eq_mul]
  have hA_le : kyFanSum hA k - (k : ℝ) * t ≤ posTrace (isHermitian_sub_real_one hA t) := by
    rw [posTrace_sub_scalar_eq hA t, kyFanSum, ← hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_max_left _ _
    · simp
  have hB_eq : posTrace (isHermitian_sub_real_one hB t) = kyFanSum hB k - (k : ℝ) * t := by
    rw [posTrace_sub_scalar_eq hB t, kyFanSum, ← hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have hle : i ≤ j0 := by show i.val ≤ k - 1; omega
      exact max_eq_left (sub_nonneg.mpr (hB.eigenvalues₀_antitone hle))
    · have hge : j0 ≤ i := by show k - 1 ≤ i.val; omega
      rw [sub_zero]
      exact max_eq_right (sub_nonpos.mpr (hB.eigenvalues₀_antitone hge))
  linarith [hpos t]

/-- **Lemma 2.1(2) (Hardy–Littlewood–Pólya Single-Kink Criterion)**:
if `0 ≤ A ≤ M • 1`, `0 ≤ B ≤ M • 1`, `re Tr(A) = re Tr(B)`, every eigenvalue of `B` lies in
`{0, t₀, M}` with `0 < t₀ < M`, and `Tr((A - t₀ I)_+) ≤ Tr((B - t₀ I)_+)`, then `A ≺ B`. -/
theorem majorizes_of_single_kink {A B : Matrix n n ℂ}
    (hA0 : A.PosSemidef) (hB0 : B.PosSemidef)
    {t₀ M : ℝ} (ht₀ : 0 < t₀) (hM : t₀ < M)
    (hAM : ((M : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef)
    (htr : Complex.re A.trace = Complex.re B.trace)
    (hBspec : ∀ i : Fin (Fintype.card n),
      hB0.isHermitian.eigenvalues₀ i = 0 ∨
      hB0.isHermitian.eigenvalues₀ i = t₀ ∨
      hB0.isHermitian.eigenvalues₀ i = M)
    (hkink : posTrace (isHermitian_sub_real_one hA0.isHermitian t₀) ≤
             posTrace (isHermitian_sub_real_one hB0.isHermitian t₀)) :
    Majorizes hA0.isHermitian hB0.isHermitian := by
  have hA_bounds : ∀ i : Fin (Fintype.card n), 0 ≤ hA0.isHermitian.eigenvalues₀ i ∧
      hA0.isHermitian.eigenvalues₀ i ≤ M := by
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have heig : hA0.isHermitian.eigenvalues (e i) = hA0.isHermitian.eigenvalues₀ i := by
      unfold Matrix.IsHermitian.eigenvalues
      rw [Equiv.symm_apply_apply]
    have h0 : 0 ≤ hA0.isHermitian.eigenvalues₀ i := by
      rw [← heig]; exact hA0.eigenvalues_nonneg (e i)
    have hle : hA0.isHermitian.eigenvalues₀ i ≤ M := by
      let v : n → ℂ := ⇑(hA0.isHermitian.eigenvectorBasis (e i))
      have hv_norm : star v ⬝ᵥ v = 1 := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
          hA0.isHermitian.eigenvectorBasis.orthonormal.1 (e i)]
        simp
      have hnn := hAM.re_dotProduct_nonneg v
      have hmul : ((M : ℂ) • (1 : Matrix n n ℂ) - A) *ᵥ v =
          ((M - hA0.isHermitian.eigenvalues (e i) : ℝ) : ℂ) • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hA0.isHermitian.mulVec_eigenvectorBasis (e i)]
        ext j
        simp [v, Complex.real_smul]
        ring
      rw [hmul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one] at hnn
      simp only [RCLike.re_to_complex, Complex.ofReal_re] at hnn
      linarith
    exact ⟨h0, hle⟩
  refine majorizes_of_forall_posTrace_le hA0.isHermitian hB0.isHermitian htr fun t => ?_
  rw [posTrace_sub_scalar_eq hA0.isHermitian t, posTrace_sub_scalar_eq hB0.isHermitian t]
  rw [posTrace_sub_scalar_eq hA0.isHermitian t₀, posTrace_sub_scalar_eq hB0.isHermitian t₀] at hkink
  have hsum_eq : ∑ i : Fin (Fintype.card n), hA0.isHermitian.eigenvalues₀ i =
      ∑ i : Fin (Fintype.card n), hB0.isHermitian.eigenvalues₀ i := by
    rw [← re_trace_eq_sum_eigenvalues₀, ← re_trace_eq_sum_eigenvalues₀, htr]
  by_cases ht_le0 : t ≤ 0
  · have hAeq : ∑ i, max (hA0.isHermitian.eigenvalues₀ i - t) 0 =
        ∑ i, (hA0.isHermitian.eigenvalues₀ i - t) :=
      Finset.sum_congr rfl fun i _ => max_eq_left (by linarith [(hA_bounds i).1])
    have hBeq : ∑ i, max (hB0.isHermitian.eigenvalues₀ i - t) 0 =
        ∑ i, (hB0.isHermitian.eigenvalues₀ i - t) :=
      Finset.sum_congr rfl fun i _ => max_eq_left (by
        rcases hBspec i with h | h | h <;> linarith)
    rw [hAeq, hBeq, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_eq]
  push Not at ht_le0
  by_cases ht_geM : M ≤ t
  · have hAeq : ∑ i, max (hA0.isHermitian.eigenvalues₀ i - t) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [(hA_bounds i).2])
    have hBeq : ∑ i, max (hB0.isHermitian.eigenvalues₀ i - t) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => max_eq_right (by
        rcases hBspec i with h | h | h <;> linarith)
    rw [hAeq, hBeq]
  push Not at ht_geM
  by_cases ht_mid : t ≤ t₀
  · have hA_interp : ∀ i : Fin (Fintype.card n),
        max (hA0.isHermitian.eigenvalues₀ i - t) 0 ≤
        (1 - t / t₀) * hA0.isHermitian.eigenvalues₀ i +
        (t / t₀) * max (hA0.isHermitian.eigenvalues₀ i - t₀) 0 := by
      intro i
      have h0 := (hA_bounds i).1
      have hq0 : 0 ≤ t / t₀ := div_nonneg ht_le0.le ht₀.le
      have hq1 : t / t₀ ≤ 1 := (div_le_one ht₀).mpr ht_mid
      apply max_le
      · have h1 : hA0.isHermitian.eigenvalues₀ i - t₀ ≤ max (hA0.isHermitian.eigenvalues₀ i - t₀) 0 :=
          le_max_left _ _
        have h2 : (t / t₀) * (hA0.isHermitian.eigenvalues₀ i - t₀) =
            (t / t₀) * hA0.isHermitian.eigenvalues₀ i - t := by field_simp
        nlinarith
      · have : 0 ≤ max (hA0.isHermitian.eigenvalues₀ i - t₀) 0 := le_max_right _ _
        nlinarith
    have hB_interp : ∀ i : Fin (Fintype.card n),
        max (hB0.isHermitian.eigenvalues₀ i - t) 0 =
        (1 - t / t₀) * hB0.isHermitian.eigenvalues₀ i +
        (t / t₀) * max (hB0.isHermitian.eigenvalues₀ i - t₀) 0 := by
      intro i
      rcases hBspec i with h | h | h
      · rw [h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [h, max_eq_left (by linarith), max_eq_right (by linarith)]; field_simp; ring
      · rw [h, max_eq_left (by linarith), max_eq_left (by linarith)]; field_simp; ring
    calc ∑ i, max (hA0.isHermitian.eigenvalues₀ i - t) 0
        ≤ ∑ i, ((1 - t / t₀) * hA0.isHermitian.eigenvalues₀ i +
                (t / t₀) * max (hA0.isHermitian.eigenvalues₀ i - t₀) 0) :=
            Finset.sum_le_sum fun i _ => hA_interp i
      _ = (1 - t / t₀) * (∑ i, hA0.isHermitian.eigenvalues₀ i) +
          (t / t₀) * (∑ i, max (hA0.isHermitian.eigenvalues₀ i - t₀) 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 - t / t₀) * (∑ i, hB0.isHermitian.eigenvalues₀ i) +
          (t / t₀) * (∑ i, max (hB0.isHermitian.eigenvalues₀ i - t₀) 0) := by
            rw [hsum_eq]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hkink (div_nonneg ht_le0.le ht₀.le))
      _ = ∑ i, max (hB0.isHermitian.eigenvalues₀ i - t) 0 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => (hB_interp i).symm
  · push Not at ht_mid
    have hMt0 : 0 < M - t₀ := sub_pos.mpr hM
    have hθ0 : 0 ≤ (M - t) / (M - t₀) := div_nonneg (by linarith) hMt0.le
    have hA_interp : ∀ i : Fin (Fintype.card n),
        max (hA0.isHermitian.eigenvalues₀ i - t) 0 ≤
        ((M - t) / (M - t₀)) * max (hA0.isHermitian.eigenvalues₀ i - t₀) 0 := by
      intro i
      have hMle := (hA_bounds i).2
      apply max_le
      · have h1 : hA0.isHermitian.eigenvalues₀ i - t₀ ≤ max (hA0.isHermitian.eigenvalues₀ i - t₀) 0 :=
          le_max_left _ _
        have h2 : (M - t) * (hA0.isHermitian.eigenvalues₀ i - t₀) -
            (M - t₀) * (hA0.isHermitian.eigenvalues₀ i - t) =
            (t - t₀) * (M - hA0.isHermitian.eigenvalues₀ i) := by ring
        have h3 : (M - t₀) * (hA0.isHermitian.eigenvalues₀ i - t) ≤
            (M - t) * (hA0.isHermitian.eigenvalues₀ i - t₀) := by nlinarith
        have h4 : hA0.isHermitian.eigenvalues₀ i - t ≤
            ((M - t) / (M - t₀)) * (hA0.isHermitian.eigenvalues₀ i - t₀) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hMt0]; linarith
        exact le_trans h4 (mul_le_mul_of_nonneg_left h1 hθ0)
      · exact mul_nonneg hθ0 (le_max_right _ _)
    have hB_interp : ∀ i : Fin (Fintype.card n),
        max (hB0.isHermitian.eigenvalues₀ i - t) 0 =
        ((M - t) / (M - t₀)) * max (hB0.isHermitian.eigenvalues₀ i - t₀) 0 := by
      intro i
      rcases hBspec i with h | h | h
      · rw [h, max_eq_right (by linarith), max_eq_right (by linarith), mul_zero]
      · rw [h, max_eq_right (by linarith), max_eq_right (by linarith), mul_zero]
      · rw [h, max_eq_left (by linarith), max_eq_left (by linarith)]
        field_simp
    calc ∑ i, max (hA0.isHermitian.eigenvalues₀ i - t) 0
        ≤ ∑ i, ((M - t) / (M - t₀)) * max (hA0.isHermitian.eigenvalues₀ i - t₀) 0 :=
            Finset.sum_le_sum fun i _ => hA_interp i
      _ = ((M - t) / (M - t₀)) * ∑ i, max (hA0.isHermitian.eigenvalues₀ i - t₀) 0 := by
            rw [← Finset.mul_sum]
      _ ≤ ((M - t) / (M - t₀)) * ∑ i, max (hB0.isHermitian.eigenvalues₀ i - t₀) 0 :=
            mul_le_mul_of_nonneg_left hkink hθ0
      _ = ∑ i, max (hB0.isHermitian.eigenvalues₀ i - t) 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => (hB_interp i).symm

end SpectralMajorization

/-! ### Three-Qubit States, Partial Traces, and Replacement Channels -/

section ThreeQubitDefs

abbrev Q1 := Fin 2
abbrev Q2 := Fin 2 × Fin 2
abbrev Q3 := Fin 2 × Fin 2 × Fin 2

/-- A density matrix is positive semidefinite with unit trace. -/
def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Standard Pauli matrices and `|0⟩⟨0|` projector on a single qubit. -/
def pauliX : Matrix Q1 Q1 ℂ := !![0, 1; 1, 0]
def pauliY : Matrix Q1 Q1 ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix Q1 Q1 ℂ := !![1, 0; 0, -1]
def proj0  : Matrix Q1 Q1 ℂ := !![1, 0; 0, 0]

/-- Three-fold Kronecker product `A ⊗ B ⊗ C` on `Q3 = Fin 2 × Fin 2 × Fin 2`. -/
def kron3 (A B C : Matrix Q1 Q1 ℂ) : Matrix Q3 Q3 ℂ := A ⊗ₖ (B ⊗ₖ C)

/-- The aligned pure product state `|000⟩⟨000|`. -/
def proj000 : Matrix Q3 Q3 ℂ := kron3 proj0 proj0 proj0

/-- Two-qubit partial traces `ρ₂₃`, `ρ₁₃`, `ρ₁₂` of a three-qubit state `ρ`. -/
def tr1 (ρ : Matrix Q3 Q3 ℂ) : Matrix Q2 Q2 ℂ :=
  Matrix.of fun (j, k) (j', k') => ∑ i : Q1, ρ (i, j, k) (i, j', k')

def tr2 (ρ : Matrix Q3 Q3 ℂ) : Matrix Q2 Q2 ℂ :=
  Matrix.of fun (i, k) (i', k') => ∑ j : Q1, ρ (i, j, k) (i', j, k')

def tr3 (ρ : Matrix Q3 Q3 ℂ) : Matrix Q2 Q2 ℂ :=
  Matrix.of fun (i, j) (i', j') => ∑ k : Q1, ρ (i, j, k) (i', j', k)

/-- Single-qubit marginals `ρ₁`, `ρ₂`, `ρ₃` of a three-qubit state `ρ`. -/
def rho1 (ρ : Matrix Q3 Q3 ℂ) : Matrix Q1 Q1 ℂ :=
  Matrix.of fun i i' => ∑ j : Q1, ∑ k : Q1, ρ (i, j, k) (i', j, k)

def rho2 (ρ : Matrix Q3 Q3 ℂ) : Matrix Q1 Q1 ℂ :=
  Matrix.of fun j j' => ∑ i : Q1, ∑ k : Q1, ρ (i, j, k) (i, j', k)

def rho3 (ρ : Matrix Q3 Q3 ℂ) : Matrix Q1 Q1 ℂ :=
  Matrix.of fun k k' => ∑ i : Q1, ∑ j : Q1, ρ (i, j, k) (i, j, k')

/-- Embeddings of a 1-qubit operator and a 2-qubit operator into `Q3` in each of the 3 slots. -/
def embed1 (A : Matrix Q1 Q1 ℂ) (B : Matrix Q2 Q2 ℂ) : Matrix Q3 Q3 ℂ :=
  A ⊗ₖ B

def embed2 (B : Matrix Q2 Q2 ℂ) (A : Matrix Q1 Q1 ℂ) : Matrix Q3 Q3 ℂ :=
  Matrix.of fun (i, j, k) (i', j', k') => B (i, k) (i', k') * A j j'

def embed3 (B : Matrix Q2 Q2 ℂ) (A : Matrix Q1 Q1 ℂ) : Matrix Q3 Q3 ℂ :=
  Matrix.of fun (i, j, k) (i', j', k') => B (i, j) (i', j') * A k k'

/-- Maximally mixed two-body and one-body operators `X₃(ρ)` and `S₁(ρ)`. -/
def X3 (ρ : Matrix Q3 Q3 ℂ) : Matrix Q3 Q3 ℂ :=
  embed1 1 (tr1 ρ) + embed2 (tr2 ρ) 1 + embed3 (tr3 ρ) 1

def S1 (ρ : Matrix Q3 Q3 ℂ) : Matrix Q3 Q3 ℂ :=
  kron3 (rho1 ρ) 1 1 + kron3 1 (rho2 ρ) 1 + kron3 1 1 (rho3 ρ)

/-- Spin-alignment operators `T₀, T₁, T₂, T₃` for an arbitrary fixed single-qubit state `Q`. -/
def T0 (Q : Matrix Q1 Q1 ℂ) : Matrix Q3 Q3 ℂ := kron3 Q Q Q

def T1 (ρ : Matrix Q3 Q3 ℂ) (Q : Matrix Q1 Q1 ℂ) : Matrix Q3 Q3 ℂ :=
  kron3 (rho1 ρ) Q Q + kron3 Q (rho2 ρ) Q + kron3 Q Q (rho3 ρ)

def T2 (ρ : Matrix Q3 Q3 ℂ) (Q : Matrix Q1 Q1 ℂ) : Matrix Q3 Q3 ℂ :=
  embed1 Q (tr1 ρ) + embed2 (tr2 ρ) Q + embed3 (tr3 ρ) Q

/-- Three-fold tensor power of the general (possibly non-unital) qubit replacement channel
`R_{q,Q}(X) = q X + (1 - q) Tr(X) Q`. -/
noncomputable def replacementChannel3 (q : ℝ) (Q : Matrix Q1 Q1 ℂ) (ρ : Matrix Q3 Q3 ℂ) :
    Matrix Q3 Q3 ℂ :=
  ((1 - q) ^ 3 : ℝ) • T0 Q +
  (q * (1 - q) ^ 2 : ℝ) • T1 ρ Q +
  (q ^ 2 * (1 - q) : ℝ) • T2 ρ Q +
  (q ^ 3 : ℝ) • ρ

/-- Wootters spin-flip map `F(M) = (Y ⊗ Y ⊗ Y) Mᵀ (Y ⊗ Y ⊗ Y)` on Hermitian matrices. -/
def YYY : Matrix Q3 Q3 ℂ := kron3 pauliY pauliY pauliY

def spinFlip (M : Matrix Q3 Q3 ℂ) : Matrix Q3 Q3 ℂ := YYY * Mᵀ * YYY

end ThreeQubitDefs

end ThreeQubitMajorization
