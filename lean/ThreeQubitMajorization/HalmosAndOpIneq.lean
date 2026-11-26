import ThreeQubitMajorization.Basic

/-!
# Halmos Two-Projections Bound, Multipartite & Reference-Assisted Operator Inequalities,
and Reference-Assisted Exact `n = 2` Majorization

This module formalizes:
* **Lemma 2.2 (`halmos_two_projections_bound`)**:
  for arbitrary finite dimensions `R, D1, D2` and arbitrary (not necessarily compatible)
  density matrices `σ_{R2}` and `τ_{R1}`,
  `Tr((σ_{R2} ⊗ I₁ + τ_{R1} ⊗ I₂ - I_{R12})_+) ≤ 1`.
* **Proposition 6.1(1) (`lin_audenaert_bipartite`)**:
  bipartite partial-trace operator inequality `I_{AB} + ρ_{AB} ⪰ ρ_A ⊗ I_B + I_A ⊗ ρ_B`
  in arbitrary finite dimensions.
* **Proposition 6.1(2) (`ref_assisted_qubit_op_ineq`)**:
  for arbitrary finite-dimensional reference space `H_R` and every `ρ_{R12} ∈ D(H_R ⊗ ℂ² ⊗ ℂ²)`,
  `I_{R12} + ρ_{R12} ⪰ ρ_{R2} ⊗ I₁ + ρ_{R1} ⊗ I₂`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix Finset

namespace ThreeQubitMajorization

section LinearAlgebraHelpers

private lemma star_mulVec_dotProduct {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Reusable finite-dimensional Bessel inequality for any finite orthonormal family `{e_k}_{k ∈ S}`. -/
lemma bessel_orthonormal {ι D : Type*} [Fintype D] [DecidableEq ι]
    (S : Finset ι) (e : ι → D → ℂ) (w : D → ℂ)
    (he1 : ∀ k ∈ S, star (e k) ⬝ᵥ e k = 1)
    (he0 : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → star (e k) ⬝ᵥ e l = 0) :
    ∑ k ∈ S, ‖star (e k) ⬝ᵥ w‖ ^ 2 ≤ ∑ d : D, ‖w d‖ ^ 2 := by
  let c : ι → ℂ := fun k => star (e k) ⬝ᵥ w
  let v : D → ℂ := fun d => ∑ k ∈ S, c k * e k d
  let proj : D → ℂ := fun d => w d - v d
  have hnn : 0 ≤ (star proj ⬝ᵥ proj).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun d _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    positivity
  have h1 : ∀ k ∈ S, star (e k) ⬝ᵥ v = c k := by
    intro k hk
    have hswap : star (e k) ⬝ᵥ v = ∑ l ∈ S, c l * (star (e k) ⬝ᵥ e l) := by
      simp only [v, dotProduct, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hswap, Finset.sum_eq_single k]
    · rw [he1 k hk, mul_one]
    · intro l hl hlk; rw [he0 k hk l hl (Ne.symm hlk), mul_zero]
    · intro hkn; exact absurd hk hkn
  have hvw : star v ⬝ᵥ w = ∑ k ∈ S, star (c k) * c k := by
    simp only [v, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hwv : star w ⬝ᵥ v = ∑ k ∈ S, star (c k) * c k := by
    have hst : star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
      rw [star_dotProduct, star_star, dotProduct_comm]
    rw [← hst, hvw, star_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [star_mul', star_star]; ring
  have hvv : star v ⬝ᵥ v = ∑ k ∈ S, star (c k) * c k := by
    have hswap : star v ⬝ᵥ v = ∑ k ∈ S, star (c k) * (star (e k) ⬝ᵥ v) := by
      simp only [v, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun k hk => by rw [h1 k hk]
  have hexpand : star proj ⬝ᵥ proj = star w ⬝ᵥ w - ∑ k ∈ S, star (c k) * c k := by
    have hsplit : star proj ⬝ᵥ proj = star w ⬝ᵥ w - star w ⬝ᵥ v - star v ⬝ᵥ w + star v ⬝ᵥ v := by
      simp only [proj, dotProduct, Pi.star_apply, star_sub, sub_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hsplit, hwv, hvw, hvv]; ring
  rw [hexpand, Complex.sub_re, Complex.re_sum] at hnn
  have hnorm_w : (star w ⬝ᵥ w).re = ∑ d : D, ‖w d‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm_c : ∑ k ∈ S, (star (c k) * c k).re = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith

end LinearAlgebraHelpers

section TripartiteEmbeddings

variable {R D1 D2 : Type*} [Fintype R] [Fintype D1] [Fintype D2]
variable [DecidableEq R] [DecidableEq D1] [DecidableEq D2]

/-- Partial trace over system `1` of a tripartite matrix on `R × D1 × D2`. -/
def trSys1 (ρ : Matrix (R × D1 × D2) (R × D1 × D2) ℂ) : Matrix (R × D2) (R × D2) ℂ :=
  Matrix.of fun (r, j) (r', j') => ∑ i : D1, ρ (r, i, j) (r', i, j')

/-- Partial trace over system `2` of a tripartite matrix on `R × D1 × D2`. -/
def trSys2 (ρ : Matrix (R × D1 × D2) (R × D1 × D2) ℂ) : Matrix (R × D1) (R × D1) ℂ :=
  Matrix.of fun (r, i) (r', i') => ∑ j : D2, ρ (r, i, j) (r', i', j)

/-- Partial trace over systems `(1, 2)` of a tripartite matrix on `R × D1 × D2`. -/
def trSys12 (ρ : Matrix (R × D1 × D2) (R × D1 × D2) ℂ) : Matrix R R ℂ :=
  Matrix.of fun r r' => ∑ i : D1, ∑ j : D2, ρ (r, i, j) (r', i, j)

/-- Embed `σ_{R2} ⊗ I₁` into `R × D1 × D2`. -/
def embedR2_I1 (σ : Matrix (R × D2) (R × D2) ℂ) : Matrix (R × D1 × D2) (R × D1 × D2) ℂ :=
  Matrix.of fun (r, i, j) (r', i', j') => if i = i' then σ (r, j) (r', j') else 0

/-- Embed `τ_{R1} ⊗ I₂` into `R × D1 × D2`. -/
def embedR1_I2 (τ : Matrix (R × D1) (R × D1) ℂ) : Matrix (R × D1 × D2) (R × D1 × D2) ℂ :=
  Matrix.of fun (r, i, j) (r', i', j') => if j = j' then τ (r, i) (r', i') else 0

/-- Embed `ρ_R ⊗ I_{12}` into `R × D1 × D2`. -/
def embedR_I12 (ρR : Matrix R R ℂ) : Matrix (R × D1 × D2) (R × D1 × D2) ℂ :=
  Matrix.of fun (r, i, j) (r', i', j') => if i = i' ∧ j = j' then ρR r r' else 0

/-- Pure-state rank-one projection `|u⟩⟨u|_{R2} ⊗ I₁` is an orthogonal projection. -/
lemma embedR2_I1_pure_idem (u : R × D2 → ℂ) (hu : ∑ p : R × D2, star (u p) * u p = 1) :
    let A : Matrix (R × D1 × D2) (R × D1 × D2) ℂ := embedR2_I1 (Matrix.vecMulVec u (star u))
    A * A = A ∧ Aᴴ = A := by
  intro A
  constructor
  · ext ⟨r, i, j⟩ ⟨r', i', j'⟩
    simp only [A, embedR2_I1, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Fintype.sum_prod_type]
    by_cases hii : i = i'
    · subst hii
      simp only [↓reduceIte]
      have h1 : ∑ r'' : R, ∑ i'' : D1, ∑ j'' : D2,
          (if i = i'' then u (r, j) * star (u (r'', j'')) else 0) *
          (if i'' = i then u (r'', j'') * star (u (r', j')) else 0) =
          u (r, j) * star (u (r', j')) * ∑ p : R × D2, star (u p) * u p := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r'' _ => ?_
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun j'' _ => by simp; ring
        · intro i'' _ hne; simp [hne, Ne.symm hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1, hu, mul_one]
    · simp only [hii, ↓reduceIte]
      refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun i'' _ =>
        Finset.sum_eq_zero fun j'' _ => ?_
      by_cases h1 : i = i''
      · subst h1; simp [hii]
      · simp [h1]
  · ext ⟨r, i, j⟩ ⟨r', i', j'⟩
    simp only [A, embedR2_I1, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    by_cases hii : i = i'
    · subst hii; simp [mul_comm]
    · simp [hii, Ne.symm hii]

lemma embedR1_I2_pure_idem (v : R × D1 → ℂ) (hv : ∑ p : R × D1, star (v p) * v p = 1) :
    let B : Matrix (R × D1 × D2) (R × D1 × D2) ℂ := embedR1_I2 (Matrix.vecMulVec v (star v))
    B * B = B ∧ Bᴴ = B := by
  intro B
  constructor
  · ext ⟨r, i, j⟩ ⟨r', i', j'⟩
    simp only [B, embedR1_I2, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Fintype.sum_prod_type]
    by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte]
      have h1 : ∑ r'' : R, ∑ i'' : D1, ∑ j'' : D2,
          (if j = j'' then v (r, i) * star (v (r'', i'')) else 0) *
          (if j'' = j then v (r'', i'') * star (v (r', i')) else 0) =
          v (r, i) * star (v (r', i')) * ∑ p : R × D1, star (v p) * v p := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r'' _ => Finset.sum_congr rfl fun i'' _ => ?_
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro j'' _ hne; simp [hne, Ne.symm hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h1, hv, mul_one]
    · simp only [hjj, ↓reduceIte]
      refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun i'' _ =>
        Finset.sum_eq_zero fun j'' _ => ?_
      by_cases h1 : j = j''
      · subst h1; simp [hjj]
      · simp [h1]
  · ext ⟨r, i, j⟩ ⟨r', i', j'⟩
    simp only [B, embedR1_I2, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    by_cases hjj : j = j'
    · subst hjj; simp [mul_comm]
    · simp [hjj, Ne.symm hjj]

/-- Pure-state case of **Lemma 2.2 (Halmos Two-Projections Bound)** via direct eigenvector
orthogonality, Bessel's inequality, and AM-GM. -/
theorem halmos_pure_bound (u : R × D2 → ℂ) (v : R × D1 → ℂ)
    (hu : ∑ p : R × D2, star (u p) * u p = 1)
    (hv : ∑ p : R × D1, star (v p) * v p = 1) :
    let A : Matrix (R × D1 × D2) (R × D1 × D2) ℂ := embedR2_I1 (Matrix.vecMulVec u (star u))
    let B : Matrix (R × D1 × D2) (R × D1 × D2) ℂ := embedR1_I2 (Matrix.vecMulVec v (star v))
    ∀ (hM : (A + B - 1).IsHermitian), posTrace hM ≤ 1 := by
  intro A B hM
  obtain ⟨hAA, hAH⟩ := embedR2_I1_pure_idem (D1 := D1) u hu
  obtain ⟨hBB, hBH⟩ := embedR1_I2_pure_idem (D2 := D2) v hv
  let S := Finset.univ.filter fun k : R × D1 × D2 => 0 < hM.eigenvalues k
  have hpos_sum : posTrace hM = ∑ k ∈ S, hM.eigenvalues k := by
    rw [posTrace, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 < hM.eigenvalues k)]
    have h1 : ∑ k ∈ S, max (hM.eigenvalues k) 0 = ∑ k ∈ S, hM.eigenvalues k :=
      Finset.sum_congr rfl fun k hk => max_eq_left (Finset.mem_filter.mp hk).2.le
    have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < hM.eigenvalues k),
        max (hM.eigenvalues k) 0 = 0 :=
      Finset.sum_eq_zero fun k hk => max_eq_right (not_lt.mp (Finset.mem_filter.mp hk).2)
    dsimp only [S] at h1 ⊢
    rw [h1, h2, add_zero]
  rw [hpos_sum]
  let ψ : (R × D1 × D2) → (R × D1 × D2) → ℂ := fun k => ⇑(hM.eigenvectorBasis k)
  let lam : (R × D1 × D2) → ℝ := hM.eigenvalues
  have hψ_orth : ∀ k l, star (ψ k) ⬝ᵥ ψ l = if k = l then 1 else 0 := by
    intro k l
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    have h := hM.eigenvectorBasis.orthonormal
    by_cases hkl : k = l
    · subst hkl; simp [inner_self_eq_norm_sq_to_K, h.1 k]
    · simp [hkl, h.2 hkl]
  have hAB_eig : ∀ k, (A + B) *ᵥ ψ k = ((1 + lam k : ℝ) : ℂ) • ψ k := by
    intro k
    have hm := hM.mulVec_eigenvectorBasis k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hm
    ext x
    have hmx := congr_fun hm x
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] at hmx ⊢
    push_cast; linear_combination hmx
  have hAB_eq : ∀ k, A *ᵥ (B *ᵥ ψ k) = (lam k : ℂ) • (A *ᵥ ψ k) := by
    intro k
    have h1 : A *ᵥ ((A + B) *ᵥ ψ k) = ((1 + lam k : ℝ) : ℂ) • (A *ᵥ ψ k) := by
      rw [hAB_eig k, Matrix.mulVec_smul]
    rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAA] at h1
    ext x
    have hx := congr_fun h1 x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    push_cast at hx; linear_combination hx
  have hBA_eq : ∀ k, B *ᵥ (A *ᵥ ψ k) = (lam k : ℂ) • (B *ᵥ ψ k) := by
    intro k
    have h1 : B *ᵥ ((A + B) *ᵥ ψ k) = ((1 + lam k : ℝ) : ℂ) • (B *ᵥ ψ k) := by
      rw [hAB_eig k, Matrix.mulVec_smul]
    have hBBv : B *ᵥ (B *ᵥ ψ k) = B *ᵥ ψ k := by rw [Matrix.mulVec_mulVec, hBB]
    rw [Matrix.add_mulVec, Matrix.mulVec_add, hBBv] at h1
    ext x
    have hx := congr_fun h1 x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    push_cast at hx; linear_combination hx
  -- Range coordinates `cx k : D1 → ℂ` and `cy k : D2 → ℂ`
  let cx : (R × D1 × D2) → D1 → ℂ := fun k i =>
    ∑ r : R, ∑ j : D2, star (u (r, j)) * ψ k (r, i, j)
  let cy : (R × D1 × D2) → D2 → ℂ := fun k j =>
    ∑ r : R, ∑ i : D1, star (v (r, i)) * ψ k (r, i, j)
  have hAψ : ∀ m r i j, (A *ᵥ ψ m) (r, i, j) = u (r, j) * cx m i := by
    intro m r i j
    simp only [A, embedR2_I1, cx, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by simp; ring
    · intro i' _ hne; simp [Ne.symm hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hBψ : ∀ m r i j, (B *ᵥ ψ m) (r, i, j) = v (r, i) * cy m j := by
    intro m r i j
    simp only [B, embedR1_I2, cy, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro j' _ hne; simp [Ne.symm hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hA_dot : ∀ k l, star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ l) = star (cx k) ⬝ᵥ cx l := by
    intro k l
    simp only [dotProduct, Pi.star_apply, hAψ, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hswap : (∑ i : D1, ∑ r : R, ∑ j : D2, star (u (r, j) * cx k i) * (u (r, j) * cx l i)) =
        ∑ i : D1, (star (cx k i) * cx l i) * ∑ p : R × D2, star (u p) * u p := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
      simp; ring
    rw [hswap, hu]; simp
  have hB_dot : ∀ k l, star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l) = star (cy k) ⬝ᵥ cy l := by
    intro k l
    simp only [dotProduct, Pi.star_apply, hBψ, Fintype.sum_prod_type]
    have hswap : (∑ r : R, ∑ i : D1, ∑ j : D2, star (v (r, i) * cy k j) * (v (r, i) * cy l j)) =
        ∑ j : D2, (star (cy k j) * cy l j) * ∑ p : R × D1, star (v p) * v p := by
      trans (∑ r : R, ∑ j : D2, ∑ i : D1, star (v (r, i) * cy k j) * (v (r, i) * cy l j))
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
      simp; ring
    rw [hswap, hv]; simp
  have hBA_dot : ∀ k, star (B *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) =
      ∑ r : R, (∑ j : D2, star (cy k j) * u (r, j)) * (∑ i : D1, star (v (r, i)) * cx k i) := by
    intro k
    simp only [dotProduct, Pi.star_apply, hAψ, hBψ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  -- Helper identities for projection inner products
  have hA_proj : ∀ k l, star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ l) = star (ψ k) ⬝ᵥ (A *ᵥ ψ l) := fun k l => by
    rw [star_mulVec_dotProduct, hAH, Matrix.mulVec_mulVec, hAA]
  have hB_proj : ∀ k l, star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l) = star (ψ k) ⬝ᵥ (B *ᵥ ψ l) := fun k l => by
    rw [star_mulVec_dotProduct, hBH, Matrix.mulVec_mulVec, hBB]
  have hA_B_eq_norm : ∀ k, k ∈ S →
      star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) = (((1 + lam k) / 2 : ℝ) : ℂ) ∧
      star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ k) = (((1 + lam k) / 2 : ℝ) : ℂ) ∧
      star (B *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) = ((lam k * (1 + lam k) / 2 : ℝ) : ℂ) := by
    intro k hk
    have hlk : 0 < lam k := (Finset.mem_filter.mp hk).2
    have hsum1 : star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) + star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ k) =
        ((1 + lam k : ℝ) : ℂ) := by
      rw [hA_proj, hB_proj, ← dotProduct_add, ← Matrix.add_mulVec, hAB_eig k, dotProduct_smul,
        hψ_orth k k]
      simp
    have hAB_1 : star (B *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) = (lam k : ℂ) * (star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k)) := by
      have h2 : star (A *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ k) = (lam k : ℂ) * (star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k)) := by
        rw [star_mulVec_dotProduct, hAH, hAB_eq k, dotProduct_smul, smul_eq_mul, ← hA_proj]
      have hreal : star (star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k)) = star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      have hst : star (star (A *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ k)) = star (B *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      rw [← hst, h2, star_mul', hreal]; simp
    have hBA_2 : star (B *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) = (lam k : ℂ) * (star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ k)) := by
      rw [star_mulVec_dotProduct, hBH, hBA_eq k, dotProduct_smul, smul_eq_mul, ← hB_proj]
    have hne : (lam k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlk.ne'
    have hAB_eq_s : star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) = star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ k) :=
      mul_left_cancel₀ hne (hAB_1.symm.trans hBA_2)
    have hA_val : star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ k) = (((1 + lam k) / 2 : ℝ) : ℂ) := by
      push_cast; push_cast at hsum1; linear_combination (hsum1 + hAB_eq_s) / 2
    have hB_val : star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ k) = (((1 + lam k) / 2 : ℝ) : ℂ) := by
      rw [← hAB_eq_s, hA_val]
    refine ⟨hA_val, hB_val, ?_⟩
    rw [hAB_1, hA_val]; push_cast; ring
  have h_orth : ∀ k ∈ S, ∀ l ∈ S, k ≠ l →
      star (cx k) ⬝ᵥ cx l = 0 ∧ star (cy k) ⬝ᵥ cy l = 0 := by
    intro k hk l hl hkl
    have hlk : 0 < lam k := (Finset.mem_filter.mp hk).2
    have hll : 0 < lam l := (Finset.mem_filter.mp hl).2
    have hsum0 : star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ l) + star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l) = 0 := by
      rw [hA_proj, hB_proj, ← dotProduct_add, ← Matrix.add_mulVec, hAB_eig l, dotProduct_smul,
        hψ_orth k l]
      simp [hkl]
    have hAB_cross : (lam l : ℂ) * (star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ l)) =
        (lam k : ℂ) * (star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l)) := by
      have hL : star (A *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l) = (lam l : ℂ) * (star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ l)) := by
        rw [star_mulVec_dotProduct, hAH, hAB_eq l, dotProduct_smul, smul_eq_mul, ← hA_proj]
      have hR : star (A *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l) = (lam k : ℂ) * (star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l)) := by
        have h1 : star (A *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l) = star (B *ᵥ (A *ᵥ ψ k)) ⬝ᵥ ψ l := by
          symm; rw [star_mulVec_dotProduct, hBH]
        rw [h1, hBA_eq k, star_smul, smul_dotProduct, smul_eq_mul,
          star_mulVec_dotProduct, hBH, ← hB_proj]
        simp
      exact hL.symm.trans hR
    have hne : ((lam k + lam l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hA0 : star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ l) = 0 := by
      have hprod : ((lam k + lam l : ℝ) : ℂ) * (star (A *ᵥ ψ k) ⬝ᵥ (A *ᵥ ψ l)) = 0 := by
        push_cast; linear_combination hAB_cross + (lam k : ℂ) * hsum0
      exact (mul_eq_zero.mp hprod).resolve_left hne
    have hB0 : star (B *ᵥ ψ k) ⬝ᵥ (B *ᵥ ψ l) = 0 := by linear_combination hsum0 - hA0
    rw [← hA_dot, ← hB_dot]
    exact ⟨hA0, hB0⟩
  let scale : (R × D1 × D2) → ℝ := fun k => Real.sqrt ((1 + lam k) / 2)
  let x : (R × D1 × D2) → D1 → ℂ := fun k i => cx k i / (scale k : ℂ)
  let y : (R × D1 × D2) → D2 → ℂ := fun k j => cy k j / (scale k : ℂ)
  have hsc2_eq : ∀ k ∈ S, (scale k : ℂ) * (scale k : ℂ) = (((1 + lam k) / 2 : ℝ) : ℂ) := by
    intro k hk
    have h1 : scale k * scale k = (1 + lam k) / 2 := by
      rw [← sq]; exact Real.sq_sqrt (by linarith [(Finset.mem_filter.mp hk).2])
    exact_mod_cast h1
  have hx_orth1 : ∀ k ∈ S, star (x k) ⬝ᵥ x k = 1 := by
    intro k hk
    have hval := (hA_B_eq_norm k hk).1; rw [hA_dot] at hval
    have hdot : star (x k) ⬝ᵥ x k = (star (cx k) ⬝ᵥ cx k) / ((scale k : ℂ) * (scale k : ℂ)) := by
      simp only [x, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def, Complex.conj_ofReal,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hval, hsc2_eq k hk]
    exact div_self (Complex.ofReal_ne_zero.mpr (by linarith [(Finset.mem_filter.mp hk).2]))
  have hy_orth1 : ∀ k ∈ S, star (y k) ⬝ᵥ y k = 1 := by
    intro k hk
    have hval := (hA_B_eq_norm k hk).2.1; rw [hB_dot] at hval
    have hdot : star (y k) ⬝ᵥ y k = (star (cy k) ⬝ᵥ cy k) / ((scale k : ℂ) * (scale k : ℂ)) := by
      simp only [y, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def, Complex.conj_ofReal,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, hval, hsc2_eq k hk]
    exact div_self (Complex.ofReal_ne_zero.mpr (by linarith [(Finset.mem_filter.mp hk).2]))
  have hx_orth0 : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → star (x k) ⬝ᵥ x l = 0 := by
    intro k hk l hl hkl
    have hdot : star (x k) ⬝ᵥ x l = (star (cx k) ⬝ᵥ cx l) / ((scale k : ℂ) * (scale l : ℂ)) := by
      simp only [x, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def, Complex.conj_ofReal,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, (h_orth k hk l hl hkl).1, zero_div]
  have hy_orth0 : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → star (y k) ⬝ᵥ y l = 0 := by
    intro k hk l hl hkl
    have hdot : star (y k) ⬝ᵥ y l = (star (cy k) ⬝ᵥ cy l) / ((scale k : ℂ) * (scale l : ℂ)) := by
      simp only [y, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def, Complex.conj_ofReal,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, (h_orth k hk l hl hkl).2, zero_div]
  have hlam_eq : ∀ k ∈ S, (lam k : ℂ) =
      ∑ r : R, (star (y k) ⬝ᵥ fun j => u (r, j)) *
               star (star (x k) ⬝ᵥ fun i => v (r, i)) := by
    intro k hk
    have hne : (((1 + lam k) / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [(Finset.mem_filter.mp hk).2])
    have hval := (hA_B_eq_norm k hk).2.2
    rw [hBA_dot] at hval
    have h1 : (∑ r : R, (star (y k) ⬝ᵥ fun j => u (r, j)) *
        star (star (x k) ⬝ᵥ fun i => v (r, i))) =
        (∑ r : R, (∑ j : D2, star (cy k j) * u (r, j)) *
          (∑ i : D1, star (v (r, i)) * cx k i)) / ((scale k : ℂ) * (scale k : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hy_term : star (y k) ⬝ᵥ (fun j => u (r, j)) =
          (∑ j : D2, star (cy k j) * u (r, j)) / (scale k : ℂ) := by
        simp only [y, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def, Complex.conj_ofReal,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hx_term : star (star (x k) ⬝ᵥ (fun i => v (r, i))) =
          (∑ i : D1, star (v (r, i)) * cx k i) / (scale k : ℂ) := by
        simp only [x, dotProduct, Pi.star_apply, star_sum, star_mul', star_div₀,
          RCLike.star_def, Complex.conj_conj, Complex.conj_ofReal, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hy_term, hx_term]; ring
    rw [h1, hval, hsc2_eq k hk]
    have hnum : ((lam k * (1 + lam k) / 2 : ℝ) : ℂ) = (lam k : ℂ) * (((1 + lam k) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum, mul_div_cancel_right₀ _ hne]
  have hterm_le : ∀ k ∈ S, lam k ≤
      (1 / 2 : ℝ) * ∑ r : R, (‖star (y k) ⬝ᵥ fun j => u (r, j)‖ ^ 2 +
                              ‖star (x k) ⬝ᵥ fun i => v (r, i)‖ ^ 2) := by
    intro k hk
    have hre : lam k = (∑ r : R, (star (y k) ⬝ᵥ fun j => u (r, j)) *
        star (star (x k) ⬝ᵥ fun i => v (r, i))).re := by
      rw [← hlam_eq k hk]; simp
    rw [hre, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let a := star (y k) ⬝ᵥ fun j => u (r, j)
    let b := star (x k) ⬝ᵥ fun i => v (r, i)
    have hre_le : (a * star b).re ≤ ‖a‖ * ‖b‖ := by
      calc (a * star b).re ≤ ‖a * star b‖ := Complex.re_le_norm _
        _ = ‖a‖ * ‖star b‖ := norm_mul _ _
        _ = ‖a‖ * ‖b‖ := by rw [norm_star]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hsum_y : ∑ r : R, ∑ k ∈ S, ‖star (y k) ⬝ᵥ fun j => u (r, j)‖ ^ 2 ≤ 1 := by
    calc ∑ r : R, ∑ k ∈ S, ‖star (y k) ⬝ᵥ fun j => u (r, j)‖ ^ 2
        ≤ ∑ r : R, ∑ j : D2, ‖u (r, j)‖ ^ 2 :=
            Finset.sum_le_sum fun r _ => bessel_orthonormal S y (fun j => u (r, j)) hy_orth1 hy_orth0
      _ = 1 := by
            have h1 : (∑ p : R × D2, star (u p) * u p).re = 1 := by rw [hu]; simp
            rw [Fintype.sum_prod_type, Complex.re_sum] at h1
            convert h1 using 1
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
              Complex.normSq_eq_norm_sq]
  have hsum_x : ∑ r : R, ∑ k ∈ S, ‖star (x k) ⬝ᵥ fun i => v (r, i)‖ ^ 2 ≤ 1 := by
    calc ∑ r : R, ∑ k ∈ S, ‖star (x k) ⬝ᵥ fun i => v (r, i)‖ ^ 2
        ≤ ∑ r : R, ∑ i : D1, ‖v (r, i)‖ ^ 2 :=
            Finset.sum_le_sum fun r _ => bessel_orthonormal S x (fun i => v (r, i)) hx_orth1 hx_orth0
      _ = 1 := by
            have h1 : (∑ p : R × D1, star (v p) * v p).re = 1 := by rw [hv]; simp
            rw [Fintype.sum_prod_type, Complex.re_sum] at h1
            convert h1 using 1
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
              Complex.normSq_eq_norm_sq]
  have hswap_sum :
      ∑ k ∈ S, ∑ r : R, (‖star (y k) ⬝ᵥ fun j => u (r, j)‖ ^ 2 +
                         ‖star (x k) ⬝ᵥ fun i => v (r, i)‖ ^ 2) =
      (∑ r : R, ∑ k ∈ S, ‖star (y k) ⬝ᵥ fun j => u (r, j)‖ ^ 2) +
      (∑ r : R, ∑ k ∈ S, ‖star (x k) ⬝ᵥ fun i => v (r, i)‖ ^ 2) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
  calc ∑ k ∈ S, lam k
      ≤ ∑ k ∈ S, (1 / 2 : ℝ) * ∑ r : R,
          (‖star (y k) ⬝ᵥ fun j => u (r, j)‖ ^ 2 + ‖star (x k) ⬝ᵥ fun i => v (r, i)‖ ^ 2) :=
          Finset.sum_le_sum fun k hk => hterm_le k hk
    _ = (1 / 2 : ℝ) * ∑ k ∈ S, ∑ r : R,
          (‖star (y k) ⬝ᵥ fun j => u (r, j)‖ ^ 2 + ‖star (x k) ⬝ᵥ fun i => v (r, i)‖ ^ 2) :=
          (Finset.mul_sum ..).symm
    _ = (1 / 2 : ℝ) * ((∑ r : R, ∑ k ∈ S, ‖star (y k) ⬝ᵥ fun j => u (r, j)‖ ^ 2) +
                       (∑ r : R, ∑ k ∈ S, ‖star (x k) ⬝ᵥ fun i => v (r, i)‖ ^ 2)) := by
          rw [hswap_sum]
    _ ≤ (1 / 2 : ℝ) * (1 + 1) := by linarith
    _ = 1 := by norm_num

/-- **Lemma 2.2 (Halmos Two-Projections Bound, General Mixed States)**:
for any finite dimensions `R, D1, D2` and any (not necessarily compatible) density matrices
`σ_{R2}` and `τ_{R1}`, `Tr((σ_{R2} ⊗ I₁ + τ_{R1} ⊗ I₂ - I_{R12})_+) ≤ 1`. -/
theorem halmos_two_projections_bound {σ : Matrix (R × D2) (R × D2) ℂ}
    {τ : Matrix (R × D1) (R × D1) ℂ}
    (hσ : IsDensityMatrix σ) (hτ : IsDensityMatrix τ) :
    ∀ (hM : (embedR2_I1 (D1 := D1) σ + embedR1_I2 (D2 := D2) τ - 1).IsHermitian),
      posTrace hM ≤ 1 := by
  intro hM
  let hHσ := hσ.1.isHermitian
  let hHτ := hτ.1.isHermitian
  let p : R × D2 → ℝ := hHσ.eigenvalues
  let q : R × D1 → ℝ := hHτ.eigenvalues
  have hp_nn : ∀ a, 0 ≤ p a := fun a => hσ.1.eigenvalues_nonneg a
  have hq_nn : ∀ b, 0 ≤ q b := fun b => hτ.1.eigenvalues_nonneg b
  have hp_sum : ∑ a : R × D2, p a = 1 := by
    have h := re_trace_eq_sum_eigenvalues hHσ; rw [hσ.2, Complex.one_re] at h; exact h.symm
  have hq_sum : ∑ b : R × D1, q b = 1 := by
    have h := re_trace_eq_sum_eigenvalues hHτ; rw [hτ.2, Complex.one_re] at h; exact h.symm
  let u : (R × D2) → (R × D2) → ℂ := fun a => ⇑(hHσ.eigenvectorBasis a)
  let v : (R × D1) → (R × D1) → ℂ := fun b => ⇑(hHτ.eigenvectorBasis b)
  have hu_norm : ∀ a, ∑ x : R × D2, star (u a x) * u a x = 1 := fun a => by
    have h := hHσ.eigenvectorBasis.orthonormal.1 a
    have h1 : star (u a) ⬝ᵥ u a = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, h]; simp
    simpa [dotProduct] using h1
  have hv_norm : ∀ b, ∑ y : R × D1, star (v b y) * v b y = 1 := fun b => by
    have h := hHτ.eigenvectorBasis.orthonormal.1 b
    have h1 : star (v b) ⬝ᵥ v b = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, h]; simp
    simpa [dotProduct] using h1
  have hσ_eq : σ = ∑ a : R × D2, p a • Matrix.vecMulVec (u a) (star (u a)) := by
    have hspec := hHσ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext x y
    have hxy := congr_fun (congr_fun hspec x) y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hxy
    rw [hxy]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.real_smul, u, p]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hτ_eq : τ = ∑ b : R × D1, q b • Matrix.vecMulVec (v b) (star (v b)) := by
    have hspec := hHτ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext x y
    have hxy := congr_fun (congr_fun hspec x) y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hxy
    rw [hxy]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.real_smul, v, q]
    refine Finset.sum_congr rfl fun b _ => by ring
  let M_pure : (R × D2) × (R × D1) → Matrix (R × D1 × D2) (R × D1 × D2) ℂ := fun ab =>
    embedR2_I1 (Matrix.vecMulVec (u ab.1) (star (u ab.1))) +
    embedR1_I2 (Matrix.vecMulVec (v ab.2) (star (v ab.2))) - 1
  have hMp_H : ∀ ab, (M_pure ab).IsHermitian := fun ab => by
    have hA := (embedR2_I1_pure_idem (D1 := D1) (u ab.1) (hu_norm ab.1)).2
    have hB := (embedR1_I2_pure_idem (D2 := D2) (v ab.2) (hv_norm ab.2)).2
    exact (Matrix.IsHermitian.add hA hB).sub Matrix.isHermitian_one
  have hdecomp : embedR2_I1 (D1 := D1) σ + embedR1_I2 (D2 := D2) τ - 1 =
      ∑ ab : (R × D2) × (R × D1), (p ab.1 * q ab.2) • M_pure ab := by
    rw [hσ_eq, hτ_eq]
    have hpc : (∑ a : R × D2, (p a : ℂ)) = 1 := by exact_mod_cast hp_sum
    have hqc : (∑ b : R × D1, (q b : ℂ)) = 1 := by exact_mod_cast hq_sum
    ext ⟨r, i, j⟩ ⟨r', i', j'⟩
    simp only [M_pure, embedR2_I1, embedR1_I2, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a : R × D2, ∑ b : R × D1, ((p a * q b : ℝ) : ℂ) *
        if i = i' then Matrix.vecMulVec (u a) (star (u a)) (r, j) (r', j') else 0) =
        if i = i' then ∑ a : R × D2, (p a : ℂ) * Matrix.vecMulVec (u a) (star (u a)) (r, j) (r', j')
        else 0 := by
      split_ifs
      · refine Finset.sum_congr rfl fun a _ => ?_
        have : ∑ b : R × D1, ((p a * q b : ℝ) : ℂ) *
            Matrix.vecMulVec (u a) (star (u a)) (r, j) (r', j') =
            (p a : ℂ) * Matrix.vecMulVec (u a) (star (u a)) (r, j) (r', j') *
            ∑ b : R × D1, (q b : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by push_cast; ring
        rw [this, hqc, mul_one]
      · simp
    have h2 : (∑ a : R × D2, ∑ b : R × D1, ((p a * q b : ℝ) : ℂ) *
        if j = j' then Matrix.vecMulVec (v b) (star (v b)) (r, i) (r', i') else 0) =
        if j = j' then ∑ b : R × D1, (q b : ℂ) * Matrix.vecMulVec (v b) (star (v b)) (r, i) (r', i')
        else 0 := by
      split_ifs
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have : ∑ a : R × D2, ((p a * q b : ℝ) : ℂ) *
            Matrix.vecMulVec (v b) (star (v b)) (r, i) (r', i') =
            (q b : ℂ) * Matrix.vecMulVec (v b) (star (v b)) (r, i) (r', i') *
            ∑ a : R × D2, (p a : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by push_cast; ring
        rw [this, hpc, mul_one]
      · simp
    have h3 : (∑ a : R × D2, ∑ b : R × D1, ((p a * q b : ℝ) : ℂ) *
        if (r, i, j) = (r', i', j') then (1 : ℂ) else 0) =
        if (r, i, j) = (r', i', j') then 1 else 0 := by
      split_ifs
      · simp only [mul_one]
        calc ∑ a : R × D2, ∑ b : R × D1, ((p a * q b : ℝ) : ℂ)
            = (∑ a : R × D2, (p a : ℂ)) * (∑ b : R × D1, (q b : ℂ)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by push_cast; rfl
          _ = 1 := by rw [hpc, hqc, mul_one]
      · simp
    rw [h1, h2, h3]
  have hsum_bound := posTrace_sum_le (Finset.univ : Finset ((R × D2) × (R × D1)))
    (fun ab => (p ab.1 * q ab.2) • M_pure ab)
    (fun ab => isHermitian_real_smul (hMp_H ab) _)
  have hpos_eq : posTrace hM =
      posTrace (isHermitian_sum (Finset.univ : Finset ((R × D2) × (R × D1)))
        (fun ab => (p ab.1 * q ab.2) • M_pure ab)
        fun ab _ => isHermitian_real_smul (hMp_H ab) _) := by
    congr 1
  rw [hpos_eq]
  calc _ ≤ ∑ ab : (R × D2) × (R × D1),
            posTrace (isHermitian_real_smul (hMp_H ab) (p ab.1 * q ab.2)) := hsum_bound
    _ = ∑ ab : (R × D2) × (R × D1), (p ab.1 * q ab.2) * posTrace (hMp_H ab) := by
          refine Finset.sum_congr rfl fun ab _ =>
            posTrace_smul (hMp_H ab) (mul_nonneg (hp_nn ab.1) (hq_nn ab.2))
    _ ≤ ∑ ab : (R × D2) × (R × D1), (p ab.1 * q ab.2) * 1 := by
          refine Finset.sum_le_sum fun ab _ =>
            mul_le_mul_of_nonneg_left
              (halmos_pure_bound (u ab.1) (v ab.2) (hu_norm ab.1) (hv_norm ab.2) (hMp_H ab))
              (mul_nonneg (hp_nn ab.1) (hq_nn ab.2))
    _ = 1 := by
          simp only [mul_one]
          rw [Fintype.sum_prod_type]
          calc (∑ a : R × D2, ∑ b : R × D1, p a * q b)
              = (∑ a : R × D2, p a) * (∑ b : R × D1, q b) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
            _ = 1 := by rw [hp_sum, hq_sum, mul_one]

end TripartiteEmbeddings

/-! ### Proposition 6.1(2): Qubit Reference-Assisted Tripartite Operator Inequality -/

section RefAssistedQubitOpIneq

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Partial transpose on the two qubit systems `(1, 2)` of `H_R ⊗ ℂ² ⊗ ℂ²`. -/
def partialTranspose12 (M : Matrix (R × Q1 × Q1) (R × Q1 × Q1) ℂ) :
    Matrix (R × Q1 × Q1) (R × Q1 × Q1) ℂ :=
  Matrix.of fun (r, i, j) (r', i', j') => M (r, i', j') (r', i, j)

/-- Unitary `I_R ⊗ Y₁ ⊗ Y₂` on `H_R ⊗ ℂ² ⊗ ℂ²`. -/
def IYY : Matrix (R × Q1 × Q1) (R × Q1 × Q1) ℂ :=
  Matrix.of fun (r, i, j) (r', i', j') =>
    if r = r' then pauliY i i' * pauliY j j' else 0

lemma IYY_hermitian : (IYY (R := R))ᴴ = IYY := by
  ext ⟨r, i, j⟩ ⟨r', i', j'⟩
  simp only [IYY, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hrr : r = r'
  · subst hrr; fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp [pauliY]
  · simp [hrr, Ne.symm hrr]

lemma IYY_sq : (IYY (R := R)) * IYY = 1 := by
  ext ⟨r, i, j⟩ ⟨r', i', j'⟩
  simp only [IYY, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hrr : r = r'
  · subst hrr
    rw [Finset.sum_eq_single r]
    · fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [pauliY, Fin.sum_univ_two]
    · intro r'' _ hne; simp [hne, Ne.symm hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · simp only [Prod.mk.injEq, hrr, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun i'' _ =>
      Finset.sum_eq_zero fun j'' _ => ?_
    by_cases h : r = r''
    · subst h; simp [hrr, Ne.symm hrr]
    · simp [h]

/-- Exact qubit reduction-map identity:
`ρ_R ⊗ I₁₂ - ρ_{R2} ⊗ I₁ - ρ_{R1} ⊗ I₂ + ρ_{R12} = (I_R ⊗ Y₁ ⊗ Y₂) ρ_{R12}^{T_{12}} (I_R ⊗ Y₁ ⊗ Y₂)`. -/
lemma reduction_map_qubit_pair (M : Matrix (R × Q1 × Q1) (R × Q1 × Q1) ℂ) :
    embedR_I12 (trSys12 M) - embedR2_I1 (trSys1 M) - embedR1_I2 (trSys2 M) + M =
      IYY * partialTranspose12 M * IYY := by
  ext ⟨r, i, j⟩ ⟨r', i', j'⟩
  simp only [embedR_I12, embedR2_I1, embedR1_I2, trSys12, trSys1, trSys2,
    IYY, partialTranspose12, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  have hR : ∑ r1 : R, ∑ i1 : Q1, ∑ j1 : Q1,
      (∑ r2 : R, ∑ i2 : Q1, ∑ j2 : Q1,
        (if r = r2 then pauliY i i2 * pauliY j j2 else 0) * M (r2, i1, j1) (r1, i2, j2)) *
      (if r1 = r' then pauliY i1 i' * pauliY j1 j' else 0) =
      ∑ i1 : Q1, ∑ j1 : Q1, ∑ i2 : Q1, ∑ j2 : Q1,
        (pauliY i i2 * pauliY j j2) * M (r, i1, j1) (r', i2, j2) * (pauliY i1 i' * pauliY j1 j') := by
    rw [Finset.sum_eq_single r']
    · refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.sum_eq_single r]
      · simp [Finset.sum_mul]; ring
      · intro r2 _ hne; simp [Ne.symm hne]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro r1 _ hne; simp [hne]
    · intro hr'; exact absurd (Finset.mem_univ r') hr'
  rw [hR]
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
  simp [pauliY, Fin.sum_univ_two] <;> ring

/-- Pure-state helper: `embedR_I12 (1 - ρ_R) + σ^{T_{12}} ⪰ 0` for `σ = |ψ⟩⟨ψ|`. -/
private lemma pure_pt_psd (ψ : R × Q1 × Q1 → ℂ) (hψ : ∑ x, star (ψ x) * ψ x = 1) :
    let σ := Matrix.vecMulVec ψ (star ψ)
    (embedR_I12 (1 - trSys12 σ) + partialTranspose12 σ).PosSemidef := by
  intro σ
  have hHerm : (embedR_I12 (1 - trSys12 σ) + partialTranspose12 σ).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext ⟨r, i, j⟩ ⟨r', i', j'⟩
    simp only [embedR_I12, partialTranspose12, trSys12, σ, Matrix.conjTranspose_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, star_add, star_sub, star_sum, star_mul', star_star]
    by_cases hij : i = i' ∧ j = j'
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      by_cases hrr : r = r'
      · subst hrr; simp [mul_comm]
      · simp [hrr, Ne.symm hrr, mul_comm]
    · have hij' : ¬(i' = i ∧ j' = j) := fun ⟨h1, h2⟩ => hij ⟨h1.symm, h2.symm⟩
      simp [hij, hij', mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun z => ?_⟩
  have hρR_psd : (trSys12 σ).PosSemidef := by
    have hH : (trSys12 σ).IsHermitian := by
      rw [Matrix.IsHermitian]; ext r r'
      simp [trSys12, σ, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_sum, mul_comm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    have hEq : star x ⬝ᵥ (trSys12 σ *ᵥ x) =
        ∑ i : Q1, ∑ j : Q1,
          star (∑ r : R, star (ψ (r, i, j)) * x r) * (∑ r : R, star (ψ (r, i, j)) * x r) := by
      simp only [dotProduct, mulVec, trSys12, σ, Matrix.of_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, star_sum, star_mul', star_star]
      trans ∑ i : Q1, ∑ j : Q1, ∑ r : R, ∑ r' : R,
          star (x r) * (ψ (r, i, j) * star (ψ (r', i, j))) * x r'
      · simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => by ring
    rw [hEq]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
    exact Complex.nonneg_iff.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩
  let hρR := hρR_psd.isHermitian
  have hUU : (hρR.eigenvectorUnitary : Matrix R R ℂ)ᴴ * (hρR.eigenvectorUnitary : Matrix R R ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρR.eigenvectorUnitary
  have hUUs : (hρR.eigenvectorUnitary : Matrix R R ℂ) * (hρR.eigenvectorUnitary : Matrix R R ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hρR.eigenvectorUnitary
  have hdiag : (hρR.eigenvectorUnitary : Matrix R R ℂ)ᴴ * trSys12 σ *
      (hρR.eigenvectorUnitary : Matrix R R ℂ) = diagonal (fun a => (hρR.eigenvalues a : ℂ)) := by
    simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hρR.conjStarAlgAut_star_eigenvectorUnitary
  have hspec : trSys12 σ = (hρR.eigenvectorUnitary : Matrix R R ℂ) *
      diagonal (fun a => (hρR.eigenvalues a : ℂ)) * (hρR.eigenvectorUnitary : Matrix R R ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hρR.spectral_theorem
  have hlam_nn : ∀ a, 0 ≤ hρR.eigenvalues a := fun a => hρR_psd.eigenvalues_nonneg a
  have hlam_sum : ∑ a : R, hρR.eigenvalues a = 1 := by
    have h1 : (trSys12 σ).trace = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply, trSys12, σ, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, mul_comm] using hψ
    have h2 := re_trace_eq_sum_eigenvalues hρR
    rw [h1, Complex.one_re] at h2; exact h2.symm
  generalize (hρR.eigenvectorUnitary : Matrix R R ℂ) = U at hUU hUUs hdiag hspec
  generalize hρR.eigenvalues = lam at hdiag hspec hlam_nn hlam_sum
  let φ : R → Q2 → ℂ := fun a p => ∑ r : R, star (U r a) * ψ (r, p.1, p.2)
  let w : R → Q2 → ℂ := fun a p => ∑ r : R, star (U r a) * z (r, p.1, p.2)
  have hφ_orth : ∀ a b : R, ∑ p : Q2, φ a p * star (φ b p) = if a = b then (lam a : ℂ) else 0 := by
    intro a b
    have hab := congr_fun (congr_fun hdiag a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hab
    rw [← hab]
    simp only [φ, trSys12, σ, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, star_sum, star_mul', star_star]
    have hstep : ∀ i j,
        (∑ r : R, star (U r a) * ψ (r, i, j)) * (∑ r' : R, U r' b * star (ψ (r', i, j))) =
        ∑ r' : R, ∑ r : R, star (U r a) * (ψ (r, i, j) * star (ψ (r', i, j))) * U r' b := by
      intro i j
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j).trans ?_
    trans ∑ r' : R, ∑ r : R, ∑ i : Q1, ∑ j : Q1,
        star (U r a) * (ψ (r, i, j) * star (ψ (r', i, j))) * U r' b
    · rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hrec : ∀ (f : R × Q1 × Q1 → ℂ) r i j,
      f (r, i, j) = ∑ a : R, U r a * ∑ r' : R, star (U r' a) * f (r', i, j) := by
    intro f r i j
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · have h1 : ∑ a : R, U r a * (star (U r a) * f (r, i, j)) =
          (∑ a : R, U r a * star (U r a)) * f (r, i, j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      have hrr := congr_fun (congr_fun hUUs r) r
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hrr
      rw [h1, hrr, one_mul]
    · intro r' _ hne
      have h1 : ∑ a : R, U r a * (star (U r' a) * f (r', i, j)) =
          (∑ a : R, U r a * star (U r' a)) * f (r', i, j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      have hrr' := congr_fun (congr_fun hUUs r) r'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne (Ne.symm hne)] at hrr'
      rw [h1, hrr', zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hterm1 : star z ⬝ᵥ (embedR_I12 (1 - trSys12 σ) *ᵥ z) =
      ∑ a : R, ((1 - lam a : ℝ) : ℂ) * ∑ p : Q2, star (w a p) * w a p := by
    have hspecR : 1 - trSys12 σ = U * diagonal (fun a => ((1 - lam a : ℝ) : ℂ)) * Uᴴ := by
      have h1 : (1 : Matrix R R ℂ) = U * (1 : Matrix R R ℂ) * Uᴴ := by simp [hUUs]
      calc 1 - trSys12 σ
          = U * (1 : Matrix R R ℂ) * Uᴴ - U * diagonal (fun a => (lam a : ℂ)) * Uᴴ := by
              rw [← h1, ← hspec]
        _ = U * (1 - diagonal (fun a => (lam a : ℂ))) * Uᴴ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * diagonal (fun a => ((1 - lam a : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext a b; by_cases h : a = b <;> simp [h]
    simp only [dotProduct, mulVec, embedR_I12, Matrix.of_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    have hcollapse : ∀ r i j,
        (∑ r' : R, ∑ i' : Q1, ∑ j' : Q1,
          (if i = i' ∧ j = j' then (1 - trSys12 σ) r r' else 0) * z (r', i', j')) =
        ∑ r' : R, (1 - trSys12 σ) r r' * z (r', i, j) := by
      intro r i j
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; simp [Ne.symm hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro i' _ hne; simp [Ne.symm hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hcollapse]
    simp only [hspecR, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hstep : ∀ i j,
        (∑ r : R, star (z (r, i, j)) *
          ∑ r' : R, (∑ a : R, U r a * ((1 - lam a : ℝ) : ℂ) * star (U r' a)) * z (r', i, j)) =
        ∑ a : R, ((1 - lam a : ℝ) : ℂ) * (star (w a (i, j)) * w a (i, j)) := by
      intro i j
      simp only [w, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      trans ∑ a : R, ∑ r : R, ∑ r' : R,
          ((1 - lam a : ℝ) : ℂ) * (U r a * star (z (r, i, j)) * (star (U r' a) * z (r', i, j)))
      · refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    trans ∑ i : Q1, ∑ j : Q1, ∑ r : R, star (z (r, i, j)) *
        ∑ r' : R, (∑ a : R, U r a * ((1 - lam a : ℝ) : ℂ) * star (U r' a)) * z (r', i, j)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    simp_rw [hstep]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  have hterm2 : star z ⬝ᵥ (partialTranspose12 σ *ᵥ z) =
      ∑ a : R, ∑ b : R,
        (∑ p : Q2, star (w a p) * star (φ b p)) * (∑ q : Q2, φ a q * w b q) := by
    have hinner : ∀ p q : Q2,
        (∑ r : R, star (z (r, p.1, p.2)) * ψ (r, q.1, q.2)) =
        ∑ a : R, star (w a p) * φ a q := by
      intro p q
      have hz' : ∀ r, z (r, p.1, p.2) = ∑ a : R, U r a * w a p := fun r => hrec z r p.1 p.2
      have hψ' : ∀ r, ψ (r, q.1, q.2) = ∑ a : R, U r a * φ a q := fun r => hrec ψ r q.1 q.2
      simp only [hz', hψ', star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single a]
      · have : ∑ r : R, star (U r a) * star (w a p) * (U r a * φ a q) =
            (∑ r : R, star (U r a) * U r a) * (star (w a p) * φ a q) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
        have haa := congr_fun (congr_fun hUU a) a
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at haa
        rw [this, haa, one_mul]
      · intro b _ hne
        have : ∑ r : R, star (U r b) * star (w b p) * (U r a * φ a q) =
            (∑ r : R, star (U r b) * U r a) * (star (w b p) * φ a q) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
        have hba := congr_fun (congr_fun hUU b) a
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hne] at hba
        rw [this, hba, zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hinner2 : ∀ p q : Q2,
        (∑ r' : R, star (ψ (r', p.1, p.2)) * z (r', q.1, q.2)) =
        ∑ b : R, star (φ b p) * w b q := by
      intro p q
      have h := congrArg star (hinner q p)
      simp only [star_sum, star_mul', star_star] at h
      convert h using 1
      · refine Finset.sum_congr rfl fun r' _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hlhs : star z ⬝ᵥ (partialTranspose12 σ *ᵥ z) =
        ∑ p : Q2, ∑ q : Q2,
          (∑ r : R, star (z (r, p.1, p.2)) * ψ (r, q.1, q.2)) *
          (∑ r' : R, star (ψ (r', p.1, p.2)) * z (r', q.1, q.2)) := by
      simp only [dotProduct, mulVec, partialTranspose12, σ, Matrix.of_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
      trans ∑ i : Q1, ∑ j : Q1, ∑ i' : Q1, ∑ j' : Q1,
          ∑ r : R, ∑ r' : R, star (z (r, i, j)) * ψ (r, i', j') * (star (ψ (r', i, j)) * z (r', i', j'))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => ?_
        refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
    rw [hlhs]
    simp_rw [hinner, hinner2]
    trans ∑ p : Q2, ∑ q : Q2, ∑ a : R, ∑ b : R,
        (star (w a p) * star (φ b p)) * (φ a q * w b q)
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    refine (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
  rw [Matrix.add_mulVec, dotProduct_add, hterm1, hterm2]
  have hre_nonneg : 0 ≤
      (∑ a : R, ((1 - lam a : ℝ) : ℂ) * ∑ p : Q2, star (w a p) * w a p +
       ∑ a : R, ∑ b : R, (∑ p : Q2, star (w a p) * star (φ b p)) *
                         (∑ q : Q2, φ a q * w b q)).re := by
    let c : R → R → ℂ := fun a b => ∑ p : Q2, star (w a p) * star (φ b p)
    have hc_star : ∀ a b, ∑ q : Q2, φ a q * w b q = star (c b a) := by
      intro a b; simp [c, star_sum, star_mul', mul_comm]
    simp_rw [hc_star]
    let Rpos := Finset.univ.filter fun b : R => 0 < lam b
    have hφ_zero : ∀ b : R, lam b = 0 → ∀ p : Q2, φ b p = 0 := by
      intro b hb0 p
      have hsum0 := hφ_orth b b
      rw [if_pos rfl, hb0] at hsum0
      have hre0 : ∑ q : Q2, ‖φ b q‖ ^ 2 = 0 := by
        have h := congrArg Complex.re hsum0
        simp only [Complex.ofReal_zero, Complex.zero_re, Complex.re_sum] at h
        convert h using 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hqp : ‖φ b p‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg _).mp hre0 p (Finset.mem_univ p)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hqp)
    have hc_zero_l : ∀ a b : R, lam b = 0 → c a b = 0 := fun a b hb0 => by simp [c, hφ_zero b hb0]
    have hc_zero_r : ∀ a b : R, lam a = 0 → c b a = 0 := fun a b ha0 => hc_zero_l b a ha0
    have hdouble : (∑ a : R, ∑ b : R, c a b * star (c b a)).re =
        ∑ a ∈ Rpos, ∑ b ∈ Rpos, (c a b * star (c b a)).re := by
      rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : R => 0 < lam a)]
      have hzero1 : ∑ a ∈ Finset.univ.filter (fun a : R => ¬ 0 < lam a),
          (∑ b : R, c a b * star (c b a)).re = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ha0 : lam a = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp ha).2) (hlam_nn a)
          simp [hc_zero_r a _ ha0]
      rw [hzero1, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : R => 0 < lam b)]
      have hzero2 : ∑ b ∈ Finset.univ.filter (fun b : R => ¬ 0 < lam b),
          (c a b * star (c b a)).re = 0 :=
        Finset.sum_eq_zero fun b hb => by
          have hb0 : lam b = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hb).2) (hlam_nn b)
          simp [hc_zero_l a b hb0]
      rw [hzero2, add_zero]
    -- Apply our reusable `bessel_orthonormal` to `e_b(p) = star(φ b p) / √(lam b)`!
    have hbessel_a : ∀ a : R, ∑ b ∈ Rpos, ‖c a b‖ ^ 2 / lam b ≤ ∑ p : Q2, ‖w a p‖ ^ 2 := by
      intro a
      let e : R → Q2 → ℂ := fun b p => star (φ b p) / (Real.sqrt (lam b) : ℂ)
      have he1 : ∀ b ∈ Rpos, star (e b) ⬝ᵥ e b = 1 := by
        intro b hb
        have hbp : 0 < lam b := (Finset.mem_filter.mp hb).2
        have h1 : star (e b) ⬝ᵥ e b =
            (∑ p : Q2, φ b p * star (φ b p)) / ((Real.sqrt (lam b) : ℂ) * (Real.sqrt (lam b) : ℂ)) := by
          simp only [e, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def,
            Complex.conj_conj, Complex.conj_ofReal, Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ => by ring
        have hsq : (Real.sqrt (lam b) : ℂ) * (Real.sqrt (lam b) : ℂ) = (lam b : ℂ) := by
          have : Real.sqrt (lam b) * Real.sqrt (lam b) = lam b := by
            rw [← sq]; exact Real.sq_sqrt hbp.le
          exact_mod_cast this
        rw [h1, hφ_orth b b, if_pos rfl, hsq]
        exact div_self (Complex.ofReal_ne_zero.mpr hbp.ne')
      have he0 : ∀ b ∈ Rpos, ∀ b' ∈ Rpos, b ≠ b' → star (e b) ⬝ᵥ e b' = 0 := by
        intro b _ b' _ hne
        have h1 : star (e b) ⬝ᵥ e b' =
            (∑ p : Q2, φ b p * star (φ b' p)) / ((Real.sqrt (lam b) : ℂ) * (Real.sqrt (lam b') : ℂ)) := by
          simp only [e, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def,
            Complex.conj_conj, Complex.conj_ofReal, Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [h1, hφ_orth b b', if_neg hne, zero_div]
      have hbes := bessel_orthonormal Rpos e (w a) he1 he0
      convert hbes using 1
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbp : 0 < lam b := (Finset.mem_filter.mp hb).2
      have hdot : star (e b) ⬝ᵥ w a = star (c a b) / (Real.sqrt (lam b) : ℂ) := by
        simp only [e, c, dotProduct, Pi.star_apply, star_div₀, star_sum, star_mul',
          RCLike.star_def, Complex.conj_conj, Complex.conj_ofReal, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hdot, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hbp.le, norm_star]
    have ht1_re : (∑ a : R, ((1 - lam a : ℝ) : ℂ) * ∑ p : Q2, star (w a p) * w a p).re =
        ∑ a : R, (1 - lam a) * ∑ p : Q2, ‖w a p‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [Complex.add_re, ht1_re, hdouble]
    have h1_ge : ∑ a ∈ Rpos, (1 - lam a) * ∑ b ∈ Rpos, ‖c a b‖ ^ 2 / lam b ≤
        ∑ a : R, (1 - lam a) * ∑ p : Q2, ‖w a p‖ ^ 2 := by
      calc ∑ a ∈ Rpos, (1 - lam a) * ∑ b ∈ Rpos, ‖c a b‖ ^ 2 / lam b
          ≤ ∑ a ∈ Rpos, (1 - lam a) * ∑ p : Q2, ‖w a p‖ ^ 2 := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hle1 : lam a ≤ 1 := by
                rw [← hlam_sum]
                exact Finset.single_le_sum (fun r _ => hlam_nn r) (Finset.mem_univ a)
              exact mul_le_mul_of_nonneg_left (hbessel_a a) (by linarith)
        _ ≤ ∑ a : R, (1 - lam a) * ∑ p : Q2, ‖w a p‖ ^ 2 := by
              refine Finset.sum_le_univ_sum_of_nonneg fun a => ?_
              have hle1 : lam a ≤ 1 := by
                rw [← hlam_sum]
                exact Finset.single_le_sum (fun r _ => hlam_nn r) (Finset.mem_univ a)
              exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hpair_sum : 0 ≤
        ∑ a ∈ Rpos, ∑ b ∈ Rpos,
          ((1 - lam a) * (‖c a b‖ ^ 2 / lam b) + (c a b * star (c b a)).re) := by
      have hsym : ∑ a ∈ Rpos, ∑ b ∈ Rpos, (1 - lam a) * (‖c a b‖ ^ 2 / lam b) =
          ∑ a ∈ Rpos, ∑ b ∈ Rpos, (1 - lam b) * (‖c b a‖ ^ 2 / lam a) := Finset.sum_comm
      have h2x : 2 * (∑ a ∈ Rpos, ∑ b ∈ Rpos,
          ((1 - lam a) * (‖c a b‖ ^ 2 / lam b) + (c a b * star (c b a)).re)) =
          ∑ a ∈ Rpos, ∑ b ∈ Rpos,
            ((1 - lam a) * (‖c a b‖ ^ 2 / lam b) + (1 - lam b) * (‖c b a‖ ^ 2 / lam a) +
             2 * (c a b * star (c b a)).re) := by
        simp only [Finset.sum_add_distrib]
        have h2c : 2 * ∑ a ∈ Rpos, ∑ b ∈ Rpos, (c a b * star (c b a)).re =
            ∑ a ∈ Rpos, ∑ b ∈ Rpos, 2 * (c a b * star (c b a)).re := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
        linarith
      have hterm_nn : ∀ a ∈ Rpos, ∀ b ∈ Rpos,
          0 ≤ (1 - lam a) * (‖c a b‖ ^ 2 / lam b) + (1 - lam b) * (‖c b a‖ ^ 2 / lam a) +
              2 * (c a b * star (c b a)).re := by
        intro a ha b hb
        have hap : 0 < lam a := (Finset.mem_filter.mp ha).2
        have hbp : 0 < lam b := (Finset.mem_filter.mp hb).2
        by_cases hab : a = b
        · subst hab
          have hcs : (c a a * star (c a a)).re = ‖c a a‖ ^ 2 := by
            rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          rw [hcs]
          have hle1 : lam a ≤ 1 := by
            rw [← hlam_sum]; exact Finset.single_le_sum (fun r _ => hlam_nn r) (Finset.mem_univ a)
          have h1 : 0 ≤ (1 - lam a) * (‖c a a‖ ^ 2 / lam a) := by positivity
          linarith [sq_nonneg ‖c a a‖]
        · have hsum_ab : lam a + lam b ≤ 1 := by
            rw [← hlam_sum]
            have hsub : ({a, b} : Finset R) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hlam_nn r)
            simpa [Finset.sum_pair hab] using hle
          have h1a : 0 ≤ 1 - lam a := by linarith
          have h1b : 0 ≤ 1 - lam b := by linarith
          have hre_ge : -(‖c a b‖ * ‖c b a‖) ≤ (c a b * star (c b a)).re := by
            have h1 : -(c a b * star (c b a)).re ≤ ‖c a b * star (c b a)‖ := by
              have := Complex.re_le_norm (-(c a b * star (c b a)))
              simpa using this
            rw [norm_mul, norm_star] at h1; linarith
          have hprod : lam a * lam b ≤ (1 - lam a) * (1 - lam b) := by nlinarith
          have hsq : 0 ≤ (Real.sqrt ((1 - lam a) / lam b) * ‖c a b‖ -
                          Real.sqrt ((1 - lam b) / lam a) * ‖c b a‖) ^ 2 := sq_nonneg _
          have hsq_exp : (Real.sqrt ((1 - lam a) / lam b) * ‖c a b‖ -
                          Real.sqrt ((1 - lam b) / lam a) * ‖c b a‖) ^ 2 =
              (1 - lam a) * (‖c a b‖ ^ 2 / lam b) + (1 - lam b) * (‖c b a‖ ^ 2 / lam a) -
              2 * Real.sqrt (((1 - lam a) * (1 - lam b)) / (lam a * lam b)) * (‖c a b‖ * ‖c b a‖) := by
            have hs1 : Real.sqrt ((1 - lam a) / lam b) ^ 2 = (1 - lam a) / lam b :=
              Real.sq_sqrt (div_nonneg h1a hbp.le)
            have hs2 : Real.sqrt ((1 - lam b) / lam a) ^ 2 = (1 - lam b) / lam a :=
              Real.sq_sqrt (div_nonneg h1b hap.le)
            have hsm : Real.sqrt ((1 - lam a) / lam b) * Real.sqrt ((1 - lam b) / lam a) =
                Real.sqrt (((1 - lam a) * (1 - lam b)) / (lam a * lam b)) := by
              rw [← Real.sqrt_mul (div_nonneg h1a hbp.le)]; congr 1; ring
            calc _ = Real.sqrt ((1 - lam a) / lam b) ^ 2 * ‖c a b‖ ^ 2 +
                     Real.sqrt ((1 - lam b) / lam a) ^ 2 * ‖c b a‖ ^ 2 -
                     2 * (Real.sqrt ((1 - lam a) / lam b) * Real.sqrt ((1 - lam b) / lam a)) *
                     (‖c a b‖ * ‖c b a‖) := by ring
              _ = _ := by rw [hs1, hs2, hsm]; ring
          have hrt_ge : 1 ≤ Real.sqrt (((1 - lam a) * (1 - lam b)) / (lam a * lam b)) := by
            rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ (mul_pos hap hbp)]
            linarith
          nlinarith [mul_nonneg (norm_nonneg (c a b)) (norm_nonneg (c b a))]
      have hsum_nn : 0 ≤ ∑ a ∈ Rpos, ∑ b ∈ Rpos,
          ((1 - lam a) * (‖c a b‖ ^ 2 / lam b) + (1 - lam b) * (‖c b a‖ ^ 2 / lam a) +
           2 * (c a b * star (c b a)).re) :=
        Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => hterm_nn a ha b hb
      linarith
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hpair_sum
    linarith
  have him0 : (star z ⬝ᵥ ((embedR_I12 (1 - trSys12 σ) + partialTranspose12 σ) *ᵥ z)).im = 0 := by
    let A : Matrix (R × Q1 × Q1) (R × Q1 × Q1) ℂ :=
      embedR_I12 (1 - trSys12 σ) + partialTranspose12 σ
    have hH : Aᴴ = A := hHerm.eq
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
    have him := congrArg Complex.im hst
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith
  rw [Matrix.add_mulVec, dotProduct_add, hterm1, hterm2] at him0
  exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him0.symm⟩

/-- **Proposition 6.1(2) (Reference-Assisted Tripartite Operator Inequality for Qubit Pairs)**:
for every finite-dimensional reference `H_R` and every density matrix `ρ_{R12} ∈ D(H_R ⊗ ℂ² ⊗ ℂ²)`,
`I_{R12} + ρ_{R12} ⪰ ρ_{R2} ⊗ I₁ + ρ_{R1} ⊗ I₂`. -/
theorem ref_assisted_qubit_op_ineq {ρ : Matrix (R × Q1 × Q1) (R × Q1 × Q1) ℂ}
    (hρ : IsDensityMatrix ρ) :
    (1 + ρ - embedR2_I1 (trSys1 ρ) - embedR1_I2 (trSys2 ρ)).PosSemidef := by
  have hpure : ∀ (ψ : R × Q1 × Q1 → ℂ), (∑ x, star (ψ x) * ψ x = 1) →
      let σ := Matrix.vecMulVec ψ (star ψ)
      (1 + σ - embedR2_I1 (trSys1 σ) - embedR1_I2 (trSys2 σ)).PosSemidef := by
    intro ψ hψ σ
    have hsplit : 1 + σ - embedR2_I1 (trSys1 σ) - embedR1_I2 (trSys2 σ) =
        embedR_I12 (1 - trSys12 σ) + IYY * partialTranspose12 σ * IYY := by
      have hred := reduction_map_qubit_pair σ
      have h1 : (1 : Matrix (R × Q1 × Q1) (R × Q1 × Q1) ℂ) =
          embedR_I12 (1 - trSys12 σ) + embedR_I12 (trSys12 σ) := by
        ext ⟨r, i, j⟩ ⟨r', i', j'⟩
        simp only [embedR_I12, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
          Prod.mk.injEq]
        by_cases h1 : i = i' ∧ j = j'
        · rcases h1 with ⟨rfl, rfl⟩; by_cases hr : r = r' <;> simp [hr]
        · have : ¬(r = r' ∧ i = i' ∧ j = j') := fun h => h1 h.2
          simp [h1, this]
      calc 1 + σ - embedR2_I1 (trSys1 σ) - embedR1_I2 (trSys2 σ)
          = embedR_I12 (1 - trSys12 σ) +
            (embedR_I12 (trSys12 σ) - embedR2_I1 (trSys1 σ) - embedR1_I2 (trSys2 σ) + σ) := by
              rw [h1]; abel
        _ = embedR_I12 (1 - trSys12 σ) + IYY * partialTranspose12 σ * IYY := by rw [hred]
    rw [hsplit]
    have hcomm : IYY * embedR_I12 (1 - trSys12 σ) * IYY = embedR_I12 (1 - trSys12 σ) := by
      have h1 : IYY * embedR_I12 (1 - trSys12 σ) = embedR_I12 (1 - trSys12 σ) * IYY := by
        ext ⟨r, i, j⟩ ⟨r', i', j'⟩
        simp only [IYY, embedR_I12, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i']
          · rw [Finset.sum_eq_single j']
            · simp only [↓reduceIte, and_self]
              rw [Finset.sum_eq_single r']
              · rw [Finset.sum_eq_single i]
                · rw [Finset.sum_eq_single j]
                  · simp [mul_comm]
                  · intro j'' _ hne; simp [Ne.symm hne]
                  · intro hj; exact absurd (Finset.mem_univ j) hj
                · intro i'' _ hne; simp [Ne.symm hne]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              · intro r'' _ hne; simp [hne, Ne.symm hne]
              · intro hr'; exact absurd (Finset.mem_univ r') hr'
            · intro j'' _ hne; simp [hne, Ne.symm hne]
            · intro hj'; exact absurd (Finset.mem_univ j') hj'
          · intro i'' _ hne; simp [hne, Ne.symm hne]
          · intro hi'; exact absurd (Finset.mem_univ i') hi'
        · intro r'' _ hne; simp [hne, Ne.symm hne]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [h1, Matrix.mul_assoc, IYY_sq, Matrix.mul_one]
    have hconj_eq : embedR_I12 (1 - trSys12 σ) + IYY * partialTranspose12 σ * IYY =
        IYY * (embedR_I12 (1 - trSys12 σ) + partialTranspose12 σ) * (IYY (R := R))ᴴ := by
      rw [IYY_hermitian, Matrix.mul_add, Matrix.add_mul, hcomm]
    rw [hconj_eq]
    exact (pure_pt_psd ψ hψ).mul_mul_conjTranspose_same IYY
  -- Convex combination over spectral decomposition of `ρ`
  let hHρ := hρ.1.isHermitian
  let p : R × Q1 × Q1 → ℝ := hHρ.eigenvalues
  have hp_nn : ∀ a, 0 ≤ p a := fun a => hρ.1.eigenvalues_nonneg a
  have hp_sum : ∑ a : R × Q1 × Q1, p a = 1 := by
    have h := re_trace_eq_sum_eigenvalues hHρ; rw [hρ.2, Complex.one_re] at h; exact h.symm
  let ψ : (R × Q1 × Q1) → (R × Q1 × Q1) → ℂ := fun a => ⇑(hHρ.eigenvectorBasis a)
  have hψ_norm : ∀ a, ∑ x : R × Q1 × Q1, star (ψ a x) * ψ a x = 1 := fun a => by
    have h := hHρ.eigenvectorBasis.orthonormal.1 a
    have h1 : star (ψ a) ⬝ᵥ ψ a = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, h]; simp
    simpa [dotProduct] using h1
  have hρ_eq : ρ = ∑ a : R × Q1 × Q1, p a • Matrix.vecMulVec (ψ a) (star (ψ a)) := by
    have hspec := hHρ.spectral_theorem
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
  have hlin : 1 + ρ - embedR2_I1 (trSys1 ρ) - embedR1_I2 (trSys2 ρ) =
      ∑ a : R × Q1 × Q1, p a •
        (1 + Matrix.vecMulVec (ψ a) (star (ψ a)) -
         embedR2_I1 (trSys1 (Matrix.vecMulVec (ψ a) (star (ψ a)))) -
         embedR1_I2 (trSys2 (Matrix.vecMulVec (ψ a) (star (ψ a))))) := by
    rw [hρ_eq]
    have hpc : (∑ a : R × Q1 × Q1, (p a : ℂ)) = 1 := by exact_mod_cast hp_sum
    ext ⟨r, i, j⟩ ⟨r', i', j'⟩
    simp only [embedR2_I1, embedR1_I2, trSys1, trSys2, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a : R × Q1 × Q1, (p a : ℂ) * if (r, i, j) = (r', i', j') then 1 else 0) =
        if (r, i, j) = (r', i', j') then 1 else 0 := by
      split_ifs <;> simp [hpc]
    have h2 : (∑ a : R × Q1 × Q1, (p a : ℂ) *
        if i = i' then ∑ i'' : Q1, Matrix.vecMulVec (ψ a) (star (ψ a)) (r, i'', j) (r', i'', j') else 0) =
        if i = i' then ∑ i'' : Q1, ∑ a : R × Q1 × Q1,
          (p a : ℂ) * Matrix.vecMulVec (ψ a) (star (ψ a)) (r, i'', j) (r', i'', j') else 0 := by
      split_ifs
      · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      · simp
    have h3 : (∑ a : R × Q1 × Q1, (p a : ℂ) *
        if j = j' then ∑ j'' : Q1, Matrix.vecMulVec (ψ a) (star (ψ a)) (r, i, j'') (r', i', j'') else 0) =
        if j = j' then ∑ j'' : Q1, ∑ a : R × Q1 × Q1,
          (p a : ℂ) * Matrix.vecMulVec (ψ a) (star (ψ a)) (r, i, j'') (r', i', j'') else 0 := by
      split_ifs
      · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      · simp
    rw [h1, h2, h3]
  rw [hlin]
  exact Matrix.posSemidef_sum Finset.univ fun a _ =>
    (hpure (ψ a) (hψ_norm a)).smul (hp_nn a)

end RefAssistedQubitOpIneq

end ThreeQubitMajorization
