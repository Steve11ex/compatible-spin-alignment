import ThreeQubitMajorization.DominantProjector

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

namespace ThreeQubitMajorization

/-- The paper's finite-dimensional spectral order. Lean indexes the decreasing
eigenvalues from zero, so the first `k` indices satisfy `i.val < k`. -/
def SpectrumMajorized {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : Prop :=
  ∃ (hA : A.IsHermitian) (hB : B.IsHermitian),
    (∀ k : ℕ, 1 ≤ k → k < Fintype.card n →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) => i.val < k), hA.eigenvalues₀ i) ≤
       ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) => i.val < k), hB.eigenvalues₀ i) ∧
    (∑ i, hA.eigenvalues₀ i) = ∑ i, hB.eigenvalues₀ i

theorem spectrumMajorized_iff {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : SpectrumMajorized A B ↔ Majorizes hA hB := by
  constructor
  · rintro ⟨_, _, hk, ht⟩
    have htr : A.trace.re = B.trace.re := by
      simpa only [← re_trace_eq_sum_eigenvalues₀] using ht
    refine ⟨fun k => ?_, htr⟩
    by_cases hfull : Fintype.card n ≤ k
    · rw [kyFanSum_full hA k hfull, kyFanSum_full hB k hfull, htr]
    by_cases hz : k = 0
    · subst k; simp [kyFanSum_zero]
    simpa only [Finset.sum_filter, kyFanSum] using hk k (by omega) (by omega)
  · rintro ⟨hk, ht⟩
    exact ⟨hA, hB, fun k _ _ => by simpa only [Finset.sum_filter, kyFanSum] using hk k,
      by simpa only [← re_trace_eq_sum_eigenvalues₀] using ht⟩

private lemma product_density {A B C : Matrix Q1 Q1 ℂ}
    (a : IsDensityMatrix A) (b : IsDensityMatrix B) (c : IsDensityMatrix C) :
    IsDensityMatrix (kron3 A B C) :=
  ⟨kron3_posSemidef a.1 b.1 c.1, by simp [kron3, Matrix.trace_kronecker, a.2, b.2, c.2]⟩

private lemma one_psd {A B C Q : Matrix Q1 Q1 ℂ}
    (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) (h : Q.PosSemidef) :
    (T1_indep A B C Q).PosSemidef :=
  ((kron3_posSemidef a h h).add (kron3_posSemidef h b h)).add (kron3_posSemidef h h c)

private lemma two_hermitian {ρ : Matrix Q3 Q3 ℂ} {A B C : Matrix Q1 Q1 ℂ}
    (w1 w2 w3 : ℝ) (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) (h : ρ.PosSemidef) :
    (W2Op w1 w2 w3 A B C ρ).IsHermitian :=
  ((isHermitian_real_smul (embed1_posSemidef a (tr1_posSemidef h)).isHermitian w1).add
    (isHermitian_real_smul (embed2_posSemidef (tr2_posSemidef h) b).isHermitian w2)).add
    (isHermitian_real_smul (embed3_posSemidef (tr3_posSemidef h) c).isHermitian w3)

/-- Theorem 1.1(1), for each specified dominant projector. -/
theorem paper_one_body {Q P A B C : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q)
    (p : IsDominantQubitProjector Q P) (a : IsDensityMatrix A) (b : IsDensityMatrix B)
    (c : IsDensityMatrix C) : SpectrumMajorized (T1_indep A B C Q) (T1_indep P P P Q) := by
  have h := p.pure.1.1
  apply (spectrumMajorized_iff (one_psd a.1 b.1 c.1 hQ.1).isHermitian
    (one_psd h h h hQ.1).isHermitian).2
  exact one_body_for_dominant p a b c _ _

theorem weightedTwoBody_on_product (u v w : ℝ) (A B C X Y Z : Matrix Q1 Q1 ℂ)
    (hx : X.trace = 1) (hy : Y.trace = 1) (hz : Z.trace = 1) :
    W2Op u v w A B C (kron3 X Y Z) =
      u • kron3 A Y Z + v • kron3 X B Z + w • kron3 X Y C := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp only [W2Op, kron3, tr1, tr2, tr3, embed1, embed2, embed3, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hx hy hz ⊢
  linear_combination ((u : ℂ) * A i l * Y j m * Z k n) * hx +
    ((v : ℂ) * X i l * B j m * Z k n) * hy + ((w : ℂ) * X i l * Y j m * C k n) * hz

/-- Theorem 1.1(2), with three independently chosen dominant projectors. -/
theorem paper_two_body {A B C P₁ P₂ P₃ : Matrix Q1 Q1 ℂ}
    (a : IsDensityMatrix A) (b : IsDensityMatrix B) (c : IsDensityMatrix C)
    (p₁ : IsDominantQubitProjector A P₁) (p₂ : IsDominantQubitProjector B P₂)
    (p₃ : IsDominantQubitProjector C P₃) {w1 w2 w3 : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    SpectrumMajorized (W2Op w1 w2 w3 A B C ρ)
      (w1 • kron3 A P₂ P₃ + w2 • kron3 P₁ B P₃ + w3 • kron3 P₁ P₂ C) := by
  rw [← weightedTwoBody_on_product w1 w2 w3 A B C P₁ P₂ P₃ p₁.pure.1.2 p₂.pure.1.2 p₃.pure.1.2]
  have h := product_density p₁.pure.1 p₂.pure.1 p₃.pure.1
  apply (spectrumMajorized_iff (two_hermitian _ _ _ a.1 b.1 c.1 hρ.1)
    (two_hermitian _ _ _ a.1 b.1 c.1 h.1)).2
  exact two_body_for_dominant p₁ p₂ p₃ h1 h2 h3 hρ _ _

noncomputable def symmetricOutput (a b c d : ℝ) (Q : Matrix Q1 Q1 ℂ) (ρ : Matrix Q3 Q3 ℂ) :=
  a • T0 Q + b • T1 ρ Q + c • T2 ρ Q + d • ρ

private lemma symmetric_hermitian (a b c d : ℝ) {Q : Matrix Q1 Q1 ℂ} {ρ : Matrix Q3 Q3 ℂ}
    (hQ : Q.PosSemidef) (hρ : ρ.PosSemidef) : (symmetricOutput a b c d Q ρ).IsHermitian := by
  have h1 := one_psd (rho1_posSemidef hρ) (rho2_posSemidef hρ) (rho3_posSemidef hρ) hQ
  have h2 : (T2 ρ Q).IsHermitian := by
    simpa [T2, W2Op] using two_hermitian 1 1 1 hQ hQ hQ hρ
  exact (((isHermitian_real_smul (kron3_posSemidef hQ hQ hQ).isHermitian a).add
    (isHermitian_real_smul h1.isHermitian b)).add (isHermitian_real_smul h2 c)).add
    (isHermitian_real_smul hρ.isHermitian d)

/-- Theorem 1.1(3) for all nonnegative weights and every dominant projector. -/
theorem paper_symmetric {Q P : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q)
    (p : IsDominantQubitProjector Q P) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    SpectrumMajorized (symmetricOutput a b c d Q ρ) (symmetricOutput a b c d Q (kron3 P P P)) := by
  have h := product_density p.pure.1 p.pure.1 p.pure.1
  apply (spectrumMajorized_iff (symmetric_hermitian _ _ _ _ hQ.1 hρ.1)
    (symmetric_hermitian _ _ _ _ hQ.1 h.1)).2
  exact symmetric_for_dominant p ha hb hc hd hρ _ _

/-- One use of the channel on an arbitrary matrix, including its trace factor. -/
noncomputable def replacement (q : ℝ) (Q X : Matrix Q1 Q1 ℂ) : Matrix Q1 Q1 ℂ :=
  (q : ℂ) • X + ((1 - (q : ℂ)) * X.trace) • Q

/-- Apply the single-site channel in the three tensor slots independently. -/
noncomputable def replacementTensor (q : ℝ) (Q : Matrix Q1 Q1 ℂ) (ρ : Matrix Q3 Q3 ℂ) :
    Matrix Q3 Q3 ℂ := Matrix.of fun (a,b,c) (x,y,z) =>
  replacement q Q (Matrix.of fun i l =>
    replacement q Q (Matrix.of fun j m =>
      replacement q Q (Matrix.of fun k n => ρ (i,j,k) (l,m,n)) c z) b y) a x

/-- On elementary tensors each factor goes through precisely one copy of the channel. -/
theorem replacementTensor_kron3 (q : ℝ) (Q A B C : Matrix Q1 Q1 ℂ) :
    replacementTensor q Q (kron3 A B C) =
      kron3 (replacement q Q A) (replacement q Q B) (replacement q Q C) := by
  ext ⟨a,b,c⟩ ⟨x,y,z⟩
  simp only [replacementTensor, replacement, kron3, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- The marginal expansion used internally equals the tensor channel on trace-one inputs. -/
theorem replacementTensor_eq {ρ : Matrix Q3 Q3 ℂ} (ht : ρ.trace = 1) (q : ℝ) (Q : Matrix Q1 Q1 ℂ) :
    replacementTensor q Q ρ = replacementChannel3 q Q ρ := by
  ext ⟨a,b,c⟩ ⟨x,y,z⟩
  simp only [replacementTensor, replacement, replacementChannel3, T0, T1, T2, rho1, rho2, rho3,
    tr1, tr2, tr3, embed1, embed2, embed3, kron3, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul, Fin.sum_univ_two, Fintype.sum_prod_type] at ht ⊢
  push_cast
  linear_combination ((1 - (q : ℂ)) ^ 3 * Q a x * Q b y * Q c z) * ht

theorem replacementTensor_density {Q : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q)
    {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1) {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (replacementTensor q Q ρ) := by
  constructor
  · rw [replacementTensor_eq hρ.2]
    have hp : 0 ≤ 1-q := by linarith
    have h1 := one_psd (rho1_posSemidef hρ.1) (rho2_posSemidef hρ.1) (rho3_posSemidef hρ.1) hQ.1
    have h2 := ((embed1_posSemidef hQ.1 (tr1_posSemidef hρ.1)).add
      (embed2_posSemidef (tr2_posSemidef hρ.1) hQ.1)).add (embed3_posSemidef (tr3_posSemidef hρ.1) hQ.1)
    exact ((((kron3_posSemidef hQ.1 hQ.1 hQ.1).smul (pow_nonneg hp 3)).add
      (h1.smul (mul_nonneg hl (sq_nonneg _)))).add
      (h2.smul (mul_nonneg (sq_nonneg _) hp))).add (hρ.1.smul (pow_nonneg hl 3))
  · have ht := hQ.2
    have hdiag : Q 1 1 = 1 - Q 0 0 := by
      simp [Matrix.trace, Fin.sum_univ_two] at ht
      linear_combination ht
    rw [← hρ.2]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      replacementTensor, replacement, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hdiag]
    ring

/-- Corollary 1.2 for the tensor product of the actual one-site maps. -/
theorem paper_replacement {Q P : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q)
    (p : IsDominantQubitProjector Q P) {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1)
    {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    SpectrumMajorized (replacementTensor q Q ρ) (replacementTensor q Q (kron3 P P P)) := by
  have h := product_density p.pure.1 p.pure.1 p.pure.1
  rw [replacementTensor_eq hρ.2, replacementTensor_eq h.2]
  have hq : 0 ≤ 1 - q := by linarith
  exact paper_symmetric hQ p (pow_nonneg hq 3) (mul_nonneg hl (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) hq) (pow_nonneg hl 3) hρ

/-- The same corollary with the manuscript's normalized ket and largest eigenvalue. -/
theorem paper_replacement_eigenvector {Q : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q)
    {v : Q1 → ℂ} (hn : (∑ i, star (v i) * v i) = 1)
    (he : Q *ᵥ v = (hQ.1.isHermitian.eigenvalues₀ 0 : ℂ) • v)
    {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1) {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    let P := vecMulVec v (star v)
    SpectrumMajorized (replacementTensor q Q ρ) (replacementTensor q Q (kron3 P P P)) :=
  paper_replacement hQ ((dominantProjector_iff_topEigenvector hQ).2 ⟨v, hn, he, rfl⟩) hl hu hρ

/-- Every output functional that decreases under spectral majorization on states
attains its minimum at the aligned product input. Applying this to `-F` gives
the corresponding maximum for a functional increasing under majorization. -/
theorem paper_replacement_schur_concave (F : Matrix Q3 Q3 ℂ → ℝ)
    (hF : ∀ {A B}, IsDensityMatrix A → IsDensityMatrix B → SpectrumMajorized A B → F B ≤ F A)
    {Q P : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q) (p : IsDominantQubitProjector Q P)
    {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1) {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    F (replacementTensor q Q (kron3 P P P)) ≤ F (replacementTensor q Q ρ) :=
  hF (replacementTensor_density hQ hl hu hρ)
    (replacementTensor_density hQ hl hu (product_density p.pure.1 p.pure.1 p.pure.1))
    (paper_replacement hQ p hl hu hρ)

end ThreeQubitMajorization
