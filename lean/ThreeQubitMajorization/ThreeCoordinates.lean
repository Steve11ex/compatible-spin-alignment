import ThreeQubitMajorization.Manuscript
import ThreeQubitMajorization.WeightReduction

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

namespace ThreeQubitMajorization.Manuscript

/-- Aligned entries in unscaled physical weights, including the full-set term.
The coordinates of a tuple are the three physical bit values. -/
noncomputable def alignedEntry3 (w : Fin 8 → ℝ) (a b : ℝ) (x : Q3) : ℝ :=
  match x with
  | (0,0,0) => a^3*w 0 + a^2*(w 1+w 2+w 4) + a*(w 3+w 5+w 6) + w 7
  | (1,0,0) => a^2*b*w 0 + a*b*(w 2+w 4) + b*w 6
  | (0,1,0) => a^2*b*w 0 + a*b*(w 1+w 4) + b*w 5
  | (0,0,1) => a^2*b*w 0 + a*b*(w 1+w 2) + b*w 3
  | (1,1,0) => a*b^2*w 0 + b^2*w 4
  | (1,0,1) => a*b^2*w 0 + b^2*w 2
  | (0,1,1) => a*b^2*w 0 + b^2*w 1
  | (1,1,1) => b^3*w 0

private theorem aligned_marginals :
    rho1 (kron3 proj0 proj0 proj0) = proj0 ∧ rho2 (kron3 proj0 proj0 proj0) = proj0 ∧
    rho3 (kron3 proj0 proj0 proj0) = proj0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rho1, rho2, rho3, kron3, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Fin.sum_univ_two, proj0]

/-- The exact eight-weight operator has the eight claimed target coordinates.
Here Q is written in its eigenbasis with eigenvalues a and b. -/
theorem output3_aligned_diagonal (w : Fin 8 → ℝ) (a b : ℝ) :
    output3 w (diagonal ![(a:ℂ),(b:ℂ)]) (kron3 proj0 proj0 proj0) =
      diagonal (fun x => (alignedEntry3 w a b x : ℂ)) := by
  have hp : proj0 = diagonal ![(1:ℂ),0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]
  simp only [output3, T0, weightedTwoBody_on_product _ _ _ _ _ _ _ _ _
    proj0_isDensityMatrix.2 proj0_isDensityMatrix.2 proj0_isDensityMatrix.2,
    aligned_marginals.1, aligned_marginals.2.1, aligned_marginals.2.2]
  simp only [hp, kron3, Matrix.diagonal_kronecker_diagonal, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  apply congrArg Matrix.diagonal
  funext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [alignedEntry3, Pi.smul_apply, Complex.real_smul] <;> ring


/-- A maximum over the star and the three faces at the fourth prefix, after
subtracting the star's score and dividing by the positive factor t. -/
def fourthAdvantage (t c x y z v w r : ℝ) : ℝ :=
  let cross := ThreeQubitMajorization.WeightReduction.crossing t c
  max (max (max 0 (-cross x v (y+z))) (-cross y w (x+z))) (-cross z r (x+y))

private theorem advantage_first {t c x y z v w r : ℝ}
    (hj : 0 ≤ WeightReduction.crossing t c y w (x+z))
    (hk : 0 ≤ WeightReduction.crossing t c z r (x+y)) :
    fourthAdvantage t c x y z v w r = max 0 (-WeightReduction.crossing t c x v (y+z)) := by
  dsimp only [fourthAdvantage]
  have hj' := (neg_nonpos.mpr hj).trans (le_max_left 0 (-WeightReduction.crossing t c x v (y+z)))
  have hk' := (neg_nonpos.mpr hk).trans (le_max_left 0 (-WeightReduction.crossing t c x v (y+z)))
  rw [max_eq_left hj', max_eq_left hk']

/-- The nontrivial fourth-prefix split preserves the exact maximum,
including the case in which the maximizing face changes. -/
theorem fourth_advantage_split {t c x y z v w r : ℝ} (ht : 0 < t) (h1 : t ≤ 1)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hexcess : y+z < t*x) :
    ∃ m s : ℝ, 0 ≤ m ∧ 0 ≤ s ∧ x=m+s ∧
      fourthAdvantage t c x y z v w r = fourthAdvantage t 0 m y z 0 0 0 +
      fourthAdvantage t 0 0 0 0 0 w r + fourthAdvantage t c s 0 0 v 0 0 := by
  obtain ⟨m,s,hm,hs,hx,htie,hj,hk,hkeep⟩ :=
    WeightReduction.fourth_prefix_split ht h1 hy hz hexcess c v
  refine ⟨m,s,hm,hs,hx,?_⟩
  have hc' := mul_nonneg (sub_nonneg.mpr h1) hc
  have conj1 : 0 ≤ WeightReduction.crossing t c y w (x+z) := by
    unfold WeightReduction.crossing at hj ⊢; linarith
  have conj2 : 0 ≤ WeightReduction.crossing t c z r (x+y) := by
    unfold WeightReduction.crossing at hk ⊢; linarith
  have res : 0 ≤ WeightReduction.crossing t c 0 0 (s+0) := by
    simpa [WeightReduction.crossing] using add_nonneg hc' hs
  rw [advantage_first conj1 conj2, advantage_first hj hk, htie,
    advantage_first (by simpa [WeightReduction.crossing] using hw : 0 ≤ WeightReduction.crossing t 0 0 w (0+0))
      (by simpa [WeightReduction.crossing] using hr : 0 ≤ WeightReduction.crossing t 0 0 r (0+0)),
    advantage_first res res, hkeep]
  simp [WeightReduction.crossing]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Exhaustive shape classification used at k=4. A node is a three-bit mask of
excited sites, ordered by inclusion of the sets of bits. -/
theorem four_downsets : ∀ J : Finset (Fin 8), J.card = 4 →
    (∀ x ∈ J, ∀ y : Fin 8, y.val &&& x.val = y.val → y ∈ J) →
    J = {0,1,2,4} ∨ J = {0,2,4,6} ∨ J = {0,1,4,5} ∨ J = {0,1,2,3} := by decide

end ThreeQubitMajorization.Manuscript
