import ThreeQubitMajorization.PaperStatements
import ThreeQubitMajorization.FourQubitPairs


open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

namespace ThreeQubitMajorization.Manuscript

abbrev M1 := Matrix Q1 Q1 ℂ
abbrev M4 := Matrix Q4 Q4 ℂ

/-- Tensor product of four one-site operators, in physical site order. -/
def tensor4 (A B C D : M1) : M4 := A ⊗ₖ (B ⊗ₖ (C ⊗ₖ D))

private def unitAt {n : Type*} [DecidableEq n] (i j : n) : Matrix n n ℂ :=
  Matrix.single i j 1

private theorem unit_tensor (i j : Q4) :
    tensor4 (unitAt i.1 j.1) (unitAt i.2.1 j.2.1)
      (unitAt i.2.2.1 j.2.2.1) (unitAt i.2.2.2 j.2.2.2) = unitAt i j := by
  simp [tensor4, unitAt, Matrix.single_kronecker_single]

private theorem expand_units (ρ : M4) : (∑ i, ∑ j, ρ i j • unitAt i j) = ρ := by
  simpa [unitAt, Matrix.smul_single] using (Matrix.matrix_eq_sum_single ρ).symm

/-- Extension from tensor matrix units of four local linear maps. All applications
below use identity, trace-and-prepare or conjugation maps. -/
noncomputable def lift4 (f g h l : M1 → M1) (ρ : M4) : M4 :=
  ∑ i : Q4, ∑ j : Q4, ρ i j • tensor4
    (f (unitAt i.1 j.1)) (g (unitAt i.2.1 j.2.1))
    (h (unitAt i.2.2.1 j.2.2.1)) (l (unitAt i.2.2.2 j.2.2.2))

theorem lift4_id (ρ : M4) : lift4 id id id id ρ = ρ := by
  simpa only [lift4, id_eq, unit_tensor] using expand_units ρ

/-- The trace factor is essential on matrix units, including off-diagonal ones. -/
noncomputable def prepare (Q B : M1) : M1 := B.trace • Q

noncomputable def pairSum (Q : M1) (ρ : M4) : M4 :=
  let d := prepare Q
  lift4 id id d d ρ + lift4 id d id d ρ + lift4 id d d id ρ +
  lift4 d id id d ρ + lift4 d id d id ρ + lift4 d d id id ρ

noncomputable def singleSum (ρ : M4) : M4 :=
  let d := prepare 1
  lift4 id d d d ρ + lift4 d id d d ρ + lift4 d d id d ρ + lift4 d d d id ρ

noncomputable def tripleSum (ρ : M4) : M4 :=
  let d := prepare 1
  lift4 d id id id ρ + lift4 id d id id ρ + lift4 id id d id ρ + lift4 id id id d ρ

noncomputable def output3 (w : Fin 8 → ℝ) (Q : M1) (ρ : Matrix Q3 Q3 ℂ) :=
  w 0 • T0 Q + w 1 • kron3 (rho1 ρ) Q Q + w 2 • kron3 Q (rho2 ρ) Q +
  w 4 • kron3 Q Q (rho3 ρ) + W2Op (w 6) (w 5) (w 3) Q Q Q ρ + w 7 • ρ

/-- The manuscript's Theorem 1, including all eight independent subset weights.
A bit mask uses bit zero for the first site. -/
def AllThree : Prop :=
  ∀ (w : Fin 8 → ℝ), (∀ i, 0 ≤ w i) → ∀ (Q P : M1), IsDensityMatrix Q →
  IsDominantQubitProjector Q P → ∀ ρ, IsDensityMatrix ρ →
  SpectrumMajorized (output3 w Q ρ) (output3 w Q (kron3 P P P))

/-- The majorization assertion in Theorem 2. Both sides retain the factor 1/6. -/
def UniformFour : Prop :=
  ∀ (Q P : M1), IsDensityMatrix Q → IsDominantQubitProjector Q P →
  ∀ ρ : M4, IsDensityMatrix ρ →
  SpectrumMajorized ((1/6 : ℝ) • pairSum Q ρ)
    ((1/6 : ℝ) • pairSum Q (tensor4 P P P P))

private theorem tensor_mul (A B C D E F G H : M1) :
    tensor4 (A*E) (B*F) (C*G) (D*H) = tensor4 A B C D * tensor4 E F G H := by
  simp only [tensor4, Matrix.mul_kronecker_mul]

private theorem tensor_star (A B C D : M1) :
    (tensor4 A B C D)ᴴ = tensor4 Aᴴ Bᴴ Cᴴ Dᴴ := by
  simp [tensor4, Matrix.conjTranspose_kronecker]

private def sand {n : Type*} [Fintype n] (A B : Matrix n n ℂ) := A * B * Aᴴ

private theorem lift4_sand (A B C D : M1) (ρ : M4) :
    lift4 (sand A) (sand B) (sand C) (sand D) ρ = sand (tensor4 A B C D) ρ := by
  unfold lift4 sand
  simpa only [tensor_mul, unit_tensor, ← tensor_star, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul] using congrArg (fun M => tensor4 A B C D * M * (tensor4 A B C D)ᴴ) (expand_units ρ)

private theorem lift4_spin (ρ : M4) :
    lift4 (fun x => sand pauliY xᵀ) (fun x => sand pauliY xᵀ)
      (fun x => sand pauliY xᵀ) (fun x => sand pauliY xᵀ) ρ =
    sand (tensor4 pauliY pauliY pauliY pauliY) ρᵀ := by
  unfold lift4 sand
  have hT (i j : Q4) : tensor4 (unitAt i.1 j.1)ᵀ (unitAt i.2.1 j.2.1)ᵀ
    (unitAt i.2.2.1 j.2.2.1)ᵀ (unitAt i.2.2.2 j.2.2.2)ᵀ = (unitAt i j)ᵀ := by
    simp [unitAt, Matrix.transpose_single, tensor4, Matrix.single_kronecker_single]
  have he : (∑ i, ∑ j, ρ i j • (unitAt i j)ᵀ) = ρᵀ := by
    simpa only [Matrix.transpose_sum, Matrix.transpose_smul] using congrArg Matrix.transpose (expand_units ρ)
  let U := tensor4 pauliY pauliY pauliY pauliY
  simpa only [U, tensor_mul, hT, ← tensor_star, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul] using congrArg (fun M => U * M * Uᴴ) he

private theorem lift_add1 (f g h l e : M1 → M1) (ρ : M4) :
    lift4 (f + e) g h l ρ = lift4 f g h l ρ + lift4 e g h l ρ := by
  ext x y
  simp [lift4, tensor4, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    add_mul, mul_add, Finset.sum_add_distrib]

private theorem lift_sub1 (f g h l e : M1 → M1) (ρ : M4) :
    lift4 (f - e) g h l ρ = lift4 f g h l ρ - lift4 e g h l ρ := by
  ext x y
  simp [lift4, tensor4, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem lift_add2 (f g h l e : M1 → M1) (ρ : M4) :
    lift4 f (g + e) h l ρ = lift4 f g h l ρ + lift4 f e h l ρ := by
  ext x y
  simp [lift4, tensor4, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    add_mul, mul_add, Finset.sum_add_distrib]

private theorem lift_sub2 (f g h l e : M1 → M1) (ρ : M4) :
    lift4 f (g - e) h l ρ = lift4 f g h l ρ - lift4 f e h l ρ := by
  ext x y
  simp [lift4, tensor4, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem lift_add3 (f g h l e : M1 → M1) (ρ : M4) :
    lift4 f g (h + e) l ρ = lift4 f g h l ρ + lift4 f g e l ρ := by
  ext x y
  simp [lift4, tensor4, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    add_mul, mul_add, Finset.sum_add_distrib]

private theorem lift_sub3 (f g h l e : M1 → M1) (ρ : M4) :
    lift4 f g (h - e) l ρ = lift4 f g h l ρ - lift4 f g e l ρ := by
  ext x y
  simp [lift4, tensor4, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem lift_add4 (f g h l e : M1 → M1) (ρ : M4) :
    lift4 f g h (l + e) ρ = lift4 f g h l ρ + lift4 f g h e ρ := by
  ext x y
  simp [lift4, tensor4, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    mul_add, Finset.sum_add_distrib]

private theorem lift_sub4 (f g h l e : M1 → M1) (ρ : M4) :
    lift4 f g h (l - e) ρ = lift4 f g h l ρ - lift4 f g h e ρ := by
  ext x y
  simp [lift4, tensor4, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    mul_sub, Finset.sum_sub_distrib]

private theorem lift_four_drop (ρ : M4) :
    lift4 (prepare 1) (prepare 1) (prepare 1) (prepare 1) ρ = ρ.trace • 1 := by
  have ht {i j : Q1} : (unitAt i j).trace = if i=j then 1 else 0 := by
    by_cases e : i=j
    · subst j; simp [unitAt, Matrix.trace_single_eq_same]
    · simp [unitAt, e]
  have hu (i j : Q4) :
      tensor4 (prepare 1 (unitAt i.1 j.1)) (prepare 1 (unitAt i.2.1 j.2.1))
        (prepare 1 (unitAt i.2.2.1 j.2.2.1)) (prepare 1 (unitAt i.2.2.2 j.2.2.2)) =
      if i=j then 1 else 0 := by
    rcases i with ⟨i₁,i₂,i₃,i₄⟩
    rcases j with ⟨a,b,c,d⟩
    by_cases h1 : i₁=a <;> by_cases h2 : i₂=b <;> by_cases h3 : i₃=c <;> by_cases h4 : i₄=d <;>
      simp [prepare, ht, tensor4, h1, h2, h3, h4, Prod.mk.injEq]
  simp [lift4, hu, Finset.sum_smul, Matrix.trace, apply_ite, Matrix.diag_apply]

private theorem flip_local : (fun B : M1 => sand pauliY Bᵀ) = prepare 1 - id := by
  funext B
  change pauliY * Bᵀ * pauliYᴴ = B.trace • (1 : M1) - B
  rw [pauliY_hermitian]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
      Matrix.trace, Matrix.diag_apply, Matrix.vecMul, dotProduct] <;>
    (ring_nf; simp only [Complex.I_sq]) <;> ring

/-- Four-site inclusion-exclusion in physical coordinates, valid even for
unnormalized and non-Hermitian inputs. -/
theorem spin_four_identity (ρ : M4) :
    sand (tensor4 pauliY pauliY pauliY pauliY) ρᵀ =
    ρ.trace • 1 - singleSum ρ + pairSum 1 ρ - tripleSum ρ + ρ := by
  rw [← lift4_spin, flip_local]
  simp only [lift_sub1, lift_sub2, lift_sub3, lift_sub4, lift_four_drop, lift4_id,
    singleSum, pairSum, tripleSum]
  abel


private theorem sand_one : sand (1 : M1) = id := by
  funext x
  simp [sand]

private theorem twirl_local :
    prepare 1 + prepare 1 = id + sand pauliX + sand pauliY + sand pauliZ := by
  funext B
  change B.trace • (1 : M1) + B.trace • (1 : M1) =
    B + pauliX * B * pauliXᴴ + pauliY * B * pauliYᴴ + pauliZ * B * pauliZᴴ
  rw [pauliY_hermitian]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    (ring_nf; simp only [Complex.I_sq]) <;> ring

private theorem sand_pos (A : M4) {ρ : M4} (h : ρ.PosSemidef) : (sand A ρ).PosSemidef :=
  h.mul_mul_conjTranspose_same A

private theorem tensor_sand_pos (A B C D : M1) {ρ : M4} (h : ρ.PosSemidef) :
    0 ≤ lift4 (sand A) (sand B) (sand C) (sand D) ρ := by
  rw [lift4_sand]
  exact (sand_pos _ h).nonneg

private theorem site_twirl1 {ρ : M4} (h : ρ.PosSemidef) :
    ρ ≤ lift4 (prepare 1) id id id ρ + lift4 (prepare 1) id id id ρ := by
  rw [← lift_add1, twirl_local]
  simp only [lift_add1, lift4_id]
  have hx := tensor_sand_pos pauliX 1 1 1 h
  have hy := tensor_sand_pos pauliY 1 1 1 h
  have hz := tensor_sand_pos pauliZ 1 1 1 h
  simp only [sand_one] at hx hy hz
  exact le_trans (le_add_of_nonneg_right hx)
    (le_trans (le_add_of_nonneg_right hy) (le_add_of_nonneg_right hz))

private theorem site_twirl2 {ρ : M4} (h : ρ.PosSemidef) :
    ρ ≤ lift4 id (prepare 1) id id ρ + lift4 id (prepare 1) id id ρ := by
  rw [← lift_add2, twirl_local]
  simp only [lift_add2, lift4_id]
  have hx := tensor_sand_pos 1 pauliX 1 1 h
  have hy := tensor_sand_pos 1 pauliY 1 1 h
  have hz := tensor_sand_pos 1 pauliZ 1 1 h
  simp only [sand_one] at hx hy hz
  exact le_trans (le_add_of_nonneg_right hx)
    (le_trans (le_add_of_nonneg_right hy) (le_add_of_nonneg_right hz))

private theorem site_twirl3 {ρ : M4} (h : ρ.PosSemidef) :
    ρ ≤ lift4 id id (prepare 1) id ρ + lift4 id id (prepare 1) id ρ := by
  rw [← lift_add3, twirl_local]
  simp only [lift_add3, lift4_id]
  have hx := tensor_sand_pos 1 1 pauliX 1 h
  have hy := tensor_sand_pos 1 1 pauliY 1 h
  have hz := tensor_sand_pos 1 1 pauliZ 1 h
  simp only [sand_one] at hx hy hz
  exact le_trans (le_add_of_nonneg_right hx)
    (le_trans (le_add_of_nonneg_right hy) (le_add_of_nonneg_right hz))

private theorem site_twirl4 {ρ : M4} (h : ρ.PosSemidef) :
    ρ ≤ lift4 id id id (prepare 1) ρ + lift4 id id id (prepare 1) ρ := by
  rw [← lift_add4, twirl_local]
  simp only [lift_add4, lift4_id]
  have hx := tensor_sand_pos 1 1 1 pauliX h
  have hy := tensor_sand_pos 1 1 1 pauliY h
  have hz := tensor_sand_pos 1 1 1 pauliZ h
  simp only [sand_one] at hx hy hz
  exact le_trans (le_add_of_nonneg_right hx)
    (le_trans (le_add_of_nonneg_right hy) (le_add_of_nonneg_right hz))

/-- Positivity of the trace-replacement contribution used in the lower-tail estimate. -/
theorem tripleSum_sub_input_psd {ρ : M4} (h : ρ.PosSemidef) : (tripleSum ρ - ρ).PosSemidef := by
  have t := add_le_add (add_le_add (site_twirl1 h) (site_twirl2 h))
    (add_le_add (site_twirl3 h) (site_twirl4 h))
  have htwo : ((tripleSum ρ - ρ) + (tripleSum ρ - ρ)).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    unfold tripleSum
    abel_nf at t ⊢
    linear_combination (norm := (abel <;> exact le_rfl)) t + h.nonneg + h.nonneg
  convert htwo.smul (show 0 ≤ (1/2 : ℝ) by norm_num) using 1 <;> module

/-- The physical matrix lower bound X ≥ Y − I from Lemma 7. -/
theorem pairSum_lower {ρ : M4} (h : IsDensityMatrix ρ) :
    singleSum ρ - 1 ≤ pairSum 1 ρ := by
  have hspin := (sand_pos (tensor4 pauliY pauliY pauliY pauliY) h.1.transpose).nonneg
  rw [spin_four_identity, h.2, one_smul] at hspin
  have htr := (tripleSum_sub_input_psd h.1).nonneg
  linear_combination (norm := (abel <;> exact le_rfl)) hspin + htr


private theorem proj_as_unit : proj0 = unitAt 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj0, unitAt, Matrix.single]

theorem lift4_aligned (f g h l : M1 → M1) :
    lift4 f g h l (tensor4 proj0 proj0 proj0 proj0) =
      tensor4 (f proj0) (g proj0) (h proj0) (l proj0) := by
  let z : Q4 := (0,0,0,0)
  have hp : tensor4 proj0 proj0 proj0 proj0 = unitAt z z := by
    simpa only [proj_as_unit] using unit_tensor z z
  rw [hp, lift4, Finset.sum_eq_single z, Finset.sum_eq_single z]
  · simp [unitAt, Matrix.single, Matrix.of_apply, z, proj_as_unit]
  · intro j _ hj; simp [unitAt, Matrix.single, Ne.symm hj]
  · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [unitAt, Matrix.single, Ne.symm hi]
  · simp

def excitations (x : Q4) : ℕ := x.1.val + x.2.1.val + x.2.2.1.val + x.2.2.2.val

noncomputable def pairLevel (a b : ℝ) (h : ℕ) : ℝ :=
  if h=0 then a^2 else if h=1 then a*b/2 else if h=2 then b^2/6 else 0

private theorem tensor_diagonal (a b c d : Q1 → ℂ) :
    tensor4 (diagonal a) (diagonal b) (diagonal c) (diagonal d) =
      diagonal (fun x : Q4 => a x.1 * (b x.2.1 * (c x.2.2.1 * d x.2.2.2))) := by
  simp [tensor4, Matrix.diagonal_kronecker_diagonal]

/-- All sixteen aligned coordinates of the normalized quantum operator in
Theorem 2. The diagonal entries are evaluated in the eigenbasis of Q. -/
theorem pairSum_aligned_diagonal (a b : ℝ) :
    (1/6 : ℝ) • pairSum (diagonal ![(a:ℂ),(b:ℂ)]) (tensor4 proj0 proj0 proj0 proj0) =
      diagonal (fun x => (pairLevel a b (excitations x) : ℂ)) := by
  have hp : proj0 = diagonal ![(1:ℂ),0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]
  have ht (Q : M1) : prepare Q proj0 = Q := by
    simp [prepare, proj0, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  simp only [pairSum, lift4_aligned, id_eq, ht]
  simp only [hp, tensor_diagonal, Matrix.diagonal_add, ← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext ⟨i,j,k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [excitations, pairLevel, Pi.smul_apply, Complex.real_smul] <;> ring

theorem pairLevel_multiplicities :
    (Finset.univ.filter (fun x : Q4 => excitations x = 0)).card = 1 ∧
    (Finset.univ.filter (fun x : Q4 => excitations x = 1)).card = 4 ∧
    (Finset.univ.filter (fun x : Q4 => excitations x = 2)).card = 6 ∧
    (Finset.univ.filter (fun x : Q4 => 3 ≤ excitations x)).card = 5 := by decide


/-- Site mask order 0,1,2,3,4,5,6,7 in the permutation-invariant specialization. -/
def bySize (a b c d : ℝ) : Fin 8 → ℝ := ![a,b,b,c,b,c,c,d]

theorem output3_bySize (a b c d : ℝ) (Q : M1) (ρ : Matrix Q3 Q3 ℂ) :
    output3 (bySize a b c d) Q ρ = symmetricOutput a b c d Q ρ := by
  simp [output3, bySize, symmetricOutput, T1, T2, W2Op, smul_add, add_assoc]

/-- Verified specialization of the present paper's actual eight-weight operator. -/
theorem allThree_bySize {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {Q P : M1} (hQ : IsDensityMatrix Q) (hP : IsDominantQubitProjector Q P)
    {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    SpectrumMajorized (output3 (bySize a b c d) Q ρ)
      (output3 (bySize a b c d) Q (kron3 P P P)) := by
  simpa only [output3_bySize] using paper_symmetric hQ hP ha hb hc hd hρ

/-- Three independent pair weights, expressed using the manuscript operator. -/
theorem allThree_pairLayer {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {Q P : M1} (hQ : IsDensityMatrix Q) (hP : IsDominantQubitProjector Q P)
    {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    let w : Fin 8 → ℝ := ![0,0,0,z,0,y,x,0]
    SpectrumMajorized (output3 w Q ρ) (output3 w Q (kron3 P P P)) := by
  simpa [output3, weightedTwoBody_on_product x y z Q Q Q P P P hP.pure.1.2 hP.pure.1.2 hP.pure.1.2]
    using paper_two_body hQ hQ hQ hP hP hP hx hy hz hρ

end ThreeQubitMajorization.Manuscript
