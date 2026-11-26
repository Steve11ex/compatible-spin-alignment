import ThreeQubitMajorization.PaperStatements
import ThreeQubitMajorization.Multipartite

/-! Basis-independent versions of the results in Appendices B and C. -/

open scoped Matrix MatrixOrder ComplexOrder Kronecker
open Matrix

namespace ThreeQubitMajorization.Appendices

variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Op (ι : Type*) := Matrix ι ι ℂ

def basisProjection (i : n) : Op n := diagonal (fun j => if j = i then 1 else 0)

/-- The spectral theorem for a rank-one density matrix, with the nonzero
eigenvector explicitly identified. -/
theorem rankOne_basis {P : Op n} (h : IsDensityMatrix P) (hr : P.rank = 1) :
    ∃ (i : n) (U : Matrix.unitaryGroup n ℂ),
      P = (U : Op n) * basisProjection i * (U : Op n)ᴴ := by
  classical
  let H := h.1.isHermitian
  have hc : Fintype.card {i // H.eigenvalues i ≠ 0} = 1 :=
    H.rank_eq_card_non_zero_eigs.symm.trans hr
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hc
  have ho (j : n) (hj : j ≠ a.val) : H.eigenvalues j = 0 := by
    by_contra hn
    exact hj (congrArg Subtype.val (ha ⟨j,hn⟩))
  have hs : ∑ j, H.eigenvalues j = 1 := by
    rw [← re_trace_eq_sum_eigenvalues H, h.2, Complex.one_re]
  rw [Finset.sum_eq_single a.val (fun j _ hj => ho j hj) (by simp)] at hs
  refine ⟨a.val, H.eigenvectorUnitary, ?_⟩
  have hd : diagonal (fun j => (H.eigenvalues j : ℂ)) = basisProjection a.val := by
    apply congrArg diagonal
    funext j
    by_cases hj : j = a.val
    · subst j; simp [hs]
    · simp [hj, ho j hj]
  simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Matrix.star_eq_conjTranspose, hd] using H.spectral_theorem

private theorem right_conjugate {A B : Op n} (h : SpectrumMajorized A B)
    (U : Op n) (hU : Uᴴ * U = 1) : SpectrumMajorized A (U * B * Uᴴ) := by
  obtain ⟨hA,hB,hk,ht⟩ := h
  have H := (spectrumMajorized_iff hA hB).1 ⟨hA,hB,hk,ht⟩
  apply (spectrumMajorized_iff hA (isHermitian_conj_unitary hB U)).2
  constructor
  · intro k
    rw [kyFanSum_unitary_conj hB hU (mul_eq_one_comm.mp hU)]
    exact H.1 k
  · rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    exact H.2

section OneBody

/-- The ordered cross terms in Appendix B.3, with the selected projector
left in the caller's coordinates. -/
def crossTerms (P A B C : Op Q1) : Op Q3 :=
  kron3 A P 1 + kron3 P B 1 + kron3 A 1 P + kron3 P 1 C +
    kron3 1 B P + kron3 1 P C

private theorem qubit_projector {P : Op Q1} (hp : IsDensityMatrix P) (hr : P.rank = 1) :
    ∃ U : Op Q1, Uᴴ * U = 1 ∧ P = U * proj0 * Uᴴ := by
  obtain ⟨i,V,hv⟩ := rankOne_basis hp hr
  have hV : (V : Op Q1)ᴴ * (V : Op Q1) = 1 := Unitary.coe_star_mul_self V
  have h0 : basisProjection (0 : Q1) = proj0 := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [basisProjection, proj0]
  have h1 : basisProjection (1 : Q1) = pauliX * proj0 * pauliXᴴ := by
    ext x y; fin_cases x <;> fin_cases y <;>
      simp [basisProjection, proj0, pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hX : pauliXᴴ * pauliX = 1 := by
    ext x y; fin_cases x <;> fin_cases y <;>
      simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  fin_cases i
  · exact ⟨V,hV,by simpa [h0] using hv⟩
  · refine ⟨(V : Op Q1) * pauliX, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V : Op Q1)ᴴ,
        hV, Matrix.one_mul, hX]
    · simpa [h1, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hv

/-- Both inequalities in Proposition B.3, including an arbitrary common
rank-one projector and all mixed inputs. -/
theorem cross_bound {P A B C : Op Q1} (hp : IsDensityMatrix P) (hr : P.rank = 1)
    (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) (hc : IsDensityMatrix C) :
    (∃ h : (crossTerms P A B C - (2 : ℂ) • 1).IsHermitian, posTrace h ≤ 4) ∧
    SpectrumMajorized (crossTerms P A B C) (diagonal (fun x => (B1_diag0 x : ℂ))) := by
  obtain ⟨U,hU,hP⟩ := qubit_projector hp hr
  have hUs := mul_eq_one_comm.mp hU
  let rotate (M : Op Q1) := Uᴴ * M * U
  have dm {M : Op Q1} (h : IsDensityMatrix M) : IsDensityMatrix (rotate M) := by
    refine ⟨h.1.conjTranspose_mul_mul_same U, ?_⟩
    simp only [rotate, Matrix.trace_mul_cycle Uᴴ M U, hUs, Matrix.one_mul, h.2]
  have unrotate (M : Op Q1) : U * rotate M * Uᴴ = M := by
    dsimp [rotate]
    calc U * (Uᴴ * M * U) * Uᴴ = (U * Uᴴ) * M * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
         _ = M := by rw [hUs, Matrix.one_mul, Matrix.mul_one]
  let F := B1 (rotate A) (rotate B) (rotate C)
  let V := kron3 U U U
  have hv : Vᴴ * V = 1 := kron3_unitary hU hU hU
  have hvs := mul_eq_one_comm.mp hv
  have hF : F.IsHermitian := (B1_posSemidef (dm ha).1 (dm hb).1 (dm hc).1).isHermitian
  have he : V * F * Vᴴ = crossTerms P A B C := by
    simp only [V, F, B1, Matrix.mul_add, Matrix.add_mul, kron3_conj, unrotate,
      ← hP, Matrix.mul_one, hUs, crossTerms]
  rw [← he]
  constructor
  · have hs := isHermitian_sub_real_one hF 2
    have hEq : V * F * Vᴴ - (2 : ℂ) • 1 = V * (F - (2 : ℂ) • 1) * Vᴴ := by
      simp [Matrix.mul_sub, Matrix.sub_mul, hvs]
    rw [hEq]
    refine ⟨isHermitian_conj_unitary hs V, ?_⟩
    calc _ = posTrace hs := posTrace_unitary_conj hs hv
         _ ≤ 4 := B1_posTrace_le_four (dm ha) (dm hb) (dm hc) hs
  · have H := B1_majorizes (dm ha) (dm hb) (dm hc)
    apply (spectrumMajorized_iff (isHermitian_conj_unitary hF V) (isHermitian_diagonal_real _)).2
    constructor
    · intro k
      rw [kyFanSum_unitary_conj hF hv hvs]
      exact H.1 k
    · rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul]
      exact H.2

end OneBody

section Depolarizing
variable {R I J : Type*} [Fintype R] [Fintype I] [Fintype J]
variable [DecidableEq R] [DecidableEq I] [DecidableEq J]

private theorem count_coordinate (j : n) :
    (Finset.univ.filter (fun x : n => x = j)).card = 1 := by
  have h : Finset.univ.filter (fun x : n => x = j) = {j} := by ext; simp
  simp [h]

/-- Appendix C.2. Hermiticity follows from the two density matrices. -/
theorem overlapping_marginals {A : Op (R × J)} {B : Op (R × I)}
    (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) :
    ∃ h : (embedR2_I1 (D1 := I) A + embedR1_I2 (D2 := J) B - 1).IsHermitian,
      posTrace h ≤ 1 := by
  have hA : (embedR2_I1 (D1 := I) A).IsHermitian := by
    apply Matrix.IsHermitian.ext
    rintro ⟨r,i,j⟩ ⟨t,k,l⟩
    by_cases hi : i=k <;> simp [embedR2_I1, hi, eq_comm, ha.1.isHermitian.apply]
  have hB : (embedR1_I2 (D2 := J) B).IsHermitian := by
    apply Matrix.IsHermitian.ext
    rintro ⟨r,i,j⟩ ⟨t,k,l⟩
    by_cases hj : j=l <;> simp [embedR1_I2, hj, eq_comm, hb.1.isHermitian.apply]
  exact ⟨(hA.add hB).sub Matrix.isHermitian_one, halmos_two_projections_bound ha hb _⟩

private theorem refDepol_hermitian (q s : ℝ) {ρ : Op (R × I × J)} (h : ρ.IsHermitian) :
    (refDepol2 q s ρ).IsHermitian := by
  have hr : (embedR_I12 (D1 := I) (D2 := J) (trSys12 ρ)).IsHermitian := by
    apply Matrix.IsHermitian.ext
    rintro ⟨r,i,j⟩ ⟨t,k,l⟩
    by_cases hi : i = k <;> by_cases hj : j = l <;> subst_vars <;>
      simp [embedR_I12, trSys12, *, eq_comm, h.apply]
  have ha : (embedR1_I2 (D2 := J) (trSys2 ρ)).IsHermitian := by
    apply Matrix.IsHermitian.ext
    rintro ⟨r,i,j⟩ ⟨t,k,l⟩
    by_cases hj : j = l <;> subst_vars <;>
      simp [embedR1_I2, trSys2, *, eq_comm, h.apply]
  have hb : (embedR2_I1 (D1 := I) (trSys1 ρ)).IsHermitian := by
    apply Matrix.IsHermitian.ext
    rintro ⟨r,i,j⟩ ⟨t,k,l⟩
    by_cases hi : i = k <;> subst_vars <;>
      simp [embedR2_I1, trSys1, *, eq_comm, h.apply]
  exact (((isHermitian_real_smul hr _).add (isHermitian_real_smul ha _)).add
    (isHermitian_real_smul hb _)).add (isHermitian_real_smul h _)

/-- One-site output at a trace-one input. -/
noncomputable def depolState (q : ℝ) (P : Op n) : Op n :=
  q • P + ((1-q) / Fintype.card n : ℝ) • (1 : Op n)

private theorem depol_conj (q : ℝ) (U : Matrix.unitaryGroup n ℂ) (P : Op n) :
    depolState q ((U : Op n) * P * (U : Op n)ᴴ) =
    (U : Op n) * depolState q P * (U : Op n)ᴴ := by
  have hu : (U : Op n) * (U : Op n)ᴴ = 1 := Unitary.coe_mul_star_self U
  simp [depolState, Matrix.mul_add, Matrix.add_mul, hu]

private theorem basis_output (q s : ℝ) (r : R) (i : I) (j : J) :
    refDepol2 q s (projR12 r i j) =
    basisProjection r ⊗ₖ (depolState q (basisProjection i) ⊗ₖ depolState s (basisProjection j)) := by
  have h1 : trSys1 (projR12 r i j) = basisProjection (r,j) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases hac : a=c <;> by_cases hbd : b=d <;> subst_vars <;>
      simp [trSys1, projR12, basisProjection, Matrix.diagonal_apply, Prod.mk.injEq, *, Finset.sum_ite_irrel]
    by_cases hcr : c = r <;> by_cases hdj : d = j <;> simp [hcr, hdj, count_coordinate]
  have h2 : trSys2 (projR12 r i j) = basisProjection (r,i) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases hac : a=c <;> by_cases hbd : b=d <;> subst_vars <;>
      simp [trSys2, projR12, basisProjection, Matrix.diagonal_apply, Prod.mk.injEq, *, Finset.sum_ite_irrel]
    by_cases hcr : c = r <;> by_cases hdi : d = i <;> simp [hcr, hdi, count_coordinate]
  have h0 : trSys12 (projR12 r i j) = basisProjection r := by
    ext a b
    by_cases hab : a=b <;> subst_vars <;>
      simp [trSys12, projR12, basisProjection, Matrix.diagonal_apply, Prod.mk.injEq, *, Finset.sum_ite_irrel]
    by_cases hbr : b = r
    · simp only [hbr, true_and, eq_self]
      rw [Finset.sum_eq_single i]
      · simp [count_coordinate]
      · intro x _ hx; simp [hx]
      · simp
    · simp [hbr]
  rw [refDepol2, h1, h2, h0]
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  by_cases ha : a=a' <;> by_cases hb : b=b' <;> by_cases hc : c=c' <;> subst_vars <;>
    simp [basisProjection, depolState, projR12, embedR_I12, embedR1_I2, embedR2_I1,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply,
      Complex.real_smul, Prod.mk.injEq, *] <;>
    split_ifs <;> simp_all <;> push_cast <;> ring

/-- Appendix C.3, for any three rank-one density matrices in their original
bases and arbitrary positive finite local dimensions. -/
theorem reference_two {ρ : Op (R × I × J)} (hρ : IsDensityMatrix ρ)
    {P : Op R} {A : Op I} {B : Op J}
    (hp : IsDensityMatrix P) (hp1 : P.rank = 1)
    (ha : IsDensityMatrix A) (ha1 : A.rank = 1)
    (hb : IsDensityMatrix B) (hb1 : B.rank = 1)
    {q s : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    SpectrumMajorized (refDepol2 q s ρ) (P ⊗ₖ (depolState q A ⊗ₖ depolState s B)) := by
  obtain ⟨r,U,rfl⟩ := rankOne_basis hp hp1
  obtain ⟨i,V,rfl⟩ := rankOne_basis ha ha1
  obtain ⟨j,W,rfl⟩ := rankOne_basis hb hb1
  have hP₀ : (projR12 r i j).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext x
    by_cases hx : x = (r,i,j) <;> simp [Pi.star_apply, hx]
  have hl := refDepol_hermitian q s hρ.1.isHermitian
  have hr := refDepol_hermitian q s hP₀
  have H := (spectrumMajorized_iff hl hr).2
    (ref_assisted_n2_majorization r i j hq hq1 hs hs1 hρ hl hr)
  rw [basis_output] at H
  let Z := (U : Op R) ⊗ₖ ((V : Op I) ⊗ₖ (W : Op J))
  have hZ : Zᴴ * Z = 1 := by
    have hu : (U : Op R)ᴴ * (U : Op R) = 1 := Unitary.coe_star_mul_self U
    have hv : (V : Op I)ᴴ * (V : Op I) = 1 := Unitary.coe_star_mul_self V
    have hw : (W : Op J)ᴴ * (W : Op J) = 1 := Unitary.coe_star_mul_self W
    simp only [Z, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hu, hv, hw, Matrix.one_kronecker_one]
  simpa only [depol_conj, Z, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] using
    right_conjugate H Z hZ

end Depolarizing
end ThreeQubitMajorization.Appendices
