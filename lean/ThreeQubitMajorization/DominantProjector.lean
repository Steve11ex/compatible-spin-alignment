import ThreeQubitMajorization.MainTheorem

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace ThreeQubitMajorization

/-- In dimension two the eigenvalues of a density matrix sum to one. An eigenvalue
is therefore maximal exactly when it is at least one half, including a tie. -/
theorem dominantProjector_iff_eigenvector {Q P : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q) :
    IsDominantQubitProjector Q P ↔
      ∃ (v : Q1 → ℂ) (a : ℝ), (∑ i, star (v i) * v i) = 1 ∧ 1 / 2 ≤ a ∧
        Q *ᵥ v = (a : ℂ) • v ∧ P = vecMulVec v (star v) := by
  constructor
  · rintro ⟨U, q, _, hu, hU, hUs, hd, rfl⟩
    let v : Q1 → ℂ := fun i => Uᴴ i 0
    have hv : (∑ i, star (v i) * v i) = 1 := by
      simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix Q1 Q1 ℂ => M 0 0) hUs
    have he : Q * Uᴴ = Uᴴ * diagonal ![(1 - q : ℂ), (q : ℂ)] := by
      rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    refine ⟨v, 1-q, hv, by linarith, ?_, ?_⟩
    · funext i
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using
        congrArg (fun M : Matrix Q1 Q1 ℂ => M i 0) he
    · apply Matrix.ext
      intro i j
      simp [proj0, v, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply, Pi.star_apply]
  · rintro ⟨v, a, hv, ha, he, rfl⟩
    let V : Matrix Q1 Q1 ℂ := !![v 0, -star (v 1); v 1, star (v 0)]
    have hn : starRingEnd ℂ (v 0) * v 0 + starRingEnd ℂ (v 1) * v 1 = 1 := by
      simpa [Fin.sum_univ_two] using hv
    have hV : Vᴴ * V = 1 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [V, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_two] <;> first | linear_combination hn | ring
    have hVs : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
    let B := Vᴴ * Q * V
    have hcol (i : Q1) : (Q * V) i 0 = (a : ℂ) * V i 0 := by
      have h := congrFun he i
      fin_cases i <;> simpa [V, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hfirst (i : Q1) : B i 0 = (a : ℂ) * (1 : Matrix Q1 Q1 ℂ) i 0 := by
      calc B i 0 = ∑ j, Vᴴ i j * ((a : ℂ) * V j 0) := by
              simp only [B, Matrix.mul_assoc, Matrix.mul_apply (M := Vᴴ), hcol]
        _ = (a : ℂ) * (Vᴴ * V) i 0 := by
              simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        _ = _ := by rw [hV]
    have hb00 : B 0 0 = (a : ℂ) := by simpa using hfirst 0
    have hb10 : B 1 0 = 0 := by simpa using hfirst 1
    have hB := hQ.1.conjTranspose_mul_mul_same V
    have hb01 : B 0 1 = 0 := by
      have hx : star (B 1 0) = B 0 1 := hB.isHermitian.apply 0 1
      simpa [hb10] using hx.symm
    have htr : B.trace = 1 := by
      dsimp [B]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVs, Matrix.one_mul, hQ.2]
    have hb11 : B 1 1 = (1 - a : ℂ) := by
      simp [Matrix.trace, Fin.sum_univ_two, hb00] at htr
      linear_combination htr
    have hnn := hB.diag_nonneg (i := 1)
    change 0 ≤ B 1 1 at hnn
    rw [hb11] at hnn
    have hlo : 0 ≤ 1-a := by simpa using (Complex.nonneg_iff.mp hnn).1
    refine ⟨Vᴴ, 1-a, hlo, by linarith, ?_, ?_, ?_, ?_⟩
    · simpa using hVs
    · simpa using hV
    · rw [Matrix.conjTranspose_conjTranspose]
      change B = _
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hb00, hb01, hb10, hb11]
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [V, proj0, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]

/-- A literal version with the first entry of the decreasingly sorted spectrum. -/
theorem dominantProjector_iff_topEigenvector {Q P : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q) :
    IsDominantQubitProjector Q P ↔
      ∃ v : Q1 → ℂ, (∑ i, star (v i) * v i) = 1 ∧
        Q *ᵥ v = (hQ.1.isHermitian.eigenvalues₀ 0 : ℂ) • v ∧ P = vecMulVec v (star v) := by
  let h := hQ.1.isHermitian
  have hs : h.eigenvalues₀ 0 + h.eigenvalues₀ 1 = 1 := by
    have ht := re_trace_eq_sum_eigenvalues₀ h
    rw [hQ.2, Complex.one_re] at ht
    exact (Fin.sum_univ_two h.eigenvalues₀).symm.trans ht.symm
  have ho : h.eigenvalues₀ 1 ≤ h.eigenvalues₀ 0 := h.eigenvalues₀_antitone (by decide)
  rw [dominantProjector_iff_eigenvector hQ]
  constructor
  · rintro ⟨v, a, hn, ha, he, hp⟩
    have hv : v ≠ 0 := by rintro rfl; simp at hn
    have hm : (a : ℂ) ∈ spectrum ℂ Q := by
      rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (show Module.End.HasEigenvector Q.toLin' (a : ℂ) v from
          ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩)
    rw [h.spectrum_eq_image_range] at hm
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hm
    have hj' : h.eigenvalues j = a := Complex.ofReal_injective hj
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, h.eigenvalues₀ i = a :=
      ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm j, hj'⟩
    have heq : a = h.eigenvalues₀ 0 := by
      fin_cases i
      · exact hi.symm
      · change h.eigenvalues₀ 1 = a at hi
        linarith only [hs, ho, hi, ha]
    exact ⟨v, hn, heq ▸ he, hp⟩
  · rintro ⟨v, hn, he, hp⟩
    exact ⟨v, h.eigenvalues₀ 0, hn, by linarith, he, hp⟩

end ThreeQubitMajorization
