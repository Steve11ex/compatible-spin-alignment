import ThreeQubitMajorization.Basic
import ThreeQubitMajorization.SimplexKeyLemma
import ThreeQubitMajorization.OneBodyDetWitness
import ThreeQubitMajorization.HalmosAndOpIneq
import ThreeQubitMajorization.TwoBodyCore

/-!
# Main Theorems: Theorem 1.1, Corollary 1.2, Proposition 6.1(1), Theorem 6.2, and Remark 6.3

This module contains the matrix proofs. The public paper statements and the
induction on the number of sites are in `PaperStatements` and `Multipartite`.
* **Proposition 4.2(b)** (`B1_majorizes`): `B⁽¹⁾(σ₁, σ₂, σ₃) ≺ B⁽¹⁾(Q₀, Q₀, Q₀)`.
* **Theorem 1.1(1)** (`one_body_general_Q_majorizes`): general-`Q` one-body alignment for
  arbitrary (possibly incompatible) `σ₁, σ₂, σ₃`.
* **Theorem 1.1(2)** (`two_body_heterogeneous_Q_majorizes`): weighted heterogeneous-`Q`
  two-body alignment for arbitrary `w₁, w₂, w₃ ≥ 0` and `Q₁, Q₂, Q₃`.
* **Theorem 1.1(3)** (`all_order_symmetric_majorizes`): all-order symmetric alignment for
  arbitrary `μ₀, μ₁, μ₂, μ₃ ≥ 0` and arbitrary `Q`.
* **Corollary 1.2** (`replacementChannel3_majorizes`): exact output majorization for three
  uses of an arbitrary (possibly non-unital) qubit replacement channel `R_{q,Q}^{⊗ 3}`.
* **Proposition 6.1(1)** (`lin_audenaert_bipartite`, `lin_audenaert_tripartite`):
  the two- and three-site inequalities in arbitrary finite dimensions.
* **Theorem 6.2** (`ref_assisted_n2_majorization`): exact reference-assisted `n = 2`
  depolarizing channel majorization in arbitrary finite dimensions.
* **Remark 6.3** (`four_qubit_partial_bound`, `ref_assisted_three_qubit_top_kink`): exact
  four-qubit partial kink bound `≤ 8` and reference-assisted three-qubit top-kink bound `≤ 1`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix Finset

namespace ThreeQubitMajorization

/-! ### Reusable Majorization Helpers -/

section MajorizationHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma majorizes_refl {A : Matrix n n ℂ} (hA : A.IsHermitian) : Majorizes hA hA :=
  ⟨fun _ => le_refl _, rfl⟩

set_option maxHeartbeats 800000 in
lemma kyFanSum_unitary_conj {A U : Matrix n n ℂ} (hA : A.IsHermitian)
    (hUU : Uᴴ * U = 1) (hUUs : U * Uᴴ = 1) (k : ℕ) :
    kyFanSum (isHermitian_conj_unitary hA U) k = kyFanSum hA k := by
  by_cases hk : k ≤ Fintype.card n
  · apply le_antisymm
    · let P := topProj (isHermitian_conj_unitary hA U) k
      have hP0 := topProj_posSemidef (isHermitian_conj_unitary hA U) k
      have hP1 := one_sub_topProj_posSemidef (isHermitian_conj_unitary hA U) k
      have hPtr := re_trace_topProj (isHermitian_conj_unitary hA U) k hk
      let Q := Uᴴ * P * U
      have hQ0 : Q.PosSemidef := hP0.conjTranspose_mul_mul_same U
      have hQ1 : (1 - Q).PosSemidef := by
        have : 1 - Q = Uᴴ * (1 - P) * U := by
          simp [Q, Matrix.mul_sub, Matrix.sub_mul, hUU]
        rw [this]; exact hP1.conjTranspose_mul_mul_same U
      have hQtr : Complex.re Q.trace = (k : ℝ) := by
        have : Q.trace = P.trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUs, Matrix.one_mul]
        rw [this, hPtr]
      have hmul : (P * (U * A * Uᴴ)).trace = (Q * A).trace := by
        calc (P * (U * A * Uᴴ)).trace
            = (Uᴴ * (P * (U * A))).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = (Q * A).trace := by simp [Q, Matrix.mul_assoc]
      rw [← re_trace_topProj_mul (isHermitian_conj_unitary hA U) k, hmul]
      exact re_trace_mul_le_kyFanSum hA hQ0 hQ1 hk hQtr
    · let P := topProj hA k
      have hP0 := topProj_posSemidef hA k
      have hP1 := one_sub_topProj_posSemidef hA k
      have hPtr := re_trace_topProj hA k hk
      let Q := U * P * Uᴴ
      have hQ0 : Q.PosSemidef := hP0.mul_mul_conjTranspose_same U
      have hQ1 : (1 - Q).PosSemidef := by
        have : 1 - Q = U * (1 - P) * Uᴴ := by
          simp [Q, Matrix.mul_sub, Matrix.sub_mul, hUUs]
        rw [this]; exact hP1.mul_mul_conjTranspose_same U
      have hQtr : Complex.re Q.trace = (k : ℝ) := by
        have : Q.trace = P.trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
        rw [this, hPtr]
      have hmul : (P * A).trace = (Q * (U * A * Uᴴ)).trace := by
        symm
        calc (Q * (U * A * Uᴴ)).trace
            = (U * P * (Uᴴ * U) * A * Uᴴ).trace := by simp [Q, Matrix.mul_assoc]
          _ = (U * (P * A) * Uᴴ).trace := by simp [hUU, Matrix.mul_assoc]
          _ = (Uᴴ * U * (P * A)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = (P * A).trace := by rw [hUU, Matrix.one_mul]
      rw [← re_trace_topProj_mul hA k, hmul]
      exact re_trace_mul_le_kyFanSum (isHermitian_conj_unitary hA U) hQ0 hQ1 hk hQtr
  · push Not at hk
    rw [kyFanSum_full _ k hk.le, kyFanSum_full _ k hk.le]
    have : (U * A * Uᴴ).trace = A.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [this]

lemma majorizes_unitary_conj_iff {A B U : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hUU : Uᴴ * U = 1) (hUUs : U * Uᴴ = 1) :
    Majorizes (isHermitian_conj_unitary hA U) (isHermitian_conj_unitary hB U) ↔
      Majorizes hA hB := by
  have htr : ∀ M : Matrix n n ℂ, (U * M * Uᴴ).trace = M.trace := fun M => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, ?_⟩
    · have := h1 k
      rwa [kyFanSum_unitary_conj hA hUU hUUs k, kyFanSum_unitary_conj hB hUU hUUs k] at this
    · rwa [htr A, htr B] at h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, ?_⟩
    · rw [kyFanSum_unitary_conj hA hUU hUUs k, kyFanSum_unitary_conj hB hUU hUUs k]; exact h1 k
    · rw [htr A, htr B]; exact h2

/-- Any PSD matrix `A` with trace `c` is majorized by `diagonal (fun i => if i = i0 then c else 0)`. -/
lemma posSemidef_majorizes_rank1 {A : Matrix n n ℂ} (hA : A.PosSemidef) (i0 : n) :
    let c := Complex.re A.trace
    Majorizes hA.isHermitian
      (isHermitian_diagonal_real (fun i => if i = i0 then c else 0)) := by
  intro c
  have hc_nn : 0 ≤ c := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  let d : n → ℝ := fun i => if i = i0 then c else 0
  have htr : Complex.re A.trace = Complex.re (diagonal (fun i => (d i : ℂ))).trace := by
    rw [Matrix.trace_diagonal, Complex.re_sum, Finset.sum_eq_single i0]
    · simp [d, c]
    · intro i _ hne; simp [d, hne]
    · intro h; exact absurd (Finset.mem_univ i0) h
  refine ⟨fun k => ?_, htr⟩
  by_cases hk0 : k = 0
  · subst hk0; simp [kyFanSum_zero]
  · have hA_le : kyFanSum hA.isHermitian k ≤ c := by
      have htr_sum : c = ∑ i : Fin (Fintype.card n), hA.isHermitian.eigenvalues₀ i :=
        re_trace_eq_sum_eigenvalues₀ hA.isHermitian
      rw [kyFanSum, htr_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_refl _
      · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
        have heig : hA.isHermitian.eigenvalues (e i) = hA.isHermitian.eigenvalues₀ i := by
          unfold Matrix.IsHermitian.eigenvalues; rw [Equiv.symm_apply_apply]
        rw [← heig]; exact hA.eigenvalues_nonneg (e i)
    have hD_ge : c ≤ kyFanSum (isHermitian_diagonal_real d) k := by
      have hkf_mono : kyFanSum (isHermitian_diagonal_real d) 1 ≤
          kyFanSum (isHermitian_diagonal_real d) k := by
        rw [kyFanSum, kyFanSum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hD_psd : (diagonal (fun j => (d j : ℂ))).PosSemidef := by
          rw [posSemidef_diagonal_iff]; intro j; dsimp [d]; split_ifs
          · exact Complex.nonneg_iff.mpr ⟨by simpa using hc_nn, by simp⟩
          · simp
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
        have heig_nn : 0 ≤ (isHermitian_diagonal_real d).eigenvalues₀ i := by
          have heig : (isHermitian_diagonal_real d).eigenvalues (e i) =
              (isHermitian_diagonal_real d).eigenvalues₀ i := by
            unfold Matrix.IsHermitian.eigenvalues; rw [Equiv.symm_apply_apply]
          rw [← heig]; exact hD_psd.eigenvalues_nonneg (e i)
        split_ifs with h1 h2
        · exact le_refl _
        · omega
        · exact heig_nn
        · exact le_refl _
      let P : Matrix n n ℂ := diagonal (fun i => if i = i0 then (1 : ℂ) else 0)
      have hP0 : P.PosSemidef := by
        rw [posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
      have hP1 : (1 - P).PosSemidef := by
        have : 1 - P = diagonal (fun i => if i = i0 then (0 : ℂ) else 1) := by
          ext i j; by_cases hij : i = j
          · subst j; by_cases h : i = i0 <;> simp [P, h]
          · simp [P, hij]
        rw [this, posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
      have hPtr : Complex.re P.trace = 1 := by
        rw [Matrix.trace_diagonal, Complex.re_sum, Finset.sum_eq_single i0]
        · simp [P]
        · intro i _ hne; simp [P, hne]
        · intro h; exact absurd (Finset.mem_univ i0) h
      have h1_le : 1 ≤ Fintype.card n := Fintype.card_pos_iff.mpr ⟨i0⟩
      have hray := re_trace_mul_le_kyFanSum (isHermitian_diagonal_real d) hP0 hP1 h1_le hPtr
      have htrPD : Complex.re (P * diagonal (fun i => (d i : ℂ))).trace = c := by
        rw [Matrix.trace, Complex.re_sum, Finset.sum_eq_single i0]
        · simp [P, d, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']
        · intro i _ hne
          simp [P, d, hne, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [htrPD] at hray
      exact le_trans hray hkf_mono
    exact le_trans hA_le hD_ge

/-- Any `0 ≤ A ≤ 1` with `re Tr(A) = |S|` is majorized by the diagonal indicator of `S`! -/
lemma majorizes_indicator_of_le_one {A : Matrix n n ℂ}
    (hA0 : A.PosSemidef) (hA1 : (1 - A).PosSemidef)
    (S : Finset n) (htr : Complex.re A.trace = (S.card : ℝ)) :
    Majorizes hA0.isHermitian
      (isHermitian_diagonal_real (fun i => if i ∈ S then (1 : ℝ) else 0)) := by
  let d : n → ℝ := fun i => if i ∈ S then (1 : ℝ) else 0
  have htr_D : Complex.re (diagonal (fun i => (d i : ℂ))).trace = (S.card : ℝ) := by
    rw [Matrix.trace_diagonal, Complex.re_sum]
    have h1 : (∑ i : n, Complex.re (d i : ℂ)) = ∑ i : n, if i ∈ S then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => by simp [d]
    rw [h1, ← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter]
  refine majorizes_of_forall_posTrace_le hA0.isHermitian (isHermitian_diagonal_real d)
    (by rw [htr, htr_D]) fun t => ?_
  rw [posTrace_sub_scalar_eq hA0.isHermitian t, posTrace_sub_scalar_eq (isHermitian_diagonal_real d) t]
  have hA_b : ∀ i : Fin (Fintype.card n),
      0 ≤ hA0.isHermitian.eigenvalues₀ i ∧ hA0.isHermitian.eigenvalues₀ i ≤ 1 := by
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have heig : hA0.isHermitian.eigenvalues (e i) = hA0.isHermitian.eigenvalues₀ i := by
      unfold Matrix.IsHermitian.eigenvalues; rw [Equiv.symm_apply_apply]
    refine ⟨by rw [← heig]; exact hA0.eigenvalues_nonneg (e i), ?_⟩
    let v : n → ℂ := ⇑(hA0.isHermitian.eigenvectorBasis (e i))
    have hv_norm : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hA0.isHermitian.eigenvectorBasis.orthonormal.1 (e i)]
      simp
    have hnn := hA1.re_dotProduct_nonneg v
    have hmul : (1 - A) *ᵥ v = ((1 - hA0.isHermitian.eigenvalues (e i) : ℝ) : ℂ) • v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hA0.isHermitian.mulVec_eigenvectorBasis (e i)]
      ext j; simp [v, Complex.real_smul] <;> ring
    rw [hmul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one] at hnn
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hnn
    linarith
  have hD_eval : ∑ i : Fin (Fintype.card n), max ((isHermitian_diagonal_real d).eigenvalues₀ i - t) 0 =
      (S.card : ℝ) * max (1 - t) 0 + ((Fintype.card n - S.card : ℕ) : ℝ) * max (-t) 0 := by
    -- Compute directly from `posTrace (diagonal (d - t))` via exact trace of positive part!
    rw [← posTrace_sub_scalar_eq (isHermitian_diagonal_real d) t]
    let D' : Matrix n n ℂ := diagonal (fun i => ((d i - t : ℝ) : ℂ))
    have hEq : diagonal (fun i => (d i : ℂ)) - t • (1 : Matrix n n ℂ) = D' := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D', Complex.real_smul]
      · simp [D', hij]
    have hpt_eq : posTrace (isHermitian_sub_real_one (isHermitian_diagonal_real d) t) =
        posTrace (isHermitian_diagonal_real (fun i => d i - t)) := by
      congr 1
    rw [hpt_eq]
    have hsum_max : posTrace (isHermitian_diagonal_real (fun i => d i - t)) =
        ∑ i : n, max (d i - t) 0 := by
      let P : Matrix n n ℂ := diagonal (fun i => if 0 ≤ d i - t then (1 : ℂ) else 0)
      have hP0 : P.PosSemidef := by rw [posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
      have hP1 : (1 - P).PosSemidef := by
        have : 1 - P = diagonal (fun i => if 0 ≤ d i - t then (0 : ℂ) else 1) := by
          ext i j; by_cases hij : i = j
          · subst j; by_cases h : t ≤ d i <;> simp [P, sub_nonneg, h]
          · simp [P, hij]
        rw [this, posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
      have hge : ∑ i : n, max (d i - t) 0 ≤ posTrace (isHermitian_diagonal_real (fun i => d i - t)) := by
        have htrP : Complex.re (P * diagonal (fun i => ((d i - t : ℝ) : ℂ))).trace =
            ∑ i : n, max (d i - t) 0 := by
          rw [Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [P, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
            ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          split_ifs with h
          · simp [max_eq_left h]
          · push Not at h; simp [max_eq_right h.le]
        rw [← htrP]
        exact re_trace_mul_le_posTrace (isHermitian_diagonal_real (fun i => d i - t)) hP0 hP1
      have hle : posTrace (isHermitian_diagonal_real (fun i => d i - t)) ≤ ∑ i : n, max (d i - t) 0 := by
        let Z : Matrix n n ℂ := diagonal (fun i => ((max (d i - t) 0 : ℝ) : ℂ))
        have hZ0 : Z.PosSemidef := by
          rw [posSemidef_diagonal_iff]; intro i
          exact Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
        have hZge : (Z - diagonal (fun i => ((d i - t : ℝ) : ℂ))).PosSemidef := by
          have : Z - diagonal (fun i => ((d i - t : ℝ) : ℂ)) =
              diagonal (fun i => ((max (d i - t) 0 - (d i - t) : ℝ) : ℂ)) := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [Z]
            · simp [Z, hij]
          rw [this, posSemidef_diagonal_iff]; intro i
          exact Complex.nonneg_iff.mpr ⟨by simp [le_max_left], by simp⟩
        have htrZ : Complex.re Z.trace = ∑ i : n, max (d i - t) 0 := by
          rw [Matrix.trace_diagonal, Complex.re_sum]; simp [Z]
        rw [← htrZ]
        exact posTrace_le_trace_of_le (isHermitian_diagonal_real (fun i => d i - t)) hZ0 hZge
      exact le_antisymm hle hge
    rw [hsum_max, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : n => i ∈ S)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : n => i ∈ S), max (d i - t) 0 =
        (S.card : ℝ) * max (1 - t) 0 := by
      have : Finset.univ.filter (fun i : n => i ∈ S) = S := by ext i; simp
      rw [this, Finset.sum_congr (g := fun _ => max (1 - t) 0) rfl fun i hi => by simp [d, hi], Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : n => i ∉ S), max (d i - t) 0 =
        ((Fintype.card n - S.card : ℕ) : ℝ) * max (-t) 0 := by
      have hcard : (Finset.univ.filter (fun i : n => i ∉ S)).card = Fintype.card n - S.card := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : n => i ∈ S)
        have hf : (Finset.univ.filter (fun i : n => i ∈ S)).card = S.card := by
          congr 1; ext i; simp
        rw [hf, Finset.card_univ] at this; omega
      rw [Finset.sum_congr (g := fun _ => max (-t) 0) rfl fun i hi => by
            have hni : i ∉ S := (Finset.mem_filter.mp hi).2
            simp [d, hni],
          Finset.sum_const, hcard, nsmul_eq_mul]
    rw [h1, h2]
  rw [hD_eval]
  have hsum_A : ∑ i : Fin (Fintype.card n), hA0.isHermitian.eigenvalues₀ i = (S.card : ℝ) := by
    rw [← re_trace_eq_sum_eigenvalues₀, htr]
  have hconv : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      max (x - t) 0 ≤ x * max (1 - t) 0 + (1 - x) * max (-t) 0 := by
    intro x hx0 hx1
    apply max_le
    · have h1 : 1 - t ≤ max (1 - t) 0 := le_max_left _ _
      have h2 : -t ≤ max (-t) 0 := le_max_left _ _
      nlinarith
    · have h1 : 0 ≤ max (1 - t) 0 := le_max_right _ _
      have h2 : 0 ≤ max (-t) 0 := le_max_right _ _
      nlinarith
  calc ∑ i : Fin (Fintype.card n), max (hA0.isHermitian.eigenvalues₀ i - t) 0
      ≤ ∑ i : Fin (Fintype.card n),
          (hA0.isHermitian.eigenvalues₀ i * max (1 - t) 0 +
           (1 - hA0.isHermitian.eigenvalues₀ i) * max (-t) 0) :=
          Finset.sum_le_sum fun i _ => hconv _ (hA_b i).1 (hA_b i).2
    _ = (∑ i : Fin (Fintype.card n), hA0.isHermitian.eigenvalues₀ i) * max (1 - t) 0 +
        ((Fintype.card n : ℝ) - ∑ i : Fin (Fintype.card n), hA0.isHermitian.eigenvalues₀ i) * max (-t) 0 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = (S.card : ℝ) * max (1 - t) 0 + ((Fintype.card n - S.card : ℕ) : ℝ) * max (-t) 0 := by
          rw [hsum_A]
          have hle : S.card ≤ Fintype.card n := S.card_le_univ
          rw [Nat.cast_sub hle]

/-- Positive scalar scaling preserves `Majorizes` against a real diagonal matrix. -/
lemma majorizes_smul_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) (d : n → ℝ)
    (hm : Majorizes hA (isHermitian_diagonal_real d)) {c : ℝ} (hc : 0 ≤ c) :
    Majorizes (isHermitian_real_smul hA c) (isHermitian_diagonal_real (fun i => c * d i)) := by
  have hEq : c • diagonal (fun i => (d i : ℂ)) = diagonal (fun i => ((c * d i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Complex.real_smul]
    · simp [hij]
  have h := majorizes_smul hA (isHermitian_diagonal_real d) hm hc
  convert h using 2
  exact hEq.symm

/-- Canonical Hamming-weight ordering of `Q3`:
`(0,0,0), (0,0,1), (0,1,0), (1,0,0), (0,1,1), (1,0,1), (1,1,0), (1,1,1)`. -/
def hammingList : Fin 8 → Q3
  | 0 => (0, 0, 0)
  | 1 => (0, 0, 1)
  | 2 => (0, 1, 0)
  | 3 => (1, 0, 0)
  | 4 => (0, 1, 1)
  | 5 => (1, 0, 1)
  | 6 => (1, 1, 0)
  | 7 => (1, 1, 1)

def hammingInv : Q3 → Fin 8
  | (0, 0, 0) => 0
  | (0, 0, 1) => 1
  | (0, 1, 0) => 2
  | (1, 0, 0) => 3
  | (0, 1, 1) => 4
  | (1, 0, 1) => 5
  | (1, 1, 0) => 6
  | (1, 1, 1) => 7

def hammingEquiv : Fin (Fintype.card Q3) ≃ Q3 :=
  (finCongr (by decide : Fintype.card Q3 = 8)).trans
    { toFun := hammingList
      invFun := hammingInv
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨i, j, k⟩ => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl }

lemma antitone_of_hamming (d : Q3 → ℝ)
    (h01 : d (0, 0, 1) ≤ d (0, 0, 0)) (h12 : d (0, 1, 0) ≤ d (0, 0, 1))
    (h23 : d (1, 0, 0) ≤ d (0, 1, 0)) (h34 : d (0, 1, 1) ≤ d (1, 0, 0))
    (h45 : d (1, 0, 1) ≤ d (0, 1, 1)) (h56 : d (1, 1, 0) ≤ d (1, 0, 1))
    (h67 : d (1, 1, 1) ≤ d (1, 1, 0)) :
    Antitone (d ∘ hammingEquiv) := by
  intro i j hij
  have h8 : ∀ a b : Fin 8, a ≤ b → d (hammingList b) ≤ d (hammingList a) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hammingList] <;> try linarith
  exact h8 (finCongr (by decide : Fintype.card Q3 = 8) i)
           (finCongr (by decide : Fintype.card Q3 = 8) j) hij

end MajorizationHelpers

/-! ### Proposition 4.2(b) and Theorem 1.1(1): General-`Q` One-Body Alignment -/

section Theorem11Part1

/-- Diagonal entries of `B⁽¹⁾(Q₀, Q₀, Q₀)`. -/
def B1_diag0 : Q3 → ℝ
  | (0, 0, 0) => 6
  | (0, 0, 1) => 2
  | (0, 1, 0) => 2
  | (1, 0, 0) => 2
  | (0, 1, 1) => 0
  | (1, 0, 1) => 0
  | (1, 1, 0) => 0
  | (1, 1, 1) => 0

lemma B1_proj0_eq_diagonal : B1 proj0 proj0 proj0 = diagonal (fun ξ => (B1_diag0 ξ : ℂ)) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
  simp [B1, kron3, proj0, B1_diag0] <;> norm_num

lemma proj0_isDensityMatrix : IsDensityMatrix proj0 := by
  have hdiag : proj0 = diagonal (fun i : Q1 => if i = 0 then (1 : ℂ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]
  refine ⟨?_, ?_⟩
  · rw [hdiag, posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
  · rw [hdiag, Matrix.trace_diagonal, Fin.sum_univ_two]; simp

lemma kron3_posSemidef {A B C : Matrix Q1 Q1 ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (kron3 A B C).PosSemidef :=
  hA.kronecker (hB.kronecker hC)

lemma B1_posSemidef {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ}
    (h1 : σ1.PosSemidef) (h2 : σ2.PosSemidef) (h3 : σ3.PosSemidef) :
    (B1 σ1 σ2 σ3).PosSemidef := by
  have h0 := proj0_isDensityMatrix.1
  have hI : (1 : Matrix Q1 Q1 ℂ).PosSemidef := Matrix.PosSemidef.one
  exact (((((kron3_posSemidef h1 h0 hI).add (kron3_posSemidef h0 h2 hI)).add
    (kron3_posSemidef h1 hI h0)).add (kron3_posSemidef h0 hI h3)).add
    (kron3_posSemidef hI h2 h0)).add (kron3_posSemidef hI h0 h3)

lemma six_sub_B1_posSemidef {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ}
    (h1 : IsDensityMatrix σ1) (h2 : IsDensityMatrix σ2) (h3 : IsDensityMatrix σ3) :
    ((6 : ℂ) • (1 : Matrix Q3 Q3 ℂ) - B1 σ1 σ2 σ3).PosSemidef := by
  have hI : (1 : Matrix Q1 Q1 ℂ).PosSemidef := Matrix.PosSemidef.one
  have h0 : proj0.PosSemidef := proj0_isDensityMatrix.1
  have h01 : (1 - proj0).PosSemidef := density_le_one proj0_isDensityMatrix
  have hs1 : (1 - σ1).PosSemidef := density_le_one h1
  have hs2 : (1 - σ2).PosSemidef := density_le_one h2
  have hs3 : (1 - σ3).PosSemidef := density_le_one h3
  have hone_sub_kron : ∀ (A B C : Matrix Q1 Q1 ℂ),
      A.PosSemidef → B.PosSemidef → (1 - A).PosSemidef → (1 - B).PosSemidef → (1 - C).PosSemidef →
      (1 - kron3 A B C).PosSemidef := by
    intro A B C hA hB h1A h1B h1C
    have hEq : (1 : Matrix Q3 Q3 ℂ) - kron3 A B C =
        kron3 (1 - A) 1 1 + kron3 A (1 - B) 1 + kron3 A B (1 - C) := by
      ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [kron3, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.kroneckerMap_apply, Prod.mk.injEq]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
      simp [hi, hj, hk] <;> ring
    rw [hEq]
    exact ((kron3_posSemidef h1A hI hI).add (kron3_posSemidef hA h1B hI)).add
      (kron3_posSemidef hA hB h1C)
  have h10 : (1 - (1 : Matrix Q1 Q1 ℂ)).PosSemidef := by rw [sub_self]; exact Matrix.PosSemidef.zero
  have hEq6 : (6 : ℂ) • (1 : Matrix Q3 Q3 ℂ) - B1 σ1 σ2 σ3 =
      (1 - kron3 σ1 proj0 1) + (1 - kron3 proj0 σ2 1) + (1 - kron3 σ1 1 proj0) +
      (1 - kron3 proj0 1 σ3) + (1 - kron3 1 σ2 proj0) + (1 - kron3 1 proj0 σ3) := by
    dsimp [B1]; ext i j; simp; ring
  rw [hEq6]
  exact (((((hone_sub_kron _ _ _ h1.1 h0 hs1 h01 h10).add
    (hone_sub_kron _ _ _ h0 h2.1 h01 hs2 h10)).add
    (hone_sub_kron _ _ _ h1.1 hI hs1 h10 h01)).add
    (hone_sub_kron _ _ _ h0 hI h01 h10 hs3)).add
    (hone_sub_kron _ _ _ hI h2.1 h10 hs2 h01)).add
    (hone_sub_kron _ _ _ hI h0 h10 h01 hs3)

lemma B1_trace {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ}
    (ht1 : σ1.trace = 1) (ht2 : σ2.trace = 1) (ht3 : σ3.trace = 1) :
    (B1 σ1 σ2 σ3).trace = 12 := by
  have hk_tr : ∀ A B C : Matrix Q1 Q1 ℂ, (kron3 A B C).trace = A.trace * B.trace * C.trace := by
    intro A B C; simp only [kron3, Matrix.trace_kronecker, mul_assoc]
  have hI : (1 : Matrix Q1 Q1 ℂ).trace = 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have h0 : proj0.trace = 1 := proj0_isDensityMatrix.2
  simp only [B1, Matrix.trace_add, hk_tr, ht1, ht2, ht3, hI, h0]; norm_num

/-- **Proposition 4.2(b) (Majorization for `B⁽¹⁾`)**:
`B⁽¹⁾(σ₁, σ₂, σ₃) ≺ B⁽¹⁾(Q₀, Q₀, Q₀) = diag(6, 2, 2, 2, 0, 0, 0, 0)` for ALL single-qubit
density matrices `σ₁, σ₂, σ₃`. -/
theorem B1_majorizes {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ}
    (h1 : IsDensityMatrix σ1) (h2 : IsDensityMatrix σ2) (h3 : IsDensityMatrix σ3) :
    Majorizes (B1_posSemidef h1.1 h2.1 h3.1).isHermitian (isHermitian_diagonal_real B1_diag0) := by
  have hA0 := B1_posSemidef h1.1 h2.1 h3.1
  have hB0 : (diagonal (fun ξ => (B1_diag0 ξ : ℂ))).PosSemidef := by
    rw [← B1_proj0_eq_diagonal]
    exact B1_posSemidef proj0_isDensityMatrix.1 proj0_isDensityMatrix.1 proj0_isDensityMatrix.1
  have hAM := six_sub_B1_posSemidef h1 h2 h3
  have htr : Complex.re (B1 σ1 σ2 σ3).trace = Complex.re (diagonal (fun ξ => (B1_diag0 ξ : ℂ))).trace := by
    rw [← B1_proj0_eq_diagonal, B1_trace h1.2 h2.2 h3.2,
      B1_trace proj0_isDensityMatrix.2 proj0_isDensityMatrix.2 proj0_isDensityMatrix.2]
  have hanti : Antitone (B1_diag0 ∘ hammingEquiv) :=
    antitone_of_hamming B1_diag0 (by norm_num [B1_diag0]) (by norm_num [B1_diag0])
      (by norm_num [B1_diag0]) (by norm_num [B1_diag0]) (by norm_num [B1_diag0])
      (by norm_num [B1_diag0]) (by norm_num [B1_diag0])
  have hBeig : ∀ i : Fin (Fintype.card Q3),
      hB0.isHermitian.eigenvalues₀ i = B1_diag0 (hammingEquiv i) := by
    intro i
    have h1 := kyFanSum_diagonal_antitone B1_diag0 hammingEquiv hanti (i.val + 1)
    have h2 := kyFanSum_diagonal_antitone B1_diag0 hammingEquiv hanti i.val
    have hdiff_B : kyFanSum (isHermitian_diagonal_real B1_diag0) (i.val + 1) -
        kyFanSum (isHermitian_diagonal_real B1_diag0) i.val =
        (isHermitian_diagonal_real B1_diag0).eigenvalues₀ i := by
      rw [kyFanSum, kyFanSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        have hlt : j.val ≠ i.val := fun hc => hne (Fin.ext hc)
        by_cases h : j.val < i.val
        · simp [h, show j.val < i.val + 1 by omega]
        · simp [h, show ¬ (j.val < i.val + 1) by omega]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hdiff_D : (∑ j : Fin (Fintype.card Q3), if j.val < i.val + 1 then B1_diag0 (hammingEquiv j) else 0) -
        (∑ j : Fin (Fintype.card Q3), if j.val < i.val then B1_diag0 (hammingEquiv j) else 0) =
        B1_diag0 (hammingEquiv i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        have hlt : j.val ≠ i.val := fun hc => hne (Fin.ext hc)
        by_cases h : j.val < i.val
        · simp [h, show j.val < i.val + 1 by omega]
        · simp [h, show ¬ (j.val < i.val + 1) by omega]
      · intro h; exact absurd (Finset.mem_univ i) h
    linarith
  have hBspec : ∀ i : Fin (Fintype.card Q3),
      hB0.isHermitian.eigenvalues₀ i = 0 ∨
      hB0.isHermitian.eigenvalues₀ i = 2 ∨
      hB0.isHermitian.eigenvalues₀ i = 6 := by
    intro i; rw [hBeig i]
    rcases hammingEquiv i with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [B1_diag0]
  have hBpos : posTrace (isHermitian_sub_real_one hB0.isHermitian 2) = 4 := by
    rw [posTrace_sub_scalar_eq hB0.isHermitian 2]
    simp_rw [hBeig]
    have h1 := Fintype.sum_equiv hammingEquiv (fun i => max (B1_diag0 (hammingEquiv i) - 2) 0)
      (fun ξ => max (B1_diag0 ξ - 2) 0) fun _ => rfl
    rw [h1]; simp [Fintype.sum_prod_type, Fin.sum_univ_two, B1_diag0]; norm_num
  have hkink : posTrace (isHermitian_sub_real_one hA0.isHermitian 2) ≤
      posTrace (isHermitian_sub_real_one hB0.isHermitian 2) := by
    rw [hBpos]
    exact B1_posTrace_le_four h1 h2 h3 _
  exact majorizes_of_single_kink hA0 hB0 (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 6)
    hAM htr hBspec hkink

/-- Diagonal entries of `A⁽¹⁾(Q₀, Q₀, Q₀)`. -/
def A1_diag0 : Q3 → ℝ
  | (0, 0, 0) => 3
  | (0, 0, 1) => 2
  | (0, 1, 0) => 2
  | (1, 0, 0) => 2
  | (0, 1, 1) => 1
  | (1, 0, 1) => 1
  | (1, 1, 0) => 1
  | (1, 1, 1) => 0

set_option maxHeartbeats 3000000 in
lemma A1_majorizes {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ}
    (h1 : IsDensityMatrix σ1) (h2 : IsDensityMatrix σ2) (h3 : IsDensityMatrix σ3) :
    let A1 := kron3 σ1 1 1 + kron3 1 σ2 1 + kron3 1 1 σ3
    ∀ hA : A1.IsHermitian, Majorizes hA (isHermitian_diagonal_real A1_diag0) := by
  intro A1 hA
  obtain ⟨U1, q1, hq1, hq1h, hU1, hU1s, hd1⟩ := qubit_diag_unitary h1
  obtain ⟨U2, q2, hq2, hq2h, hU2, hU2s, hd2⟩ := qubit_diag_unitary h2
  obtain ⟨U3, q3, hq3, hq3h, hU3, hU3s, hd3⟩ := qubit_diag_unitary h3
  let U := kron3 U1 U2 U3
  have hUU : Uᴴ * U = 1 := by dsimp only [U]; rw [kron3_conjTranspose, kron3_mul, hU1, hU2, hU3, kron3_one]
  have hUUs : U * Uᴴ = 1 := by dsimp only [U]; rw [kron3_conjTranspose, kron3_mul, hU1s, hU2s, hU3s, kron3_one]
  let dA : Q3 → ℝ := fun (i, j, k) =>
    (if i = 0 then 1 - q1 else q1) + (if j = 0 then 1 - q2 else q2) + (if k = 0 then 1 - q3 else q3)
  have hconj : U * A1 * Uᴴ = diagonal (fun ξ => (dA ξ : ℂ)) := by
    have h1u : U * kron3 σ1 1 1 * Uᴴ = kron3 (diagonal ![(1 - q1 : ℂ), (q1 : ℂ)]) 1 1 := by
      dsimp only [U]
      rw [kron3_conjTranspose, kron3_mul, kron3_mul, Matrix.mul_one, Matrix.mul_one, hd1, hU2s, hU3s]
    have h2u : U * kron3 1 σ2 1 * Uᴴ = kron3 1 (diagonal ![(1 - q2 : ℂ), (q2 : ℂ)]) 1 := by
      dsimp only [U]
      rw [kron3_conjTranspose, kron3_mul, kron3_mul, Matrix.mul_one, Matrix.mul_one, hd2, hU1s, hU3s]
    have h3u : U * kron3 1 1 σ3 * Uᴴ = kron3 1 1 (diagonal ![(1 - q3 : ℂ), (q3 : ℂ)]) := by
      dsimp only [U]
      rw [kron3_conjTranspose, kron3_mul, kron3_mul, Matrix.mul_one, Matrix.mul_one, hd3, hU1s, hU2s]
    rw [show U * A1 * Uᴴ = U * kron3 σ1 1 1 * Uᴴ + U * kron3 1 σ2 1 * Uᴴ + U * kron3 1 1 σ3 * Uᴴ by
      dsimp [A1]; simp [Matrix.mul_add, Matrix.add_mul], h1u, h2u, h3u]
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
    simp [kron3, dA, Matrix.kroneckerMap_apply] <;> ring
  have hdiag_maj : Majorizes (isHermitian_diagonal_real dA) (isHermitian_diagonal_real A1_diag0) := by
    let wt : Q3 → ℝ := fun (a, b, c) =>
      (if a = 0 then 1 - q1 else q1) * (if b = 0 then 1 - q2 else q2) * (if c = 0 then 1 - q3 else q3)
    have hwt_nn : ∀ b, 0 ≤ wt b := fun ⟨a, b, c⟩ => by
      have nn (q : ℝ) (i : Q1) (hl : 0 ≤ q) (hu : q ≤ 1 / 2) :
          0 ≤ (if i = 0 then 1 - q else q) := by split_ifs <;> linarith
      exact mul_nonneg (mul_nonneg (nn q1 a hq1 hq1h) (nn q2 b hq2 hq2h)) (nn q3 c hq3 hq3h)
    have hwt_sum : ∑ b : Q3, wt b = 1 := by
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, wt] <;> ring
    let flipEquiv : Q3 → (Q3 ≃ Q3) := fun (a, b, c) =>
      { toFun := fun (i, j, k) => (if a = 0 then i else 1 - i, if b = 0 then j else 1 - j, if c = 0 then k else 1 - k)
        invFun := fun (i, j, k) => (if a = 0 then i else 1 - i, if b = 0 then j else 1 - j, if c = 0 then k else 1 - k)
        left_inv := fun ⟨i, j, k⟩ => by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
        right_inv := fun ⟨i, j, k⟩ => by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl }
    let Mflip : Q3 → Matrix Q3 Q3 ℂ := fun b =>
      permMat (flipEquiv b) * diagonal (fun ξ => (A1_diag0 ξ : ℂ)) * (permMat (flipEquiv b))ᴴ
    have hMflip_H : ∀ b, (Mflip b).IsHermitian := fun b =>
      isHermitian_conj_unitary (isHermitian_diagonal_real A1_diag0) (permMat (flipEquiv b))
    have hconv : diagonal (fun ξ => (dA ξ : ℂ)) = ∑ b : Q3, wt b • Mflip b := by
      ext x y
      simp only [Mflip, Matrix.sum_apply, Matrix.smul_apply, permMat_conj_apply, Complex.real_smul]
      by_cases h : x = y
      · subst y; rcases x with ⟨i,j,k⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, dA, wt, flipEquiv, A1_diag0] <;> ring
      · simp [Matrix.diagonal_apply, h]
    have htr : Complex.re (diagonal (fun ξ => (dA ξ : ℂ))).trace =
        Complex.re (diagonal (fun ξ => (A1_diag0 ξ : ℂ))).trace := by
      rw [Matrix.trace_diagonal, Matrix.trace_diagonal, Complex.re_sum, Complex.re_sum]
      simp [Complex.ofReal_re, Fintype.sum_prod_type, Fin.sum_univ_two, dA, A1_diag0]; ring
    refine ⟨fun k => ?_, htr⟩
    by_cases hk : k ≤ Fintype.card Q3
    · let hD := isHermitian_diagonal_real dA
      let P := topProj hD k
      have hP0 := topProj_posSemidef hD k
      have hP1 := one_sub_topProj_posSemidef hD k
      have hPtr := re_trace_topProj hD k hk
      have hlin (T : Matrix Q3 Q3 ℂ) :
          (T * diagonal (fun x => (dA x : ℂ))).trace.re = ∑ b, wt b * (T * Mflip b).trace.re := by
        rw [hconv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [← re_trace_topProj_mul hD k, hlin]
      calc ∑ b, wt b * (P * Mflip b).trace.re
          ≤ ∑ b, wt b * kyFanSum (isHermitian_diagonal_real A1_diag0) k := by
            refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hwt_nn b)
            obtain ⟨hPP,hPPs⟩ := permMat_unitary (flipEquiv b)
            have hb := re_trace_mul_le_kyFanSum (hMflip_H b) hP0 hP1 hk hPtr
            exact hb.trans_eq (kyFanSum_unitary_conj _ hPP hPPs k)
        _ = _ := by rw [← Finset.sum_mul, hwt_sum, one_mul]
    · rw [kyFanSum_full _ k (by omega), kyFanSum_full _ k (by omega), htr]
  refine ⟨fun k => ?_, ?_⟩
  · rw [← kyFanSum_unitary_conj hA hUU hUUs k]
    rw [kyFanSum_congr (isHermitian_conj_unitary hA U) (isHermitian_diagonal_real dA) hconj k]
    exact hdiag_maj.1 k
  · have htrU : (U * A1 * Uᴴ).trace = A1.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [← htrU, hconj]; exact hdiag_maj.2

/-- Independent one-body alignment operator `σ₁ ⊗ Q ⊗ Q + Q ⊗ σ₂ ⊗ Q + Q ⊗ Q ⊗ σ₃`. -/
def T1_indep (σ1 σ2 σ3 Q : Matrix Q1 Q1 ℂ) : Matrix Q3 Q3 ℂ :=
  kron3 σ1 Q Q + kron3 Q σ2 Q + kron3 Q Q σ3

/-- Diagonal entries of `T1_indep proj0 proj0 proj0 (diag(a, 1-a))`. -/
def T1_diag (a : ℝ) : Q3 → ℝ := fun ξ =>
  (1 - a) ^ 2 * A1_diag0 ξ + ((1 - a) * (2 * a - 1)) * B1_diag0 ξ +
    (2 * a - 1) ^ 2 * (if ξ = (0, 0, 0) then (3 : ℝ) else 0)

lemma T1_diag_antitone {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    Antitone (T1_diag a ∘ hammingEquiv) := by
  have h1 : 0 ≤ (1 - a) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 - a) * (2 * a - 1) := by nlinarith
  have h3 : 0 ≤ (2 * a - 1) ^ 2 := sq_nonneg _
  exact antitone_of_hamming (T1_diag a)
    (by dsimp [T1_diag, A1_diag0, B1_diag0]; nlinarith)
    (by dsimp [T1_diag, A1_diag0, B1_diag0]; nlinarith)
    (by dsimp [T1_diag, A1_diag0, B1_diag0]; nlinarith)
    (by dsimp [T1_diag, A1_diag0, B1_diag0]; nlinarith)
    (by dsimp [T1_diag, A1_diag0, B1_diag0]; nlinarith)
    (by dsimp [T1_diag, A1_diag0, B1_diag0]; nlinarith)
    (by dsimp [T1_diag, A1_diag0, B1_diag0]; nlinarith)

/-- **Theorem 1.1(1) (Diagonal `Q` form)**: for `Q = diag(a, 1 - a)` with `a ∈ [1/2, 1]` and
arbitrary (possibly incompatible) single-qubit density matrices `σ₁, σ₂, σ₃`,
`σ₁ ⊗ Q ⊗ Q + Q ⊗ σ₂ ⊗ Q + Q ⊗ Q ⊗ σ₃ ≺ Q₀ ⊗ Q ⊗ Q + Q ⊗ Q₀ ⊗ Q + Q ⊗ Q ⊗ Q₀`. -/
theorem one_body_general_Q_majorizes_diag {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1)
    {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ}
    (h1 : IsDensityMatrix σ1) (h2 : IsDensityMatrix σ2) (h3 : IsDensityMatrix σ3) :
    let Q : Matrix Q1 Q1 ℂ := diagonal ![(a : ℂ), (1 - a : ℂ)]
    ∀ hL : (T1_indep σ1 σ2 σ3 Q).IsHermitian,
      Majorizes hL (isHermitian_diagonal_real (T1_diag a)) := by
  intro Q hL
  have hc1 : 0 ≤ (1 - a) ^ 2 := sq_nonneg _
  have hc2 : 0 ≤ (1 - a) * (2 * a - 1) := by nlinarith
  have hc3 : 0 ≤ (2 * a - 1) ^ 2 := sq_nonneg _
  let A1 := kron3 σ1 1 1 + kron3 1 σ2 1 + kron3 1 1 σ3
  let C1 := kron3 σ1 proj0 proj0 + kron3 proj0 σ2 proj0 + kron3 proj0 proj0 σ3
  have hQ_eq : Q = (1 - a) • (1 : Matrix Q1 Q1 ℂ) + (2 * a - 1) • proj0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, proj0, Complex.real_smul] <;> push_cast <;> ring
  have hT1_decomp : T1_indep σ1 σ2 σ3 Q =
      ((1 - a) ^ 2) • A1 + ((1 - a) * (2 * a - 1)) • B1 σ1 σ2 σ3 + ((2 * a - 1) ^ 2) • C1 := by
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    simp only [T1_indep, A1, B1, C1, hQ_eq, kron3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Complex.real_smul]
    push_cast; ring
  have hA1_H : A1.IsHermitian := by
    have hI : (1 : Matrix Q1 Q1 ℂ).IsHermitian := Matrix.isHermitian_one
    have hk : ∀ X Y Z : Matrix Q1 Q1 ℂ, X.IsHermitian → Y.IsHermitian → Z.IsHermitian →
        (kron3 X Y Z).IsHermitian := fun X Y Z hX hY hZ => by
      rw [Matrix.IsHermitian, kron3_conjTranspose, hX, hY, hZ]
    exact ((hk _ _ _ h1.1.isHermitian hI hI).add (hk _ _ _ hI h2.1.isHermitian hI)).add
      (hk _ _ _ hI hI h3.1.isHermitian)
  have hC1_psd : C1.PosSemidef :=
    ((kron3_posSemidef h1.1 proj0_isDensityMatrix.1 proj0_isDensityMatrix.1).add
      (kron3_posSemidef proj0_isDensityMatrix.1 h2.1 proj0_isDensityMatrix.1)).add
      (kron3_posSemidef proj0_isDensityMatrix.1 proj0_isDensityMatrix.1 h3.1)
  have hC1_tr : Complex.re C1.trace = 3 := by
    have hk_tr : ∀ X Y Z : Matrix Q1 Q1 ℂ, (kron3 X Y Z).trace = X.trace * Y.trace * Z.trace := by
      intro X Y Z; simp only [kron3, Matrix.trace_kronecker, mul_assoc]
    have h0 : proj0.trace = 1 := proj0_isDensityMatrix.2
    have htr : C1.trace = 3 := by
      simp only [C1, Matrix.trace_add, hk_tr, h1.2, h2.2, h3.2, h0]; norm_num
    rw [htr]; norm_num
  have hmA : Majorizes (isHermitian_real_smul hA1_H ((1 - a) ^ 2))
      (isHermitian_diagonal_real (fun ξ => (1 - a) ^ 2 * A1_diag0 ξ)) :=
    majorizes_smul_diagonal hA1_H A1_diag0 (A1_majorizes h1 h2 h3 hA1_H) hc1
  have hmB : Majorizes (isHermitian_real_smul (B1_posSemidef h1.1 h2.1 h3.1).isHermitian ((1 - a) * (2 * a - 1)))
      (isHermitian_diagonal_real (fun ξ => ((1 - a) * (2 * a - 1)) * B1_diag0 ξ)) :=
    majorizes_smul_diagonal _ B1_diag0 (B1_majorizes h1 h2 h3) hc2
  have hmC : Majorizes (isHermitian_real_smul hC1_psd.isHermitian ((2 * a - 1) ^ 2))
      (isHermitian_diagonal_real (fun ξ => (2 * a - 1) ^ 2 * (if ξ = (0, 0, 0) then (3 : ℝ) else 0))) := by
    have hC0 := posSemidef_majorizes_rank1 hC1_psd (0, 0, 0)
    rw [hC1_tr] at hC0
    exact majorizes_smul_diagonal hC1_psd.isHermitian _ hC0 hc3
  have hantiA : Antitone ((fun ξ => (1 - a) ^ 2 * A1_diag0 ξ) ∘ hammingEquiv) :=
    antitone_of_hamming _ (by dsimp [A1_diag0]; nlinarith) (by dsimp [A1_diag0]; nlinarith)
      (by dsimp [A1_diag0]; nlinarith) (by dsimp [A1_diag0]; nlinarith) (by dsimp [A1_diag0]; nlinarith)
      (by dsimp [A1_diag0]; nlinarith) (by dsimp [A1_diag0]; nlinarith)
  have hantiB : Antitone ((fun ξ => ((1 - a) * (2 * a - 1)) * B1_diag0 ξ) ∘ hammingEquiv) :=
    antitone_of_hamming _ (by dsimp [B1_diag0]; nlinarith) (by dsimp [B1_diag0]; nlinarith)
      (by dsimp [B1_diag0]; nlinarith) (by dsimp [B1_diag0]; nlinarith) (by dsimp [B1_diag0]; nlinarith)
      (by dsimp [B1_diag0]; nlinarith) (by dsimp [B1_diag0]; nlinarith)
  have hantiC : Antitone ((fun ξ => (2 * a - 1) ^ 2 * (if ξ = (0, 0, 0) then (3 : ℝ) else 0)) ∘ hammingEquiv) :=
    antitone_of_hamming _ (by simp; nlinarith) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hmAB := majorizes_add_diagonal_comonotonic _ _ _ _ hammingEquiv hantiA hantiB hmA hmB
  have hantiAB : Antitone (((fun ξ => (1 - a) ^ 2 * A1_diag0 ξ) +
      (fun ξ => ((1 - a) * (2 * a - 1)) * B1_diag0 ξ)) ∘ hammingEquiv) :=
    fun i j hij => add_le_add (hantiA hij) (hantiB hij)
  have hmABC := majorizes_add_diagonal_comonotonic _ _ _ _ hammingEquiv hantiAB hantiC hmAB hmC
  have hd_eq : ((fun ξ => (1 - a) ^ 2 * A1_diag0 ξ) +
      (fun ξ => ((1 - a) * (2 * a - 1)) * B1_diag0 ξ)) +
      (fun ξ => (2 * a - 1) ^ 2 * (if ξ = (0, 0, 0) then (3 : ℝ) else 0)) = T1_diag a := by
    funext ξ; simp [T1_diag]
  convert hmABC using 2 <;> rw [hd_eq]

/-- Helper: `T1_indep proj0 proj0 proj0 (diag(a, 1-a)) = diagonal (T1_diag a)`. -/
lemma T1_indep_proj0_eq_diagonal (a : ℝ) :
    T1_indep proj0 proj0 proj0 (diagonal ![(a : ℂ), (1 - a : ℂ)]) =
      diagonal (fun ξ => (T1_diag a ξ : ℂ)) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
  simp [T1_indep, kron3, proj0, T1_diag, A1_diag0, B1_diag0] <;> ring

/-- In an ordered eigenbasis of `Q`, `P` is the projector onto the first basis vector.
The choice of basis includes every pure projector when the eigenvalues coincide. -/
def IsDominantQubitProjector (Q P : Matrix Q1 Q1 ℂ) : Prop :=
  ∃ (U : Matrix Q1 Q1 ℂ) (q : ℝ), 0 ≤ q ∧ q ≤ 1 / 2 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    U * Q * Uᴴ = diagonal ![(1 - q : ℂ), (q : ℂ)] ∧ P = Uᴴ * proj0 * U

lemma exists_dominantQubitProjector {Q : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q) :
    ∃ P, IsDominantQubitProjector Q P := by
  obtain ⟨U, q, hl, hu, hx, hy, hd⟩ := qubit_diag_unitary hQ
  exact ⟨_, U, q, hl, hu, hx, hy, hd, rfl⟩

lemma IsDominantQubitProjector.pure {Q P : Matrix Q1 Q1 ℂ} (h : IsDominantQubitProjector Q P) :
    IsDensityMatrix P ∧ P * P = P := by
  obtain ⟨U, q, _, _, _, hUUs, _, rfl⟩ := h
  let P_Q : Matrix Q1 Q1 ℂ := Uᴴ * proj0 * U
  have hPQ_dm : IsDensityMatrix P_Q := by
    refine ⟨proj0_isDensityMatrix.1.conjTranspose_mul_mul_same U, ?_⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUs, Matrix.one_mul, proj0_isDensityMatrix.2]
  have hPQ_idem : P_Q * P_Q = P_Q := by
    have hp02 : proj0 * proj0 = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.mul_apply, Fin.sum_univ_two]
    calc (Uᴴ * proj0 * U) * (Uᴴ * proj0 * U)
        = Uᴴ * proj0 * (U * Uᴴ) * proj0 * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (proj0 * proj0) * U := by simp [hUUs, Matrix.mul_assoc]
      _ = Uᴴ * proj0 * U := by rw [hp02]
  exact ⟨hPQ_dm, hPQ_idem⟩

theorem one_body_for_dominant {Q P_Q : Matrix Q1 Q1 ℂ} (hP : IsDominantQubitProjector Q P_Q) :
      ∀ {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ},
        IsDensityMatrix σ1 → IsDensityMatrix σ2 → IsDensityMatrix σ3 →
        ∀ (hL : (T1_indep σ1 σ2 σ3 Q).IsHermitian) (hR : (T1_indep P_Q P_Q P_Q Q).IsHermitian),
          Majorizes hL hR := by
  obtain ⟨U, q, hq0, hqh, hUU, hUUs, hUQ, rfl⟩ := hP
  let P_Q := Uᴴ * proj0 * U
  intro σ1 σ2 σ3 h1 h2 h3 hL hR
  let W := kron3 U U U
  have hWW : Wᴴ * W = 1 := by dsimp only [W]; rw [kron3_conjTranspose, kron3_mul, hUU, kron3_one]
  have hWWs : W * Wᴴ = 1 := by dsimp only [W]; rw [kron3_conjTranspose, kron3_mul, hUUs, kron3_one]
  have hdm_conj : ∀ {σ : Matrix Q1 Q1 ℂ}, IsDensityMatrix σ → IsDensityMatrix (U * σ * Uᴴ) := by
    intro σ hσ
    refine ⟨hσ.1.mul_mul_conjTranspose_same U, ?_⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hσ.2]
  have hUPQ : U * P_Q * Uᴴ = proj0 := by
    calc U * (Uᴴ * proj0 * U) * Uᴴ
        = (U * Uᴴ) * proj0 * (U * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = proj0 := by simp [hUUs]
  have hQ_d : U * Q * Uᴴ = diagonal ![(1 - q : ℂ), (q : ℂ)] := hUQ
  have hQ_d' : diagonal ![((1 - q : ℝ) : ℂ), (1 - ((1 - q : ℝ) : ℂ))] = diagonal ![(1 - q : ℂ), (q : ℂ)] := by
    congr 1; ext i; fin_cases i <;> simp
  have hWL : W * T1_indep σ1 σ2 σ3 Q * Wᴴ =
      T1_indep (U * σ1 * Uᴴ) (U * σ2 * Uᴴ) (U * σ3 * Uᴴ) (diagonal ![((1 - q : ℝ) : ℂ), (1 - ((1 - q : ℝ) : ℂ))]) := by
    dsimp only [W, T1_indep]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, kron3_conjTranspose,
      kron3_mul, kron3_mul, kron3_mul, kron3_mul, kron3_mul, kron3_mul, hQ_d, hQ_d']
  have hWR : W * T1_indep P_Q P_Q P_Q Q * Wᴴ = diagonal (fun ξ => (T1_diag (1 - q) ξ : ℂ)) := by
    dsimp only [W, T1_indep]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, kron3_conjTranspose,
      kron3_mul, kron3_mul, kron3_mul, kron3_mul, kron3_mul, kron3_mul, hUPQ, hQ_d, ← hQ_d',
      ← T1_indep_proj0_eq_diagonal (1 - q)]
    rfl
  rw [← majorizes_unitary_conj_iff hL hR hWW hWWs]
  have hmain := one_body_general_Q_majorizes_diag (a := 1 - q) (by linarith) (by linarith)
    (hdm_conj h1) (hdm_conj h2) (hdm_conj h3)
    (by rw [← hWL]; exact isHermitian_conj_unitary hL W)
  convert hmain using 2

theorem one_body_general_Q_majorizes {Q : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q) :
    ∃ (P_Q : Matrix Q1 Q1 ℂ), IsDensityMatrix P_Q ∧ P_Q * P_Q = P_Q ∧
      ∀ {σ1 σ2 σ3 : Matrix Q1 Q1 ℂ},
        IsDensityMatrix σ1 → IsDensityMatrix σ2 → IsDensityMatrix σ3 →
        ∀ (hL : (T1_indep σ1 σ2 σ3 Q).IsHermitian) (hR : (T1_indep P_Q P_Q P_Q Q).IsHermitian),
          Majorizes hL hR := by
  obtain ⟨P, hP⟩ := exists_dominantQubitProjector hQ
  exact ⟨P, hP.pure.1, hP.pure.2, @one_body_for_dominant Q P hP⟩

end Theorem11Part1

/-! ### Theorem 1.1(2): Weighted Heterogeneous-`Q` Two-Body Alignment -/

section Theorem11Part2

/-- Weighted heterogeneous two-body operator `w₁ (Q₁ ⊗ ρ₂₃) + w₂ (ρ₁₃ ⊗ Q₂) + w₃ (ρ₁₂ ⊗ Q₃)`. -/
def W2 (w1 w2 w3 : ℝ) (Q1_m Q2_m Q3_m ρ : Matrix Q3 Q3 ℂ → Matrix Q3 Q3 ℂ) := Unit

noncomputable def W2Op (w1 w2 w3 : ℝ) (Q1_m Q2_m Q3_m : Matrix Q1 Q1 ℂ) (ρ : Matrix Q3 Q3 ℂ) : Matrix Q3 Q3 ℂ :=
  w1 • embed1 Q1_m (tr1 ρ) + w2 • embed2 (tr2 ρ) Q2_m + w3 • embed3 (tr3 ρ) Q3_m

/-- Diagonal entries of `embed3 (tr3 proj000) 1`. -/
def E3_diag0 : Q3 → ℝ
  | (0, 0, 0) => 1
  | (0, 0, 1) => 1
  | _ => 0

/-- Diagonal entries of `embed3 (tr3 proj000) 1 + embed2 (tr2 proj000) 1`. -/
def E23_diag0 : Q3 → ℝ
  | (0, 0, 0) => 2
  | (0, 0, 1) => 1
  | (0, 1, 0) => 1
  | _ => 0

lemma embed3_tr3_majorizes {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    Majorizes (embed3_posSemidef (tr3_posSemidef hρ.1) Matrix.PosSemidef.one).isHermitian
      (isHermitian_diagonal_real E3_diag0) := by
  have htr3 : (tr3 ρ).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, tr3, Fintype.sum_prod_type] using
      (by rw [← hρ.2]; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two])
  have h0 : (embed3 (tr3 ρ) 1).PosSemidef := embed3_posSemidef (tr3_posSemidef hρ.1) Matrix.PosSemidef.one
  have h1 : (1 - embed3 (tr3 ρ) 1).PosSemidef := by
    have hEq : (1 : Matrix Q3 Q3 ℂ) - embed3 (tr3 ρ) 1 = embed3 (1 - tr3 ρ) 1 := by
      ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [embed3, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;> simp [hi, hj, hk]
    rw [hEq]
    exact embed3_posSemidef (density_le_one ⟨tr3_posSemidef hρ.1, htr3⟩) Matrix.PosSemidef.one
  have htr : Complex.re (embed3 (tr3 ρ) 1).trace = (({(0, 0, 0), (0, 0, 1)} : Finset Q3).card : ℝ) := by
    have ht : (embed3 (tr3 ρ) 1).trace = 2 := by
      have htr' : ∑ i : Q1, ∑ j : Q1, ∑ k : Q1, ρ (i, j, k) (i, j, k) = 1 := by
        simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using hρ.2
      simp only [Matrix.trace, Matrix.diag_apply, embed3, tr3, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] at htr' ⊢
      simp only [↓reduceIte, mul_one]; linear_combination 2 * htr'
    rw [ht]; norm_num
  have hmaj := majorizes_indicator_of_le_one h0 h1 {(0, 0, 0), (0, 0, 1)} htr
  convert hmaj using 2
  funext ⟨i, j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [E3_diag0]

/-- Exact Halmos majorization for `embed2 (tr2 ρ) 1 + embed3 (tr3 ρ) 1 ≺ diag(2, 1, 1, 0, 0, 0, 0, 0)`. -/
lemma embed23_halmos_majorizes {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    let A := embed2 (tr2 ρ) 1 + embed3 (tr3 ρ) 1
    Majorizes ((embed2_posSemidef (tr2_posSemidef hρ.1) Matrix.PosSemidef.one).add
      (embed3_posSemidef (tr3_posSemidef hρ.1) Matrix.PosSemidef.one)).isHermitian
      (isHermitian_diagonal_real E23_diag0) := by
  intro A
  have htr2 : (tr2 ρ).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, tr2, Fintype.sum_prod_type] using
      (by rw [← hρ.2]; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; ring)
  have htr3 : (tr3 ρ).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, tr3, Fintype.sum_prod_type] using
      (by rw [← hρ.2]; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two])
  have hA0 : A.PosSemidef :=
    (embed2_posSemidef (tr2_posSemidef hρ.1) Matrix.PosSemidef.one).add
      (embed3_posSemidef (tr3_posSemidef hρ.1) Matrix.PosSemidef.one)
  have hB0 : (diagonal (fun ξ => (E23_diag0 ξ : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]; rintro ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [E23_diag0]
  have hAM : ((2 : ℂ) • (1 : Matrix Q3 Q3 ℂ) - A).PosSemidef := by
    have hEq : (2 : ℂ) • (1 : Matrix Q3 Q3 ℂ) - A =
        embed2 (1 - tr2 ρ) 1 + embed3 (1 - tr3 ρ) 1 := by
      ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [A, embed2, embed3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
      simp [hi, hj, hk] <;> ring
    rw [hEq]
    exact (embed2_posSemidef (density_le_one ⟨tr2_posSemidef hρ.1, htr2⟩) Matrix.PosSemidef.one).add
      (embed3_posSemidef (density_le_one ⟨tr3_posSemidef hρ.1, htr3⟩) Matrix.PosSemidef.one)
  have htr : Complex.re A.trace = Complex.re (diagonal (fun ξ => (E23_diag0 ξ : ℂ))).trace := by
    have hA_tr : A.trace = 4 := by
      have htr' : ∑ i : Q1, ∑ j : Q1, ∑ k : Q1, ρ (i, j, k) (i, j, k) = 1 := by
        simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using hρ.2
      simp only [A, Matrix.trace, Matrix.diag_apply, embed2, embed3, tr2, tr3, Matrix.add_apply,
        Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at htr' ⊢
      simp only [↓reduceIte, mul_one]; linear_combination 4 * htr'
    have hD_tr : (diagonal (fun ξ => (E23_diag0 ξ : ℂ))).trace = 4 := by
      rw [Matrix.trace_diagonal]
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, E23_diag0]; norm_num
    rw [hA_tr, hD_tr]
  have hanti : Antitone (E23_diag0 ∘ hammingEquiv) :=
    antitone_of_hamming E23_diag0 (by norm_num [E23_diag0]) (by norm_num [E23_diag0])
      (by norm_num [E23_diag0]) (by norm_num [E23_diag0]) (by norm_num [E23_diag0])
      (by norm_num [E23_diag0]) (by norm_num [E23_diag0])
  have hBeig : ∀ i : Fin (Fintype.card Q3),
      hB0.isHermitian.eigenvalues₀ i = E23_diag0 (hammingEquiv i) := by
    intro i
    have h1 := kyFanSum_diagonal_antitone E23_diag0 hammingEquiv hanti (i.val + 1)
    have h2 := kyFanSum_diagonal_antitone E23_diag0 hammingEquiv hanti i.val
    have hdiff_B : kyFanSum (isHermitian_diagonal_real E23_diag0) (i.val + 1) -
        kyFanSum (isHermitian_diagonal_real E23_diag0) i.val =
        (isHermitian_diagonal_real E23_diag0).eigenvalues₀ i := by
      rw [kyFanSum, kyFanSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        have hlt : j.val ≠ i.val := fun hc => hne (Fin.ext hc)
        by_cases h : j.val < i.val
        · simp [h, show j.val < i.val + 1 by omega]
        · simp [h, show ¬ (j.val < i.val + 1) by omega]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hdiff_D : (∑ j : Fin (Fintype.card Q3), if j.val < i.val + 1 then E23_diag0 (hammingEquiv j) else 0) -
        (∑ j : Fin (Fintype.card Q3), if j.val < i.val then E23_diag0 (hammingEquiv j) else 0) =
        E23_diag0 (hammingEquiv i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        have hlt : j.val ≠ i.val := fun hc => hne (Fin.ext hc)
        by_cases h : j.val < i.val
        · simp [h, show j.val < i.val + 1 by omega]
        · simp [h, show ¬ (j.val < i.val + 1) by omega]
      · intro h; exact absurd (Finset.mem_univ i) h
    linarith
  have hBspec : ∀ i : Fin (Fintype.card Q3),
      hB0.isHermitian.eigenvalues₀ i = 0 ∨
      hB0.isHermitian.eigenvalues₀ i = 1 ∨
      hB0.isHermitian.eigenvalues₀ i = 2 := by
    intro i; rw [hBeig i]
    rcases hammingEquiv i with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [E23_diag0]
  have hBpos : posTrace (isHermitian_sub_real_one hB0.isHermitian 1) = 1 := by
    rw [posTrace_sub_scalar_eq hB0.isHermitian 1]
    simp_rw [hBeig]
    have h1 := Fintype.sum_equiv hammingEquiv (fun i => max (E23_diag0 (hammingEquiv i) - 1) 0)
      (fun ξ => max (E23_diag0 ξ - 1) 0) fun _ => rfl
    rw [h1]; simp [Fintype.sum_prod_type, Fin.sum_univ_two, E23_diag0]; norm_num
  have hHalmos := halmos_two_projections_bound (R := Q1) (D1 := Q1) (D2 := Q1)
    ⟨tr2_posSemidef hρ.1, htr2⟩ ⟨tr3_posSemidef hρ.1, htr3⟩
  have hA_eq_emb : A = embedR2_I1 (D1 := Q1) (tr2 ρ) + embedR1_I2 (D2 := Q1) (tr3 ρ) := by
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    simp only [A, embed2, embed3, embedR2_I1, embedR1_I2, Matrix.add_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hj : j = j' <;> by_cases hk : k = k' <;> simp [hj, hk]
  have hkink : posTrace (isHermitian_sub_real_one hA0.isHermitian 1) ≤
      posTrace (isHermitian_sub_real_one hB0.isHermitian 1) := by
    rw [hBpos]
    have hH_emb : (embedR2_I1 (D1 := Q1) (tr2 ρ) + embedR1_I2 (D2 := Q1) (tr3 ρ) - 1).IsHermitian := by
      rw [← hA_eq_emb]; exact hA0.isHermitian.sub Matrix.isHermitian_one
    have hEq : posTrace (isHermitian_sub_real_one hA0.isHermitian 1) = posTrace hH_emb := by
      congr 1; simp [hA_eq_emb]
    rw [hEq]; exact hHalmos hH_emb
  exact majorizes_of_single_kink hA0 hB0 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    hAM htr hBspec hkink

/-- Diagonal entries of `W2Op w1 w2 w3 (diag(a1, 1-a1)) (diag(a2, 1-a2)) (diag(a3, 1-a3)) proj000`. -/
def W2_diag (w1 w2 w3 a1 a2 a3 : ℝ) : Q3 → ℝ
  | (0, 0, 0) => w1 * a1 + w2 * a2 + w3 * a3
  | (1, 0, 0) => w1 * (1 - a1)
  | (0, 1, 0) => w2 * (1 - a2)
  | (0, 0, 1) => w3 * (1 - a3)
  | _ => 0

lemma W2Op_proj000_eq_diagonal (w1 w2 w3 a1 a2 a3 : ℝ) :
    W2Op w1 w2 w3 (diagonal ![(a1 : ℂ), (1 - a1 : ℂ)]) (diagonal ![(a2 : ℂ), (1 - a2 : ℂ)])
      (diagonal ![(a3 : ℂ), (1 - a3 : ℂ)]) proj000 =
      diagonal (fun ξ => (W2_diag w1 w2 w3 a1 a2 a3 ξ : ℂ)) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
  simp [W2Op, proj000, kron3, proj0, embed1, embed2, embed3, tr1, tr2, tr3, W2_diag,
    Complex.real_smul, Fin.sum_univ_two] <;> ring

/-- Sorted case of **Theorem 1.1(2)** for diagonal `Q_i` when `w₁(1-a₁) ≤ w₂(1-a₂) ≤ w₃(1-a₃)`. -/
private lemma two_body_heterogeneous_diag_sorted
    {w1 w2 w3 a1 a2 a3 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (ha1l : 1 / 2 ≤ a1) (ha1u : a1 ≤ 1) (ha2l : 1 / 2 ≤ a2) (ha2u : a2 ≤ 1)
    (ha3l : 1 / 2 ≤ a3) (ha3u : a3 ≤ 1)
    (h12 : w1 * (1 - a1) ≤ w2 * (1 - a2)) (h23 : w2 * (1 - a2) ≤ w3 * (1 - a3))
    {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    let Q1m : Matrix Q1 Q1 ℂ := diagonal ![(a1 : ℂ), (1 - a1 : ℂ)]
    let Q2m : Matrix Q1 Q1 ℂ := diagonal ![(a2 : ℂ), (1 - a2 : ℂ)]
    let Q3m : Matrix Q1 Q1 ℂ := diagonal ![(a3 : ℂ), (1 - a3 : ℂ)]
    ∀ hL : (W2Op w1 w2 w3 Q1m Q2m Q3m ρ).IsHermitian,
      Majorizes hL (isHermitian_diagonal_real (W2_diag w1 w2 w3 a1 a2 a3)) := by
  intro Q1m Q2m Q3m hL
  let wt1 := w1 * (1 - a1); let wt2 := w2 * (1 - a2); let wt3 := w3 * (1 - a3)
  let u1 := w1 * (2 * a1 - 1); let u2 := w2 * (2 * a2 - 1); let u3 := w3 * (2 * a3 - 1)
  have hwt1 : 0 ≤ wt1 := mul_nonneg hw1 (by linarith)
  have hwt21 : 0 ≤ wt2 - wt1 := by dsimp [wt1, wt2]; linarith
  have hwt32 : 0 ≤ wt3 - wt2 := by dsimp [wt2, wt3]; linarith
  have hu1 : 0 ≤ u1 := mul_nonneg hw1 (by linarith)
  have hu2 : 0 ≤ u2 := mul_nonneg hw2 (by linarith)
  have hu3 : 0 ≤ u3 := mul_nonneg hw3 (by linarith)
  let Y : Matrix Q3 Q3 ℂ :=
    u1 • embed1 proj0 (tr1 ρ) + u2 • embed2 (tr2 ρ) proj0 + u3 • embed3 (tr3 ρ) proj0
  have hQ_eq : ∀ a : ℝ, diagonal ![(a : ℂ), (1 - a : ℂ)] =
      (1 - a) • (1 : Matrix Q1 Q1 ℂ) + (2 * a - 1) • proj0 := fun a => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Complex.real_smul] <;> push_cast <;> ring
  have hdecomp : W2Op w1 w2 w3 Q1m Q2m Q3m ρ =
      (wt3 - wt2) • embed3 (tr3 ρ) 1 +
      (wt2 - wt1) • (embed2 (tr2 ρ) 1 + embed3 (tr3 ρ) 1) +
      wt1 • X3 ρ + Y := by
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    simp only [W2Op, Y, X3, Q1m, Q2m, Q3m, hQ_eq, embed1, embed2, embed3,
      Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Complex.real_smul, wt1, wt2, wt3, u1, u2, u3]
    push_cast; ring
  have hY_psd : Y.PosSemidef :=
    (((embed1_posSemidef proj0_isDensityMatrix.1 (tr1_posSemidef hρ.1)).smul hu1).add
      ((embed2_posSemidef (tr2_posSemidef hρ.1) proj0_isDensityMatrix.1).smul hu2)).add
      ((embed3_posSemidef (tr3_posSemidef hρ.1) proj0_isDensityMatrix.1).smul hu3)
  have hY_tr : Complex.re Y.trace = u1 + u2 + u3 := by
    have htr' : ∑ i : Q1, ∑ j : Q1, ∑ k : Q1, ρ (i, j, k) (i, j, k) = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using hρ.2
    have h1 : (embed1 proj0 (tr1 ρ)).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, embed1, tr1, proj0, Matrix.kroneckerMap_apply,
        Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at htr' ⊢
      simp; linear_combination htr'
    have h2 : (embed2 (tr2 ρ) proj0).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, embed2, tr2, proj0, Matrix.of_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] at htr' ⊢
      simp; linear_combination htr'
    have h3 : (embed3 (tr3 ρ) proj0).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, embed3, tr3, proj0, Matrix.of_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] at htr' ⊢
      simp; linear_combination htr'
    have htrY : Y.trace = ((u1 + u2 + u3 : ℝ) : ℂ) := by
      dsimp only [Y]
      rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        h1, h2, h3]
      simp [Complex.real_smul] <;> ring
    rw [htrY, Complex.ofReal_re]
  have hm1 := majorizes_smul_diagonal _ E3_diag0 (embed3_tr3_majorizes hρ) hwt32
  have hm2 := majorizes_smul_diagonal _ E23_diag0 (embed23_halmos_majorizes hρ) hwt21
  have hm3 : Majorizes (isHermitian_real_smul (isHermitian_X3 hρ.1.isHermitian) wt1)
      (isHermitian_diagonal_real (fun ξ => wt1 * X3_diag0 ξ)) := by
    have hX := X3_majorizes hρ
    have hX' : Majorizes (isHermitian_X3 hρ.1.isHermitian) (isHermitian_diagonal_real X3_diag0) := by
      convert hX using 2; exact X3_proj000_eq_diagonal.symm
    exact majorizes_smul_diagonal _ X3_diag0 hX' hwt1
  have hm4 : Majorizes hY_psd.isHermitian
      (isHermitian_diagonal_real (fun ξ => if ξ = (0, 0, 0) then u1 + u2 + u3 else 0)) := by
    have h := posSemidef_majorizes_rank1 hY_psd (0, 0, 0)
    rwa [hY_tr] at h
  have ha1 : Antitone ((fun ξ => (wt3 - wt2) * E3_diag0 ξ) ∘ hammingEquiv) :=
    antitone_of_hamming _ (by simp [E3_diag0]) (by simp [E3_diag0]; linarith) (by simp [E3_diag0])
      (by simp [E3_diag0]) (by simp [E3_diag0]) (by simp [E3_diag0]) (by simp [E3_diag0])
  have ha2 : Antitone ((fun ξ => (wt2 - wt1) * E23_diag0 ξ) ∘ hammingEquiv) :=
    antitone_of_hamming _ (by simp [E23_diag0]; linarith) (by simp [E23_diag0])
      (by simp [E23_diag0]; linarith) (by simp [E23_diag0]) (by simp [E23_diag0])
      (by simp [E23_diag0]) (by simp [E23_diag0])
  have ha3 : Antitone ((fun ξ => wt1 * X3_diag0 ξ) ∘ hammingEquiv) :=
    antitone_of_hamming _ (by simp [X3_diag0]; linarith) (by simp [X3_diag0]) (by simp [X3_diag0])
      (by simp [X3_diag0]; linarith) (by simp [X3_diag0]) (by simp [X3_diag0]) (by simp [X3_diag0])
  have ha4 : Antitone ((fun ξ => if ξ = (0, 0, 0) then u1 + u2 + u3 else 0) ∘ hammingEquiv) :=
    antitone_of_hamming _ (by simp; linarith) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hm12 := majorizes_add_diagonal_comonotonic _ _ _ _ hammingEquiv ha1 ha2 hm1 hm2
  have ha12 : Antitone (((fun ξ => (wt3 - wt2) * E3_diag0 ξ) +
      (fun ξ => (wt2 - wt1) * E23_diag0 ξ)) ∘ hammingEquiv) :=
    fun i j hij => add_le_add (ha1 hij) (ha2 hij)
  have hm123 := majorizes_add_diagonal_comonotonic _ _ _ _ hammingEquiv ha12 ha3 hm12 hm3
  have ha123 : Antitone ((((fun ξ => (wt3 - wt2) * E3_diag0 ξ) +
      (fun ξ => (wt2 - wt1) * E23_diag0 ξ)) + (fun ξ => wt1 * X3_diag0 ξ)) ∘ hammingEquiv) :=
    fun i j hij => add_le_add (ha12 hij) (ha3 hij)
  have hm1234 := majorizes_add_diagonal_comonotonic _ _ _ _ hammingEquiv ha123 ha4 hm123 hm4
  have hd_eq : ((((fun ξ => (wt3 - wt2) * E3_diag0 ξ) + (fun ξ => (wt2 - wt1) * E23_diag0 ξ)) +
      (fun ξ => wt1 * X3_diag0 ξ)) + (fun ξ => if ξ = (0, 0, 0) then u1 + u2 + u3 else 0)) =
      W2_diag w1 w2 w3 a1 a2 a3 := by
    funext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [E3_diag0, E23_diag0, X3_diag0, W2_diag, wt1, wt2, wt3, u1, u2, u3] <;> ring
  convert hm1234 using 2 <;> rw [hd_eq]

/-- General (unsorted) diagonal case of **Theorem 1.1(2)** by qubit permutation symmetry. -/
theorem two_body_heterogeneous_diag
    {w1 w2 w3 a1 a2 a3 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (ha1l : 1 / 2 ≤ a1) (ha1u : a1 ≤ 1) (ha2l : 1 / 2 ≤ a2) (ha2u : a2 ≤ 1)
    (ha3l : 1 / 2 ≤ a3) (ha3u : a3 ≤ 1)
    {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    let Q1m : Matrix Q1 Q1 ℂ := diagonal ![(a1 : ℂ), (1 - a1 : ℂ)]
    let Q2m : Matrix Q1 Q1 ℂ := diagonal ![(a2 : ℂ), (1 - a2 : ℂ)]
    let Q3m : Matrix Q1 Q1 ℂ := diagonal ![(a3 : ℂ), (1 - a3 : ℂ)]
    ∀ hL : (W2Op w1 w2 w3 Q1m Q2m Q3m ρ).IsHermitian,
      Majorizes hL (isHermitian_diagonal_real (W2_diag w1 w2 w3 a1 a2 a3)) := by
  intro Q1m Q2m Q3m hL
  have hdm_perm : ∀ (e : Q3 ≃ Q3) (σ : Matrix Q3 Q3 ℂ),
      IsDensityMatrix σ → IsDensityMatrix (permMat e * σ * (permMat e)ᴴ) := by
    intro e σ hσ
    obtain ⟨hPP, _⟩ := permMat_unitary e
    refine ⟨hσ.1.mul_mul_conjTranspose_same (permMat e), ?_⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, Matrix.one_mul, hσ.2]
  have hswap12_W2 : ∀ (v1 v2 v3 b1 b2 b3 : ℝ) (σ : Matrix Q3 Q3 ℂ),
      permMat swap12Equiv * W2Op v1 v2 v3 (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)])
        (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)]) (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)]) σ *
        (permMat swap12Equiv)ᴴ =
      W2Op v2 v1 v3 (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)])
        (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)]) (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)])
        (permMat swap12Equiv * σ * (permMat swap12Equiv)ᴴ) := by
    intro v1 v2 v3 b1 b2 b3 σ
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    rw [permMat_conj_apply]
    simp only [W2Op, embed1, embed2, embed3, tr1, tr2, tr3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, permMat_conj_apply, swap12Equiv,
      Equiv.coe_fn_symm_mk, Complex.real_smul, Fin.sum_univ_two]
    ring
  have hswap23_W2 : ∀ (v1 v2 v3 b1 b2 b3 : ℝ) (σ : Matrix Q3 Q3 ℂ),
      permMat swap23Equiv * W2Op v1 v2 v3 (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)])
        (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)]) (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)]) σ *
        (permMat swap23Equiv)ᴴ =
      W2Op v1 v3 v2 (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)])
        (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)]) (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)])
        (permMat swap23Equiv * σ * (permMat swap23Equiv)ᴴ) := by
    intro v1 v2 v3 b1 b2 b3 σ
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    rw [permMat_conj_apply]
    simp only [W2Op, embed1, embed2, embed3, tr1, tr2, tr3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, permMat_conj_apply, swap23Equiv,
      Equiv.coe_fn_symm_mk, Complex.real_smul, Fin.sum_univ_two]
    ring
  have hswap12_D : ∀ (v1 v2 v3 b1 b2 b3 : ℝ),
      permMat swap12Equiv * diagonal (fun ξ => (W2_diag v1 v2 v3 b1 b2 b3 ξ : ℂ)) *
        (permMat swap12Equiv)ᴴ =
      diagonal (fun ξ => (W2_diag v2 v1 v3 b2 b1 b3 ξ : ℂ)) := by
    intro v1 v2 v3 b1 b2 b3
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    rw [permMat_conj_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
    simp [swap12Equiv, W2_diag] <;> ring
  have hswap23_D : ∀ (v1 v2 v3 b1 b2 b3 : ℝ),
      permMat swap23Equiv * diagonal (fun ξ => (W2_diag v1 v2 v3 b1 b2 b3 ξ : ℂ)) *
        (permMat swap23Equiv)ᴴ =
      diagonal (fun ξ => (W2_diag v1 v3 v2 b1 b3 b2 ξ : ℂ)) := by
    intro v1 v2 v3 b1 b2 b3
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    rw [permMat_conj_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
    simp [swap23Equiv, W2_diag] <;> ring
  have hred12 : ∀ (v1 v2 v3 b1 b2 b3 : ℝ) (σ : Matrix Q3 Q3 ℂ)
      (h1 : (W2Op v1 v2 v3 (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)]) (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)])
              (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)]) σ).IsHermitian)
      (h2 : (W2Op v2 v1 v3 (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)]) (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)])
              (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)]) (permMat swap12Equiv * σ * (permMat swap12Equiv)ᴴ)).IsHermitian),
      Majorizes h2 (isHermitian_diagonal_real (W2_diag v2 v1 v3 b2 b1 b3)) →
      Majorizes h1 (isHermitian_diagonal_real (W2_diag v1 v2 v3 b1 b2 b3)) := by
    intro v1 v2 v3 b1 b2 b3 σ h1 h2 hm
    obtain ⟨hPP, hPPs⟩ := permMat_unitary swap12Equiv
    rw [← majorizes_unitary_conj_iff h1 (isHermitian_diagonal_real (W2_diag v1 v2 v3 b1 b2 b3)) hPP hPPs]
    convert hm using 2
    · exact hswap12_W2 v1 v2 v3 b1 b2 b3 σ
    · exact hswap12_D v1 v2 v3 b1 b2 b3
  have hred23 : ∀ (v1 v2 v3 b1 b2 b3 : ℝ) (σ : Matrix Q3 Q3 ℂ)
      (h1 : (W2Op v1 v2 v3 (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)]) (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)])
              (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)]) σ).IsHermitian)
      (h2 : (W2Op v1 v3 v2 (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)]) (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)])
              (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)]) (permMat swap23Equiv * σ * (permMat swap23Equiv)ᴴ)).IsHermitian),
      Majorizes h2 (isHermitian_diagonal_real (W2_diag v1 v3 v2 b1 b3 b2)) →
      Majorizes h1 (isHermitian_diagonal_real (W2_diag v1 v2 v3 b1 b2 b3)) := by
    intro v1 v2 v3 b1 b2 b3 σ h1 h2 hm
    obtain ⟨hPP, hPPs⟩ := permMat_unitary swap23Equiv
    rw [← majorizes_unitary_conj_iff h1 (isHermitian_diagonal_real (W2_diag v1 v2 v3 b1 b2 b3)) hPP hPPs]
    convert hm using 2
    · exact hswap23_W2 v1 v2 v3 b1 b2 b3 σ
    · exact hswap23_D v1 v2 v3 b1 b2 b3
  have hW2_H : ∀ (v1 v2 v3 b1 b2 b3 : ℝ) (σ : Matrix Q3 Q3 ℂ), IsDensityMatrix σ →
      (W2Op v1 v2 v3 (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)]) (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)])
        (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)]) σ).IsHermitian := by
    intro v1 v2 v3 b1 b2 b3 σ hσ
    have hdH : ∀ b : ℝ, (diagonal ![(b : ℂ), (1 - b : ℂ)]).IsHermitian := fun b => by
      rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have h1 : (embed1 (diagonal ![(b1 : ℂ), (1 - b1 : ℂ)]) (tr1 σ)).IsHermitian := by
      rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [embed1, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      have ht := congr_fun (congr_fun (isHermitian_tr1 hσ.1.isHermitian) (j, k)) (j', k')
      have hd := congr_fun (congr_fun (hdH b1) i) i'
      simp only [Matrix.conjTranspose_apply] at ht hd; rw [ht, hd]
    have h2 : (embed2 (tr2 σ) (diagonal ![(b2 : ℂ), (1 - b2 : ℂ)])).IsHermitian := by
      rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [embed2, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
      have ht := congr_fun (congr_fun (isHermitian_tr2 hσ.1.isHermitian) (i, k)) (i', k')
      have hd := congr_fun (congr_fun (hdH b2) j) j'
      simp only [Matrix.conjTranspose_apply] at ht hd; rw [ht, hd]
    have h3 : (embed3 (tr3 σ) (diagonal ![(b3 : ℂ), (1 - b3 : ℂ)])).IsHermitian := by
      rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [embed3, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
      have ht := congr_fun (congr_fun (isHermitian_tr3 hσ.1.isHermitian) (i, j)) (i', j')
      have hd := congr_fun (congr_fun (hdH b3) k) k'
      simp only [Matrix.conjTranspose_apply] at ht hd; rw [ht, hd]
    exact ((isHermitian_real_smul h1 v1).add (isHermitian_real_smul h2 v2)).add
      (isHermitian_real_smul h3 v3)
  let t1 := w1 * (1 - a1); let t2 := w2 * (1 - a2); let t3 := w3 * (1 - a3)
  rcases le_total t1 t2 with h12 | h21
  · rcases le_total t2 t3 with h23 | h32
    · exact two_body_heterogeneous_diag_sorted hw1 hw2 hw3 ha1l ha1u ha2l ha2u ha3l ha3u h12 h23 hρ hL
    · apply hred23 w1 w2 w3 a1 a2 a3 ρ hL (hW2_H _ _ _ _ _ _ _ (hdm_perm swap23Equiv ρ hρ))
      rcases le_total t1 t3 with h13 | h31
      · exact two_body_heterogeneous_diag_sorted hw1 hw3 hw2 ha1l ha1u ha3l ha3u ha2l ha2u h13 h32
          (hdm_perm swap23Equiv ρ hρ) _
      · apply hred12 w1 w3 w2 a1 a3 a2 _ _ (hW2_H _ _ _ _ _ _ _ (hdm_perm swap12Equiv _ (hdm_perm swap23Equiv ρ hρ)))
        exact two_body_heterogeneous_diag_sorted hw3 hw1 hw2 ha3l ha3u ha1l ha1u ha2l ha2u h31 h12
          (hdm_perm swap12Equiv _ (hdm_perm swap23Equiv ρ hρ)) _
  · apply hred12 w1 w2 w3 a1 a2 a3 ρ hL (hW2_H _ _ _ _ _ _ _ (hdm_perm swap12Equiv ρ hρ))
    rcases le_total t1 t3 with h13 | h31
    · exact two_body_heterogeneous_diag_sorted hw2 hw1 hw3 ha2l ha2u ha1l ha1u ha3l ha3u h21 h13
        (hdm_perm swap12Equiv ρ hρ) _
    · apply hred23 w2 w1 w3 a2 a1 a3 _ _ (hW2_H _ _ _ _ _ _ _ (hdm_perm swap23Equiv _ (hdm_perm swap12Equiv ρ hρ)))
      rcases le_total t2 t3 with h23 | h32
      · exact two_body_heterogeneous_diag_sorted hw2 hw3 hw1 ha2l ha2u ha3l ha3u ha1l ha1u h23 h31
          (hdm_perm swap23Equiv _ (hdm_perm swap12Equiv ρ hρ)) _
      · apply hred12 w2 w3 w1 a2 a3 a1 _ _
          (hW2_H _ _ _ _ _ _ _ (hdm_perm swap12Equiv _ (hdm_perm swap23Equiv _ (hdm_perm swap12Equiv ρ hρ))))
        exact two_body_heterogeneous_diag_sorted hw3 hw2 hw1 ha3l ha3u ha2l ha2u ha1l ha1u h32 h21
          (hdm_perm swap12Equiv _ (hdm_perm swap23Equiv _ (hdm_perm swap12Equiv ρ hρ))) _

/-- Local unitary equivariance of `W2Op`. -/
lemma W2Op_local_conj (w1 w2 w3 : ℝ) (U1 U2 U3 Q1m Q2m Q3m : Matrix Q1 Q1 ℂ)
    (h1 : U1ᴴ * U1 = 1) (h2 : U2ᴴ * U2 = 1) (h3 : U3ᴴ * U3 = 1) (ρ : Matrix Q3 Q3 ℂ) :
    kron3 U1 U2 U3 * W2Op w1 w2 w3 Q1m Q2m Q3m ρ * (kron3 U1 U2 U3)ᴴ =
      W2Op w1 w2 w3 (U1 * Q1m * U1ᴴ) (U2 * Q2m * U2ᴴ) (U3 * Q3m * U3ᴴ)
        (kron3 U1 U2 U3 * ρ * (kron3 U1 U2 U3)ᴴ) := by
  have h1s : ∀ i i', ∑ a : Q1, star (U1 a i) * U1 a i' = if i = i' then 1 else 0 := fun i i' => by
    have h := congr_fun (congr_fun h1 i) i'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h2s : ∀ j j', ∑ b : Q1, star (U2 b j) * U2 b j' = if j = j' then 1 else 0 := fun j j' => by
    have h := congr_fun (congr_fun h2 j) j'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h3s : ∀ k k', ∑ c : Q1, star (U3 c k) * U3 c k' = if k = k' then 1 else 0 := fun k k' => by
    have h := congr_fun (congr_fun h3 k) k'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have htr1 : tr1 (kron3 U1 U2 U3 * ρ * (kron3 U1 U2 U3)ᴴ) =
      (U2 ⊗ₖ U3) * tr1 ρ * (U2 ⊗ₖ U3)ᴴ := by
    ext ⟨b, c⟩ ⟨b', c'⟩
    simp only [tr1, kron3, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul']
    calc ∑ a : Q1, ∑ i' : Q1, ∑ j' : Q1, ∑ k' : Q1,
          (∑ i : Q1, ∑ j : Q1, ∑ k : Q1, U1 a i * (U2 b j * U3 c k) * ρ (i, j, k) (i', j', k')) *
          (star (U1 a i') * (star (U2 b' j') * star (U3 c' k')))
        = ∑ i' : Q1, ∑ i : Q1, ∑ j' : Q1, ∑ j : Q1, ∑ k' : Q1, ∑ k : Q1,
            (∑ a : Q1, star (U1 a i') * U1 a i) *
            ((U2 b j * U3 c k) * ρ (i, j, k) (i', j', k') * (star (U2 b' j') * star (U3 c' k'))) := by
              simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring
      _ = ∑ i' : Q1, ∑ j' : Q1, ∑ j : Q1, ∑ k' : Q1, ∑ k : Q1,
            (U2 b j * U3 c k) * ρ (i', j, k) (i', j', k') * (star (U2 b' j') * star (U3 c' k')) := by
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [Finset.sum_eq_single i']
              · refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_
                rw [h1s i' i']; simp
              · intro i _ hne
                refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun j _ =>
                  Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
                rw [h1s i' i, if_neg (Ne.symm hne), zero_mul]
              · intro hi; exact absurd (Finset.mem_univ i') hi
      _ = ∑ j' : Q1, ∑ k' : Q1,
            (∑ j : Q1, ∑ k : Q1, U2 b j * U3 c k * ∑ i : Q1, ρ (i, j, k) (i, j', k')) *
            (star (U2 b' j') * star (U3 c' k')) := by
              simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring
  have htr2 : tr2 (kron3 U1 U2 U3 * ρ * (kron3 U1 U2 U3)ᴴ) =
      (U1 ⊗ₖ U3) * tr2 ρ * (U1 ⊗ₖ U3)ᴴ := by
    ext ⟨a, c⟩ ⟨a', c'⟩
    simp only [tr2, kron3, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul']
    calc ∑ b : Q1, ∑ i' : Q1, ∑ j' : Q1, ∑ k' : Q1,
          (∑ i : Q1, ∑ j : Q1, ∑ k : Q1, U1 a i * (U2 b j * U3 c k) * ρ (i, j, k) (i', j', k')) *
          (star (U1 a' i') * (star (U2 b j') * star (U3 c' k')))
        = ∑ j' : Q1, ∑ j : Q1, ∑ i' : Q1, ∑ i : Q1, ∑ k' : Q1, ∑ k : Q1,
            (∑ b : Q1, star (U2 b j') * U2 b j) *
            ((U1 a i * U3 c k) * ρ (i, j, k) (i', j', k') * (star (U1 a' i') * star (U3 c' k'))) := by
              simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring
      _ = ∑ j' : Q1, ∑ i' : Q1, ∑ i : Q1, ∑ k' : Q1, ∑ k : Q1,
            (U1 a i * U3 c k) * ρ (i, j', k) (i', j', k') * (star (U1 a' i') * star (U3 c' k')) := by
              refine Finset.sum_congr rfl fun j' _ => ?_
              rw [Finset.sum_eq_single j']
              · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_
                rw [h2s j' j']; simp
              · intro j _ hne
                refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun i _ =>
                  Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
                rw [h2s j' j, if_neg (Ne.symm hne), zero_mul]
              · intro hj; exact absurd (Finset.mem_univ j') hj
      _ = ∑ i' : Q1, ∑ k' : Q1,
            (∑ i : Q1, ∑ k : Q1, U1 a i * U3 c k * ∑ j : Q1, ρ (i, j, k) (i', j, k')) *
            (star (U1 a' i') * star (U3 c' k')) := by
              simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring
  have htr3 : tr3 (kron3 U1 U2 U3 * ρ * (kron3 U1 U2 U3)ᴴ) =
      (U1 ⊗ₖ U2) * tr3 ρ * (U1 ⊗ₖ U2)ᴴ := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [tr3, kron3, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul']
    calc ∑ c : Q1, ∑ i' : Q1, ∑ j' : Q1, ∑ k' : Q1,
          (∑ i : Q1, ∑ j : Q1, ∑ k : Q1, U1 a i * (U2 b j * U3 c k) * ρ (i, j, k) (i', j', k')) *
          (star (U1 a' i') * (star (U2 b' j') * star (U3 c k')))
        = ∑ k' : Q1, ∑ k : Q1, ∑ i' : Q1, ∑ i : Q1, ∑ j' : Q1, ∑ j : Q1,
            (∑ c : Q1, star (U3 c k') * U3 c k) *
            ((U1 a i * U2 b j) * ρ (i, j, k) (i', j', k') * (star (U1 a' i') * star (U2 b' j'))) := by
              simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring
      _ = ∑ k' : Q1, ∑ i' : Q1, ∑ i : Q1, ∑ j' : Q1, ∑ j : Q1,
            (U1 a i * U2 b j) * ρ (i, j, k') (i', j', k') * (star (U1 a' i') * star (U2 b' j')) := by
              refine Finset.sum_congr rfl fun k' _ => ?_
              rw [Finset.sum_eq_single k']
              · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
                rw [h3s k' k']; simp
              · intro k _ hne
                refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun i _ =>
                  Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun j _ => ?_
                rw [h3s k' k, if_neg (Ne.symm hne), zero_mul]
              · intro hk; exact absurd (Finset.mem_univ k') hk
      _ = ∑ i' : Q1, ∑ j' : Q1,
            (∑ i : Q1, ∑ j : Q1, U1 a i * U2 b j * ∑ k : Q1, ρ (i, j, k) (i', j', k)) *
            (star (U1 a' i') * star (U2 b' j')) := by
              simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_two]; ring
  have he1 : kron3 U1 U2 U3 * embed1 Q1m (tr1 ρ) * (kron3 U1 U2 U3)ᴴ =
      embed1 (U1 * Q1m * U1ᴴ) (tr1 (kron3 U1 U2 U3 * ρ * (kron3 U1 U2 U3)ᴴ)) := by
    rw [htr1]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [embed1, kron3, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul', Fin.sum_univ_two]
    ring
  have he2 : kron3 U1 U2 U3 * embed2 (tr2 ρ) Q2m * (kron3 U1 U2 U3)ᴴ =
      embed2 (tr2 (kron3 U1 U2 U3 * ρ * (kron3 U1 U2 U3)ᴴ)) (U2 * Q2m * U2ᴴ) := by
    rw [htr2]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [embed2, kron3, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, star_mul', Fin.sum_univ_two]
    ring
  have he3 : kron3 U1 U2 U3 * embed3 (tr3 ρ) Q3m * (kron3 U1 U2 U3)ᴴ =
      embed3 (tr3 (kron3 U1 U2 U3 * ρ * (kron3 U1 U2 U3)ᴴ)) (U3 * Q3m * U3ᴴ) := by
    rw [htr3]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [embed3, kron3, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, star_mul', Fin.sum_univ_two]
    ring
  dsimp only [W2Op]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, he1, he2, he3]

/-- **Theorem 1.1(2) (General basis, heterogeneous `Q₁, Q₂, Q₃`, arbitrary `w₁, w₂, w₃ ≥ 0`)**:
for any dominant eigenprojectors `P₁, P₂, P₃` of the three single-qubit density
matrices `Q₁, Q₂, Q₃`, for all `w₁, w₂, w₃ ≥ 0` and every three-qubit density
matrix `ρ`, `W₂(ρ) ≺ W₂(P₁ ⊗ P₂ ⊗ P₃)`. -/
theorem two_body_for_dominant {Q1m Q2m Q3m P1 P2 P3 : Matrix Q1 Q1 ℂ}
    (h1 : IsDominantQubitProjector Q1m P1) (h2 : IsDominantQubitProjector Q2m P2)
    (h3 : IsDominantQubitProjector Q3m P3) :
      ∀ {w1 w2 w3 : ℝ}, 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 →
      ∀ {ρ : Matrix Q3 Q3 ℂ}, IsDensityMatrix ρ →
      ∀ (hL : (W2Op w1 w2 w3 Q1m Q2m Q3m ρ).IsHermitian)
        (hR : (W2Op w1 w2 w3 Q1m Q2m Q3m (kron3 P1 P2 P3)).IsHermitian),
        Majorizes hL hR := by
  obtain ⟨U1, q1, hq1, hq1h, hU1, hU1s, hUQ1, rfl⟩ := h1
  obtain ⟨U2, q2, hq2, hq2h, hU2, hU2s, hUQ2, rfl⟩ := h2
  obtain ⟨U3, q3, hq3, hq3h, hU3, hU3s, hUQ3, rfl⟩ := h3
  let P1 := U1ᴴ * proj0 * U1
  let P2 := U2ᴴ * proj0 * U2
  let P3 := U3ᴴ * proj0 * U3
  intro w1 w2 w3 hw1 hw2 hw3 ρ hρ hL hR
  let W := kron3 U1 U2 U3
  have hWW : Wᴴ * W = 1 := by dsimp only [W]; rw [kron3_conjTranspose, kron3_mul, hU1, hU2, hU3, kron3_one]
  have hWWs : W * Wᴴ = 1 := by dsimp only [W]; rw [kron3_conjTranspose, kron3_mul, hU1s, hU2s, hU3s, kron3_one]
  have hρ' : IsDensityMatrix (W * ρ * Wᴴ) :=
    ⟨hρ.1.mul_mul_conjTranspose_same W, by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul, hρ.2]⟩
  have hWP : W * kron3 P1 P2 P3 * Wᴴ = proj000 := by
    dsimp only [W, P1, P2, P3, proj000]
    rw [kron3_conjTranspose, kron3_mul, kron3_mul]
    have h1 : U1 * (U1ᴴ * proj0 * U1) * U1ᴴ = proj0 := by
      calc U1 * (U1ᴴ * proj0 * U1) * U1ᴴ = (U1 * U1ᴴ) * proj0 * (U1 * U1ᴴ) := by simp [Matrix.mul_assoc]
        _ = proj0 := by simp [hU1s]
    have h2 : U2 * (U2ᴴ * proj0 * U2) * U2ᴴ = proj0 := by
      calc U2 * (U2ᴴ * proj0 * U2) * U2ᴴ = (U2 * U2ᴴ) * proj0 * (U2 * U2ᴴ) := by simp [Matrix.mul_assoc]
        _ = proj0 := by simp [hU2s]
    have h3 : U3 * (U3ᴴ * proj0 * U3) * U3ᴴ = proj0 := by
      calc U3 * (U3ᴴ * proj0 * U3) * U3ᴴ = (U3 * U3ᴴ) * proj0 * (U3 * U3ᴴ) := by simp [Matrix.mul_assoc]
        _ = proj0 := by simp [hU3s]
    rw [h1, h2, h3]
  have hd_eq : ∀ q : ℝ, diagonal ![(1 - q : ℂ), (q : ℂ)] = diagonal ![((1 - q : ℝ) : ℂ), (1 - ((1 - q : ℝ) : ℂ))] :=
    fun q => by congr 1; ext i; fin_cases i <;> simp
  have hWL : W * W2Op w1 w2 w3 Q1m Q2m Q3m ρ * Wᴴ =
      W2Op w1 w2 w3 (diagonal ![((1 - q1 : ℝ) : ℂ), (1 - ((1 - q1 : ℝ) : ℂ))])
        (diagonal ![((1 - q2 : ℝ) : ℂ), (1 - ((1 - q2 : ℝ) : ℂ))])
        (diagonal ![((1 - q3 : ℝ) : ℂ), (1 - ((1 - q3 : ℝ) : ℂ))]) (W * ρ * Wᴴ) := by
    rw [W2Op_local_conj w1 w2 w3 U1 U2 U3 Q1m Q2m Q3m hU1 hU2 hU3 ρ, hUQ1, hUQ2, hUQ3,
      hd_eq q1, hd_eq q2, hd_eq q3]
  have hWR : W * W2Op w1 w2 w3 Q1m Q2m Q3m (kron3 P1 P2 P3) * Wᴴ =
      diagonal (fun ξ => (W2_diag w1 w2 w3 (1 - q1) (1 - q2) (1 - q3) ξ : ℂ)) := by
    rw [W2Op_local_conj w1 w2 w3 U1 U2 U3 Q1m Q2m Q3m hU1 hU2 hU3, hUQ1, hUQ2, hUQ3,
      hd_eq q1, hd_eq q2, hd_eq q3, hWP, W2Op_proj000_eq_diagonal]
  rw [← majorizes_unitary_conj_iff hL hR hWW hWWs]
  have hmain := two_body_heterogeneous_diag (a1 := 1 - q1) (a2 := 1 - q2) (a3 := 1 - q3)
    hw1 hw2 hw3 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hρ'
    (by rw [← hWL]; exact isHermitian_conj_unitary hL W)
  convert hmain using 2

theorem two_body_heterogeneous_Q_majorizes
    {Q1m Q2m Q3m : Matrix Q1 Q1 ℂ}
    (hQ1 : IsDensityMatrix Q1m) (hQ2 : IsDensityMatrix Q2m) (hQ3 : IsDensityMatrix Q3m) :
    ∃ (P1 P2 P3 : Matrix Q1 Q1 ℂ),
      IsDensityMatrix P1 ∧ IsDensityMatrix P2 ∧ IsDensityMatrix P3 ∧
      ∀ {w1 w2 w3 : ℝ}, 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 →
      ∀ {ρ : Matrix Q3 Q3 ℂ}, IsDensityMatrix ρ →
      ∀ (hL : (W2Op w1 w2 w3 Q1m Q2m Q3m ρ).IsHermitian)
        (hR : (W2Op w1 w2 w3 Q1m Q2m Q3m (kron3 P1 P2 P3)).IsHermitian),
        Majorizes hL hR := by
  obtain ⟨P1, h1⟩ := exists_dominantQubitProjector hQ1
  obtain ⟨P2, h2⟩ := exists_dominantQubitProjector hQ2
  obtain ⟨P3, h3⟩ := exists_dominantQubitProjector hQ3
  exact ⟨P1, P2, P3, h1.pure.1, h2.pure.1, h3.pure.1, @two_body_for_dominant _ _ _ _ _ _ h1 h2 h3⟩

end Theorem11Part2

/-! ### Theorem 1.1(3) and Corollary 1.2: All-Order Alignment and Replacement Channels -/

section Theorem11Part3AndCorollary12

/-- Diagonal entries of `T₀(diag(a, 1 - a))`. -/
def T0_diag (a : ℝ) : Q3 → ℝ
  | (0, 0, 0) => a ^ 3
  | (0, 0, 1) => a ^ 2 * (1 - a)
  | (0, 1, 0) => a ^ 2 * (1 - a)
  | (1, 0, 0) => a ^ 2 * (1 - a)
  | (0, 1, 1) => a * (1 - a) ^ 2
  | (1, 0, 1) => a * (1 - a) ^ 2
  | (1, 1, 0) => a * (1 - a) ^ 2
  | (1, 1, 1) => (1 - a) ^ 3

lemma T0_diag_eq (a : ℝ) :
    T0 (diagonal ![(a : ℂ), (1 - a : ℂ)]) = diagonal (fun ξ => (T0_diag a ξ : ℂ)) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
  simp [T0, kron3, T0_diag] <;> ring <;> simp_all

lemma T0_diag_antitone {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    Antitone (T0_diag a ∘ hammingEquiv) := by
  have ha0 : 0 ≤ a := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  have h2a : 0 ≤ 2 * a - 1 := by linarith
  exact antitone_of_hamming (T0_diag a)
    (by dsimp [T0_diag]; nlinarith [sq_nonneg a])
    (by dsimp [T0_diag]; rfl)
    (by dsimp [T0_diag]; rfl)
    (by dsimp [T0_diag]; nlinarith [mul_nonneg ha0 h1a])
    (by dsimp [T0_diag]; rfl)
    (by dsimp [T0_diag]; rfl)
    (by dsimp [T0_diag]; nlinarith [sq_nonneg (1 - a)])

/-- **Theorem 1.1(3) (Diagonal `Q` form)**: for `Q = diag(a, 1 - a)` with `a ∈ [1/2, 1]`,
arbitrary `μ₀, μ₁, μ₂, μ₃ ≥ 0`, and every three-qubit density matrix `ρ`,
`μ₀ T₀(Q) + μ₁ T₁(ρ; Q) + μ₂ T₂(ρ; Q) + μ₃ ρ ≺ μ₀ T₀(Q) + μ₁ T₁(|000⟩⟨000|; Q) + μ₂ T₂(|000⟩⟨000|; Q) + μ₃ |000⟩⟨000|`. -/
theorem all_order_symmetric_majorizes_diag {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1)
    {μ0 μ1 μ2 μ3 : ℝ} (hμ0 : 0 ≤ μ0) (hμ1 : 0 ≤ μ1) (hμ2 : 0 ≤ μ2) (hμ3 : 0 ≤ μ3)
    {ρ : Matrix Q3 Q3 ℂ} (hρ : IsDensityMatrix ρ) :
    let Q : Matrix Q1 Q1 ℂ := diagonal ![(a : ℂ), (1 - a : ℂ)]
    let L := μ0 • T0 Q + μ1 • T1 ρ Q + μ2 • T2 ρ Q + μ3 • ρ
    let R := μ0 • T0 Q + μ1 • T1 proj000 Q + μ2 • T2 proj000 Q + μ3 • proj000
    ∀ (hL : L.IsHermitian) (hR : R.IsHermitian), Majorizes hL hR := by
  intro Q L R hL hR
  have hQ_H : Q.IsHermitian := by rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hT0_H : (T0 Q).IsHermitian := by rw [T0_diag_eq]; exact isHermitian_diagonal_real _
  have hT1_H : (T1 ρ Q).IsHermitian := by
    have hk : ∀ A B C : Matrix Q1 Q1 ℂ, A.IsHermitian → B.IsHermitian → C.IsHermitian →
        (kron3 A B C).IsHermitian := fun A B C hA hB hC => by
      rw [Matrix.IsHermitian, kron3_conjTranspose, hA, hB, hC]
    exact ((hk _ _ _ (isHermitian_rho1 hρ.1.isHermitian) hQ_H hQ_H).add
      (hk _ _ _ hQ_H (isHermitian_rho2 hρ.1.isHermitian) hQ_H)).add
      (hk _ _ _ hQ_H hQ_H (isHermitian_rho3 hρ.1.isHermitian))
  have hT2_eq : T2 ρ Q = W2Op 1 1 1 Q Q Q ρ := by
    dsimp [T2, W2Op]; simp
  have hT2_H : (T2 ρ Q).IsHermitian := by
    have h1 : (embed1 Q (tr1 ρ)).IsHermitian := by
      rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [embed1, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      have ht := congr_fun (congr_fun (isHermitian_tr1 hρ.1.isHermitian) (j, k)) (j', k')
      have hd := congr_fun (congr_fun hQ_H i) i'
      simp only [Matrix.conjTranspose_apply] at ht hd; rw [ht, hd]
    have h2 : (embed2 (tr2 ρ) Q).IsHermitian := by
      rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [embed2, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
      have ht := congr_fun (congr_fun (isHermitian_tr2 hρ.1.isHermitian) (i, k)) (i', k')
      have hd := congr_fun (congr_fun hQ_H j) j'
      simp only [Matrix.conjTranspose_apply] at ht hd; rw [ht, hd]
    have h3 : (embed3 (tr3 ρ) Q).IsHermitian := by
      rw [Matrix.IsHermitian]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      simp only [embed3, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
      have ht := congr_fun (congr_fun (isHermitian_tr3 hρ.1.isHermitian) (i, j)) (i', j')
      have hd := congr_fun (congr_fun hQ_H k) k'
      simp only [Matrix.conjTranspose_apply] at ht hd; rw [ht, hd]
    exact (h1.add h2).add h3
  have hm0 : Majorizes (isHermitian_real_smul hT0_H μ0)
      (isHermitian_diagonal_real (fun ξ => μ0 * T0_diag a ξ)) := by
    have hr := majorizes_refl (isHermitian_diagonal_real (T0_diag a))
    have h := majorizes_smul_diagonal _ (T0_diag a) hr hμ0
    convert h using 2; exact T0_diag_eq a
  have hm1 : Majorizes (isHermitian_real_smul hT1_H μ1)
      (isHermitian_diagonal_real (fun ξ => μ1 * T1_diag a ξ)) := by
    have h1 := one_body_general_Q_majorizes_diag ha1 ha2
      ⟨rho1_posSemidef hρ.1, rho1_trace hρ.2⟩
      ⟨rho2_posSemidef hρ.1, rho2_trace hρ.2⟩
      ⟨rho3_posSemidef hρ.1, rho3_trace hρ.2⟩ hT1_H
    exact majorizes_smul_diagonal hT1_H (T1_diag a) h1 hμ1
  have hm2 : Majorizes (isHermitian_real_smul hT2_H μ2)
      (isHermitian_diagonal_real (fun ξ => μ2 * W2_diag 1 1 1 a a a ξ)) := by
    have h2 := two_body_heterogeneous_diag (w1 := 1) (w2 := 1) (w3 := 1) (by norm_num) (by norm_num) (by norm_num)
      ha1 ha2 ha1 ha2 ha1 ha2 hρ (by rw [← hT2_eq]; exact hT2_H)
    have h2' : Majorizes hT2_H (isHermitian_diagonal_real (W2_diag 1 1 1 a a a)) := by
      convert h2 using 2
    exact majorizes_smul_diagonal hT2_H (W2_diag 1 1 1 a a a) h2' hμ2
  have hm3 : Majorizes (isHermitian_real_smul hρ.1.isHermitian μ3)
      (isHermitian_diagonal_real (fun ξ => μ3 * (if ξ = (0, 0, 0) then (1 : ℝ) else 0))) := by
    have h3 := posSemidef_majorizes_rank1 hρ.1 (0, 0, 0)
    apply majorizes_smul_diagonal hρ.1.isHermitian _ _ hμ3
    simpa only [hρ.2, Complex.one_re] using h3
  have ha0 : Antitone ((fun ξ => μ0 * T0_diag a ξ) ∘ hammingEquiv) := fun i j hij =>
    mul_le_mul_of_nonneg_left (T0_diag_antitone ha1 ha2 hij) hμ0
  have ha1' : Antitone ((fun ξ => μ1 * T1_diag a ξ) ∘ hammingEquiv) := fun i j hij =>
    mul_le_mul_of_nonneg_left (T1_diag_antitone ha1 ha2 hij) hμ1
  have ha2' : Antitone ((fun ξ => μ2 * W2_diag 1 1 1 a a a ξ) ∘ hammingEquiv) :=
    antitone_of_hamming _
      (by simp [W2_diag]; nlinarith) (by simp [W2_diag]) (by simp [W2_diag])
      (by simp [W2_diag]; nlinarith) (by simp [W2_diag]) (by simp [W2_diag]) (by simp [W2_diag])
  have ha3' : Antitone ((fun ξ => μ3 * (if ξ = (0, 0, 0) then (1 : ℝ) else 0)) ∘ hammingEquiv) :=
    antitone_of_hamming _ (by simp; linarith) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hm01 := majorizes_add_diagonal_comonotonic _ _ _ _ hammingEquiv ha0 ha1' hm0 hm1
  have ha01 : Antitone (((fun ξ => μ0 * T0_diag a ξ) + (fun ξ => μ1 * T1_diag a ξ)) ∘ hammingEquiv) :=
    fun i j hij => add_le_add (ha0 hij) (ha1' hij)
  have hm012 := majorizes_add_diagonal_comonotonic _ _ _ _ hammingEquiv ha01 ha2' hm01 hm2
  have ha012 : Antitone ((((fun ξ => μ0 * T0_diag a ξ) + (fun ξ => μ1 * T1_diag a ξ)) +
      (fun ξ => μ2 * W2_diag 1 1 1 a a a ξ)) ∘ hammingEquiv) :=
    fun i j hij => add_le_add (ha01 hij) (ha2' hij)
  have hm0123 := majorizes_add_diagonal_comonotonic _ _ _ _ hammingEquiv ha012 ha3' hm012 hm3
  have hR_eq : R = diagonal (fun ξ =>
      ((μ0 * T0_diag a ξ + μ1 * T1_diag a ξ + μ2 * W2_diag 1 1 1 a a a ξ +
        μ3 * (if ξ = (0, 0, 0) then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
    have hr1 : rho1 proj000 = proj0 := by
      ext i i'; fin_cases i <;> fin_cases i' <;> simp [rho1, proj000, kron3, proj0, Fin.sum_univ_two]
    have hr2 : rho2 proj000 = proj0 := by
      ext j j'; fin_cases j <;> fin_cases j' <;> simp [rho2, proj000, kron3, proj0, Fin.sum_univ_two]
    have hr3 : rho3 proj000 = proj0 := by
      ext k k'; fin_cases k <;> fin_cases k' <;> simp [rho3, proj000, kron3, proj0, Fin.sum_univ_two]
    have hT1p : T1 proj000 Q = diagonal (fun ξ => (T1_diag a ξ : ℂ)) := by
      rw [T1, hr1, hr2, hr3]; exact T1_indep_proj0_eq_diagonal a
    have hT2p : T2 proj000 Q = diagonal (fun ξ => (W2_diag 1 1 1 a a a ξ : ℂ)) := by
      have : T2 proj000 Q = W2Op 1 1 1 Q Q Q proj000 := by dsimp [T2, W2Op]; simp
      rw [this]; exact W2Op_proj000_eq_diagonal 1 1 1 a a a
    have hp000 : proj000 = diagonal (fun ξ : Q3 => if ξ = (0, 0, 0) then (1 : ℂ) else 0) := by
      ext ⟨i, j, k⟩ ⟨i', j', k'⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
      fin_cases i' <;> fin_cases j' <;> fin_cases k' <;>
      simp [proj000, kron3, proj0]
    dsimp only [R]
    rw [T0_diag_eq a, hT1p, hT2p, hp000]
    ext ξ ξ'; by_cases h : ξ = ξ'
    · subst h; simp [Complex.real_smul]; split_ifs <;> simp <;> ring
    · simp [h]
  convert hm0123 using 2

/-- **Theorem 1.1(3) (General basis, arbitrary `Q`)**: for EVERY single-qubit density matrix `Q`,
every dominant eigenprojector `P_Q` of `Q`, all `μ₀, μ₁, μ₂, μ₃ ≥ 0` and
EVERY three-qubit density matrix `ρ`,
`μ₀ T₀(Q) + μ₁ T₁(ρ; Q) + μ₂ T₂(ρ; Q) + μ₃ ρ ≺ μ₀ T₀(Q) + μ₁ T₁(P_Q⊗³; Q) + μ₂ T₂(P_Q⊗³; Q) + μ₃ P_Q⊗³`. -/
theorem symmetric_for_dominant {Q P_Q : Matrix Q1 Q1 ℂ} (hP : IsDominantQubitProjector Q P_Q) :
      ∀ {μ0 μ1 μ2 μ3 : ℝ}, 0 ≤ μ0 → 0 ≤ μ1 → 0 ≤ μ2 → 0 ≤ μ3 →
      ∀ {ρ : Matrix Q3 Q3 ℂ}, IsDensityMatrix ρ →
      let L := μ0 • T0 Q + μ1 • T1 ρ Q + μ2 • T2 ρ Q + μ3 • ρ
      let R := μ0 • T0 Q + μ1 • T1 (kron3 P_Q P_Q P_Q) Q +
               μ2 • T2 (kron3 P_Q P_Q P_Q) Q + μ3 • kron3 P_Q P_Q P_Q
      ∀ (hL : L.IsHermitian) (hR : R.IsHermitian), Majorizes hL hR := by
  obtain ⟨U, q, hq0, hqh, hUU, hUUs, hUQ, rfl⟩ := hP
  let P_Q := Uᴴ * proj0 * U
  intro μ0 μ1 μ2 μ3 hμ0 hμ1 hμ2 hμ3 ρ hρ L R hL hR
  let W := kron3 U U U
  have hWW : Wᴴ * W = 1 := by dsimp only [W]; rw [kron3_conjTranspose, kron3_mul, hUU, kron3_one]
  have hWWs : W * Wᴴ = 1 := by dsimp only [W]; rw [kron3_conjTranspose, kron3_mul, hUUs, kron3_one]
  have hρ' : IsDensityMatrix (W * ρ * Wᴴ) :=
    ⟨hρ.1.mul_mul_conjTranspose_same W, by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul, hρ.2]⟩
  let Qd : Matrix Q1 Q1 ℂ := diagonal ![((1 - q : ℝ) : ℂ), (1 - ((1 - q : ℝ) : ℂ))]
  have hQd : U * Q * Uᴴ = Qd := by
    rw [hUQ]; dsimp only [Qd]; congr 1; ext i; fin_cases i <;> simp
  have hWP : W * kron3 P_Q P_Q P_Q * Wᴴ = proj000 := by
    dsimp only [W, P_Q, proj000]
    rw [kron3_conjTranspose, kron3_mul, kron3_mul]
    have h1 : U * (Uᴴ * proj0 * U) * Uᴴ = proj0 := by
      calc U * (Uᴴ * proj0 * U) * Uᴴ = (U * Uᴴ) * proj0 * (U * Uᴴ) := by simp [Matrix.mul_assoc]
        _ = proj0 := by simp [hUUs]
    rw [h1]
  have hT0c : W * T0 Q * Wᴴ = T0 Qd := by
    dsimp only [W, T0]; rw [kron3_conjTranspose, kron3_mul, kron3_mul, hQd]
  have hT1c : ∀ σ : Matrix Q3 Q3 ℂ, W * T1 σ Q * Wᴴ = T1 (W * σ * Wᴴ) Qd := fun σ => by
    dsimp only [W, T1]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, kron3_conjTranspose,
      kron3_mul, kron3_mul, kron3_mul, kron3_mul, kron3_mul, kron3_mul, hQd,
      ← kron3_conjTranspose, rho1_local_conj U U U hUU hUU, rho2_local_conj U U U hUU hUU, rho3_local_conj U U U hUU hUU]
  have hT2c : ∀ σ : Matrix Q3 Q3 ℂ, W * T2 σ Q * Wᴴ = T2 (W * σ * Wᴴ) Qd := fun σ => by
    have h1 : T2 σ Q = W2Op 1 1 1 Q Q Q σ := by dsimp [T2, W2Op]; simp
    have h2 : T2 (W * σ * Wᴴ) Qd = W2Op 1 1 1 Qd Qd Qd (W * σ * Wᴴ) := by dsimp [T2, W2Op]; simp
    rw [h1, h2, ← hQd]
    exact W2Op_local_conj 1 1 1 U U U Q Q Q hUU hUU hUU σ
  have hWL : W * L * Wᴴ = μ0 • T0 Qd + μ1 • T1 (W * ρ * Wᴴ) Qd + μ2 • T2 (W * ρ * Wᴴ) Qd + μ3 • (W * ρ * Wᴴ) := by
    dsimp only [L]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hT0c, hT1c, hT2c]
  have hWR : W * R * Wᴴ = μ0 • T0 Qd + μ1 • T1 proj000 Qd + μ2 • T2 proj000 Qd + μ3 • proj000 := by
    dsimp only [R]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hT0c, hT1c, hT2c, hWP]
  rw [← majorizes_unitary_conj_iff hL hR hWW hWWs]
  have hmain := all_order_symmetric_majorizes_diag (a := 1 - q) (by linarith) (by linarith)
    hμ0 hμ1 hμ2 hμ3 hρ'
    (by rw [← hWL]; exact isHermitian_conj_unitary hL W)
    (by rw [← hWR]; exact isHermitian_conj_unitary hR W)
  convert hmain using 2

theorem all_order_symmetric_majorizes {Q : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q) :
    ∃ (P_Q : Matrix Q1 Q1 ℂ), IsDensityMatrix P_Q ∧ P_Q * P_Q = P_Q ∧
      ∀ {μ0 μ1 μ2 μ3 : ℝ}, 0 ≤ μ0 → 0 ≤ μ1 → 0 ≤ μ2 → 0 ≤ μ3 →
      ∀ {ρ : Matrix Q3 Q3 ℂ}, IsDensityMatrix ρ →
      let L := μ0 • T0 Q + μ1 • T1 ρ Q + μ2 • T2 ρ Q + μ3 • ρ
      let R := μ0 • T0 Q + μ1 • T1 (kron3 P_Q P_Q P_Q) Q +
               μ2 • T2 (kron3 P_Q P_Q P_Q) Q + μ3 • kron3 P_Q P_Q P_Q
      ∀ (hL : L.IsHermitian) (hR : R.IsHermitian), Majorizes hL hR := by
  obtain ⟨P, hP⟩ := exists_dominantQubitProjector hQ
  exact ⟨P, hP.pure.1, hP.pure.2, @symmetric_for_dominant _ _ hP⟩

/-- **Corollary 1.2 (Exact Output Majorization for Three Uses of Arbitrary Qubit Replacement
Channels `R_{q,Q}^{⊗ 3}`)**: for every `q ∈ [0, 1]` and EVERY single-qubit density matrix `Q`
(possibly non-unital!), there exists a pure dominant eigenstate `P_Q` of `Q` such that for
EVERY three-qubit density matrix `ρ`,
`R_{q,Q}^{⊗ 3}(ρ) ≺ R_{q,Q}^{⊗ 3}(P_Q ⊗ P_Q ⊗ P_Q)`. -/
theorem replacementChannel3_majorizes {Q : Matrix Q1 Q1 ℂ} (hQ : IsDensityMatrix Q) :
    ∃ (P_Q : Matrix Q1 Q1 ℂ), IsDensityMatrix P_Q ∧ P_Q * P_Q = P_Q ∧
      ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ∀ {ρ : Matrix Q3 Q3 ℂ}, IsDensityMatrix ρ →
      ∀ (hL : (replacementChannel3 q Q ρ).IsHermitian)
        (hR : (replacementChannel3 q Q (kron3 P_Q P_Q P_Q)).IsHermitian),
        Majorizes hL hR := by
  obtain ⟨P_Q, hPQ_dm, hPQ_idem, hthm⟩ := all_order_symmetric_majorizes hQ
  refine ⟨P_Q, hPQ_dm, hPQ_idem, fun {q} hq0 hq1 {ρ} hρ hL hR => ?_⟩
  have h1q : 0 ≤ 1 - q := by linarith
  exact hthm (by positivity : 0 ≤ (1 - q) ^ 3)
    (by positivity : 0 ≤ q * (1 - q) ^ 2)
    (by positivity : 0 ≤ q ^ 2 * (1 - q))
    (by positivity : 0 ≤ q ^ 3) hρ hL hR

end Theorem11Part3AndCorollary12

/-! ### Proposition 6.1(1): Universal Multipartite Lin–Audenaert Operator Inequality -/

section LinAudenaert

variable {D1 D2 D3 : Type*} [Fintype D1] [Fintype D2] [Fintype D3]
variable [DecidableEq D1] [DecidableEq D2] [DecidableEq D3]

def trBip2 (ρ : Matrix (D1 × D2) (D1 × D2) ℂ) : Matrix D1 D1 ℂ :=
  Matrix.of fun i i' => ∑ j : D2, ρ (i, j) (i', j)

def trBip1 (ρ : Matrix (D1 × D2) (D1 × D2) ℂ) : Matrix D2 D2 ℂ :=
  Matrix.of fun j j' => ∑ i : D1, ρ (i, j) (i, j')

def embBip1 (A : Matrix D1 D1 ℂ) : Matrix (D1 × D2) (D1 × D2) ℂ :=
  Matrix.of fun (i, j) (i', j') => if j = j' then A i i' else 0

def embBip2 (B : Matrix D2 D2 ℂ) : Matrix (D1 × D2) (D1 × D2) ℂ :=
  Matrix.of fun (i, j) (i', j') => if i = i' then B j j' else 0

private lemma trBip2_psd {ρ : Matrix (D1 × D2) (D1 × D2) ℂ} (hρ : ρ.PosSemidef) :
    (trBip2 ρ).PosSemidef := by
  have h : trBip2 ρ = ∑ j : D2, ρ.submatrix (fun i => (i, j)) (fun i => (i, j)) := by
    ext i i'; simp [trBip2, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum Finset.univ fun j _ => hρ.submatrix _

lemma trBip2_density {ρ : Matrix (D1 × D2) (D1 × D2) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (trBip2 ρ) :=
  ⟨trBip2_psd hρ.1, by simpa [Matrix.trace, Matrix.diag_apply, trBip2, Fintype.sum_prod_type] using hρ.2⟩

/-- Pure-state helper for **Proposition 6.1(1)** via Bessel's inequality and Cauchy–Schwarz. -/
private lemma lin_audenaert_pure (ψ : D1 × D2 → ℂ) (hψ : ∑ x : D1 × D2, star (ψ x) * ψ x = 1) :
    let σ := Matrix.vecMulVec ψ (star ψ)
    (1 + σ - embBip1 (trBip2 σ) - embBip2 (trBip1 σ)).PosSemidef := by
  intro σ
  have hHerm : (1 + σ - embBip1 (trBip2 σ) - embBip2 (trBip1 σ)).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [σ, embBip1, embBip2, trBip1, trBip2, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_sub, star_add, star_sum, star_mul', star_star, Prod.mk.injEq]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [hi, hj, Ne.symm, mul_comm]
  have hρ1_psd : (trBip2 σ).PosSemidef := trBip2_psd (Matrix.posSemidef_vecMulVec_self_star ψ)
  let hρ1 := hρ1_psd.isHermitian
  have hUU : (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ)ᴴ * (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρ1.eigenvectorUnitary
  have hUUs : (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ) * (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hρ1.eigenvectorUnitary
  have hdiag : (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ)ᴴ * trBip2 σ *
      (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ) = diagonal (fun k => (hρ1.eigenvalues k : ℂ)) := by
    simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hρ1.conjStarAlgAut_star_eigenvectorUnitary
  have hspec : trBip2 σ = (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ) *
      diagonal (fun k => (hρ1.eigenvalues k : ℂ)) * (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hρ1.spectral_theorem
  have hp_nn : ∀ k, 0 ≤ hρ1.eigenvalues k := fun k => hρ1_psd.eigenvalues_nonneg k
  have hp_sum : ∑ k : D1, hρ1.eigenvalues k = 1 := by
    have h1 : (trBip2 σ).trace = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply, trBip2, σ, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, mul_comm] using hψ
    have h2 := re_trace_eq_sum_eigenvalues hρ1
    rw [h1, Complex.one_re] at h2; exact h2.symm
  generalize (hρ1.eigenvectorUnitary : Matrix D1 D1 ℂ) = U at hUU hUUs hdiag hspec
  generalize hρ1.eigenvalues = p at hdiag hspec hp_nn hp_sum
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun z => ?_⟩
  let φ : D1 → D2 → ℂ := fun k j => ∑ i : D1, star (U i k) * ψ (i, j)
  let w : D1 → D2 → ℂ := fun k j => ∑ i : D1, star (U i k) * z (i, j)
  have hφ_orth : ∀ k l : D1, ∑ j : D2, φ k j * star (φ l j) = if k = l then (p k : ℂ) else 0 := by
    intro k l
    have hkl := congr_fun (congr_fun hdiag k) l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hkl
    rw [← hkl]
    simp only [φ, trBip2, σ, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_sum, star_mul', star_star]
    have hst : ∀ j : D2,
        (∑ i : D1, star (U i k) * ψ (i, j)) * (∑ i' : D1, U i' l * star (ψ (i', j))) =
        ∑ i' : D1, ∑ i : D1, star (U i k) * (ψ (i, j) * star (ψ (i', j))) * U i' l := by
      intro j
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    refine (Finset.sum_congr rfl fun j _ => hst j).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i' _ => Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hrec : ∀ (f : D1 × D2 → ℂ) i j,
      f (i, j) = ∑ k : D1, U i k * ∑ i' : D1, star (U i' k) * f (i', j) := by
    intro f i j
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have h1 : ∑ k : D1, U i k * (star (U i k) * f (i, j)) =
          (∑ k : D1, U i k * star (U i k)) * f (i, j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      have hii := congr_fun (congr_fun hUUs i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
      rw [h1, hii, one_mul]
    · intro i' _ hne
      have h1 : ∑ k : D1, U i k * (star (U i' k) * f (i', j)) =
          (∑ k : D1, U i k * star (U i' k)) * f (i', j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      have hii' := congr_fun (congr_fun hUUs i) i'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne (Ne.symm hne)] at hii'
      rw [h1, hii', zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Compute the 3 quadratic-form pieces in the `U`-rotated coordinates `(w_k, φ_k)`
  have hinner_f : ∀ (f g : D1 × D2 → ℂ) (j j' : D2),
      (∑ i : D1, star (f (i, j)) * g (i, j')) =
      ∑ k : D1, star (∑ i : D1, star (U i k) * f (i, j)) * (∑ i : D1, star (U i k) * g (i, j')) := by
    intro f g j j'
    let x : D1 → ℂ := fun i => f (i, j)
    let y : D1 → ℂ := fun i => g (i, j')
    change star x ⬝ᵥ y = star (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ y)
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hUUs, Matrix.one_mulVec]
  have ht_I_ρ1 : (star z ⬝ᵥ ((1 - embBip1 (trBip2 σ)) *ᵥ z)).re =
      ∑ k : D1, (1 - p k) * ∑ j : D2, ‖w k j‖ ^ 2 := by
    have hspec1 : 1 - trBip2 σ = U * diagonal (fun k => ((1 - p k : ℝ) : ℂ)) * Uᴴ := by
      have h1 : (1 : Matrix D1 D1 ℂ) = U * (1 : Matrix D1 D1 ℂ) * Uᴴ := by simp [hUUs]
      calc 1 - trBip2 σ = U * (1 : Matrix D1 D1 ℂ) * Uᴴ - U * diagonal (fun k => (p k : ℂ)) * Uᴴ := by
              rw [← h1, ← hspec]
        _ = U * (1 - diagonal (fun k => (p k : ℂ))) * Uᴴ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * diagonal (fun k => ((1 - p k : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext k l; by_cases h : k = l <;> simp [h]
    have hEq : star z ⬝ᵥ ((1 - embBip1 (trBip2 σ)) *ᵥ z) =
        ∑ k : D1, ((1 - p k : ℝ) : ℂ) * ∑ j : D2, star (w k j) * w k j := by
      have h1 : 1 - embBip1 (D2 := D2) (trBip2 σ) = embBip1 (1 - trBip2 σ) := by
        ext ⟨i, j⟩ ⟨i', j'⟩
        simp only [embBip1, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
        by_cases hj : j = j' <;> simp [hj]
      rw [h1]
      simp only [dotProduct, mulVec, embBip1, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
      have hcol : ∀ i j,
          (∑ i' : D1, ∑ j' : D2, (if j = j' then (1 - trBip2 σ) i i' else 0) * z (i', j')) =
          ∑ i' : D1, (1 - trBip2 σ) i i' * z (i', j) := by
        intro i j
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; simp [Ne.symm hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hcol]
      simp only [hspec1, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]
      have hst : ∀ j : D2,
          (∑ i : D1, star (z (i, j)) *
            ∑ i' : D1, (∑ k : D1, U i k * ((1 - p k : ℝ) : ℂ) * star (U i' k)) * z (i', j)) =
          ∑ k : D1, ((1 - p k : ℝ) : ℂ) * (star (w k j) * w k j) := by
        intro j
        simp only [w, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        trans ∑ k : D1, ∑ i : D1, ∑ i' : D1,
            ((1 - p k : ℝ) : ℂ) * (U i k * star (z (i, j)) * (star (U i' k) * z (i', j)))
        · refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
      simp_rw [hst]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    rw [hEq, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have ht_σ : (star z ⬝ᵥ (σ *ᵥ z)).re = ‖∑ k : D1, star (φ k) ⬝ᵥ w k‖ ^ 2 := by
    have hdot : star ψ ⬝ᵥ z = ∑ k : D1, star (φ k) ⬝ᵥ w k := by
      simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have : ∀ j : D2, (∑ i : D1, star (ψ (i, j)) * z (i, j)) = ∑ k : D1, star (φ k j) * w k j :=
        fun j => hinner_f ψ z j j
      simp_rw [this]; exact Finset.sum_comm
    have hq : star z ⬝ᵥ (σ *ᵥ z) = star (star ψ ⬝ᵥ z) * (star ψ ⬝ᵥ z) := by
      simp only [σ, dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
        star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hq, hdot, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have ht_ρ2 : (star z ⬝ᵥ (embBip2 (trBip1 σ) *ᵥ z)).re =
      ∑ k : D1, ∑ l : D1, ‖star (φ l) ⬝ᵥ w k‖ ^ 2 := by
    have hEq : star z ⬝ᵥ (embBip2 (trBip1 σ) *ᵥ z) =
        ∑ k : D1, ∑ l : D1, star (star (φ l) ⬝ᵥ w k) * (star (φ l) ⬝ᵥ w k) := by
      have hρ2_eq : ∀ j j' : D2, trBip1 σ j j' = ∑ l : D1, φ l j * star (φ l j') := fun j j' => by
        simp only [trBip1, σ, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        have := hinner_f ψ ψ j' j
        simpa [φ, mul_comm] using this
      simp only [dotProduct, mulVec, embBip2, Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
      have hcol : ∀ i j,
          (∑ i' : D1, ∑ j' : D2, (if i = i' then trBip1 σ j j' else 0) * z (i', j')) =
          ∑ j' : D2, trBip1 σ j j' * z (i, j') := by
        intro i j
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; simp [Ne.symm hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hcol, hρ2_eq]
      calc ∑ i : D1, ∑ j : D2, star (z (i, j)) * ∑ j' : D2, (∑ l : D1, φ l j * star (φ l j')) * z (i, j')
          = ∑ l : D1, ∑ j : D2, ∑ j' : D2, (φ l j * star (φ l j')) * ∑ i : D1, star (z (i, j)) * z (i, j') := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              conv_lhs =>
                enter [2, i, 2, j]
                rw [Finset.sum_comm]
              conv_lhs =>
                enter [2, i]
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ l : D1, ∑ j : D2, ∑ j' : D2, (φ l j * star (φ l j')) * ∑ k : D1, star (w k j) * w k j' := by
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun j' _ => ?_
              rw [hinner_f z z j j']
        _ = ∑ k : D1, ∑ l : D1,
              (∑ j : D2, star (w k j) * φ l j) * (∑ j' : D2, star (φ l j') * w k j') := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              conv_lhs =>
                enter [2, l, 2, j]
                rw [Finset.sum_comm]
              conv_lhs =>
                enter [2, l]
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
        _ = ∑ k : D1, ∑ l : D1, star (star (φ l) ⬝ᵥ w k) * (star (φ l) ⬝ᵥ w k) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              congr 1; simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [hEq, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  -- Now prove `(star z ⬝ᵥ ((1 + σ - embBip1 (trBip2 σ) - embBip2 (trBip1 σ)) *ᵥ z)).re ≥ 0`
  have hre_nonneg : 0 ≤ (star z ⬝ᵥ ((1 + σ - embBip1 (trBip2 σ) - embBip2 (trBip1 σ)) *ᵥ z)).re := by
    have hsplit : (star z ⬝ᵥ ((1 + σ - embBip1 (trBip2 σ) - embBip2 (trBip1 σ)) *ᵥ z)).re =
        (star z ⬝ᵥ ((1 - embBip1 (trBip2 σ)) *ᵥ z)).re +
        (star z ⬝ᵥ (σ *ᵥ z)).re - (star z ⬝ᵥ (embBip2 (trBip1 σ) *ᵥ z)).re := by
      have h1 : 1 + σ - embBip1 (trBip2 σ) - embBip2 (trBip1 σ) =
          (1 - embBip1 (trBip2 σ)) + σ - embBip2 (trBip1 σ) := by abel
      rw [h1, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
        Complex.sub_re, Complex.add_re]
    rw [hsplit, ht_I_ρ1, ht_σ, ht_ρ2]
    let Dpos := Finset.univ.filter fun l : D1 => 0 < p l
    have hφ_zero : ∀ l : D1, p l = 0 → ∀ j : D2, φ l j = 0 := by
      intro l hl0 j
      have hsum0 := hφ_orth l l; rw [if_pos rfl, hl0] at hsum0
      have hre0 : ∑ j' : D2, ‖φ l j'‖ ^ 2 = 0 := by
        have h := congrArg Complex.re hsum0
        simp only [Complex.ofReal_zero, Complex.zero_re, Complex.re_sum] at h
        convert h using 1; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).mp hre0 j (Finset.mem_univ j)))
    -- Normalized orthonormal basis `e_l = φ_l / √(p_l)` for `l ∈ Dpos`
    let e : D1 → D2 → ℂ := fun l j => φ l j / (Real.sqrt (p l) : ℂ)
    have he1 : ∀ l ∈ Dpos, star (e l) ⬝ᵥ e l = 1 := by
      intro l hl
      have hlp : 0 < p l := (Finset.mem_filter.mp hl).2
      have h1 : star (e l) ⬝ᵥ e l =
          (∑ j : D2, φ l j * star (φ l j)) / ((Real.sqrt (p l) : ℂ) * (Real.sqrt (p l) : ℂ)) := by
        simp only [e, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def, Complex.conj_ofReal,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsq : (Real.sqrt (p l) : ℂ) * (Real.sqrt (p l) : ℂ) = (p l : ℂ) := by
        exact_mod_cast (by rw [← sq]; exact Real.sq_sqrt hlp.le)
      rw [h1, hφ_orth l l, if_pos rfl, hsq]
      exact div_self (Complex.ofReal_ne_zero.mpr hlp.ne')
    have he0 : ∀ l ∈ Dpos, ∀ l' ∈ Dpos, l ≠ l' → star (e l) ⬝ᵥ e l' = 0 := by
      intro l _ l' _ hne
      have h1 : star (e l) ⬝ᵥ e l' =
          (∑ j : D2, φ l' j * star (φ l j)) / ((Real.sqrt (p l) : ℂ) * (Real.sqrt (p l') : ℂ)) := by
        simp only [e, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def, Complex.conj_ofReal,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hφ_orth l' l, if_neg (Ne.symm hne), zero_div]
    -- Define `c k l = star (e l) ⬝ᵥ w k` (so `star (φ l) ⬝ᵥ w k = √(p l) * c k l` for `l ∈ Dpos`)
    let c : D1 → D1 → ℂ := fun k l => if l ∈ Dpos then star (e l) ⬝ᵥ w k else 0
    have hφw_eq : ∀ k l : D1, star (φ l) ⬝ᵥ w k = (Real.sqrt (p l) : ℂ) * c k l := by
      intro k l
      by_cases hl : l ∈ Dpos
      · have hlp : 0 < p l := (Finset.mem_filter.mp hl).2
        have hne : (Real.sqrt (p l) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hlp).ne'
        simp only [c, hl, ↓reduceIte, e, dotProduct, Pi.star_apply, star_div₀, RCLike.star_def,
          Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
      · have hl0 : p l = 0 := le_antisymm (not_lt.mp (by simpa [Dpos] using hl)) (hp_nn l)
        simp [c, hl, dotProduct, hφ_zero l hl0]
    have hnorm_φw : ∀ k l : D1, ‖star (φ l) ⬝ᵥ w k‖ ^ 2 = p l * ‖c k l‖ ^ 2 := fun k l => by
      rw [hφw_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hp_nn l)]
    have hbessel : ∀ k : D1, ∑ l : D1, ‖c k l‖ ^ 2 ≤ ∑ j : D2, ‖w k j‖ ^ 2 := by
      intro k
      have h1 : ∑ l : D1, ‖c k l‖ ^ 2 = ∑ l ∈ Dpos, ‖star (e l) ⬝ᵥ w k‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : D1 => l ∈ Dpos)]
        have hz : ∑ l ∈ Finset.univ.filter (fun l : D1 => l ∉ Dpos), ‖c k l‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun l hl => by simp [c, (Finset.mem_filter.mp hl).2]
        rw [hz, add_zero]
        have hf : Finset.univ.filter (fun l : D1 => l ∈ Dpos) = Dpos := by ext l; simp
        rw [hf]
        exact Finset.sum_congr rfl fun l hl => by simp [c, hl]
      rw [h1]
      exact bessel_orthonormal Dpos e (w k) he1 he0
    have hp_le1 : ∀ k : D1, p k ≤ 1 := fun k => by
      rw [← hp_sum]; exact Finset.single_le_sum (fun i _ => hp_nn i) (Finset.mem_univ k)
    -- Step 1: Lower bound `∑ (1 - p k) ‖w k‖² - ∑∑ p l ‖c k l‖²` by Bessel
    have hstep1 : ∑ k : D1, (1 - 2 * p k) * ‖c k k‖ ^ 2 ≤
        (∑ k : D1, (1 - p k) * ∑ j : D2, ‖w k j‖ ^ 2) - ∑ k : D1, ∑ l : D1, ‖star (φ l) ⬝ᵥ w k‖ ^ 2 := by
      simp_rw [hnorm_φw]
      have hbes_sum : ∑ k : D1, (1 - p k) * ∑ l : D1, ‖c k l‖ ^ 2 ≤
          ∑ k : D1, (1 - p k) * ∑ j : D2, ‖w k j‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbessel k) (by linarith [hp_le1 k])
      have hdiff : (∑ k : D1, (1 - p k) * ∑ l : D1, ‖c k l‖ ^ 2) -
          ∑ k : D1, ∑ l : D1, p l * ‖c k l‖ ^ 2 =
          ∑ k : D1, ∑ l : D1, (1 - p k - p l) * ‖c k l‖ ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hoff_nn : ∑ k : D1, (1 - 2 * p k) * ‖c k k‖ ^ 2 ≤
          ∑ k : D1, ∑ l : D1, (1 - p k - p l) * ‖c k l‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hdiag_t : (1 - p k - p k) * ‖c k k‖ ^ 2 = (1 - 2 * p k) * ‖c k k‖ ^ 2 := by ring
        rw [hdiag_t]
        have hrest : 0 ≤ ∑ l ∈ Finset.univ.erase k, (1 - p k - p l) * ‖c k l‖ ^ 2 := by
          refine Finset.sum_nonneg fun l hl => ?_
          have hne : l ≠ k := Finset.ne_of_mem_erase hl
          have hpair : p k + p l ≤ 1 := by
            rw [← hp_sum]
            have hsub : ({k, l} : Finset D1) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hp_nn i
            rwa [Finset.sum_pair (Ne.symm hne)] at this
          exact mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      linarith
    -- Step 2: Prove `0 ≤ ∑ k, (1 - 2 p k) ‖x k‖² + ‖∑ k, √(p k) x k‖²` for `x k := c k k`!
    let x : D1 → ℂ := fun k => c k k
    have hdiag_nn : 0 ≤ (∑ k : D1, (1 - 2 * p k) * ‖x k‖ ^ 2) +
        ‖∑ k : D1, (Real.sqrt (p k) : ℂ) * x k‖ ^ 2 := by
      by_cases hall : ∀ k : D1, p k ≤ 1 / 2
      · have h1 : 0 ≤ ∑ k : D1, (1 - 2 * p k) * ‖x k‖ ^ 2 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [hall k]) (sq_nonneg _)
        have h2 : 0 ≤ ‖∑ k : D1, (Real.sqrt (p k) : ℂ) * x k‖ ^ 2 := sq_nonneg _
        linarith
      · push Not at hall
        obtain ⟨k0, hk0⟩ := hall
        have hp_k0_le1 : p k0 ≤ 1 := hp_le1 k0
        -- If `p k0 = 1`, all other `p k = 0`, so the sum is `(1-2)|x k0|² + |x k0|² + ∑_{k≠k0} |x k|² ≥ 0`
        by_cases hk0_1 : p k0 = 1
        · have hrest0 : ∀ k : D1, k ≠ k0 → p k = 0 := fun k hne => by
            have hsum_er : ∑ l ∈ Finset.univ.erase k0, p l = 0 := by
              have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k0); linarith
            exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hp_nn l).mp hsum_er k
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
          have hsum_x : ∑ k : D1, (Real.sqrt (p k) : ℂ) * x k = x k0 := by
            rw [Finset.sum_eq_single k0]
            · simp [hk0_1]
            · intro k _ hne; simp [hrest0 k hne]
            · intro h; exact absurd (Finset.mem_univ k0) h
          rw [hsum_x, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
          have hrest_nn : 0 ≤ ∑ k ∈ Finset.univ.erase k0, (1 - 2 * p k) * ‖x k‖ ^ 2 :=
            Finset.sum_nonneg fun k hk => by
              rw [hrest0 k (Finset.ne_of_mem_erase hk)]; positivity
          rw [hk0_1]; linarith
        · -- Active case `1/2 < p k0 < 1`: exact 2-line Cauchy–Schwarz identity from equation (529)!
          have hp_k0_lt1 : p k0 < 1 := lt_of_le_of_ne hp_k0_le1 hk0_1
          let d1 : ℝ := 2 * p k0 - 1
          have hd1_pos : 0 < d1 := by dsimp [d1]; linarith
          have h1mp : 0 < 1 - p k0 := by linarith
          let y : ℂ := ∑ k ∈ Finset.univ.erase k0, (Real.sqrt (p k) : ℂ) * x k
          have hsplit_sum : ∑ k : D1, (Real.sqrt (p k) : ℂ) * x k =
              (Real.sqrt (p k0) : ℂ) * x k0 + y :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ k0)).symm
          have hrest_d : ∀ k ∈ Finset.univ.erase k0, d1 ≤ 1 - 2 * p k := fun k hk => by
            have hne : k ≠ k0 := Finset.ne_of_mem_erase hk
            have hpair : p k0 + p k ≤ 1 := by
              rw [← hp_sum]
              have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k0, k} : Finset D1))
                fun i _ _ => hp_nn i
              rwa [Finset.sum_pair (Ne.symm hne)] at this
            dsimp [d1]; linarith
          have hsum_pk : ∑ k ∈ Finset.univ.erase k0, p k = 1 - p k0 := by
            have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k0); linarith
          have hcs_y : ‖y‖ ^ 2 ≤ (∑ k ∈ Finset.univ.erase k0, (1 - 2 * p k) * ‖x k‖ ^ 2) *
              ((1 - p k0) / d1) := by
            have htri : ‖y‖ ≤ ∑ k ∈ Finset.univ.erase k0,
                (Real.sqrt (1 - 2 * p k) * ‖x k‖) * (Real.sqrt (p k) / Real.sqrt (1 - 2 * p k)) := by
              calc ‖y‖ ≤ ∑ k ∈ Finset.univ.erase k0, ‖(Real.sqrt (p k) : ℂ) * x k‖ := norm_sum_le _ _
                _ = ∑ k ∈ Finset.univ.erase k0,
                      (Real.sqrt (1 - 2 * p k) * ‖x k‖) * (Real.sqrt (p k) / Real.sqrt (1 - 2 * p k)) := by
                      refine Finset.sum_congr rfl fun k hk => ?_
                      have hdk : 0 < 1 - 2 * p k := lt_of_lt_of_le hd1_pos (hrest_d k hk)
                      have hne : Real.sqrt (1 - 2 * p k) ≠ 0 := (Real.sqrt_pos.mpr hdk).ne'
                      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
                      field_simp
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k0)
              (fun k => Real.sqrt (1 - 2 * p k) * ‖x k‖)
              (fun k => Real.sqrt (p k) / Real.sqrt (1 - 2 * p k))
            have h1 : (∑ k ∈ Finset.univ.erase k0, (Real.sqrt (1 - 2 * p k) * ‖x k‖) ^ 2) =
                ∑ k ∈ Finset.univ.erase k0, (1 - 2 * p k) * ‖x k‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hdk : 0 ≤ 1 - 2 * p k := le_trans hd1_pos.le (hrest_d k hk)
              rw [mul_pow, Real.sq_sqrt hdk]
            have h2 : (∑ k ∈ Finset.univ.erase k0, (Real.sqrt (p k) / Real.sqrt (1 - 2 * p k)) ^ 2) ≤
                (1 - p k0) / d1 := by
              calc ∑ k ∈ Finset.univ.erase k0, (Real.sqrt (p k) / Real.sqrt (1 - 2 * p k)) ^ 2
                  = ∑ k ∈ Finset.univ.erase k0, p k / (1 - 2 * p k) := by
                      refine Finset.sum_congr rfl fun k hk => ?_
                      have hdk : 0 ≤ 1 - 2 * p k := le_trans hd1_pos.le (hrest_d k hk)
                      rw [div_pow, Real.sq_sqrt (hp_nn k), Real.sq_sqrt hdk]
                _ ≤ ∑ k ∈ Finset.univ.erase k0, p k / d1 :=
                      Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_left (hp_nn k) hd1_pos (hrest_d k hk)
                _ = (1 - p k0) / d1 := by rw [← Finset.sum_div, hsum_pk]
            rw [h1] at hcs
            have hnn_sum : 0 ≤ ∑ k ∈ Finset.univ.erase k0, (1 - 2 * p k) * ‖x k‖ ^ 2 :=
              Finset.sum_nonneg fun k hk => mul_nonneg (le_trans hd1_pos.le (hrest_d k hk)) (sq_nonneg _)
            have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _
            exact le_trans (by nlinarith) (le_trans hcs (mul_le_mul_of_nonneg_left h2 hnn_sum))
          have hrest_ge : (d1 / (1 - p k0)) * ‖y‖ ^ 2 ≤
              ∑ k ∈ Finset.univ.erase k0, (1 - 2 * p k) * ‖x k‖ ^ 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ h1mp]
            have hmul := mul_le_mul_of_nonneg_left hcs_y hd1_pos.le
            have : d1 * ((∑ k ∈ Finset.univ.erase k0, (1 - 2 * p k) * ‖x k‖ ^ 2) * ((1 - p k0) / d1)) =
                (∑ k ∈ Finset.univ.erase k0, (1 - 2 * p k) * ‖x k‖ ^ 2) * (1 - p k0) := by
              field_simp
            linarith
          -- Exact completion-of-square identity (equation 529 of the paper)
          let z0 : ℂ := y + (((1 - p k0) / Real.sqrt (p k0) : ℝ) : ℂ) * x k0
          have hpk0_pos : 0 < p k0 := by linarith
          have hsqrt_ne : Real.sqrt (p k0) ≠ 0 := (Real.sqrt_pos.mpr hpk0_pos).ne'
          have hcomp : -d1 * ‖x k0‖ ^ 2 + (d1 / (1 - p k0)) * ‖y‖ ^ 2 +
              ‖(Real.sqrt (p k0) : ℂ) * x k0 + y‖ ^ 2 =
              (p k0 / (1 - p k0)) * ‖z0‖ ^ 2 := by
            -- Expand `‖a + b‖² = ‖a‖² + ‖b‖² + 2 (a * star b).re` on both sides
            have hnorm_add : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * star v).re := by
              intro u v
              have h : ((‖u + v‖ ^ 2 : ℝ) : ℂ) = (u + v) * star (u + v) := by
                rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              have hre := congrArg Complex.re h
              simp only [Complex.ofReal_re, star_add, add_mul, mul_add, Complex.add_re] at hre
              have hu : (u * star u).re = ‖u‖ ^ 2 := by
                rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
              have hv : (v * star v).re = ‖v‖ ^ 2 := by
                rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
              have huv : (v * star u).re = (u * star v).re := by
                have := congrArg Complex.re (show star (u * star v) = v * star u by
                  simp [star_mul', mul_comm])
                simpa using this.symm
              linarith
            rw [hnorm_add, hnorm_add]
            have h1 : ‖(Real.sqrt (p k0) : ℂ) * x k0‖ ^ 2 = p k0 * ‖x k0‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                mul_pow, Real.sq_sqrt hpk0_pos.le]
            have h2 : ‖(((1 - p k0) / Real.sqrt (p k0) : ℝ) : ℂ) * x k0‖ ^ 2 =
                ((1 - p k0) ^ 2 / p k0) * ‖x k0‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (div_nonneg h1mp.le (Real.sqrt_nonneg _)),
                mul_pow, div_pow, Real.sq_sqrt hpk0_pos.le]
            have h3 : ((Real.sqrt (p k0) : ℂ) * x k0 * star y).re =
                Real.sqrt (p k0) * (x k0 * star y).re := by
              rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have h4 : (y * star ((((1 - p k0) / Real.sqrt (p k0) : ℝ) : ℂ) * x k0)).re =
                ((1 - p k0) / Real.sqrt (p k0)) * (x k0 * star y).re := by
              have hst : y * star ((((1 - p k0) / Real.sqrt (p k0) : ℝ) : ℂ) * x k0) =
                  (((1 - p k0) / Real.sqrt (p k0) : ℝ) : ℂ) * (y * star (x k0)) := by
                rw [star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
              rw [hst, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              congr 1
              have := congrArg Complex.re (show star (x k0 * star y) = y * star (x k0) by
                simp [star_mul', mul_comm])
              simpa using this.symm
            rw [h1, h2, h3, h4]
            have hsq : Real.sqrt (p k0) ^ 2 = p k0 := Real.sq_sqrt hpk0_pos.le
            dsimp [d1]
            have h1mp_ne : 1 - p k0 ≠ 0 := h1mp.ne'
            have hpk0_ne : p k0 ≠ 0 := hpk0_pos.ne'
            field_simp
            linear_combination (2 * (1 - p k0) * (x k0 * (starRingEnd ℂ) y).re) * hsq
          rw [hsplit_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
          have hnn_rhs : 0 ≤ (p k0 / (1 - p k0)) * ‖z0‖ ^ 2 := by positivity
          have hk0_term : (1 - 2 * p k0) * ‖x k0‖ ^ 2 = -d1 * ‖x k0‖ ^ 2 := by dsimp [d1]; ring
          linarith
    have hsum_eq : ∑ k : D1, star (φ k) ⬝ᵥ w k = ∑ k : D1, (Real.sqrt (p k) : ℂ) * x k :=
      Finset.sum_congr rfl fun k _ => hφw_eq k k
    rw [hsum_eq]; linarith
  have him0 : (star z ⬝ᵥ ((1 + σ - embBip1 (trBip2 σ) - embBip2 (trBip1 σ)) *ᵥ z)).im = 0 := by
    exact hHerm.im_star_dotProduct_mulVec_self z
  exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him0.symm⟩

/-- **Proposition 6.1(1) (Bipartite Lin–Audenaert Operator Inequality, arbitrary dimensions)**:
for arbitrary finite dimensions `D₁, D₂` and every density matrix `ρ ∈ D(D₁ × D₂)`,
`I + ρ ⪰ ρ₁ ⊗ I₂ + I₁ ⊗ ρ₂`. -/
theorem lin_audenaert_bipartite {ρ : Matrix (D1 × D2) (D1 × D2) ℂ} (hρ : IsDensityMatrix ρ) :
    (1 + ρ - embBip1 (trBip2 ρ) - embBip2 (trBip1 ρ)).PosSemidef := by
  let hH := hρ.1.isHermitian
  let p : D1 × D2 → ℝ := hH.eigenvalues
  have hp_nn : ∀ a, 0 ≤ p a := fun a => hρ.1.eigenvalues_nonneg a
  have hp_sum : ∑ a : D1 × D2, p a = 1 := by
    have h := re_trace_eq_sum_eigenvalues hH; rw [hρ.2, Complex.one_re] at h; exact h.symm
  let ψ : (D1 × D2) → (D1 × D2) → ℂ := fun a => ⇑(hH.eigenvectorBasis a)
  have hψ_norm : ∀ a, ∑ x : D1 × D2, star (ψ a x) * ψ a x = 1 := fun a => by
    have h := hH.eigenvectorBasis.orthonormal.1 a
    have h1 : star (ψ a) ⬝ᵥ ψ a = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, h]
      simp
    simpa [dotProduct] using h1
  have hρ_eq : ρ = ∑ a : D1 × D2, p a • Matrix.vecMulVec (ψ a) (star (ψ a)) := by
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
  have hlin : 1 + ρ - embBip1 (trBip2 ρ) - embBip2 (trBip1 ρ) =
      ∑ a : D1 × D2, p a •
        (1 + Matrix.vecMulVec (ψ a) (star (ψ a)) -
         embBip1 (trBip2 (Matrix.vecMulVec (ψ a) (star (ψ a)))) -
         embBip2 (trBip1 (Matrix.vecMulVec (ψ a) (star (ψ a))))) := by
    rw [hρ_eq]
    have hpc : (∑ a : D1 × D2, (p a : ℂ)) = 1 := by exact_mod_cast hp_sum
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [embBip1, embBip2, trBip1, trBip2, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a : D1 × D2, (p a : ℂ) * if (i, j) = (i', j') then 1 else 0) =
        if (i, j) = (i', j') then 1 else 0 := by split_ifs <;> simp [hpc]
    have h2 : (∑ a : D1 × D2, (p a : ℂ) *
        if j = j' then ∑ j0 : D2, Matrix.vecMulVec (ψ a) (star (ψ a)) (i, j0) (i', j0) else 0) =
        if j = j' then ∑ j0 : D2, ∑ a : D1 × D2,
          (p a : ℂ) * Matrix.vecMulVec (ψ a) (star (ψ a)) (i, j0) (i', j0) else 0 := by
      split_ifs
      · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      · simp
    have h3 : (∑ a : D1 × D2, (p a : ℂ) *
        if i = i' then ∑ i0 : D1, Matrix.vecMulVec (ψ a) (star (ψ a)) (i0, j) (i0, j') else 0) =
        if i = i' then ∑ i0 : D1, ∑ a : D1 × D2,
          (p a : ℂ) * Matrix.vecMulVec (ψ a) (star (ψ a)) (i0, j) (i0, j') else 0 := by
      split_ifs
      · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      · simp
    rw [h1, h2, h3]
  rw [hlin]
  exact Matrix.posSemidef_sum Finset.univ fun a _ =>
    (lin_audenaert_pure (ψ a) (hψ_norm a)).smul (hp_nn a)

/-- **Proposition 6.1(1) (Tripartite Lin–Audenaert Inequality, arbitrary dimensions)**:
for arbitrary finite dimensions `D₁, D₂, D₃` and every density matrix `ρ ∈ D(D₁ × D₂ × D₃)`,
`2 I + ρ ⪰ ρ₁ ⊗ I₂₃ + I₁ ⊗ ρ₂ ⊗ I₃ + I₁₂ ⊗ ρ₃`. -/
theorem lin_audenaert_tripartite {ρ : Matrix ((D1 × D2) × D3) ((D1 × D2) × D3) ℂ}
    (hρ : IsDensityMatrix ρ) :
    let ρ12 := trBip2 ρ
    let ρ1 := trBip2 ρ12
    let ρ2 := trBip1 ρ12
    let ρ3 := trBip1 ρ
    ((2 : ℂ) • (1 : Matrix ((D1 × D2) × D3) ((D1 × D2) × D3) ℂ) + ρ -
      embBip1 (embBip1 ρ1) - embBip1 (embBip2 ρ2) - embBip2 ρ3).PosSemidef := by
  intro ρ12 ρ1 ρ2 ρ3
  have h12_dm : IsDensityMatrix ρ12 := trBip2_density hρ
  have houter := lin_audenaert_bipartite hρ
  have hinner_12 := lin_audenaert_bipartite h12_dm
  have hinner : (embBip1 (D2 := D3) (1 + ρ12 - embBip1 ρ1 - embBip2 ρ2)).PosSemidef := by
    have hEq : embBip1 (D2 := D3) (1 + ρ12 - embBip1 ρ1 - embBip2 ρ2) =
        (1 + ρ12 - embBip1 ρ1 - embBip2 ρ2) ⊗ₖ (1 : Matrix D3 D3 ℂ) := by
      ext ⟨a, k⟩ ⟨b, k'⟩
      simp only [embBip1, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h : k = k' <;> simp [h]
    rw [hEq]; exact hinner_12.kronecker Matrix.PosSemidef.one
  have hsum : (2 : ℂ) • (1 : Matrix ((D1 × D2) × D3) ((D1 × D2) × D3) ℂ) + ρ -
      embBip1 (embBip1 ρ1) - embBip1 (embBip2 ρ2) - embBip2 ρ3 =
      (1 + ρ - embBip1 ρ12 - embBip2 ρ3) + embBip1 (1 + ρ12 - embBip1 ρ1 - embBip2 ρ2) := by
    ext ⟨a, k⟩ ⟨b, k'⟩
    simp only [embBip1, embBip2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hk : k = k' <;> by_cases hab : a = b <;> simp [hk, hab] <;> ring
  rw [hsum]; exact houter.add hinner

end LinAudenaert

/-! ### Theorem 6.2: Exact Reference-Assisted `n = 2` Majorization in Arbitrary Dimensions -/

section Theorem62RefAssistedN2

variable {R D1 D2 : Type*} [Fintype R] [Fintype D1] [Fintype D2]
variable [DecidableEq R] [DecidableEq D1] [DecidableEq D2]

/-- Reference-assisted two-use depolarizing channel `(id_R ⊗ D_{q₁,d₁} ⊗ D_{q₂,d₂})(ρ)`. -/
noncomputable def refDepol2 (q1 q2 : ℝ) (ρ : Matrix (R × D1 × D2) (R × D1 × D2) ℂ) :
    Matrix (R × D1 × D2) (R × D1 × D2) ℂ :=
  ((1 - q1) * (1 - q2) / ((Fintype.card D1 : ℝ) * (Fintype.card D2 : ℝ))) • embedR_I12 (trSys12 ρ) +
  (q1 * (1 - q2) / (Fintype.card D2 : ℝ)) • embedR1_I2 (trSys2 ρ) +
  ((1 - q1) * q2 / (Fintype.card D1 : ℝ)) • embedR2_I1 (trSys1 ρ) +
  (q1 * q2) • ρ

/-- Product pure state `|r0, i0, j0⟩⟨r0, i0, j0|` on `R × D1 × D2`. -/
def projR12 (r0 : R) (i0 : D1) (j0 : D2) : Matrix (R × D1 × D2) (R × D1 × D2) ℂ :=
  diagonal (fun x => if x = (r0, i0, j0) then (1 : ℂ) else 0)

/-- Priority rank for simultaneous descending ordering in Theorem 6.2 (`c1 ≥ c2` case). -/
def refRank (r0 : R) (i0 : D1) (j0 : D2) : R × D1 × D2 → ℕ
  | (r, i, j) =>
    if r ≠ r0 then 4
    else if i = i0 ∧ j = j0 then 0
    else if i = i0 then 1
    else if j = j0 then 2
    else 3

set_option maxHeartbeats 1000000 in
/-- Helper: `c1 ≥ c2` case of **Theorem 6.2**. -/
private lemma ref_assisted_n2_ge (r0 : R) (i0 : D1) (j0 : D2)
    {q1 q2 : ℝ} (hq1l : 0 ≤ q1) (hq1u : q1 ≤ 1) (hq2l : 0 ≤ q2) (hq2u : q2 ≤ 1)
    (hc : (1 - q1) * q2 / (Fintype.card D1 : ℝ) ≤ q1 * (1 - q2) / (Fintype.card D2 : ℝ))
    {ρ : Matrix (R × D1 × D2) (R × D1 × D2) ℂ} (hρ : IsDensityMatrix ρ)
    (hL : (refDepol2 q1 q2 ρ).IsHermitian)
    (hR : (refDepol2 q1 q2 (projR12 r0 i0 j0)).IsHermitian) :
    Majorizes hL hR := by
  have hd1_pos : (0 : ℝ) < (Fintype.card D1 : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i0⟩)
  have hd2_pos : (0 : ℝ) < (Fintype.card D2 : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j0⟩)
  let c0 := (1 - q1) * (1 - q2) / ((Fintype.card D1 : ℝ) * (Fintype.card D2 : ℝ))
  let c1 := q1 * (1 - q2) / (Fintype.card D2 : ℝ)
  let c2 := (1 - q1) * q2 / (Fintype.card D1 : ℝ)
  let c3 := q1 * q2
  have hc0 : 0 ≤ c0 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hd1_pos hd2_pos).le
  have hc12 : 0 ≤ c1 - c2 := by dsimp [c1, c2]; linarith
  have hc2 : 0 ≤ c2 := div_nonneg (mul_nonneg (by linarith) hq2l) hd1_pos.le
  have hc3 : 0 ≤ c3 := mul_nonneg hq1l hq2l
  -- Common descending ordering `σ` sorting `refRank` in non-decreasing order via `Tuple.sort`!
  let e0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (R × D1 × D2)))
  let σ : Fin (Fintype.card (R × D1 × D2)) ≃ R × D1 × D2 :=
    (Tuple.sort (refRank r0 i0 j0 ∘ e0)).trans e0
  have hmono_rank : Monotone (refRank r0 i0 j0 ∘ σ) := Tuple.monotone_sort (refRank r0 i0 j0 ∘ e0)
  -- Marginal density matrix proofs
  have htr12_dm : IsDensityMatrix (trSys12 ρ) := by
    have he : trSys12 ρ = trBip2 ρ := by ext r s; simp [trSys12, trBip2, Fintype.sum_prod_type]
    rw [he]; exact trBip2_density hρ
  have htr1_dm : IsDensityMatrix (trSys1 ρ) := by
    refine ⟨?_, ?_⟩
    · have he : trSys1 ρ = ∑ i : D1, ρ.submatrix (fun x : R × D2 => (x.1,i,x.2)) (fun x => (x.1,i,x.2)) := by
        ext x y; simp [trSys1, Matrix.sum_apply]
      rw [he]; exact Matrix.posSemidef_sum Finset.univ fun i _ => hρ.1.submatrix _
    · rw [← hρ.2]; simp only [Matrix.trace, Matrix.diag_apply, trSys1, Matrix.of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
  have htr2_dm : IsDensityMatrix (trSys2 ρ) := by
    refine ⟨?_, ?_⟩
    · have he : trSys2 ρ = ∑ j : D2, ρ.submatrix (fun x : R × D1 => (x.1,x.2,j)) (fun x => (x.1,x.2,j)) := by
        ext x y; simp [trSys2, Matrix.sum_apply]
      rw [he]; exact Matrix.posSemidef_sum Finset.univ fun j _ => hρ.1.submatrix _
    · simpa [Matrix.trace, Matrix.diag_apply, trSys2, Fintype.sum_prod_type] using hρ.2
  -- PSD helpers for `embedR_I12`, `embedR1_I2`, `embedR2_I1`
  have hembR_psd : ∀ {A : Matrix R R ℂ}, A.PosSemidef → (embedR_I12 (D1 := D1) (D2 := D2) A).PosSemidef := by
    intro A hA
    have hEq : embedR_I12 (D1 := D1) (D2 := D2) A = A ⊗ₖ (1 : Matrix (D1 × D2) (D1 × D2) ℂ) := by
      ext ⟨r, i, j⟩ ⟨r', i', j'⟩
      simp only [embedR_I12, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : i = i' ∧ j = j' <;> simp [h]
    rw [hEq]; exact hA.kronecker Matrix.PosSemidef.one
  have hembR1_psd : ∀ {A : Matrix (R × D1) (R × D1) ℂ}, A.PosSemidef →
      (embedR1_I2 (D2 := D2) A).PosSemidef := by
    intro A hA
    let f : R × D1 × D2 → (R × D1) × D2 := fun (r,i,j) => ((r,i),j)
    have he : embedR1_I2 A = (A ⊗ₖ (1 : Matrix D2 D2 ℂ)).submatrix f f := by
      ext ⟨r,i,j⟩ ⟨s,i',j'⟩; by_cases h : j = j' <;> simp [embedR1_I2, f, Matrix.one_apply, h]
    rw [he]; exact (hA.kronecker Matrix.PosSemidef.one).submatrix f
  have hembR2_psd : ∀ {A : Matrix (R × D2) (R × D2) ℂ}, A.PosSemidef →
      (embedR2_I1 (D1 := D1) A).PosSemidef := by
    intro A hA
    let f : R × D1 × D2 → (R × D2) × D1 := fun (r,i,j) => ((r,j),i)
    have he : embedR2_I1 A = (A ⊗ₖ (1 : Matrix D1 D1 ℂ)).submatrix f f := by
      ext ⟨r,i,j⟩ ⟨s,i',j'⟩; by_cases h : i = i' <;> simp [embedR2_I1, f, Matrix.one_apply, h]
    rw [he]; exact (hA.kronecker Matrix.PosSemidef.one).submatrix f
  -- Four building-block majorizations against diagonal functions of `refRank`
  let d0 : R × D1 × D2 → ℝ := fun x => if x.1 = r0 then 1 else 0
  let d1 : R × D1 × D2 → ℝ := fun x => if x.1 = r0 ∧ x.2.1 = i0 then 1 else 0
  let d2 : R × D1 × D2 → ℝ := fun x =>
    (if x.1 = r0 ∧ x.2.1 = i0 then 1 else 0) + (if x.1 = r0 ∧ x.2.2 = j0 then 1 else 0)
  let d3 : R × D1 × D2 → ℝ := fun x => if x = (r0, i0, j0) then 1 else 0
  let cut (t : ℕ) (x : R × D1 × D2) : ℝ := if refRank r0 i0 j0 x ≤ t then 1 else 0
  have hcut (t : ℕ) : Antitone (cut t ∘ σ) := by
    intro a b hab
    have hr := hmono_rank hab
    change refRank r0 i0 j0 (σ a) ≤ refRank r0 i0 j0 (σ b) at hr
    dsimp [cut]; split_ifs <;> norm_num <;> omega
  have hd0 : d0 = cut 3 := by
    funext ⟨r,i,j⟩; by_cases h : r = r0 <;> by_cases g : i = i0 <;> by_cases k : j = j0 <;> simp [d0, cut, refRank, h, g, k]
  have hd1 : d1 = cut 1 := by
    funext ⟨r,i,j⟩; by_cases h : r = r0 <;> by_cases g : i = i0 <;> by_cases k : j = j0 <;> simp [d1, cut, refRank, h, g, k]
  have hd2 : d2 = cut 0 + cut 2 := by
    funext ⟨r,i,j⟩; by_cases h : r = r0 <;> by_cases g : i = i0 <;> by_cases k : j = j0 <;> simp [d2, cut, refRank, h, g, k]
  have hd3 : d3 = cut 0 := by
    funext ⟨r,i,j⟩; by_cases h : r = r0 <;> by_cases g : i = i0 <;> by_cases k : j = j0 <;> simp [d3, cut, refRank, h, g, k]
  have hanti2 : Antitone (d2 ∘ σ) := by
    rw [hd2]; exact fun a b h => add_le_add (hcut 0 h) (hcut 2 h)
  -- (0) `embedR_I12 (trSys12 ρ) ≺ diag d0`
  have hm0 : Majorizes (hembR_psd htr12_dm.1).isHermitian (isHermitian_diagonal_real d0) := by
    let S0 : Finset (R × D1 × D2) := Finset.univ.filter fun x => x.1 = r0
    have hle1 : (1 - embedR_I12 (D1 := D1) (D2 := D2) (trSys12 ρ)).PosSemidef := by
      have : 1 - embedR_I12 (D1 := D1) (D2 := D2) (trSys12 ρ) = embedR_I12 (1 - trSys12 ρ) := by
        ext ⟨r, i, j⟩ ⟨r', i', j'⟩
        simp only [embedR_I12, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
        by_cases h : i = i' ∧ j = j' <;> simp [h]
      rw [this]; exact hembR_psd (density_le_one htr12_dm)
    have htr0 : Complex.re (embedR_I12 (D1 := D1) (D2 := D2) (trSys12 ρ)).trace = (S0.card : ℝ) := by
      have hcard : S0.card = Fintype.card D1 * Fintype.card D2 := by
        have hbij : S0 = Finset.image (fun p : D1 × D2 => (r0, p)) Finset.univ := by
          ext ⟨r, i, j⟩; simp [S0, eq_comm]
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
          Finset.card_univ, Fintype.card_prod]
      have ht : (embedR_I12 (D1 := D1) (D2 := D2) (trSys12 ρ)).trace =
          ((Fintype.card D1 * Fintype.card D2 : ℕ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, embedR_I12, Matrix.of_apply, Fintype.sum_prod_type,
          and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have htr : ∑ r : R, trSys12 ρ r r = 1 := by simpa [Matrix.trace, Matrix.diag_apply] using htr12_dm.2
        rw [← Finset.mul_sum, htr, mul_one, Fintype.card_prod]
      rw [ht, hcard]; simp
    have hmaj := majorizes_indicator_of_le_one (hembR_psd htr12_dm.1) hle1 S0 htr0
    convert hmaj using 2
    funext x; simp [d0, S0]
  -- (1) `embedR1_I2 (trSys2 ρ) ≺ diag d1`
  have hm1 : Majorizes (hembR1_psd htr2_dm.1).isHermitian (isHermitian_diagonal_real d1) := by
    let S1 : Finset (R × D1 × D2) := Finset.univ.filter fun x => x.1 = r0 ∧ x.2.1 = i0
    have hle1 : (1 - embedR1_I2 (D2 := D2) (trSys2 ρ)).PosSemidef := by
      have : 1 - embedR1_I2 (D2 := D2) (trSys2 ρ) = embedR1_I2 (1 - trSys2 ρ) := by
        ext ⟨r, i, j⟩ ⟨r', i', j'⟩
        simp only [embedR1_I2, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
        by_cases h : j = j' <;> simp [h]
      rw [this]; exact hembR1_psd (density_le_one htr2_dm)
    have htr1 : Complex.re (embedR1_I2 (D2 := D2) (trSys2 ρ)).trace = (S1.card : ℝ) := by
      have hcard : S1.card = Fintype.card D2 := by
        have hbij : S1 = Finset.image (fun j : D2 => (r0, i0, j)) Finset.univ := by
          ext ⟨r, i, j⟩; simp [S1, eq_comm]
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ]
      have ht : (embedR1_I2 (D2 := D2) (trSys2 ρ)).trace = (Fintype.card D2 : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, embedR1_I2, Matrix.of_apply, Fintype.sum_prod_type,
          ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have htr : ∑ r : R, ∑ i : D1, trSys2 ρ (r, i) (r, i) = 1 := by
          simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using htr2_dm.2
        have h1 : (∑ r : R, ∑ i : D1, (Fintype.card D2 : ℂ) * trSys2 ρ (r, i) (r, i)) =
            (Fintype.card D2 : ℂ) * ∑ r : R, ∑ i : D1, trSys2 ρ (r, i) (r, i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
        rw [h1, htr, mul_one]
      rw [ht, hcard]; simp
    have hmaj := majorizes_indicator_of_le_one (hembR1_psd htr2_dm.1) hle1 S1 htr1
    convert hmaj using 2
    funext x; simp [d1, S1]
  -- (2) `embedR2_I1 (trSys1 ρ) + embedR1_I2 (trSys2 ρ) ≺ diag d2` via `halmos_two_projections_bound`!
  have hm2 : Majorizes ((hembR2_psd htr1_dm.1).add (hembR1_psd htr2_dm.1)).isHermitian
      (isHermitian_diagonal_real d2) := by
    have hA0 := (hembR2_psd htr1_dm.1).add (hembR1_psd htr2_dm.1)
    have hB0 : (diagonal (fun x => (d2 x : ℂ))).PosSemidef := by
      rw [posSemidef_diagonal_iff]; intro x; dsimp [d2]; split_ifs <;> norm_num [Complex.nonneg_iff]
    have hAM : ((2 : ℂ) • (1 : Matrix (R × D1 × D2) (R × D1 × D2) ℂ) -
        (embedR2_I1 (trSys1 ρ) + embedR1_I2 (trSys2 ρ))).PosSemidef := by
      have hEq : (2 : ℂ) • (1 : Matrix (R × D1 × D2) (R × D1 × D2) ℂ) -
          (embedR2_I1 (trSys1 ρ) + embedR1_I2 (trSys2 ρ)) =
          embedR2_I1 (1 - trSys1 ρ) + embedR1_I2 (1 - trSys2 ρ) := by
        ext ⟨r, i, j⟩ ⟨r', i', j'⟩
        simp only [embedR2_I1, embedR1_I2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul]
        by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hr : r = r' <;> simp [hi, hj, hr] <;> ring
      rw [hEq]
      exact (hembR2_psd (density_le_one htr1_dm)).add (hembR1_psd (density_le_one htr2_dm))
    have htr_A : (embedR2_I1 (D1 := D1) (trSys1 ρ) + embedR1_I2 (D2 := D2) (trSys2 ρ)).trace =
        (Fintype.card D1 : ℂ) + (Fintype.card D2 : ℂ) := by
      rw [Matrix.trace_add]
      have ht1 : (embedR2_I1 (D1 := D1) (trSys1 ρ)).trace = (Fintype.card D1 : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, embedR2_I1, Matrix.of_apply, Fintype.sum_prod_type,
          ↓reduceIte]
        have htr : ∑ r : R, ∑ j : D2, trSys1 ρ (r, j) (r, j) = 1 := by
          simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using htr1_dm.2
        have h1 : (∑ r : R, ∑ _ : D1, ∑ j : D2, trSys1 ρ (r, j) (r, j)) =
            (Fintype.card D1 : ℂ) * ∑ r : R, ∑ j : D2, trSys1 ρ (r, j) (r, j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by simp [Finset.sum_const, nsmul_eq_mul]
        rw [h1, htr, mul_one]
      have ht2 : (embedR1_I2 (D2 := D2) (trSys2 ρ)).trace = (Fintype.card D2 : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, embedR1_I2, Matrix.of_apply, Fintype.sum_prod_type,
          ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have htr : ∑ r : R, ∑ i : D1, trSys2 ρ (r, i) (r, i) = 1 := by
          simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using htr2_dm.2
        have h1 : (∑ r : R, ∑ i : D1, (Fintype.card D2 : ℂ) * trSys2 ρ (r, i) (r, i)) =
            (Fintype.card D2 : ℂ) * ∑ r : R, ∑ i : D1, trSys2 ρ (r, i) (r, i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
        rw [h1, htr, mul_one]
      rw [ht1, ht2]
    have htr_D : (diagonal (fun x => (d2 x : ℂ))).trace = (Fintype.card D1 : ℂ) + (Fintype.card D2 : ℂ) := by
      rw [Matrix.trace_diagonal]
      simp only [d2, Complex.ofReal_add, Finset.sum_add_distrib, Fintype.sum_prod_type]
      have s1 : (∑ r : R, ∑ i : D1, ∑ _ : D2, ((if r = r0 ∧ i = i0 then (1 : ℝ) else 0 : ℝ) : ℂ)) =
          (Fintype.card D2 : ℂ) := by
        rw [Finset.sum_eq_single r0]
        · rw [Finset.sum_eq_single i0]
          · simp
          · intro i _ hne; simp [hne]
          · intro hi; exact absurd (Finset.mem_univ i0) hi
        · intro r _ hne; simp [hne]
        · intro hr; exact absurd (Finset.mem_univ r0) hr
      have s2 : (∑ r : R, ∑ _ : D1, ∑ j : D2, ((if r = r0 ∧ j = j0 then (1 : ℝ) else 0 : ℝ) : ℂ)) =
          (Fintype.card D1 : ℂ) := by
        rw [Finset.sum_eq_single r0]
        · refine (Finset.sum_congr (g := fun _ : D1 => (1 : ℂ)) rfl fun _ _ => ?_).trans (by simp)
          rw [Finset.sum_eq_single j0]
          · simp
          · intro j _ hne; simp [hne]
          · intro hj; exact absurd (Finset.mem_univ j0) hj
        · intro r _ hne; simp [hne]
        · intro hr; exact absurd (Finset.mem_univ r0) hr
      rw [s1, s2, add_comm]
    have hBeig : ∀ k : Fin (Fintype.card (R × D1 × D2)),
        hB0.isHermitian.eigenvalues₀ k = d2 (σ k) := by
      intro k
      have h1 := kyFanSum_diagonal_antitone d2 σ hanti2 (k.val + 1)
      have h2 := kyFanSum_diagonal_antitone d2 σ hanti2 k.val
      have hdiff_B : kyFanSum (isHermitian_diagonal_real d2) (k.val + 1) -
          kyFanSum (isHermitian_diagonal_real d2) k.val =
          (isHermitian_diagonal_real d2).eigenvalues₀ k := by
        rw [kyFanSum, kyFanSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp
        · intro j _ hne
          have hlt : j.val ≠ k.val := fun hc => hne (Fin.ext hc)
          by_cases h : j.val < k.val
          · simp [h, show j.val < k.val + 1 by omega]
          · simp [h, show ¬ (j.val < k.val + 1) by omega]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hdiff_D : (∑ j : Fin (Fintype.card (R × D1 × D2)), if j.val < k.val + 1 then d2 (σ j) else 0) -
          (∑ j : Fin (Fintype.card (R × D1 × D2)), if j.val < k.val then d2 (σ j) else 0) = d2 (σ k) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp
        · intro j _ hne
          have hlt : j.val ≠ k.val := fun hc => hne (Fin.ext hc)
          by_cases h : j.val < k.val
          · simp [h, show j.val < k.val + 1 by omega]
          · simp [h, show ¬ (j.val < k.val + 1) by omega]
        · intro h; exact absurd (Finset.mem_univ k) h
      linarith
    have hBspec : ∀ k : Fin (Fintype.card (R × D1 × D2)),
        hB0.isHermitian.eigenvalues₀ k = 0 ∨
        hB0.isHermitian.eigenvalues₀ k = 1 ∨
        hB0.isHermitian.eigenvalues₀ k = 2 := by
      intro k; rw [hBeig k]; dsimp [d2]; split_ifs <;> norm_num
    have hBpos : posTrace (isHermitian_sub_real_one hB0.isHermitian 1) = 1 := by
      rw [posTrace_sub_scalar_eq hB0.isHermitian 1]
      simp_rw [hBeig]
      have h1 := Fintype.sum_equiv σ (fun k => max (d2 (σ k) - 1) 0)
        (fun x => max (d2 x - 1) 0) fun _ => rfl
      rw [h1, Finset.sum_eq_single (r0, i0, j0)]
      · simp [d2]
      · rintro ⟨r, i, j⟩ _ hne
        have : ¬ (r = r0 ∧ i = i0 ∧ j = j0) := fun ⟨h1, h2, h3⟩ => hne (by subst h1 h2 h3; rfl)
        dsimp [d2]; split_ifs with a b
        · exact absurd ⟨a.1, a.2, b.2⟩ this
        · norm_num
        · norm_num
        · norm_num
      · intro h; exact absurd (Finset.mem_univ _) h
    have hkink : posTrace (isHermitian_sub_real_one hA0.isHermitian 1) ≤
        posTrace (isHermitian_sub_real_one hB0.isHermitian 1) := by
      rw [hBpos]
      have hH_hal : (embedR2_I1 (D1 := D1) (trSys1 ρ) + embedR1_I2 (D2 := D2) (trSys2 ρ) - 1).IsHermitian :=
        hA0.isHermitian.sub Matrix.isHermitian_one
      have hEq : posTrace (isHermitian_sub_real_one hA0.isHermitian 1) = posTrace hH_hal := by
        congr 1; simp
      rw [hEq]; exact halmos_two_projections_bound htr1_dm htr2_dm hH_hal
    exact majorizes_of_single_kink hA0 hB0 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      hAM (by rw [htr_A, htr_D]) hBspec hkink
  -- (3) `ρ ≺ diag d3`
  have hm3 : Majorizes hρ.1.isHermitian (isHermitian_diagonal_real d3) := by
    have h := posSemidef_majorizes_rank1 hρ.1 (r0, i0, j0)
    simpa only [d3, hρ.2, Complex.one_re] using h
  -- Co-monotonicity of all 4 scaled diagonals along `σ`
  have ha0 : Antitone ((fun x => c0 * d0 x) ∘ σ) := fun a b hab => by
    apply mul_le_mul_of_nonneg_left _ hc0
    rw [hd0]; exact hcut 3 hab
  have ha1 : Antitone ((fun x => (c1 - c2) * d1 x) ∘ σ) := fun a b hab => by
    apply mul_le_mul_of_nonneg_left _ hc12
    rw [hd1]; exact hcut 1 hab
  have ha2 : Antitone ((fun x => c2 * d2 x) ∘ σ) := fun a b hab => by
    apply mul_le_mul_of_nonneg_left _ hc2
    exact hanti2 hab
  have ha3 : Antitone ((fun x => c3 * d3 x) ∘ σ) := fun a b hab => by
    apply mul_le_mul_of_nonneg_left _ hc3
    rw [hd3]; exact hcut 0 hab
  have hs0 := majorizes_smul_diagonal _ d0 hm0 hc0
  have hs1 := majorizes_smul_diagonal _ d1 hm1 hc12
  have hs2 := majorizes_smul_diagonal _ d2 hm2 hc2
  have hs3 := majorizes_smul_diagonal _ d3 hm3 hc3
  have hm01 := majorizes_add_diagonal_comonotonic _ _ _ _ σ ha0 ha1 hs0 hs1
  have ha01 : Antitone (((fun x => c0 * d0 x) + (fun x => (c1 - c2) * d1 x)) ∘ σ) :=
    fun a b hab => add_le_add (ha0 hab) (ha1 hab)
  have hm012 := majorizes_add_diagonal_comonotonic _ _ _ _ σ ha01 ha2 hm01 hs2
  have ha012 : Antitone ((((fun x => c0 * d0 x) + (fun x => (c1 - c2) * d1 x)) +
      (fun x => c2 * d2 x)) ∘ σ) := fun a b hab => add_le_add (ha01 hab) (ha2 hab)
  have hm0123 := majorizes_add_diagonal_comonotonic _ _ _ _ σ ha012 ha3 hm012 hs3
  have hL_eq : refDepol2 q1 q2 ρ =
      c0 • embedR_I12 (trSys12 ρ) + (c1 - c2) • embedR1_I2 (trSys2 ρ) +
      c2 • (embedR2_I1 (trSys1 ρ) + embedR1_I2 (trSys2 ρ)) + c3 • ρ := by
    dsimp only [refDepol2, c0, c1, c2, c3]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  have hR_eq : refDepol2 q1 q2 (projR12 r0 i0 j0) =
      diagonal (fun x => ((c0 * d0 x + (c1 - c2) * d1 x + c2 * d2 x + c3 * d3 x : ℝ) : ℂ)) := by
    have htr12_p : trSys12 (projR12 r0 i0 j0) = diagonal (fun r : R => if r = r0 then (1 : ℂ) else 0) := by
      ext r r'
      simp only [trSys12, projR12, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j0]
        · by_cases h : r = r'
          · subst h; by_cases hr : r = r0 <;> simp [hr]
          · simp [h]
        · intro j _ hne; simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j0) hj
      · intro i _ hne; exact Finset.sum_eq_zero fun j _ => by simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    have htr1_p : trSys1 (projR12 r0 i0 j0) =
        diagonal (fun p : R × D2 => if p = (r0, j0) then (1 : ℂ) else 0) := by
      ext ⟨r, j⟩ ⟨r', j'⟩
      simp only [trSys1, projR12, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single i0]
      · by_cases h : r = r' ∧ j = j'
        · rcases h with ⟨rfl, rfl⟩; by_cases h2 : r = r0 ∧ j = j0 <;> simp [h2]
        · simp [h]
      · intro i _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    have htr2_p : trSys2 (projR12 r0 i0 j0) =
        diagonal (fun p : R × D1 => if p = (r0, i0) then (1 : ℂ) else 0) := by
      ext ⟨r, i⟩ ⟨r', i'⟩
      simp only [trSys2, projR12, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single j0]
      · by_cases h : r = r' ∧ i = i'
        · rcases h with ⟨rfl, rfl⟩; by_cases h2 : r = r0 ∧ i = i0 <;> simp [h2]
        · simp [h]
      · intro j _ hne; simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
    dsimp only [refDepol2]
    rw [htr12_p, htr1_p, htr2_p]
    ext ⟨r, i, j⟩ ⟨r', i', j'⟩
    by_cases h : (r, i, j) = (r', i', j')
    · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl,rfl⟩
      simp only [embedR_I12, embedR1_I2, embedR2_I1, projR12, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.diagonal_apply_eq, Complex.real_smul, and_self, ↓reduceIte,
        d0, d1, d2, d3, c0, c1, c2, c3, Prod.mk.injEq]
      by_cases hr : r = r0 <;> by_cases hi : i = i0 <;> by_cases hj : j = j0 <;>
        simp [hr, hi, hj] <;> push_cast <;> ring
    · have hne : ¬ (r = r' ∧ i = i' ∧ j = j') := fun ⟨a, b, c⟩ => h (by subst a b c; rfl)
      simp only [embedR_I12, embedR1_I2, embedR2_I1, projR12, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Complex.real_smul, Prod.mk.injEq, hne, ↓reduceIte]
      by_cases hr : r = r' <;> by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp_all
  convert hm0123 using 2

/-- **Theorem 6.2 (Reference-Assisted Exact Majorization for `n = 2` in Arbitrary Dimensions)**:
for arbitrary finite dimensions `R, D₁, D₂` (with basepoints `r0, i0, j0`), arbitrary `q₁, q₂ ∈ [0, 1]`,
and every tripartite density matrix `ρ ∈ D(R × D₁ × D₂)`,
`(id_R ⊗ D_{q₁, d₁} ⊗ D_{q₂, d₂})(ρ) ≺ (id_R ⊗ D_{q₁, d₁} ⊗ D_{q₂, d₂})(|r₀, i₀, j₀⟩⟨r₀, i₀, j₀|)`. -/
theorem ref_assisted_n2_majorization (r0 : R) (i0 : D1) (j0 : D2)
    {q1 q2 : ℝ} (hq1l : 0 ≤ q1) (hq1u : q1 ≤ 1) (hq2l : 0 ≤ q2) (hq2u : q2 ≤ 1)
    {ρ : Matrix (R × D1 × D2) (R × D1 × D2) ℂ} (hρ : IsDensityMatrix ρ)
    (hL : (refDepol2 q1 q2 ρ).IsHermitian)
    (hR : (refDepol2 q1 q2 (projR12 r0 i0 j0)).IsHermitian) :
    Majorizes hL hR := by
  rcases le_total ((1 - q1) * q2 / (Fintype.card D1 : ℝ)) (q1 * (1 - q2) / (Fintype.card D2 : ℝ))
    with hc | hc
  · exact ref_assisted_n2_ge r0 i0 j0 hq1l hq1u hq2l hq2u hc hρ hL hR
  · -- Swap systems `D1` and `D2` via unitary reindexing `e : R × D1 × D2 ≃ R × D2 × D1`
    let sw : R × D1 × D2 ≃ R × D2 × D1 :=
      { toFun := fun (r, i, j) => (r, j, i)
        invFun := fun (r, j, i) => (r, i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let ρ' : Matrix (R × D2 × D1) (R × D2 × D1) ℂ := ρ.submatrix sw.symm sw.symm
    have hρ' : IsDensityMatrix ρ' := by
      refine ⟨hρ.1.submatrix sw.symm, ?_⟩
      rw [Matrix.trace, ← hρ.2, Matrix.trace]
      exact Fintype.sum_equiv sw.symm _ _ fun _ => rfl
    have hswap (M : Matrix (R × D1 × D2) (R × D1 × D2) ℂ) :
        refDepol2 q2 q1 (M.submatrix sw.symm sw.symm) = (refDepol2 q1 q2 M).submatrix sw.symm sw.symm := by
      ext ⟨r,j,i⟩ ⟨s,l,k⟩
      simp only [refDepol2, embedR_I12, embedR1_I2, embedR2_I1, trSys12, trSys1, trSys2,
        Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Complex.real_smul, sw, Equiv.coe_fn_symm_mk]
      have h12 : (∑ b : D2, ∑ a : D1, M (r,a,b) (s,a,b)) = ∑ a : D1, ∑ b : D2, M (r,a,b) (s,a,b) := Finset.sum_comm
      rw [h12]
      simp only [and_comm (a := j = l) (b := i = k)] <;> try rfl
      push_cast; ring
    have hp : projR12 r0 j0 i0 = (projR12 r0 i0 j0).submatrix sw.symm sw.symm := by
      ext ⟨r,j,i⟩ ⟨s,l,k⟩
      simp [projR12, sw, Matrix.diagonal_apply, and_left_comm, and_comm, and_assoc]
    have hL_sub := hswap ρ
    have hR_sub : refDepol2 q2 q1 (projR12 r0 j0 i0) =
        (refDepol2 q1 q2 (projR12 r0 i0 j0)).submatrix sw.symm sw.symm := by rw [hp, hswap]
    have hL' : (refDepol2 q2 q1 ρ').IsHermitian := hL_sub.symm ▸ hL.submatrix sw.symm
    have hR' : (refDepol2 q2 q1 (projR12 r0 j0 i0)).IsHermitian := hR_sub.symm ▸ hR.submatrix sw.symm
    have hmain := ref_assisted_n2_ge r0 j0 i0 hq2l hq2u hq1l hq1u (by simpa [mul_comm] using hc) hρ' hL' hR'
    -- Reindexing by an equivalence `sw` preserves `kyFanSum` and `trace`!
    have hkf_sub : ∀ (M : Matrix (R × D1 × D2) (R × D1 × D2) ℂ) (hM : M.IsHermitian) (k : ℕ),
        kyFanSum (hM.submatrix sw.symm) k = kyFanSum hM k := by
      intro M hM k
      have hcard : Fintype.card (R × D2 × D1) = Fintype.card (R × D1 × D2) := Fintype.card_congr sw.symm
      by_cases hk : k ≤ Fintype.card (R × D1 × D2)
      · have hk' : k ≤ Fintype.card (R × D2 × D1) := by omega
        apply le_antisymm
        · let P := topProj (hM.submatrix sw.symm) k
          let Q := P.submatrix sw sw
          have hQ0 : Q.PosSemidef := (topProj_posSemidef (hM.submatrix sw.symm) k).submatrix sw
          have hQ1 : (1 - Q).PosSemidef := by
            have : 1 - Q = (1 - P).submatrix sw sw := by
              ext x y; by_cases h : x = y <;> simp [Q, h, sw.injective.ne]
            rw [this]; exact (one_sub_topProj_posSemidef (hM.submatrix sw.symm) k).submatrix sw
          have hQtr : Complex.re Q.trace = (k : ℝ) := by
            have : Q.trace = P.trace := Fintype.sum_equiv sw _ _ fun _ => rfl
            rw [this]; exact re_trace_topProj (hM.submatrix sw.symm) k hk'
          have hmul : (Q * M).trace = (P * M.submatrix sw.symm sw.symm).trace := by
            simp only [Q, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
            refine (Fintype.sum_equiv sw _ _ fun x => ?_)
            exact Fintype.sum_equiv sw _ _ fun y => by simp
          rw [← re_trace_topProj_mul (hM.submatrix sw.symm) k, ← hmul]
          exact re_trace_mul_le_kyFanSum hM hQ0 hQ1 hk hQtr
        · let P := topProj hM k
          let Q := P.submatrix sw.symm sw.symm
          have hQ0 : Q.PosSemidef := (topProj_posSemidef hM k).submatrix sw.symm
          have hQ1 : (1 - Q).PosSemidef := by
            have : 1 - Q = (1 - P).submatrix sw.symm sw.symm := by
              ext x y; by_cases h : x = y <;> simp [Q, h, sw.symm.injective.ne]
            rw [this]; exact (one_sub_topProj_posSemidef hM k).submatrix sw.symm
          have hQtr : Complex.re Q.trace = (k : ℝ) := by
            have : Q.trace = P.trace := Fintype.sum_equiv sw.symm _ _ fun _ => rfl
            rw [this]; exact re_trace_topProj hM k hk
          have hmul : (Q * M.submatrix sw.symm sw.symm).trace = (P * M).trace := by
            simp only [Q, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
            refine (Fintype.sum_equiv sw.symm _ _ fun x => ?_)
            exact Fintype.sum_equiv sw.symm _ _ fun y => by simp
          rw [← re_trace_topProj_mul hM k, ← hmul]
          exact re_trace_mul_le_kyFanSum (hM.submatrix sw.symm) hQ0 hQ1 hk' hQtr
      · push Not at hk
        have hk' : Fintype.card (R × D2 × D1) ≤ k := by omega
        rw [kyFanSum_full _ k hk', kyFanSum_full _ k hk.le]
        have : (M.submatrix sw.symm sw.symm).trace = M.trace := Fintype.sum_equiv sw.symm _ _ fun _ => rfl
        rw [this]
    refine ⟨fun k => ?_, ?_⟩
    · have hk := hmain.1 k
      have e1 : kyFanSum hL' k = kyFanSum (hL.submatrix sw.symm) k := by congr 1
      have e2 : kyFanSum hR' k = kyFanSum (hR.submatrix sw.symm) k := by congr 1
      rw [e1, e2, hkf_sub _ hL k, hkf_sub _ hR k] at hk; exact hk
    · have ht := hmain.2
      have e1 : (refDepol2 q2 q1 ρ').trace = (refDepol2 q1 q2 ρ).trace := by
        rw [hL_sub]; exact Fintype.sum_equiv sw.symm _ _ fun _ => rfl
      have e2 : (refDepol2 q2 q1 (projR12 r0 j0 i0)).trace =
          (refDepol2 q1 q2 (projR12 r0 i0 j0)).trace := by
        rw [hR_sub]; exact Fintype.sum_equiv sw.symm _ _ fun _ => rfl
      rw [e1, e2] at ht; exact ht

end Theorem62RefAssistedN2

/-! ### Remark 6.3: Four-Qubit Partial Bound and Reference-Assisted Three-Qubit Top Kink -/

section Remark63

abbrev Q4 := Q1 × Q1 × Q1 × Q1

/-- Partial traces `ρ_{\setminus k}` (`k = 1, 2, 3, 4`) of a 4-qubit state `ρ`. -/
def tr4_1 (ρ : Matrix Q4 Q4 ℂ) : Matrix Q3 Q3 ℂ :=
  Matrix.of fun (b, c, d) (b', c', d') => ∑ a : Q1, ρ (a, b, c, d) (a, b', c', d')

def tr4_2 (ρ : Matrix Q4 Q4 ℂ) : Matrix Q3 Q3 ℂ :=
  Matrix.of fun (a, c, d) (a', c', d') => ∑ b : Q1, ρ (a, b, c, d) (a', b, c', d')

def tr4_3 (ρ : Matrix Q4 Q4 ℂ) : Matrix Q3 Q3 ℂ :=
  Matrix.of fun (a, b, d) (a', b', d') => ∑ c : Q1, ρ (a, b, c, d) (a', b', c, d')

def tr4_4 (ρ : Matrix Q4 Q4 ℂ) : Matrix Q3 Q3 ℂ :=
  Matrix.of fun (a, b, c) (a', b', c') => ∑ d : Q1, ρ (a, b, c, d) (a', b', c', d)

/-- Embedding a 3-qubit operator `M` with `I₂` in slot `k ∈ {1, 2, 3, 4}`. -/
def emb4_1 (M : Matrix Q3 Q3 ℂ) : Matrix Q4 Q4 ℂ :=
  Matrix.of fun (a, b, c, d) (a', b', c', d') => if a = a' then M (b, c, d) (b', c', d') else 0

def emb4_2 (M : Matrix Q3 Q3 ℂ) : Matrix Q4 Q4 ℂ :=
  Matrix.of fun (a, b, c, d) (a', b', c', d') => if b = b' then M (a, c, d) (a', c', d') else 0

def emb4_3 (M : Matrix Q3 Q3 ℂ) : Matrix Q4 Q4 ℂ :=
  Matrix.of fun (a, b, c, d) (a', b', c', d') => if c = c' then M (a, b, d) (a', b', d') else 0

def emb4_4 (M : Matrix Q3 Q3 ℂ) : Matrix Q4 Q4 ℂ :=
  Matrix.of fun (a, b, c, d) (a', b', c', d') => if d = d' then M (a, b, c) (a', b', c') else 0

/-- Four-qubit two-body operator `T₂⁽⁴⁾(ρ) = (1/2) ∑_{k=1}^4 X₃(ρ_{\setminus k}) ⊗ I_k`
(sum of all 6 two-qubit marginals embedded with `I ⊗ I`). -/
noncomputable def T2_4 (ρ : Matrix Q4 Q4 ℂ) : Matrix Q4 Q4 ℂ :=
  (1 / 2 : ℝ) • (emb4_1 (X3 (tr4_1 ρ)) + emb4_2 (X3 (tr4_2 ρ)) +
                 emb4_3 (X3 (tr4_3 ρ)) + emb4_4 (X3 (tr4_4 ρ)))

/-- Helper: tensoring a Hermitian matrix `M` on `Q3` with `I₂` doubles `posTrace`. -/
private lemma posTrace_emb4_1 {M : Matrix Q3 Q3 ℂ} (hM : M.IsHermitian)
    (hE : (emb4_1 M).IsHermitian) : posTrace hE = 2 * posTrace hM := by
  let U : Matrix Q3 Q3 ℂ := hM.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUUs : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (fun x => (hM.eigenvalues x : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hM.spectral_theorem
  let W : Matrix Q4 Q4 ℂ := (1 : Matrix Q1 Q1 ℂ) ⊗ₖ U
  have hWW : Wᴴ * W = 1 := by
    dsimp only [W]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUU, Matrix.one_kronecker_one]
  have hEq : emb4_1 M = (1 : Matrix Q1 Q1 ℂ) ⊗ₖ M := by
    ext ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    simp only [emb4_1, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : a = a' <;> simp [h]
  have hdiag : Wᴴ * emb4_1 M * W = diagonal (fun p : Q4 => (hM.eigenvalues p.2 : ℂ)) := by
    rw [hEq]; dsimp only [W]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hdiagM : Uᴴ * M * U = diagonal (fun x => (hM.eigenvalues x : ℂ)) := by
      simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [hdiagM]
    ext ⟨a,x⟩ ⟨b,y⟩
    by_cases h : a = b <;> by_cases g : x = y <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h, g]
  have hW_inv : (Wᴴ)ᴴ * Wᴴ = 1 := by
    dsimp only [W]; rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUUs, Matrix.one_kronecker_one]
  have hpt := posTrace_unitary_conj hE hW_inv
  rw [← hpt]
  have hpt2 : posTrace (isHermitian_conj_unitary hE Wᴴ) =
      posTrace (isHermitian_diagonal_real (fun p : Q4 => hM.eigenvalues p.2)) := by
    apply posTrace_congr _ _
    simpa only [Matrix.conjTranspose_conjTranspose] using hdiag
  rw [hpt2]
  -- `posTrace` of real diagonal matrix = sum of positive parts of entries
  have hdiag_pt : ∀ (d : Q4 → ℝ), posTrace (isHermitian_diagonal_real d) = ∑ p : Q4, max (d p) 0 := by
    intro d
    let P : Matrix Q4 Q4 ℂ := diagonal (fun p => if 0 ≤ d p then (1 : ℂ) else 0)
    have hP0 : P.PosSemidef := by rw [posSemidef_diagonal_iff]; intro p; split_ifs <;> simp
    have hP1 : (1 - P).PosSemidef := by
      have : 1 - P = diagonal (fun p => if 0 ≤ d p then (0 : ℂ) else 1) := by
        ext x y; by_cases h : x = y
        · subst y; by_cases g : 0 ≤ d x <;> simp [P, g]
        · simp [P, Matrix.diagonal_apply, h]
      rw [this, posSemidef_diagonal_iff]; intro p; split_ifs <;> simp
    have hge : ∑ p : Q4, max (d p) 0 ≤ posTrace (isHermitian_diagonal_real d) := by
      have htrP : Complex.re (P * diagonal (fun p => (d p : ℂ))).trace = ∑ p : Q4, max (d p) 0 := by
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [P, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
          ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        split_ifs with h
        · simp [max_eq_left h]
        · push Not at h; simp [max_eq_right h.le]
      rw [← htrP]; exact re_trace_mul_le_posTrace (isHermitian_diagonal_real d) hP0 hP1
    have hle : posTrace (isHermitian_diagonal_real d) ≤ ∑ p : Q4, max (d p) 0 := by
      let Z : Matrix Q4 Q4 ℂ := diagonal (fun p => ((max (d p) 0 : ℝ) : ℂ))
      have hZ0 : Z.PosSemidef := by
        rw [posSemidef_diagonal_iff]; intro p; exact Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
      have hZge : (Z - diagonal (fun p => (d p : ℂ))).PosSemidef := by
        have : Z - diagonal (fun p => (d p : ℂ)) =
            diagonal (fun p => ((max (d p) 0 - d p : ℝ) : ℂ)) := by
          ext x y; by_cases h : x = y <;> simp [Z, Matrix.diagonal_apply, h]
        rw [this, posSemidef_diagonal_iff]; intro p
        exact Complex.nonneg_iff.mpr ⟨by simp [le_max_left], by simp⟩
      have htrZ : Complex.re Z.trace = ∑ p : Q4, max (d p) 0 := by
        rw [Matrix.trace_diagonal, Complex.re_sum]; simp [Z]
      rw [← htrZ]; exact posTrace_le_trace_of_le (isHermitian_diagonal_real d) hZ0 hZge
    exact le_antisymm hle hge
  rw [hdiag_pt, posTrace, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two] <;> ring

/-- **Remark 6.3(a) (Exact Four-Qubit Partial Kink Bound)**: for every four-qubit density
matrix `ρ`, `Tr((T₂⁽⁴⁾(ρ) - 2 I₁₆)_+) ≤ 8` (tight at `|0000⟩⟨0000|`). -/
theorem four_qubit_partial_bound {ρ : Matrix Q4 Q4 ℂ} (hρ : IsDensityMatrix ρ)
    (hH : (T2_4 ρ - (2 : ℂ) • 1).IsHermitian) : posTrace hH ≤ 8 := by
  -- Permutations moving qubit `k` to slot `1`
  let e2 : Q4 ≃ Q4 := ⟨fun (a, b, c, d) => (b, a, c, d), fun (b, a, c, d) => (a, b, c, d), fun _ => rfl, fun _ => rfl⟩
  let e3 : Q4 ≃ Q4 := ⟨fun (a, b, c, d) => (c, a, b, d), fun (c, a, b, d) => (a, b, c, d), fun _ => rfl, fun _ => rfl⟩
  let e4 : Q4 ≃ Q4 := ⟨fun (a, b, c, d) => (d, a, b, c), fun (d, a, b, c) => (a, b, c, d), fun _ => rfl, fun _ => rfl⟩
  have htr1_dm : ∀ (σ : Matrix Q4 Q4 ℂ), IsDensityMatrix σ → IsDensityMatrix (tr4_1 σ) := by
    intro σ hσ
    refine ⟨?_, ?_⟩
    · have he : tr4_1 σ = ∑ a : Q1, σ.submatrix (fun x => (a,x)) (fun x => (a,x)) := by
        ext x y; simp [tr4_1, Matrix.sum_apply]
      rw [he]; exact Matrix.posSemidef_sum Finset.univ fun a _ => hσ.1.submatrix _
    · rw [← hσ.2]; simp only [Matrix.trace, Matrix.diag_apply, tr4_1, Matrix.of_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have hdm_sub : ∀ (e : Q4 ≃ Q4), IsDensityMatrix (ρ.submatrix e.symm e.symm) := fun e =>
    ⟨hρ.1.submatrix e.symm, by
      rw [Matrix.trace, ← hρ.2, Matrix.trace]; exact Fintype.sum_equiv e.symm _ _ fun _ => rfl⟩
  have htr2_eq : tr4_2 ρ = tr4_1 (ρ.submatrix e2.symm e2.symm) := by
    ext ⟨a, c, d⟩ ⟨a', c', d'⟩; rfl
  have htr3_eq : tr4_3 ρ = tr4_1 (ρ.submatrix e3.symm e3.symm) := by
    ext ⟨a, b, d⟩ ⟨a', b', d'⟩; rfl
  have htr4_eq : tr4_4 ρ = tr4_1 (ρ.submatrix e4.symm e4.symm) := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩; rfl
  have hpt_sub : ∀ (M : Matrix Q4 Q4 ℂ) (hM : M.IsHermitian) (e : Q4 ≃ Q4),
      posTrace (hM.submatrix e) = posTrace hM := by
    intro M hM e
    let P : Matrix Q4 Q4 ℂ := Matrix.of fun x y => if e x = y then 1 else 0
    have hPP : Pᴴ * P = 1 := by
      ext x y; simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, apply_ite star, star_one, star_zero]
      rw [Finset.sum_eq_single (e.symm x)]
      · by_cases h : x = y
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro z _ hne
        have : e z ≠ x := fun hc => hne (by rw [← hc, e.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hEq : P * M * Pᴴ = M.submatrix e e := by
      ext x y; simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.submatrix_apply, apply_ite star, star_one, star_zero]
      rw [Finset.sum_eq_single (e y)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (e x)]
        · simp
        · intro z _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpt := posTrace_unitary_conj hM hPP
    rw [← hpt]; congr 1; exact hEq.symm
  -- Split `T2_4 ρ - 2 • 1 = (1/2) • ∑_{k=1}^4 emb4_k (X3 (tr4_k ρ) - 1)`
  let A1 := emb4_1 (X3 (tr4_1 ρ) - 1)
  let A2 := emb4_2 (X3 (tr4_2 ρ) - 1)
  let A3 := emb4_3 (X3 (tr4_3 ρ) - 1)
  let A4 := emb4_4 (X3 (tr4_4 ρ) - 1)
  have h1_H : (X3 (tr4_1 ρ) - 1).IsHermitian :=
    (isHermitian_X3 (htr1_dm ρ hρ).1.isHermitian).sub Matrix.isHermitian_one
  have h2_H : (X3 (tr4_2 ρ) - 1).IsHermitian := by
    rw [htr2_eq]; exact (isHermitian_X3 (htr1_dm _ (hdm_sub e2)).1.isHermitian).sub Matrix.isHermitian_one
  have h3_H : (X3 (tr4_3 ρ) - 1).IsHermitian := by
    rw [htr3_eq]; exact (isHermitian_X3 (htr1_dm _ (hdm_sub e3)).1.isHermitian).sub Matrix.isHermitian_one
  have h4_H : (X3 (tr4_4 ρ) - 1).IsHermitian := by
    rw [htr4_eq]; exact (isHermitian_X3 (htr1_dm _ (hdm_sub e4)).1.isHermitian).sub Matrix.isHermitian_one
  have hemb_H : ∀ {M : Matrix Q3 Q3 ℂ}, M.IsHermitian → (emb4_1 M).IsHermitian := fun hM => by
    rw [Matrix.IsHermitian]; ext ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    simp only [emb4_1, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases ha : a = a' <;> simp [ha, Ne.symm]
    have h := congr_fun (congr_fun hM (b, c, d)) (b', c', d')
    simpa [Matrix.conjTranspose_apply] using h
  have hA1_H : A1.IsHermitian := hemb_H h1_H
  have hA2_eq : A2 = (emb4_1 (X3 (tr4_2 ρ) - 1)).submatrix e2 e2 := by
    ext ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩; rfl
  have hA3_eq : A3 = (emb4_1 (X3 (tr4_3 ρ) - 1)).submatrix e3 e3 := by
    ext ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩; rfl
  have hA4_eq : A4 = (emb4_1 (X3 (tr4_4 ρ) - 1)).submatrix e4 e4 := by
    ext ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩; rfl
  have hA2_H : A2.IsHermitian := by rw [hA2_eq]; exact (hemb_H h2_H).submatrix e2
  have hA3_H : A3.IsHermitian := by rw [hA3_eq]; exact (hemb_H h3_H).submatrix e3
  have hA4_H : A4.IsHermitian := by rw [hA4_eq]; exact (hemb_H h4_H).submatrix e4
  have hsplit : T2_4 ρ - (2 : ℂ) • 1 = (1 / 2 : ℝ) • (A1 + A2 + A3 + A4) := by
    ext ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    simp only [T2_4, A1, A2, A3, A4, emb4_1, emb4_2, emb4_3, emb4_4, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq,
      Complex.real_smul, smul_eq_mul]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;> by_cases hd : d = d' <;>
    simp [ha, hb, hc, hd] <;> ring
  have hb1 : posTrace hA1_H ≤ 4 := by
    rw [posTrace_emb4_1 h1_H hA1_H]
    linarith [X3_posTrace_le_two (htr1_dm ρ hρ)]
  have hb2 : posTrace hA2_H ≤ 4 := by
    have hEq : posTrace hA2_H = posTrace ((hemb_H h2_H).submatrix e2) := by congr 1
    rw [hEq, hpt_sub _ (hemb_H h2_H) e2, posTrace_emb4_1 h2_H (hemb_H h2_H)]
    have hX := X3_posTrace_le_two (htr1_dm _ (hdm_sub e2))
    have hEq2 : posTrace h2_H = posTrace ((isHermitian_X3 (htr1_dm _ (hdm_sub e2)).1.isHermitian).sub Matrix.isHermitian_one) := by
      congr 1
    rw [hEq2]; linarith
  have hb3 : posTrace hA3_H ≤ 4 := by
    have hEq : posTrace hA3_H = posTrace ((hemb_H h3_H).submatrix e3) := by congr 1
    rw [hEq, hpt_sub _ (hemb_H h3_H) e3, posTrace_emb4_1 h3_H (hemb_H h3_H)]
    have hX := X3_posTrace_le_two (htr1_dm _ (hdm_sub e3))
    have hEq3 : posTrace h3_H = posTrace ((isHermitian_X3 (htr1_dm _ (hdm_sub e3)).1.isHermitian).sub Matrix.isHermitian_one) := by
      congr 1
    rw [hEq3]; linarith
  have hb4 : posTrace hA4_H ≤ 4 := by
    have hEq : posTrace hA4_H = posTrace ((hemb_H h4_H).submatrix e4) := by congr 1
    rw [hEq, hpt_sub _ (hemb_H h4_H) e4, posTrace_emb4_1 h4_H (hemb_H h4_H)]
    have hX := X3_posTrace_le_two (htr1_dm _ (hdm_sub e4))
    have hEq4 : posTrace h4_H = posTrace ((isHermitian_X3 (htr1_dm _ (hdm_sub e4)).1.isHermitian).sub Matrix.isHermitian_one) := by
      congr 1
    rw [hEq4]; linarith
  have hsum_H := ((hA1_H.add hA2_H).add hA3_H).add hA4_H
  have hpt_eq : posTrace hH = posTrace (isHermitian_real_smul hsum_H (1 / 2 : ℝ)) := by congr 1
  rw [hpt_eq, posTrace_smul hsum_H (by norm_num)]
  have hsub := le_trans (posTrace_add_le ((hA1_H.add hA2_H).add hA3_H) hA4_H)
    (add_le_add (le_trans (posTrace_add_le (hA1_H.add hA2_H) hA3_H)
      (add_le_add (posTrace_add_le hA1_H hA2_H) le_rfl)) le_rfl)
  linarith

/-- Reference-assisted three-qubit operator `X_{3,R}(ρ_{R123}) = ρ_{R23}⊗I₁ + ρ_{R13}⊗I₂ + ρ_{R12}⊗I₃`. -/
def X3_ref {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Matrix ((R × Q1) × Q1 × Q1) ((R × Q1) × Q1 × Q1) ℂ) :
    Matrix ((R × Q1) × Q1 × Q1) ((R × Q1) × Q1 × Q1) ℂ :=
  -- Here the first factor `(R × Q1)` groups `(R, qubit 3)`, and the pair `Q1 × Q1` is `(qubit 1, qubit 2)`.
  embedR2_I1 (trSys1 ρ) + embedR1_I2 (trSys2 ρ) +
  Matrix.of fun ((r, c), a, b) ((r', c'), a', b') =>
    if c = c' then ∑ c0 : Q1, ρ ((r, c0), a, b) ((r', c0), a', b') else 0

/-- **Remark 6.3(b) (Reference-Assisted Three-Qubit Operator Inequality and Top-Kink Bound)**:
for every finite reference `R` and every density matrix `ρ_{R123}`,
`X_{3,R}(ρ_{R123}) ⪯ 2 I_{R123} + ρ_{R123}` and `Tr((X_{3,R}(ρ_{R123}) - 2 I_{R123})_+) ≤ 1`. -/
theorem ref_assisted_three_qubit_top_kink {R : Type*} [Fintype R] [DecidableEq R]
    {ρ : Matrix ((R × Q1) × Q1 × Q1) ((R × Q1) × Q1 × Q1) ℂ} (hρ : IsDensityMatrix ρ) :
    ((2 : ℂ) • (1 : Matrix ((R × Q1) × Q1 × Q1) ((R × Q1) × Q1 × Q1) ℂ) + ρ - X3_ref ρ).PosSemidef ∧
    ∀ (hH : (X3_ref ρ - (2 : ℂ) • 1).IsHermitian), posTrace hH ≤ 1 := by
  have hop1 := ref_assisted_qubit_op_ineq (R := R × Q1) hρ
  -- The third term `ρ_{R12} ⊗ I₃` satisfies `ρ_{R12} ⊗ I₃ ⪯ I`
  let E3 : Matrix ((R × Q1) × Q1 × Q1) ((R × Q1) × Q1 × Q1) ℂ :=
    Matrix.of fun ((r, c), a, b) ((r', c'), a', b') =>
      if c = c' then ∑ c0 : Q1, ρ ((r, c0), a, b) ((r', c0), a', b') else 0
  have hE3_le1 : (1 - E3).PosSemidef := by
    let sw3 : ((R × Q1) × Q1 × Q1) ≃ ((R × Q1 × Q1) × Q1) :=
      { toFun := fun ((r, c), a, b) => ((r, a, b), c)
        invFun := fun ((r, a, b), c) => ((r, c), a, b)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let ρ' : Matrix ((R × Q1 × Q1) × Q1) ((R × Q1 × Q1) × Q1) ℂ := ρ.submatrix sw3.symm sw3.symm
    have hρ'_dm : IsDensityMatrix ρ' :=
      ⟨hρ.1.submatrix sw3.symm, by
        rw [Matrix.trace, ← hρ.2, Matrix.trace]; exact Fintype.sum_equiv sw3.symm _ _ fun _ => rfl⟩
    have htr_dm : IsDensityMatrix (trBip2 ρ') := trBip2_density hρ'_dm
    have h1_sub : ((1 - trBip2 ρ') ⊗ₖ (1 : Matrix Q1 Q1 ℂ)).PosSemidef :=
      (density_le_one htr_dm).kronecker Matrix.PosSemidef.one
    have hEq : 1 - E3 = ((1 - trBip2 ρ') ⊗ₖ (1 : Matrix Q1 Q1 ℂ)).submatrix sw3 sw3 := by
      ext ⟨⟨r, c⟩, a, b⟩ ⟨⟨r', c'⟩, a', b'⟩
      simp only [E3, ρ', trBip2, sw3, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Prod.mk.injEq]
      by_cases hc : c = c' <;> simp [hc]
    rw [hEq]; exact h1_sub.submatrix sw3
  have hop : ((2 : ℂ) • (1 : Matrix ((R × Q1) × Q1 × Q1) ((R × Q1) × Q1 × Q1) ℂ) + ρ - X3_ref ρ).PosSemidef := by
    have hEq : (2 : ℂ) • (1 : Matrix ((R × Q1) × Q1 × Q1) ((R × Q1) × Q1 × Q1) ℂ) + ρ - X3_ref ρ =
        (1 + ρ - embedR2_I1 (trSys1 ρ) - embedR1_I2 (trSys2 ρ)) + (1 - E3) := by
      dsimp only [X3_ref, E3]; ext x y; simp; ring
    rw [hEq]; exact hop1.add hE3_le1
  refine ⟨hop, fun hH => ?_⟩
  have hle : (ρ - (X3_ref ρ - (2 : ℂ) • 1)).PosSemidef := by
    have hEq : ρ - (X3_ref ρ - (2 : ℂ) • 1) =
        (2 : ℂ) • (1 : Matrix ((R × Q1) × Q1 × Q1) ((R × Q1) × Q1 × Q1) ℂ) + ρ - X3_ref ρ := by
      ext x y; simp; ring
    rw [hEq]; exact hop
  have hpt := posTrace_le_trace_of_le hH hρ.1 hle
  rw [hρ.2, Complex.one_re] at hpt; exact hpt

end Remark63

end ThreeQubitMajorization

