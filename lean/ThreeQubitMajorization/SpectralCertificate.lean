import ThreeQubitMajorization.Manuscript

open Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

namespace ThreeQubitMajorization.Manuscript

def prefixSet (k : Fin 17) : Finset (Fin 16) :=
  univ.filter (fun i => i.val < k.val)

def flatTarget (i : Fin 16) : ℕ :=
  if i.val = 0 then 6 else if i.val ≤ 4 then 3 else if i.val ≤ 10 then 1 else 0

private theorem prefixCard : ∀ k : Fin 17, (prefixSet k).card = k.val := by decide

private theorem prefixValues : ∀ k : Fin 17, 0 < k.val →
    ∑ i ∈ prefixSet k, flatTarget i = min (3*k.val+3) (min (k.val+13) 24) := by decide

private theorem thresholdPrefix (s : Fin 16 → ℝ) (k : Fin 17) (t : ℝ) :
    ∑ i ∈ prefixSet k, s i ≤ (k.val : ℝ)*t + ∑ i, max (s i-t) 0 := by
  have hand (i : Fin 16) : s i ≤ t + max (s i-t) 0 := by
    linarith [le_max_left (s i-t) (0:ℝ)]
  calc
    ∑ i ∈ prefixSet k, s i ≤ ∑ i ∈ prefixSet k, (t + max (s i-t) 0) :=
      Finset.sum_le_sum (fun i _ => hand i)
    _ = (k.val : ℝ)*t + ∑ i ∈ prefixSet k, max (s i-t) 0 := by
      simp [Finset.sum_add_distrib, prefixCard, nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add_right
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intros
      exact le_max_right _ _

/-- The two positive-part estimates give all sixteen Ky Fan inequalities for
the unnormalized spectrum of Lemma 7. The input array can be instantiated
with the decreasing eigenvalues; no sorting assumption is needed here. -/
theorem flat_prefix_certificate (s : Fin 16 → ℝ) (hpos : ∀ i, 0 ≤ s i)
    (htrace : ∑ i, s i = 24) (hupper : ∑ i, max (s i-3) 0 ≤ 3)
    (hlower : ∑ i, max (1-s i) 0 ≤ 5) (k : Fin 17) :
    ∑ i ∈ prefixSet k, s i ≤ ∑ i ∈ prefixSet k, (flatTarget i : ℝ) := by
  by_cases hk : k.val = 0
  · simp [prefixSet, hk]
  have point (i : Fin 16) : max (s i - 1) 0 = s i - 1 + max (1-s i) 0 := by
    rcases le_total (s i) 1 with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have ht : ∑ i, max (s i-1) 0 ≤ 13 := by
    simp_rw [point, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    norm_num [htrace]
    linarith
  have hall : ∑ i ∈ prefixSet k, s i ≤ 24 := by
    rw [← htrace]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hpos i)
  have hm : ∑ i ∈ prefixSet k, (flatTarget i : ℝ) =
      min (3*(k.val:ℝ)+3) (min ((k.val:ℝ)+13) 24) := by
    exact_mod_cast (prefixValues k (by omega))
  rw [hm]
  refine le_min ?_ (le_min ?_ hall)
  · linarith [thresholdPrefix s k 3]
  · linarith [thresholdPrefix s k 1]


/-- One matching in the uniform four-qubit pair proof. This holds for arbitrary
local dimensions. Its positive part above one has trace at most one. -/
theorem matching_positive_tail {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (ha : IsDensityMatrix A) (hb : IsDensityMatrix B)
    (h : (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B - 1).IsHermitian) :
    posTrace h ≤ 1 := by
  have identity : A ⊗ₖ B - (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B - 1) =
      (1-A) ⊗ₖ (1-B) := by
    ext ⟨i,j⟩ ⟨r,s⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply]
    have he : (1 : Matrix (m × n) (m × n) ℂ) (i,j) (r,s) =
        (1 : Matrix m m ℂ) i r * (1 : Matrix n n ℂ) j s := by
      rw [← Matrix.one_kronecker_one (m := m) (n := n)]
      rfl
    rw [he]; ring
  have hdom := (density_le_one ha).kronecker (density_le_one hb)
  rw [← identity] at hdom
  simpa [Matrix.trace_kronecker, ha.2, hb.2] using
    (posTrace_le_trace_of_le h (ha.1.kronecker hb.1) hdom)

end ThreeQubitMajorization.Manuscript
