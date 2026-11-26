import ThreeQubitMajorization.MainTheorem

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

namespace ThreeQubitMajorization

/-- Basis of a tensor product. Each new factor is appended on the right. -/
def ProductBasis (first : ℕ) : List ℕ → Type
  | [] => Fin first
  | d :: ds => ProductBasis first ds × Fin d

instance (first : ℕ) (ds : List ℕ) : Fintype (ProductBasis first ds) := by
  induction ds with
  | nil => exact inferInstanceAs (Fintype (Fin first))
  | cons d ds ih => exact inferInstanceAs (Fintype (ProductBasis first ds × Fin d))

instance (first : ℕ) (ds : List ℕ) : DecidableEq (ProductBasis first ds) := by
  induction ds with
  | nil => exact inferInstanceAs (DecidableEq (Fin first))
  | cons d ds ih => exact inferInstanceAs (DecidableEq (ProductBasis first ds × Fin d))

/-- The marginal on site `i`, tensored with identities on every other site.
Site 0 is the most recently appended factor. -/
def embeddedOneSite (first : ℕ) : (ds : List ℕ) → Fin (ds.length + 1) →
    Matrix (ProductBasis first ds) (ProductBasis first ds) ℂ →
    Matrix (ProductBasis first ds) (ProductBasis first ds) ℂ
  | [], _, ρ => ρ
  | _d :: ds, i, ρ => Fin.cases (embBip2 (trBip1 ρ))
      (fun j => embBip1 (embeddedOneSite first ds j (trBip2 ρ))) i

private lemma marginal_sum_step {A D I : Type*} [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] [Fintype I] (c : ℂ) (ρ : Matrix (A × D) (A × D) ℂ)
    (M : I → Matrix A A ℂ) :
    (c + 1) • 1 + ρ - (embBip2 (trBip1 ρ) + ∑ i, embBip1 (M i)) =
      (1 + ρ - embBip1 (trBip2 ρ) - embBip2 (trBip1 ρ)) +
      ((c • 1 + trBip2 ρ - ∑ i, M i) ⊗ₖ (1 : Matrix D D ℂ)) := by
  ext ⟨a,k⟩ ⟨b,l⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, embBip1, embBip2, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h : k = l <;> by_cases g : a = b <;> simp [h, g]
  ring

/-- Proposition 6.1(1) for any finite list of dimensions. The total number of
sites is `ds.length + 1`, so the coefficient of the identity is `ds.length`. -/
theorem lin_audenaert_multipartite (first : ℕ) (ds : List ℕ)
    (ρ : Matrix (ProductBasis first ds) (ProductBasis first ds) ℂ) (hρ : IsDensityMatrix ρ) :
    ((ds.length : ℂ) • 1 + ρ - ∑ i, embeddedOneSite first ds i ρ).PosSemidef := by
  induction ds with
  | nil => simpa [embeddedOneSite] using (Matrix.PosSemidef.zero :
      (0 : Matrix (ProductBasis first []) (ProductBasis first []) ℂ).PosSemidef)
  | cons d ds ih =>
    let A := ProductBasis first ds
    let σ : Matrix (A × Fin d) (A × Fin d) ℂ := ρ
    let τ : Matrix A A ℂ := trBip2 ρ
    let S : Matrix A A ℂ := ∑ i, embeddedOneSite first ds i τ
    have hinner := ih τ (trBip2_density hρ)
    have houter := lin_audenaert_bipartite hρ
    have he : ((ds.length : ℂ) • 1 + τ - S).PosSemidef := hinner
    have hsum : ((d :: ds).length : ℂ) • 1 + ρ - ∑ i, embeddedOneSite first (d :: ds) i ρ =
        (1 + σ - embBip1 (D2 := Fin d) τ - embBip2 (D1 := A) (trBip1 σ)) +
        (((ds.length : ℂ) • 1 + τ - S) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [Fin.sum_univ_succ]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact marginal_sum_step (ds.length : ℂ) σ (fun i => embeddedOneSite first ds i τ)
    rw [hsum]
    exact houter.add (he.kronecker Matrix.PosSemidef.one)

end ThreeQubitMajorization
