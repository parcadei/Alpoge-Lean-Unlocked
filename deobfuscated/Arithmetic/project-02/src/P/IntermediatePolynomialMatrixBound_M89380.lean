import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

namespace ParametricMatrix

open Filter

variable {K : Type} [Field K] {A : Subfield K}

theorem parametric_matrix_entries {r : ℕ} (M : ∀ τ : supported_on K, Matrix (Fin r) (Fin r) τ.k)
    (p : ∀ τ : supported_on K, Fin r → τ.k) (c : Fin r) (hM : ∀ i j, NaturalScalarFamilyCondition A fun τ => M τ i j)
    (hp : ∀ i, NaturalScalarFamilyCondition A fun τ => p τ i) (i j : Fin r) :
    NaturalScalarFamilyCondition A fun τ => (M τ).updateCol c (p τ) i j := by
  by_cases h : j = c
  · subst h
    simpa [Matrix.updateCol_self] using hp i
  · simpa [Matrix.updateCol_ne h] using hM i j

variable (hA : ParametricPolynomialLaws A) (hm : RationalAdjointSpanLaws A) {J : Type} [Fintype J] {r : ℕ}
  (M : ∀ τ : supported_on K, Matrix (Fin r) J τ.k) (ω : supported_on K → J → ℝ)
  (hM : ∀ i j, NaturalScalarFamilyCondition A fun τ => M τ i j) (hω : ∀ j, Mat_100 A fun τ => ω τ j)
include hA hm hM hω

theorem rational_adjoint_span_constants : Mat_100 A fun τ => valuation_constant τ.v (M τ) (ω τ) :=
  hm.sup (Fin r → J) (fun σ τ => τ.v ((M τ).submatrix id σ).det * ∏ j, ω τ (σ j)) fun σ =>
    hm.mul _ _ (hm.atom _ (hA.det r (fun τ => (M τ).submatrix id σ) fun i j => hM i (σ j)))
      (hm.prod (Fin r) Finset.univ (fun j τ => ω τ (σ j)) fun j _ => hω (σ j))

omit hA in
theorem rational_adjoint_span_top : Mat_100 A fun τ => top τ.v (M τ) (ω τ) :=
  hm.sup (Fin r × J) (fun q τ => τ.v (M τ q.1 q.2) * ω τ q.2) fun q =>
    hm.mul _ _ (hm.atom _ (hM q.1 q.2)) (hω q.2)

theorem rational_adjoint_span_valuation_scale : Mat_100 A fun τ => valuation_scale τ.v (M τ) (ω τ) :=
  hm.mul _ _ (hm.pow _ r (hm.max _ _ hm.one (rational_adjoint_span_top hm M ω hM hω)))
    (hm.max _ _ hm.one (hm.inv _ (rational_adjoint_span_constants hA hm M ω hM hω)))

theorem rational_adjoint_span_neighborhood (p : ∀ τ : supported_on K, Fin r → τ.k) (hp : ∀ i, NaturalScalarFamilyCondition A fun τ => p τ i) :
    Mat_100 A fun τ => exists_finite_valuation_neighborhood τ.v (M τ) (ω τ) (p τ) := by
  have hs : Mat_100 A fun τ => ⨆ x : (Fin r → J) × Fin r,
      τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j) :=
    hm.sup ((Fin r → J) × Fin r) (fun x τ => τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j)) fun x =>
      hm.mul _ _ (hm.atom _ (hA.det r _ (parametric_matrix_entries (fun τ => (M τ).submatrix id x.1) p x.2
          (fun i j => hM i (x.1 j)) hp)))
        (hm.prod (Fin r) _ (fun j τ => ω τ (x.1 j)) fun j _ => hω (x.1 j))
  exact hm.congr _ _ (hm.mul _ _ hs (hm.inv _ (rational_adjoint_span_constants hA hm M ω hM hω)))
    (Eventually.of_forall fun τ => (div_eq_mul_inv _ _).symm)

end ParametricMatrix

open ParametricMatrix in
theorem intermediate_polynomial_matrix_bound : intermediate_field_bounds_of_pullback_and_span := fun hA hm K _ _ _ A _ M ω hM hω =>
  ⟨rational_adjoint_span_constants (hA K A) (hm K A) M ω hM hω, rational_adjoint_span_valuation_scale (hA K A) (hm K A) M ω hM hω,
    fun p hp => rational_adjoint_span_neighborhood (hA K A) (hm K A) M ω hM hω p hp⟩

end w_arith.ValuedFieldExtensions_5.RingExpr
