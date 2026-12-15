import P.MultivariatePolynomialCondition_M47861
import P.ArithmeticAction_M89826

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra Matrix MvPolynomial
open integral_matrix_polynomial_bound (WeightedPullbackData pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def integral_polynomial_criterion_5 : Prop := differential_certificate_induction fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E ∧ IndependentResidueFamily m R m g) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ j, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0
def integral_polynomial_property_7 : Prop := ∀ (D : IsHypersurfacePresentation) c R, HeightGrowthBounds D R → c ∈ D.X → dependent_automorphy_entries ℝ R c → ∃ s : Finset (matrix_transformation_group D.n), s.card ≤ F R ∧ (∀ a ∈ s, a ∈ D.norm_kronecker_eq_mul 3 ∧ Adj_101 (F R) a) ∧
  subgroup_coefficient_ring (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → WeightedPullbackData D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le a.1) * D.pm c +
    (1 - D.pm c) * intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le a.1) * (1 - D.pm c)).det = 1
def integral_generators_polynomial_condition : Prop := differential_certificate_induction fun T m R => ∀ (x : Fin (T.n + 1) → T.R) f, (∀ b, lowering_eq_inv_smul_raising m R (x b)) → AlgebraicIndependent Alg_100 x →
  (∀ i, IsIntegral (Algebra.adjoin Alg_100 (Set.range x)) (m.z i)) → lowering_eq_inv_smul_raising m R f → ∃ q : Polynomial (MvPolynomial (Fin (T.n + 1)) Alg_100),
    q.Monic ∧ Irreducible q ∧ q.natDegree ≤ F R ∧ (∀ i, ZeroFreePolydisc (F R) (q.coeff i)) ∧ q.eval₂ (aeval x : _ →ₐ[Alg_100] T.R) f = 0
def polynomial_specialization_condition_66 : Prop := differential_certificate_induction fun T m R => ∀ f, lowering_eq_inv_smul_raising m R f → (T.recursive_weight_bound f).natDegree ≤ R ∧ (∀ j, lowering_eq_inv_smul_raising m (F R) ((T.recursive_weight_bound f).coeff j)) ∧
  (f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ → ∃ P : MvPolynomial m.κ Alg_100, ZeroFreePolydisc (F R) P ∧ f = aeval m.z P ∧ ∀ j, T.ideal_tuple_condition j f → P.IsHomogeneous j)
def exists_common_algebraic_germ_scaling : Prop := differential_certificate_induction fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R) (ξ : T.X), ∀ j ≤ R, Fintype.card ι ≤ R → GeneralPosition_1 ξ →
  (∀ i, u i ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ T.ideal_tuple_condition j (u i) ∧ ∀ l, ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (T.ev ξ (u i) / T.ev ξ (u l))) → (∀ x, ∃ i, T.ev x (u i) ≠ 0) →
    ∃ c : Alg_100, c ≠ 0 ∧ ∀ i, GermExpressionBound m (F R) (c • u i)
def theta_ratio_dependence : Prop := ∀ (D : IsHypersurfacePresentation) M R y, HeightGrowthBounds D R → Ari_100 M R → D.complex_matrix_function_condition y → dependent_automorphy_entries ℝ R y → ∀ i j, is_dependent_over_set (F R) ((S.C D).θ M y i / (S.C D).θ M y j)

end PolynomialMethods.M
