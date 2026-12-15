import P.ExistsBoundedAnnihilatorOfAeval_M52583
import P.LieNormBound_M15518

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.K
open finite_scale_index Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [WeightedAutomorphyFactor K E] {T : EvenAutomorphicFunctionConditions K} {L : IntegralLieBracket n} {D : IsHypersurfacePresentation}
open analytic_on_complex_ball (differential_height_family_condition exists_bounded_integer_kernel_generators)

theorem automorphism_product_complexity_bound [ZeroSeparation T] [ProductCoordinateModel T s] [Field E] [BoundedProductRing K E] [ScaleDominates s (smooth_transition_chain_rule K E) i] [EvenHeightInequalities s D.L j] : HasBoundedRelationComplexity T s (fun _ (g : transform_compatible D.n E) => N.ProductFieldAutomorphism D g) (max i j + 16) :=
  have h := (inferInstance : HasBoundedRelationComplexity T s (fun _ (g : transform_compatible D.n E × Unit) => IsUnit g.1.det ∧ ∀ x, g.1 * ad D.L E x = ad D.L E (g.1 *ᵥ x) * g.1) _)
  (h.comp _ _ _ (h' := bounded_doubled_coordinates h.c)).up'
instance HasBoundedRelationComplexity.algebraic_adjoin_of_dimension_gap [ZeroSeparation T] [ProductCoordinateModel T s] [Field E] [BoundedProductRing K E] [ScaleDominates s (smooth_transition_chain_rule K E) i] [EvenHeightInequalities s D.L j] [WeightedAutomorphyFactor K α] {f : α → transform_compatible D.n E} [section_coordinate_condition T s f k] :
    HasBoundedRelationComplexity T s (fun _ a => N.ProductFieldAutomorphism D (f a)) (max (max i j + 16) k + 2) := automorphism_product_complexity_bound.eval_two_relation_of_algebraic_coefficients α f k
variable [ProductCoordinateModel complex_series_value s] [WeightedAutomorphyFactor ℝ α]
theorem integral_system_complexity_bound [EvenHeightInequalities s D.L j] : HasBoundedRelationComplexity complex_series_value s (fun _ y => y ∈ homogeneous_system_of_integral_extension D.L) (j + 23) :=
  have h := (inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (y : complex_coordinate_condition D.n ℝ × Unit) => ad D.L ℝ y.1 ^ 3 = -ad D.L ℝ y.1 ∧ (D.exists_exponential_summability y.1).PosDef) _)
  (h.comp _ _ _ (h' := bounded_doubled_coordinates h.c)).up'
instance HasBoundedRelationComplexity.homogeneous_system_of_integral_extension [EvenHeightInequalities s D.L j] {f : α → complex_coordinate_condition D.n ℝ} [section_coordinate_condition complex_series_value s f i] : HasBoundedRelationComplexity complex_series_value s (fun _ a => f a ∈ homogeneous_system_of_integral_extension D.L) (max (j + 23) i + 2) := integral_system_complexity_bound.eval_two_relation_of_algebraic_coefficients α f i
instance HasBoundedRelationComplexity.pp [EvenHeightInequalities s D.L j] {f g : α → complex_coordinate_condition D.n ℝ} [section_coordinate_condition complex_series_value s f i] [section_coordinate_condition complex_series_value s g k] :
    HasBoundedRelationComplexity complex_series_value s (fun _ a => f a ∈ D.pp (g a)) (max j (max i k) + 14) :=
  (HasBoundedRelationComplexity.relation_complexity_comp (S := fun _ v y => ∃ x, ad D.L ℝ y *ᵥ x = v) inferInstance α f g i k).up'
instance HasBoundedRelationComplexity.the_104 [EvenHeightInequalities s D.L j] {f : α → transform_compatible D.n ℂ} {g : α → complex_coordinate_condition D.n ℝ} [section_coordinate_condition complex_series_value s f i] [section_coordinate_condition complex_series_value s g k] :
    HasBoundedRelationComplexity complex_series_value s (fun _ a => D.weighted_witt_matrix_condition (f a) (g a)) (max j (max i k) + 30) :=
  (HasBoundedRelationComplexity.relation_complexity_comp (S := fun _ v y => D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.exi_101 y) * v * D.exi_101 y = 0) inferInstance α f g i k).up'
instance DefinableFormula.co [EvenHeightInequalities s D.L j] : DefinableFormula complex_series_value s (fun p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => D.co p.1 p.2) (j + 50) :=
  ⟨(inferInstance : Mie_100 complex_series_value s (fun p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ =>
    I • ((D.pm p.2 * D.pm p.1 + (1 - D.pm p.2) * (1 - D.pm p.1))⁻¹ *ᵥ (D.pm p.2 *ᵥ block_mem_lie_algebra_iff p.1))) _).up'⟩
variable [DomainScaleBound s D j]
omit [WeightedAutomorphyFactor ℝ α] in
theorem bounded_complex_series_relations : HasBoundedRelationComplexity complex_series_value s (fun _ y => y ∈ D.X) (j + 45) :=
  (inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (y : complex_coordinate_condition D.n ℝ) => ∃ b : complex_coordinate_condition D.n ℝ, ((1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ b = 0 ∧
    PosDef (D.exists_exponential_summability D.y₀ * (1 - ad D.L ℝ b ^ 2) : transform_compatible D.n ℝ)) ∧
    ((1 - ad D.L ℝ b)⁻¹ * (1 + ad D.L ℝ b)) *ᵥ D.y₀ = y) _).up'.symplectic_similitude_restriction fun _ y => by
      exact (Set.ext_iff.1 (L.lie_norm_bound _ D.L _ D.mem).1.image_eq y).symm
instance HasBoundedRelationComplexity.prime_quotient_substitution_relations {f : α → complex_coordinate_condition D.n ℝ} [section_coordinate_condition complex_series_value s f i] : HasBoundedRelationComplexity complex_series_value s (fun _ a => f a ∈ D.X) (max (j + 45) i + 2) := bounded_complex_series_relations.eval_two_relation_of_algebraic_coefficients α f i
instance HasBoundedRelationComplexity.bounded_relation_complexity_of_section_coordinate {f : α → transform_compatible D.n ℝ} [section_coordinate_condition complex_series_value s f i] : HasBoundedRelationComplexity complex_series_value s (fun _ a => differential_height_family_condition D (f a)) (max i j + 55) :=
  ((inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (g : transform_compatible D.n ℝ × Unit) => N.ProductFieldAutomorphism D g.1 ∧ ∀ y ∈ D.X, g.1 *ᵥ y ∈ D.X) _).relation_complexity_comp
    (S := fun _ g _ => differential_height_family_condition D g) α f (fun _ => ()) i i (v := ⟨⟨(HasBoundedRelationComplexity.const (h := ⟨Fintype.card_sum.trans_le
      (ScaleDominates.matrix_evaluations_eq_on_domain (section_coordinate_condition.p (T := complex_series_value) (f := f)).g.c).le⟩)).symplectic_similitude_restriction fun _ _ => iff_true_intro rfl⟩⟩)).up'
section
variable {x y : α → complex_coordinate_condition D.n ℝ} [u : section_coordinate_condition complex_series_value s x k] [v : section_coordinate_condition complex_series_value s y l]
instance HasBoundedRelationComplexity.real_pair_transform_of_vanishing {g : α → transform_compatible D.n ℂ} [section_coordinate_condition complex_series_value s g i] : HasBoundedRelationComplexity complex_series_value s (fun _ a => N.real_pair_transform_condition D (g a) (x a) (y a)) (max (max i j) (max k l) + 55) :=
  (HasBoundedRelationComplexity.relation_complexity_comp (S := fun _ g (p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ) => p.2 ∈ D.X ∧ D.exi_101 p.2 *ᵥ (block_mem_lie_algebra_iff p.2 - g *ᵥ block_mem_lie_algebra_iff p.1) = block_mem_lie_algebra_iff p.2 - g *ᵥ block_mem_lie_algebra_iff p.1)
    inferInstance α g (fun a => (x a, y a)) i _ (v := ⟨u.p.mk' v.p⟩)).up'
instance HasBoundedRelationComplexity.trdeg_of_independent_coordinate_polynomials {g : α → complex_coordinate_condition D.n ℂ} [section_coordinate_condition complex_series_value s g i] : HasBoundedRelationComplexity complex_series_value s (fun _ a => D.PeriodUniformization (g a) (x a) (y a)) (max (max i j) (max k l) + 80) :=
  (HasBoundedRelationComplexity.real_pair_transform_of_vanishing (g := fun a => D.e2 (g a))).up'
end
instance DefinableFormula.automorphy_factor_pow_ne_zero_and_continuous : DefinableFormula complex_series_value s (fun p : transform_compatible D.n ℂ × complex_coordinate_condition D.n ℝ => D.automorphy_factor_pow_ne_zero_and_continuous p.1 p.2) (j + 70) :=
  ⟨(Mie_100.comp₂ (g := fun (g : transform_compatible D.n ℂ) ξ => (D.exi_101 D.y₀ * g * D.e2 ξ * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀)).det) Mie_100.exists_coordinate_slice_degree_lt_three _ Prod.fst
    (fun p : transform_compatible D.n ℂ × complex_coordinate_condition D.n ℝ => D.co D.y₀ p.2) _ _).up'⟩
instance DefinableFormula.eq_zero_of_recursive_divisibility : DefinableFormula complex_series_value s (D.co D.y₀) (j + 55) := ⟨(DefinableFormula.co.p.comp₂ _ (fun _ => D.y₀) (fun y => y) _ _).up'⟩
instance DefinableFormula.exists_bounded_integer_kernel_generators : DefinableFormula complex_series_value s (exists_bounded_integer_kernel_generators D) (j + 62) :=
  ⟨(Mie_100.comp (g := fun ξ : complex_coordinate_condition D.n ℂ => D.e2 (-star ξ)) DefinableFormula.exi_101.p _ (D.co D.y₀) _ (h' := ⟨DefinableFormula.eq_zero_of_recursive_divisibility.p⟩)).up'⟩
instance DefinableFormula.sum_100 : DefinableFormula complex_series_value s (analytic_on_complex_ball.sum_100 D) (j + 85) :=
  ⟨(DefinableFormula.not_countable_image_ball.p.comp _ _ _ (h' := ⟨DefinableFormula.automorphy_factor_pow_ne_zero_and_continuous.p.comp₂ _ (analytic_on_complex_ball.exists_bounded_integer_kernel_generators D) (fun y => y) _ _ (u := ⟨DefinableFormula.exists_bounded_integer_kernel_generators.p⟩)⟩)).up'⟩

example {R : ℕ} (finite_closure_of_mul_sub_mul : complex_series_automorphic_norm_condition) (h : HeightGrowthBounds D R) : PointedDifferentialAlgebra (A 150 R) fun b : ℝ => ∀ y ∈ D.X, ‖y‖ * analytic_on_complex_ball.sum_100 D y ≤ b ∧ ‖D.co D.y₀ y‖ ≤ b := by
  have := finite_closure_of_mul_sub_mul.coordinate_row_pairing h.1
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  exact unary_relation_complexity_bound (coordinate_row_pairing h.1) 150

end PolynomialMethods.K
