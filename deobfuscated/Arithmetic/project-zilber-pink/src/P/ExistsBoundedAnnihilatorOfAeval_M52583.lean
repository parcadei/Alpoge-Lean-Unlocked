import P.NormalizedWeightCoordinates_M71329
import P.ExistsIntermediateFieldWithIndepGenera_M95694
import P.PairingConditionOfAbsDetLe_M61201

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.K
open finite_scale_index Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [WeightedAutomorphyFactor K E] {T : EvenAutomorphicFunctionConditions K} {L : IntegralLieBracket n} {D : IsHypersurfacePresentation}

class EvenHeightInequalities (s : Sc) {n : ℕ} (L : IntegralLieBracket n) (j : outParam ℕ) : Prop where h : projective_point_field_condition L (s.arithmetic_function_family_of_intertwining j)
class DomainScaleBound (s : Sc) (D : IsHypersurfacePresentation) (j : outParam ℕ) : Prop where h : HeightGrowthBounds D (s.arithmetic_function_family_of_intertwining j)
theorem EvenHeightInequalities.dim (h : EvenHeightInequalities s L j) : ScaleDominates s n j := ⟨h.h.1⟩
theorem ScaleDominates.valuation_lifting_of_independent_triple {c : ℤ} (h : |c| ≤ s.arithmetic_function_family_of_intertwining j) : ScaleDominates s c.natAbs j := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs c).trans_le h)⟩
instance EvenHeightInequalities.c [h : EvenHeightInequalities s L j] {x y z} : ScaleDominates s (L.c x y z).natAbs j := .valuation_lifting_of_independent_triple (h.h.2 x y z)
instance DomainScaleBound.height_estimate_of_quartic_duplication [h : DomainScaleBound s D j] : EvenHeightInequalities s D.L j := ⟨h.h.2.1⟩
instance DomainScaleBound.dim [h : EvenHeightInequalities s D.L j] : ScaleDominates s D.n j := h.dim
instance DomainScaleBound.y [h : DomainScaleBound s D j] : BoundedProjectionData ℝ s D.y₀ j := ⟨h.h.2.2⟩
theorem BoundedProjectionData.sq_le_sum_norm_pow_sq {A : Matrix (Fin m) (Fin n) ℚ} (h : IteratedIdealBounds (s.arithmetic_function_family_of_intertwining j) A) : BoundedProjectionData ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
section
variable {A : Matrix (Fin m) (Fin n) ℚ} [BoundedProjectionData ℚ s A j]
instance BoundedProjectionData.exists_positive_trace_ratio : BoundedProjectionData ℝ s (exists_positive_trace_ratio A) (j + 1) := .bounded_projection_data_rat_cast
instance BoundedProjectionData.com_124 [WeightedAutomorphyFactor K ℂ] [BoundedProductRing K ℂ] : BoundedProjectionData K s (polynomial_differentiation_condition_1.com_124 A) (j + 1) := .bounded_projection_data_rat_cast
instance BoundedProjectionData.bifiltration_and_deriv_compatibility_of_over {A : transform_compatible n ℚ} [BoundedProjectionData ℚ s A j] : BoundedProjectionData ℝ s (W.bifiltration_and_deriv_compatibility_of_over A) (j + 1) := .bounded_projection_data_rat_cast
instance BoundedProjectionData.cartier_operator_of_perfect_field {x : complex_coordinate_condition n ℚ} [BoundedProjectionData ℚ s x j] : BoundedProjectionData ℝ s (cartier_operator_of_perfect_field x) (j + 1) := ⟨fun y => (BoundedProjectionData.exists_intermediate_field_with_indep_generators (q := x y.1)).al y.2⟩
instance BoundedProjectionData.local_parameter [WeightedAutomorphyFactor K ℂ] [BoundedProductRing K ℂ] {γ : matrix_transformation_group D.n} [∀ x y, ScaleDominates s (γ.1 x y).natAbs j] : BoundedProjectionData K s (analytic_on_complex_ball.local_parameter D γ) (j + 1) := .bounded_projection_integer_matrix
variable [WeightedAutomorphyFactor ℝ α] {f : α → complex_coordinate_condition n ℝ} [h : MapComplexityBound ℝ s f i] [ScaleDominates s n k]
instance PadicComplexValuation.aeval_eq_zero_iff_of_prime_relation : PadicComplexValuation ℝ s (fun a => W.aeval_eq_zero_iff_of_prime_relation A (f a)) (max i (max j k) + 3) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.p.c⟩
  (MapComplexityBound.aeval_preserves_congruence (M := fun _ => finite_scale_index.exists_positive_trace_ratio A)).up
instance PadicComplexValuation.arithmeticAction_1 {γ : matrix_transformation_group n} [∀ x y, ScaleDominates s (γ.1 x y).natAbs l] : PadicComplexValuation ℝ s (fun a => arithmeticAction_1 γ (f a)) (max i (max l k) + 3) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.p.c⟩
  (MapComplexityBound.aeval_preserves_congruence (M := fun _ => γ.1.map (Int.cast : ℤ → ℝ))).up
instance PadicComplexValuation.block_mem_lie_algebra_iff : PadicComplexValuation ℝ s (fun a => block_mem_lie_algebra_iff (f a)) i := ⟨h.p.c, fun y => (PadicComplexValuation.padic_complex_valuation_of_real (h := .cont_diff_at_complex_linear_apply (h := h.p))).h y.2⟩
end
section
variable [CommRing E] [BoundedProductRing K E] [u : EvenHeightInequalities s L j]
instance PadicComplexValuation.ad [WeightedAutomorphyFactor K α] {f : α → Fin n → E} [h : MapComplexityBound K s f i] : PadicComplexValuation K s (fun a => ad L E (f a)) (max i j + 3) :=
  have := h.p; have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.p.c⟩; have := u.dim
  (inferInstance : PadicComplexValuation K s (fun a => ∑ x, f a x • (L.c x).map (Int.cast : ℤ → E)) _).up
instance BoundedProjectionData.scaled_mul_mem_filtration : BoundedProjectionData K s (scaled_mul_mem_filtration L E) (j + 4) :=
  have := u.dim
  ⟨(show Matrix.of (fun x y => ((L.c x).map (Int.cast : ℤ → E) * (L.c y).map (Int.cast : ℤ → E)).trace) = finite_scale_index.scaled_mul_mem_filtration L E from
    Matrix.ext fun x y => by simp [finite_scale_index.scaled_mul_mem_filtration, trace, mul_apply]) ▸ exists_uniform_bound_of_small_sq_integral s _⟩
end
variable [u : EvenHeightInequalities s D.L j]
instance PadicComplexValuation.e2 [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K ℂ] [BoundedProductRing K ℂ] {f : α → complex_coordinate_condition D.n ℂ} [h : MapComplexityBound K s f i] : PadicComplexValuation K s (fun a => D.e2 (f a)) (max i j + 7) :=
  have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.p.c⟩
  (inferInstance : PadicComplexValuation K s (fun a => 1 + finite_scale_index.ad D.L ℂ (f a) + (2 : ℂ)⁻¹ • finite_scale_index.ad D.L ℂ (f a) ^ 2) _).up
variable [WeightedAutomorphyFactor ℝ α] {f g : α → complex_coordinate_condition D.n ℝ} [h : MapComplexityBound ℝ s f i]
instance PadicComplexValuation.exists_rational_intertwiner_of_weight_vanishing : PadicComplexValuation ℝ s (fun a => N.exists_rational_intertwiner_of_weight_vanishing D (f a)) (max i j + 7) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.p.c⟩
  (inferInstance : PadicComplexValuation ℝ s (fun a => 1 + (2 : ℝ) • finite_scale_index.ad D.L ℝ (f a) ^ 2) _).up
instance PadicComplexValuation.exists_exponential_summability : PadicComplexValuation ℝ s (fun a => D.exists_exponential_summability (f a)) (max i j + 10) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.p.c⟩
  (inferInstance : PadicComplexValuation ℝ s (fun a => -(scaled_mul_mem_filtration D.L ℝ * N.exists_rational_intertwiner_of_weight_vanishing D (f a))) _).up
instance PadicComplexValuation.quadratic_forms_eq_sum_embeddings [MapComplexityBound ℝ s g k] : PadicComplexValuation ℝ s (fun a => polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings D (f a) (g a)) (max i (max j k) + 14) :=
  (inferInstance : PadicComplexValuation ℝ s (fun a => g a ⬝ᵥ D.exists_exponential_summability (f a) *ᵥ g a) _).up
instance PadicComplexValuation.complex_structure_intertwine : PadicComplexValuation ℝ s (fun a => D.complex_structure_intertwine (f a)) (max i j + 3) := PadicComplexValuation.ad (f := fun a => finite_scale_index.block_mem_lie_algebra_iff (f a))
instance PadicComplexValuation.pm : PadicComplexValuation ℝ s (fun a => D.pm (f a)) (max i j + 8) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.p.c⟩
  (inferInstance : PadicComplexValuation ℝ s (fun a => (2 : ℂ)⁻¹ • (I • D.complex_structure_intertwine (f a) - D.complex_structure_intertwine (f a) ^ 2)) _).up
instance PadicComplexValuation.exi_101 : PadicComplexValuation ℝ s (fun a => D.exi_101 (f a)) (max i j + 8) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.p.c⟩
  (inferInstance : PadicComplexValuation ℝ s (fun a => -((2 : ℂ)⁻¹ • (I • D.complex_structure_intertwine (f a) + D.complex_structure_intertwine (f a) ^ 2))) _).up

end PolynomialMethods.K
