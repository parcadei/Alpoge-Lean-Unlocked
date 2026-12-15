import Statements.ZilberPinkHeights
import P.FiniteIndexCondition_M42314
import P.Cone_M08830

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace ZilberPinkHeights_1

variable {n : ℕ}

def toL (L : ZilberPinkHeights.PureShimura.LieLattice n) : finite_scale_index.IntegralLieBracket n := ⟨L.c, L.alt, L.jac⟩
def integral_bracket_lattice (L : finite_scale_index.IntegralLieBracket n) : ZilberPinkHeights.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem to_l_integral_bracket_lattice (L : finite_scale_index.IntegralLieBracket n) : toL (integral_bracket_lattice L) = L := rfl
theorem of_lattice_to_lattice (L : ZilberPinkHeights.PureShimura.LieLattice n) : integral_bracket_lattice (toL L) = L := rfl

def toD (D : ZilberPinkHeights.MixedShimura.Datum n) : ArithmeticMatrix.ApproximateRootTranslations n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def mixed_shimura_datum (D : ArithmeticMatrix.ApproximateRootTranslations n) : ZilberPinkHeights.MixedShimura.Datum n := ⟨integral_bracket_lattice D.L, D.w, D.u, D.deg, D.exists_common_valuation_denominator, D.low⟩
theorem to_datum_of_datum (D : ArithmeticMatrix.ApproximateRootTranslations n) : toD (mixed_shimura_datum D) = D := rfl
theorem of_datum_to_datum (D : ZilberPinkHeights.MixedShimura.Datum n) : mixed_shimura_datum (toD D) = D := rfl

section pure
variable (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem homogeneous_system_of_integral_extension : ZilberPinkHeights.PureShimura.periodPoints L = finite_scale_index.homogeneous_system_of_integral_extension (toL L) := rfl
theorem dom : ZilberPinkHeights.PureShimura.hermitianDomain L J₀ = finite_scale_index.prime_quotient_substitution_relations (toL L) J₀ := rfl
theorem mollify_support_and_fderiv : ZilberPinkHeights.PureShimura.complexDimension L J₀ = finite_scale_index.mollify_support_and_fderiv (toL L) J₀ := rfl
theorem exi_118 : ZilberPinkHeights.PureShimura.Special L J₀ Γ = finite_scale_index.dyadic_derivation_condition (toL L) J₀ Γ := rfl
theorem pure_is_form_eq : ZilberPinkHeights.PureShimura.IsForm L J₀ Γ = finite_scale_index.IsForm_1 (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkHeights.PureShimura.Closed L J₀ Γ = finite_scale_index.Closed_1 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Closed finite_scale_index.Closed_1
  rewrite [pure_is_form_eq L J₀ Γ]
  exact rfl

theorem pure_subvariety_eq_matrix_domain : ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ = finite_scale_index.matrix_domain_condition (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Subvariety finite_scale_index.matrix_domain_condition
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkHeights.PureShimura.chains L J₀ Γ = finite_scale_index.exists_convex_interpolation_data (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.chains finite_scale_index.exists_convex_interpolation_data
  rewrite [pure_subvariety_eq_matrix_domain L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ = finite_scale_index.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.krullDimension finite_scale_index.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkHeights.PureShimura.defect L J₀ Γ = finite_scale_index.local_derivation_defect (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.defect finite_scale_index.local_derivation_defect
  rewrite [exi_118 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem pure_optimal_eq_domain_pair : ZilberPinkHeights.PureShimura.Optimal L J₀ Γ = finite_scale_index.domain_pair_condition (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.PureShimura.Optimal finite_scale_index.domain_pair_condition
  rewrite [pure_subvariety_eq_matrix_domain L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkHeights.PureShimuraBounds.Comp L J₀ Γ = PolynomialMethods.ValuationExtensionWithFrame (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkHeights.PureShimuraBounds.Comp PolynomialMethods.ValuationExtensionWithFrame
  rewrite [pure_subvariety_eq_matrix_domain L J₀ Γ]
  exact rfl

theorem norm_kronecker_eq_mul : ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ = PolynomialMethods.norm_kronecker_eq_mul (toL L) J₀ := rfl
theorem index : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ = PolynomialMethods.sta_100 (toL L) J₀ Γ := rfl
theorem small : ZilberPinkHeights.PureShimuraBounds.Small L = PolynomialMethods.projective_point_field_condition (toL L) := rfl
theorem differentiable_at_of_commutes_with_i : ZilberPinkHeights.PureShimuraBounds.ComplexityAtMost L J₀ Γ = PolynomialMethods.subgroup_growth_condition_1 (toL L) J₀ Γ := rfl
theorem fg : ZilberPinkHeights.PureShimuraBounds.FinitelyGeneratedOfDegree = PolynomialMethods.complex_intermediate_field_bound := rfl
theorem exists_integral_lift_of_integer : ZilberPinkHeights.PureShimuraBounds.ackermannBound = PolynomialMethods.exists_integral_lift_of_integer := rfl

theorem exists_ring_maps_with_nilpotent_images (k x : ℕ) : ZilberPinkHeights.PureShimuraBounds.iteratedTower k x = PolynomialMethods.exists_ring_maps_with_nilpotent_images k x := by
  induction k with
  | zero => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, PolynomialMethods.exists_ring_maps_with_nilpotent_images]
  | succ k ih => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, PolynomialMethods.exists_ring_maps_with_nilpotent_images, ih]

theorem om : ZilberPinkHeights.PureShimuraBounds.towerBound = PolynomialMethods.characteristic_locus := by
  funext a b c d
  unfold ZilberPinkHeights.PureShimuraBounds.towerBound PolynomialMethods.characteristic_locus
  exact exists_ring_maps_with_nilpotent_images _ _

variable {r : ℕ} (θ : Fin r → ZilberPinkHeights.PureShimura.FrameMatrix L J₀ → ℂ)

theorem cone : ZilberPinkHeights.PureShimuraBounds.cone L J₀ θ = PolynomialMethods.con_100 (toL L) J₀ θ := rfl
theorem cut_out_over_field_eq : ZilberPinkHeights.PureShimuraBounds.CutOutOverField L J₀ θ = PolynomialMethods.height_region_condition (toL L) J₀ θ := rfl
theorem pure_cut_out_over_integers_eq_bounded_height : ZilberPinkHeights.PureShimuraBounds.CutOutOverIntegers L J₀ θ = PolynomialMethods.has_bounded_height_1 (toL L) J₀ θ := rfl

theorem projective_image_criterion_of_integer_coeffs (R : ℕ) (ζ : ℂ) : ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ Γ R ζ ↔ PolynomialMethods.BoundedFormSystem (toL L) J₀ θ Γ R ζ := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩⟩
  · have f := h.form
    rewrite [pure_is_form_eq L J₀ Γ] at f
    exact f
  · rewrite [pure_is_form_eq L J₀ Γ]
    exact h.form

theorem integral_coordinate_specialization : ZilberPinkHeights.PureShimuraBounds.FewOptimal L J₀ Γ θ = PolynomialMethods.subgroup_growth_condition (toL L) J₀ Γ θ := by
  funext K ω ω' V
  unfold ZilberPinkHeights.PureShimuraBounds.FewOptimal PolynomialMethods.subgroup_growth_condition
  rewrite [pure_optimal_eq_domain_pair L J₀ Γ, comp L J₀ Γ, cut_out_over_field_eq L J₀ θ, exi_118 L J₀ Γ, differentiable_at_of_commutes_with_i L J₀ Γ]
  exact rfl

theorem pure_model_bound_eq : ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ = PolynomialMethods.complex_coefficient_growth (toL L) J₀ θ Γ := by
  funext ζ C κ
  unfold ZilberPinkHeights.PureShimuraBounds.ModelBound PolynomialMethods.complex_coefficient_growth
  rewrite [closed L J₀ Γ, integral_coordinate_specialization L J₀ Γ θ, cut_out_over_field_eq L J₀ θ, fg]
  exact rfl

theorem polynomial_span_degree_estimate : ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ = PolynomialMethods.special_locus_height_bound_condition (toL L) J₀ θ Γ := by
  funext c
  unfold ZilberPinkHeights.PureShimuraBounds.OptimalHeights PolynomialMethods.special_locus_height_bound_condition
  rewrite [closed L J₀ Γ, pure_optimal_eq_domain_pair L J₀ Γ, dim L J₀ Γ, pure_cut_out_over_integers_eq_bounded_height L J₀ θ, cone L J₀ θ]
  exact rfl

theorem body (M s : ℕ) (ζ : ℂ) :
    (ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ M) (ZilberPinkHeights.PureShimuraBounds.ackermannBound s) ζ ∧
      ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ ζ (ZilberPinkHeights.PureShimuraBounds.towerBound n (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)))
        (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)) ∧
      ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => ZilberPinkHeights.PureShimuraBounds.ackermannBound^[12] (b + s)) ↔
    (PolynomialMethods.BoundedFormSystem (toL L) J₀ θ (Γ ⊓ PolynomialMethods.norm_kronecker_eq_mul (toL L) J₀ M) (PolynomialMethods.exists_integral_lift_of_integer s) ζ ∧
      PolynomialMethods.complex_coefficient_growth (toL L) J₀ θ Γ ζ (PolynomialMethods.characteristic_locus n (PolynomialMethods.exists_integral_lift_of_integer (PolynomialMethods.exists_integral_lift_of_integer s))) (PolynomialMethods.exists_integral_lift_of_integer (PolynomialMethods.exists_integral_lift_of_integer s)) ∧
      PolynomialMethods.special_locus_height_bound_condition (toL L) J₀ θ Γ fun b => PolynomialMethods.exists_integral_lift_of_integer^[12] (b + s)) := by
  rewrite [pure_model_bound_eq L J₀ Γ θ, polynomial_span_degree_estimate L J₀ Γ θ, om, exists_integral_lift_of_integer, norm_kronecker_eq_mul L J₀]
  exact and_congr (projective_image_criterion_of_integer_coeffs L J₀ _ θ _ _) Iff.rfl

end pure

theorem closed_eq_internal : @ZilberPinkHeights.OptimalSubvarieties.Closed = @is_admissible_matrix.Closed_1 := rfl
theorem subvariety_eq_matrix_domain_condition : @ZilberPinkHeights.OptimalSubvarieties.Subvariety = @is_admissible_matrix.matrix_domain_condition := rfl
theorem optimal_eq_domain_pair_condition : @ZilberPinkHeights.OptimalSubvarieties.Optimal = @is_admissible_matrix.domain_pair_condition := rfl

section theta_coordinate_value_pow_four_transform
variable (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem mixed_period_points_eq : ZilberPinkHeights.MixedShimura.periodPoints D = ArithmeticMatrix.homogeneous_system_of_integral_extension (toD D) := rfl
theorem hermitian_domain_eq_prime_quotient_relations : ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀ = ArithmeticMatrix.prime_quotient_substitution_relations (toD D) μ₀ := rfl
theorem complex_dimension_eq_mollify_support_and_fderiv : ZilberPinkHeights.MixedShimura.complexDimension D μ₀ = ArithmeticMatrix.mollify_support_and_fderiv (toD D) μ₀ := rfl
theorem mixed_arithmetic_eq : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ = ArithmeticMatrix.is_arithmetic_subgroup (toD D) μ₀ Γ := rfl
theorem mixed_special_eq_dyadic_derivation_condition : ZilberPinkHeights.MixedShimura.Special D μ₀ Γ = ArithmeticMatrix.dyadic_derivation_condition (toD D) μ₀ Γ := rfl
theorem mixed_is_form_eq : ZilberPinkHeights.MixedShimura.IsForm D μ₀ Γ = ArithmeticMatrix.IsForm_1 (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem mixed_shimura_forms_eq : ZilberPinkHeights.MixedShimura.forms D μ₀ Γ = ArithmeticMatrix.filtered_piece_le_homogeneous_image (toD D) μ₀ Γ := by
  unfold ZilberPinkHeights.MixedShimura.forms ArithmeticMatrix.filtered_piece_le_homogeneous_image
  rewrite [mixed_is_form_eq D μ₀ Γ]
  exact rfl

theorem optimal_within_eq_ideal_rank : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ Γ = ArithmeticAlgebra.ideal_rank_relation (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.MixedShimuraBounds.OptimalWithin ArithmeticAlgebra.ideal_rank_relation
  rewrite [mixed_shimura_forms_eq D μ₀ Γ]
  exact rfl

theorem mixed_forms_eq : ZilberPinkHeights.MixedShimura.forms D μ₀ = ArithmeticMatrix.filtered_piece_le_homogeneous_image (toD D) μ₀ := funext fun Γ => mixed_shimura_forms_eq D μ₀ Γ
theorem mixed_optimal_within_eq : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ = ArithmeticAlgebra.ideal_rank_relation (toD D) μ₀ := funext fun Γ => optimal_within_eq_ideal_rank D μ₀ Γ
theorem mixed_index_eq : ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ = ArithmeticAlgebra.sta_100 (toD D) μ₀ Γ := rfl
theorem small_eq_projective_point_field_condition : ZilberPinkHeights.MixedShimuraBounds.Small D = ArithmeticAlgebra.projective_point_field_condition (toD D) := rfl
theorem ackermann_bound_eq : ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound = ArithmeticAlgebra.Q.exists_integral_lift_of_integer := rfl

variable {κ : Type} (θ : (Fin n → ℂ) → κ → ℂ)

theorem mixed_cut_out_over_integers_eq : ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ = ArithmeticAlgebra.Q.has_bounded_height_1 (toD D) μ₀ θ := rfl
theorem mixed_model_equations_eq : ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ = ArithmeticAlgebra.Q.coefficient_growth_condition (toD D) μ₀ Γ θ := rfl

theorem mixed_heights_at_most_eq : ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ = ArithmeticAlgebra.Q.degree_sequence_condition (toD D) μ₀ Γ θ := by
  funext c
  unfold ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost ArithmeticAlgebra.Q.degree_sequence_condition
  rewrite [mixed_forms_eq D μ₀, mixed_optimal_within_eq D μ₀, mixed_cut_out_over_integers_eq D μ₀ θ]
  exact rfl

theorem mixed_model_iff_projective_image [Fintype κ] (R : ℕ) : ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ R ↔ ArithmeticAlgebra.Q.ProjectiveImageCriterion (toD D) μ₀ Γ θ R := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩⟩
  · have f := h.form
    rewrite [mixed_is_form_eq D μ₀ Γ] at f
    exact f
  · have f := h.cl
    rewrite [mixed_shimura_forms_eq D μ₀ Γ] at f
    exact f
  · rewrite [mixed_is_form_eq D μ₀ Γ]
    exact h.form
  · rewrite [mixed_shimura_forms_eq D μ₀ Γ]
    exact h.cl

theorem mixed_shimura_zilber_pink_holds [Fintype κ] (N s : ℕ) :
    (ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ (fun ω => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (ω + s)) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ fun b => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s)) ↔
    (ArithmeticAlgebra.sta_100 (toD D) μ₀ Γ (ArithmeticAlgebra.Q.exists_integral_lift_of_integer s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ArithmeticAlgebra.Q.ProjectiveImageCriterion (toD D) μ₀ Γ θ (ArithmeticAlgebra.Q.exists_integral_lift_of_integer s) ∧
      ArithmeticAlgebra.Q.coefficient_growth_condition (toD D) μ₀ Γ θ (fun ω => ArithmeticAlgebra.Q.exists_integral_lift_of_integer (ω + s)) ∧
      ArithmeticAlgebra.Q.degree_sequence_condition (toD D) μ₀ Γ θ fun b => ArithmeticAlgebra.Q.exists_integral_lift_of_integer (b + s)) := by
  rewrite [mixed_index_eq D μ₀ Γ, mixed_model_equations_eq D μ₀ Γ θ, mixed_heights_at_most_eq D μ₀ Γ θ, ackermann_bound_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (mixed_model_iff_projective_image D μ₀ Γ θ _) Iff.rfl))

end theta_coordinate_value_pow_four_transform

def zilber_pink_height_bound_3 : Prop := PolynomialMethods.box_parametrization_principle fun {n} L J₀ M s => ∀ Γ, PolynomialMethods.sta_100 L J₀ Γ s →
  ∃ (r : ℕ) (θ : Fin r → finite_scale_index.DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ,
    PolynomialMethods.BoundedFormSystem L J₀ θ (Γ ⊓ PolynomialMethods.norm_kronecker_eq_mul L J₀ M) (PolynomialMethods.exists_integral_lift_of_integer s) ζ ∧
      PolynomialMethods.complex_coefficient_growth L J₀ θ Γ ζ (PolynomialMethods.characteristic_locus n (PolynomialMethods.exists_integral_lift_of_integer (PolynomialMethods.exists_integral_lift_of_integer s))) (PolynomialMethods.exists_integral_lift_of_integer (PolynomialMethods.exists_integral_lift_of_integer s)) ∧
      PolynomialMethods.special_locus_height_bound_condition L J₀ θ Γ fun b => PolynomialMethods.exists_integral_lift_of_integer^[12] (b + s)

def exceptional_height_condition_1 : Prop := PolynomialMethods.box_parametrization_principle fun {n} L J₀ M s => ∀ Γ, PolynomialMethods.sta_100 L J₀ Γ s →
  ∀ (r : ℕ) (θ : Fin r → finite_scale_index.DifferentialGeneratingSystem L J₀ → ℂ) ζ, PolynomialMethods.BoundedFormSystem L J₀ θ (Γ ⊓ PolynomialMethods.norm_kronecker_eq_mul L J₀ M) s ζ → ∃ ξ,
    PolynomialMethods.BoundedFormSystem L J₀ θ (Γ ⊓ PolynomialMethods.norm_kronecker_eq_mul L J₀ M) (PolynomialMethods.exists_integral_lift_of_integer s) ξ ∧
      PolynomialMethods.complex_coefficient_growth L J₀ θ Γ ξ (PolynomialMethods.characteristic_locus n (PolynomialMethods.exists_integral_lift_of_integer (PolynomialMethods.exists_integral_lift_of_integer s))) (PolynomialMethods.exists_integral_lift_of_integer (PolynomialMethods.exists_integral_lift_of_integer s)) ∧
      PolynomialMethods.special_locus_height_bound_condition L J₀ θ Γ fun b => PolynomialMethods.exists_integral_lift_of_integer^[12] (b + s)

theorem zilber_pink_height_bound_of_unlikely_intersection (h : PolynomialMethods.unlikely_intersection_height_condition) : zilber_pink_height_bound_3 := fun n L J₀ M s a b c d e Γ i => by
  obtain ⟨r, θ, ζ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i
  exact ⟨r, θ, ζ, m, u, v⟩

theorem exceptional_height_of_finite_index_condition (h : PolynomialMethods.finite_index_condition_23) : exceptional_height_condition_1 := fun n L J₀ M s a b c d e Γ i r θ ζ g => by
  obtain ⟨ξ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i r θ ζ g
  exact ⟨ξ, m, u, v⟩

theorem pure_model_heights_iff : ZilberPinkHeights.PureShimuraBounds.ModelHeights ↔ zilber_pink_height_bound_3 :=
  ⟨fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (integral_bracket_lattice L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body (integral_bracket_lattice L) J₀ Γ θ M s ζ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body L J₀ Γ θ M s ζ).mpr m⟩⟩

theorem pure_any_model_bounds_iff : ZilberPinkHeights.PureShimuraBounds.AnyModelBounds ↔ exceptional_height_condition_1 :=
  ⟨fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (integral_bracket_lattice L) J₀ M s a b c d e Γ i r θ ζ ((projective_image_criterion_of_integer_coeffs (integral_bracket_lattice L) J₀ _ θ s ζ).mpr g)
    exact ⟨ξ, (body (integral_bracket_lattice L) J₀ Γ θ M s ξ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i r θ ζ ((projective_image_criterion_of_integer_coeffs L J₀ _ θ s ζ).mp g)
    exact ⟨ξ, (body L J₀ Γ θ M s ξ).mpr m⟩⟩

theorem theta_coordinate_value_pow_four_transform : ZilberPinkHeights.MixedShimuraBounds.Models.Heights ↔ ArithmeticAlgebra.Q.number_field_zeta_condition :=
  ⟨fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (mixed_shimura_datum D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (mixed_shimura_zilber_pink_holds (mixed_shimura_datum D) μ₀ Λ θ N s).mp m⟩,
   fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (toD D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (mixed_shimura_zilber_pink_holds D μ₀ Λ θ N s).mpr m⟩⟩

theorem iff : ZilberPinkHeights.Statement ↔ zilber_pink_height_bound_3 ∧ exceptional_height_condition_1 ∧ ArithmeticAlgebra.Q.number_field_zeta_condition :=
  and_congr pure_model_heights_iff (and_congr pure_any_model_bounds_iff theta_coordinate_value_pow_four_transform)

theorem of (a : PolynomialMethods.unlikely_intersection_height_condition) (b : PolynomialMethods.finite_index_condition_23) (c : ArithmeticAlgebra.Q.number_field_zeta_condition) : ZilberPinkHeights.Statement :=
  iff.mpr ⟨zilber_pink_height_bound_of_unlikely_intersection a, exceptional_height_of_finite_index_condition b, c⟩

end ZilberPinkHeights_1
