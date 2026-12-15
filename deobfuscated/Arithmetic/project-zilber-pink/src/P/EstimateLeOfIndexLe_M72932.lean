import P.ExistsFiniteFiberOffExceptionalSet_M87685
import P.StageBoundMono_M44305
import P.NormKroneckerEqMul_M18682

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S ArithmeticMatrix.matrix_index_condition ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open is_admissible_matrix (co is_semisimple_ad_of_commuting is_admissible_complex_matrix)
open PolynomialMatrix_4 (E Le ContainsSpecialLinear_1 con_101 exists_alg_hom_of_relations)
open PolynomialMethods.B (residue_subgroup)
open finite_scale_index.analytic_on_complex_ball (sum_100 local_parameter)

variable {b b' : ℕ} (l : b ≤ b')
include l
theorem SiegelTransformationBounds.mono {g r M a : ℕ} (h : SiegelTransformationBounds g r M a b) : SiegelTransformationBounds g r M a b' :=
  ⟨h.law, h.low, fun T m => (h.scaled_span_pow_mul_mem T m).imp fun _ p => ⟨p.1.trans l, p.2⟩, fun T m => (h.filtered_independent_frame T m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
theorem FilteredRationalSection.mono {D κ} [Fintype κ] {t : _ → κ → ℂ} {Λ a j 𝒥} (h : FilteredRationalSection D t Λ a j b 𝒥) : FilteredRationalSection D t Λ a j b' 𝒥 :=
  ⟨h.integral_of_derivation_valuation_bounds, h.law, h.low, fun y m => (h.filtered_independent_frame y m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}
theorem BasePointFreeForms.mono {e : TaggedMatrixPreservation D μ₀ r B 𝔲} (h : BasePointFreeForms e b) : BasePointFreeForms e b' := ⟨h.1.trans l, h.2.1.trans l, fun _ _ _ => PolynomialMethods.B.log_height_monomials_le_1 (h.2.2.1 _ _ _) l,
  fun t m A p q i => (h.2.2.2 t m A p q i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) p)⟩
theorem index_finset_subset {Γ} : bounded_degree_functions_1 D μ₀ Γ b ⊆ bounded_degree_functions_1 D μ₀ Γ b' := fun _ ⟨k, p, s, f, h, q⟩ =>
  ⟨k, p.trans l, s, f, fun c m => ⟨fun i => PolynomialMethods.B.log_height_monomials_le_1 ((h c m).1 i) l, (h c m).2⟩, q⟩
omit l
theorem estimate_le_of_index_le {F k R} (g : PolynomialMethods.GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (l : k ≤ 999) : E k R ≤ F R := special_linear_of_iterate (m := 0) g b le_rfl l
theorem polynomial_bound_of_continuation (evr_100 : is_admissible_matrix.vector_submodule_of_matrix) (scaled_det_eq_of_mem_span : is_admissible_matrix.analytic_continuation_condition_4) : analytic_polynomial_condition_21 := by
  rintro fs sc sr up F pol_113 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R matrix_transform_bound_mono_1 cs affine_lie_morphism_of_torsion_fixed q0 rational_matrix_to_real_1 bal exists_uniform_length_of_degree_growth Γ lb δ _ ⟨𝒢, hG, rfl⟩
  have h_loc_15100 : ContainsSpecialLinear_1 (R + M) := exists_uniform_length_of_degree_growth.indexed_integral_expression.mono le_add_self
  obtain ⟨a, p, fs⟩ := fs g M r (E 95 (R + M)) (exists_uniform_length_of_degree_growth.mono le_rfl le_self_add) ⟨PolynomialMatrix_4.bound_mono_right 95 le_add_self, exists_alg_hom_of_relations 95 (matrix_transform_bound_mono_1.2.1.trans le_self_add)⟩
  obtain ⟨a', p', j, pj, 𝒥, sc, ms⟩ := sc n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R matrix_transform_bound_mono_1 cs affine_lie_morphism_of_torsion_fixed q0 rational_matrix_to_real_1 bal exists_uniform_length_of_degree_growth
  rw [PolynomialMatrix_4.exp_iterate_add] at p fs
  replace up := up n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ a a' j _ 𝒥 (h_loc_15100.E _) p (PolynomialMatrix_4.up p') (PolynomialMatrix_4.up pj)
    ((sr n D μ₀ h₀ g r B 𝔲 e R matrix_transform_bound_mono_1).mono (PolynomialMatrix_4.up (PolynomialMatrix_4.bound_mono_right 3 le_self_add))) fs (sc.mono (PolynomialMatrix_4.up le_rfl))
    (fun γ h => ⟨lb.1.1 γ h, let ⟨β, y, δ, δ', z, w, v⟩ := lb.2 γ h; ⟨β, y, δ, ⟨δ', z, w⟩, v⟩⟩) δ
  obtain ⟨π₁, π₂, π, -⟩ := (evr_100 g' 0).2 g r M
  have homogeneous_relation_matrix : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, (show SiegelGeometry.WittCoordinateLift (g' + 0) from τ (e.σ μ).2) ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g' 0 := fun μ m =>
    ⟨(ms _ (field_range_le_of_ratios_generate e m).2.1).1, ms _ (field_range_le_of_ratios_generate e m).2.1⟩
  have ev : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ P, eval (exists_generators_with_coordinate_ratios (co M) (fun y => SiegelGeometry.number_field_evaluation_estimate M (τ y)) (e.σ μ)) (rename (fun k => (π₁ k, (π₂ k).2)) P) =
      eval (co M (exists_combined_theta_data e τ μ)) P := fun μ m P => by
    rw [eval_rename]
    have : ∀ k : is_admissible_complex_matrix g' 0 M, co M (show SiegelGeometry.WittCoordinateLift (g' + 0) from τ (e.σ μ).2) k = SiegelGeometry.number_field_evaluation_estimate M (τ (e.σ μ).2) k.2 := by
      rintro ⟨_ | o, c⟩
      exacts [(((evr_100 g' 0).1 _ (homogeneous_relation_matrix μ m)).2.2.2 M (none, c)).2, o.1.1.elim0]
    exact congrArg (eval · P) (funext fun k => ((π _ (field_range_le_of_ratios_generate e m).1 _ (homogeneous_relation_matrix μ m) k).trans (congrArg (_ * ·) (this _))).symm)
  have le : E 2 (δ + E (1 + 95) (R + M)) ≤ F (δ + R + M) := by
    have norm_sq_mul_pow_le_sum_of_squares := h_loc_15100.mono (show _ ≤ δ + R + M by omega)
    exact (PolynomialMatrix_4.bound_mono_right 2 (con_101 (k := 1 + 95) norm_sq_mul_pow_le_sum_of_squares (.add (.measure_singleton_eq_zero (exists_alg_hom_of_relations _ (by omega))) (.measure_singleton_eq_zero (PolynomialMatrix_4.bound_mono_right _ (by omega)))))).trans
      ((PolynomialMatrix_4.exp_iterate_add _ _ _).trans_le (estimate_le_of_index_le pol_113 norm_sq_mul_pow_le_sum_of_squares (by norm_num)))
  refine normalized_lie_matrix_bound (D := D.box_parametrization_bot) (fun _ => And.left) fun μ m z => ?_
  obtain ⟨P, hP, z⟩ : ∃ P ∈ 𝒢, eval (co M (exists_combined_theta_data e τ μ)) P ≠ 0 := by
    by_contra! y
    exact z ⟨m, ((scaled_det_eq_of_mem_span g r g' 0).1 _ _).1.2 ⟨(field_range_le_of_ratios_generate e m).1, homogeneous_relation_matrix μ m⟩, y⟩
  obtain ⟨T, u, v⟩ := up (rename _ P) ⟨(hG P hP).1.imp fun _ y => ⟨y.1, y.2.rename_isHomogeneous⟩, fun _ => trivial⟩
  obtain ⟨f, y, w⟩ : ∃ f ∈ T, f μ ≠ 0 := by
    by_contra! y
    exact z ((ev μ m P).symm.trans (v.ge ⟨m, y⟩).2)
  exact ⟨f, index_finset_subset le (u y), w, fun ν k => (v.le ⟨k.1, (ev ν k.1 P).trans (k.2.2 P hP)⟩).2 f y⟩
end ArithmeticAlgebra.DirectSumDecomposition
