import P.FieldRangeLeOfRatiosGenerate_M86899
import P.DefinableVectorCombination_M22110
import P.EvalFrobeniusScaling_M24432

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FieldOfDefinition
open MvPolynomial IntermediateField Set
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation LocalPeriodChart)

theorem exists_weight_exponent_bounds (exists_finite_coefficients_of_mem_adjoin : UniformPoints_1.eventual_chain_matrix_conditions_after_map) (uniform_points_polynomial_condition_1 : UniformPoints_1.subfield_generation_condition) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.idempotent_transform_of_lie_realization := by
  intro k K _ _ cl _ _ φ ι _ y s r η n m f top tb pb
  obtain ⟨a, η', q, χ, A, B, i, v, ha, hq, hη, h_cont_106, isa_101, coordinate_transform, minimal_relation_of_independent_eval, z, q0, bracket_quadratic_form_le, representation_mem_of_pair, real_coordinate, definable_coordinate_bounds, e⟩ := pb
  obtain ⟨c1, c2⟩ := exists_finite_coefficients_of_mem_adjoin k K φ ι y
  choose a₀ complex_linear_part_basis using fun l => c1 n _ (ha l)
  choose q₀ eq using fun o => c1 n _ (hq o).1
  obtain rfl : a = φ ∘ algebraMap k K ∘ a₀ := funext fun l => (complex_linear_part_basis l).symm
  obtain rfl : q = φ.comp (algebraMap k K) ∘ q₀ := funext fun o => (eq o).symm
  have matrix_transform_bound_mono_1 : ∀ {τ : Type} (w : τ → K), Sum.elim (φ ∘ algebraMap k K ∘ a₀) (φ ∘ w) = φ ∘ Sum.elim (algebraMap k K ∘ a₀) w := fun w => funext fun o => by
    cases o <;> rfl
  have cont_diff_at_smul_fderiv_apply : ∀ {τ : Type} (w : τ → K) o, Sum.elim (algebraMap k K ∘ a₀) w o ∈ adjoin k (range w) := fun w =>
    Sum.rec (fun l => (adjoin k (range w)).algebraMap_mem (a₀ l)) fun j => subset_adjoin k _ (mem_range_self j)
  rw [matrix_transform_bound_mono_1] at hq
  choose h_loc_230 eη using fun o => SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.exists_nonzero_specialization_denominator φ (hq o).2
  obtain rfl : η' = φ ∘ h_loc_230 := funext fun o => (eη o).symm
  obtain ⟨χ, -, rfl⟩ := (c2 _).1 n χ h_cont_106
  obtain ⟨A, -, rfl⟩ := (c2 _).1 n A isa_101
  obtain ⟨B, -, rfl⟩ := (c2 _).1 n B coordinate_transform
  rw [matrix_transform_bound_mono_1] at hη
  have top' : adjoin k (range h_loc_230) = ⊤ := top_le_iff.1 (top ▸ adjoin_le_iff.2 (range_subset_iff.2 fun o => normalized_power_in_adjoin ((SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.valuation_eval_degree_bound φ).1 (hη o)) _ (cont_diff_at_smul_fderiv_apply h_loc_230)))
  have pairing_mul_vec_eq_dot : ∀ j, ∃ w, LocalPeriodChart n (Sum.elim (algebraMap k K ∘ a₀) (h_loc_230 ∘ some)) (η (.inr j)) w ∧ ∀ c, v c j = φ (w (.inr c)) := fun j => by
    obtain ⟨v', h⟩ := definable_coordinate_bounds j
    replace h : LocalPeriodChart n (φ ∘ Sum.elim (algebraMap k K ∘ a₀) (h_loc_230 ∘ some)) (φ (η (.inr j))) (Sum.elim v' (v · j)) := matrix_transform_bound_mono_1 (h_loc_230 ∘ some) ▸ h
    choose w hw using SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.exists_preimage_of_local_period_chart φ h
    rw [← funext hw] at h
    exact ⟨w, (SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.coordinate_derivative_of_simple_root φ).1 h, fun c => (hw (.inr c)).symm⟩
  choose w signed_coordinate_entry_1 hw using pairing_mul_vec_eq_dot
  have h_loc_25147 : IsTranscendenceBasis k (h_loc_230 ∘ some) := transcendence_basis_of_dependent_extension_1 tb fun j => algebraic_of_period_chart (signed_coordinate_entry_1 j) _ (cont_diff_at_smul_fderiv_apply _)
  obtain ⟨D, exists_valuation_comparison_family, -⟩ := (exists_homogeneous_of_bounded_polynomial k K (show (⊤ : IntermediateField k K).FG from top ▸ fg_adjoin_of_finite (finite_range η)) (Fin r) _ h_loc_25147).1
  have period_pairing_sequence : (Matrix.of v).det = φ (eval_complexity_bound D (η ∘ .inr)) := by
    rw [eval_complexity_bound, RingHom.map_det]
    congr 1
    ext c j
    refine (hw j c).trans (congrArg φ (coordinate_eq_derivation (signed_coordinate_entry_1 j) (D c) (.inr c) (Sum.rec (fun l => ?_) fun b => ?_)))
    · exact ((D c).map_algebraMap (a₀ l)).trans (if_neg Sum.inr_ne_inl).symm
    · exact (exists_valuation_comparison_family.dual c b).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)
  rw [pderiv_map, map_witt_eval] at bracket_quadratic_form_le
  rw [map_witt_eval] at q0 representation_mem_of_pair
  rw [eval_frobenius_scaling] at z
  rw [eval_frobenius_scaling, eval_frobenius_scaling, period_pairing_sequence, Function.comp_apply, ← map_pow, ← map_mul, ← map_mul, ← map_mul] at e
  let _ : Algebra k ℂ := (φ.comp (algebraMap k K)).toAlgebra
  exact ⟨h_loc_230, q₀, χ, A, B, i, D, top', exists_valuation_comparison_family, ((uniform_points_polynomial_condition_1 k ℂ _).1 cl χ).1 minimal_relation_of_independent_eval, (map_eq_zero φ).1 z, (map_eq_zero _).1 q0, (map_ne_zero _).1 bracket_quadratic_form_le, (map_ne_zero _).1 representation_mem_of_pair,
    (map_eq_zero (φ.comp (algebraMap k K))).1 real_coordinate, φ.injective e⟩
end UniformPoints_1.FieldOfDefinition
