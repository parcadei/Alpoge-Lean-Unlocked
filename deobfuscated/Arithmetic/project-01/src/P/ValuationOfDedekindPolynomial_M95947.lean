import P.ValuationChartHypotheses_M05640
import P.AlgebraicRelationOfCofiniteSpecializat_M70649
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace SmoothHypersurfaces_1.EffectiveForm_1
open OptionIndexEmbedding

theorem valuation_of_dedekind_polynomial : primrec_computable_arithmetic_closure → dedekind_arithmetic_condition_11 → specialized_root_height_bound → log_height_le_adelic_height_with_error → w_arith.FieldPointFunctor.dual_number_arithmetic_polynomial_condition → primitive_recursive_relation_height_bound := by
  intro cp wd exists_residue_hom fl exists_common_period_mod_ideal
  have ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ := fun f g a b => ((cp f g).1 a b).2.2.1
  have exists_ring_maps_with_nilpotent_images : ∀ k : ℕ, (Primrec fun g : ℕ => AbcStatement_1.tower_1 3 (k * (g + 1) ^ 5)) ∧ Monotone fun g : ℕ => AbcStatement_1.tower_1 3 (k * (g + 1) ^ 5) := bounded_separating_coordinates ad
  obtain ⟨T, ⟨matrix_tuple_value, affine_combination_mem_target⟩, witt_linear_map⟩ : ∃ T, (Primrec T ∧ Monotone T) ∧ w_arith.FieldPointFunctor.uniform_arithmetic_bounds_1 T := ⟨_, exists_ring_maps_with_nilpotent_images _, exists_common_period_mod_ideal⟩
  obtain ⟨pE, C, tot_100, hC⟩ := algebraic_relation_of_cofinite_specializations ad matrix_tuple_value affine_combination_mem_target
  refine ⟨_, pE, C, tot_100, fun σ b p N ι K _ _ _ y τ h_arg_4130 pb is_compatible_lie_extension ⟨c, valuation_det_le_of_span, m, combine_algebra_blocks, u, v, ξ, f, fr, pair_eq_code_of_equality, _, h_lt_532, hj, c1, c2⟩ int i => (OptionIndexEmbedding.tendsto_of_flat_valuation_transfer τ i).trans ?_⟩
  choose R hR using fun k : Fin c × Fin p => ((hj k.1).2.2.2 k.2).2
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := sum_eval_partial_derivatives (u := fun k : Fin c × Fin p => u k.1 k.2) (v := fun a k => v k.1 a k.2) (fun k => (hR k).2) fun _ => rfl
  obtain ⟨a, a', h⟩ := fl b c m p N ι K y τ u (fun j => exists_section_derivative_matrix (u j) (v j)) ξ f valuation_det_le_of_span combine_algebra_blocks is_compatible_lie_extension pair_eq_code_of_equality (fun a => (h_lt_532 a).1) (fun j => ⟨(hj j).1, (hj j).2.1, fun l e => (hj j).2.1
    (Matrix.det_eq_zero_of_column_eq_zero l fun s => (congrArg (v j s l / ·) e).trans (div_zero _))⟩) c1 c2 int
  rcases witt_linear_map (2 * (b + 1) ^ 5) (Fin p) (Fin c × Fin p) _ (le_trans (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul valuation_det_le_of_span pb]) (small b))
    (fun k => exists_uniform_lattice_bound_1 (inj k) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (small b) ((wd _ _ b).2.2 (hR k).1).2.1 ((wd _ _ b).2.2 (hR k).1).2.2) K _
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun k : Fin c × Fin p => v k.1 s k.2) ⟨t1, t2, fun _ _ => rfl, matrix_submodule_bound_combined⟩ with ⟨H, H0, finite_feature_condition, e⟩ | k
  · exact absurd (fr H ((wd _ H _).1 (finite_feature_condition.1.trans Nat.lt_two_pow_self.le) (exists_bounded_coeffs_of_mem_span finite_feature_condition.2)) e) H0
  have h0 := (Height.zero_le_logHeight₁ _).trans (OptionIndexEmbedding.tendsto_of_flat_valuation_transfer τ i)
  exact exists_exponential_counting_parameters combine_algebra_blocks (Nat.one_le_cast.2 finrank_pos) h0 (Real.log_natCast_nonneg N) (algebraic_dependence_over_tower K) (hC σ b h_arg_4130) h
    ((k (fun w t => .inr (a w, t)) (fun w t => .inr (a' w, t)) (fun w => (hj _).2.1) fun w => (hj _).2.1).trans (add_le_add le_rfl (intertwining_operator_comparison _ K)))
    (OptionIndexEmbedding.pol_100 valuation_det_le_of_span pb h0 (Nat.cast_nonneg _) (OptionIndexEmbedding.tendsto_of_flat_valuation_transfer τ) fun l => exists_residue_hom b _ K τ _ _ ((hj l.1).2.2.2 l.2).2)

end SmoothHypersurfaces_1.EffectiveForm_1
