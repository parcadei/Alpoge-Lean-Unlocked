import P.ScaleDominates_M61470
import P.FinrankAdjoinLeCardOfGaloisLabels_M86264
import P.ExistsIntermediateFieldWithIndepGenera_M82783
import P.AlgebraicIndependentOfAdjoinEqTop_M06717
import P.ExistsUniversalSupportPolynomial_M04045
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntermediateFieldLinearAlgebra.C
open Set UniformBounds_1 UniformPoints_1.C
theorem transfer_derivation_bounds {k F M σ τ ι ι' κ κ' : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {E : σ → Derivation k M M}
    {E' : τ → Derivation F M M} {Θ scale_eq_1 : M} {b : ι → M} {b' : ι' → M} {m : ℕ} {f : κ → M} (ε : κ' → κ) (h : bounded_field_representation E' F scale_eq_1 b' m f) (a : ∀ O, DualDerivationBasis F O → ∀ x, EtaleSolution E' O m (x * scale_eq_1 ^ m) 1 → EtaleSolution E O m (x * Θ ^ m) 1)
    (c : ∀ O, DualDerivationBasis F O → (∀ i, b i ∈ O) → ∀ i, b' i ∈ O) : bounded_field_representation E F Θ b m (f ∘ ε) := fun O d j l => ⟨fun π u => by
  have := (h O d (ε j) l).1 π u
  rw [mul_right_comm] at this ⊢
  exact a O d _ this, fun n => a O d _ ((h O d (ε j) l).2 (c O d n))⟩
theorem exi_113 (flt : UniformPoints_1.C.intermediate_field_valuation_bound) (uniform_point_valuation_bound : UniformPoints_1.C.derivation_order_representation_spec) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : UniformPoints_1.C.analytic_continuation_hypothesis_1 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E finite_of_separating_valuations gen even_coordinate_form _ μ l F _ _ _ _ projective_realization_bound _ p _ ⟨analytic_at_of_local_condition, v, g, tb, symmetric_shear_conjugation, hg⟩ d B hp _ total_degree_aeval_le_sq
  have prime_bound_of_valuation_reduction := DedekindValuations_4.C.prime_bound_of_valuation_reduction finite_of_separating_valuations even_coordinate_form
  have tr := DedekindValuations_4.C.trdeg_of_independent_coordinate_polynomials finite_of_separating_valuations even_coordinate_form
  have frame_residual := DedekindValuations_4.C.frame_residual finite_of_separating_valuations even_coordinate_form
  have h_surj_18 (w : M) (h : σ → K) : ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D h) := by
    rw [ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound, DedekindValuations_4.C.det_option_eq_mul_minor _ fun b => (prime_bound_of_valuation_reduction none (h b)).trans (map_zero _), ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound, RingHom.map_det]
    exact congrArg (_ * Matrix.det ·) (Matrix.ext fun a b => prime_bound_of_valuation_reduction (some a) (h b))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨arithmetic_parameter_bound_3, _, jet_eval⟩ := valuation_extension_tower (F := F) DynamicalSetting_1.base_field projective_realization_bound even_coordinate_form.fg (GT.AdjoinTower.fg_of_le le_top even_coordinate_form.fg)
  have mem_theta_addition_law_iff (o : Option σ) : g * o.elim 1 v ∈ valuation_filtration_piece D μ l := hg _ (by cases o <;> simp)
  have kl (o : Option σ) : derivation_order_condition D l (g * o.elim 1 v) := ((uniform_points_of_polynomial_bounds k K finite_of_separating_valuations.fg σ z D finite_of_separating_valuations).1 μ l).2.2.1 p _ (mem_theta_addition_law_iff o)
  suffices s : ∃ (f : Fin (d + 1) → M) (m : ℕ), 0 < m ∧ m ≤ (d + 4) * B ∧ IsTranscendenceBasis F f ∧ bounded_field_representation E F (y ^ 2)⁻¹ (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) m f by
    obtain ⟨f, m, m0, le, finite_closure_of_mul_sub_mul, h⟩ := s
    refine ⟨l, _, (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) ∘ (Fintype.equivFin (Option σ)).symm, f, m, m0, le, fun i => Submodule.subset_span ⟨l, le_rfl, _, mem_theta_addition_law_iff _, rfl⟩, finite_closure_of_mul_sub_mul,
      fun O o j q => ⟨(h O o j q).1, fun n => (h O o j q).2 fun i => ?_⟩⟩
    simpa using n (Fintype.equivFin (Option σ) i)
  by_cases ins : ∀ a, algebraMap F M a ∈ range (algebraMap K M)
  · obtain ⟨_, _, _⟩ := lie_comparison_of_sequence_inclusion (k := k) ins
    obtain ⟨e, be⟩ := exists_independent_subfamily_span_eq (algebraic_adjoin_of_subset (F := F) tb.isAlgebraic (IntermediateField.subset_adjoin F (range v))) (trdeg_eq_of_succ finite_of_separating_valuations.tb even_coordinate_form.tb total_degree_aeval_le_sq)
    obtain ⟨v', e', h_loc_25147, q, h⟩ := ValuationIntegrality_7.C.ext finite_of_separating_valuations.tb be
    have t1 : Algebra.trdeg F M = Cardinal.mk (Option (Fin d)) := total_degree_aeval_le_sq.trans (by simp)
    obtain ⟨J, D', E', complex_block_matrix, f', g', a, a'⟩ := exists_rescaled_parameter_bounds finite_of_separating_valuations even_coordinate_form prime_bound_of_valuation_reduction tr h_surj_18 exists_homogeneous_of_bounded_polynomial rel h_loc_25147 e' (q ▸ be) h t1
    have complex_sequence_estimate : algebraMap K M J ≠ 0 := (map_ne_zero _).2 complex_block_matrix
    have c0 : g / J ^ l ≠ 0 := div_ne_zero symmetric_shear_conjugation (pow_ne_zero _ complex_block_matrix)
    have h_loc_21312 (o : Option (Fin d)) : derivation_order_condition D' l (g / J ^ l * (o.map e).elim 1 v) := fun O o' π u => (a O o' _ _).1 (by
      rw [mul_right_comm, mul_right_comm (g / J ^ l), div_mul_cancel₀ _ (pow_ne_zero _ complex_block_matrix)]
      exact kl _ O (dual_derivation_basis_restrict_scalars o') π u)
    obtain ⟨group_action_of_lie_data, mb'⟩ := (uniform_points_of_polynomial_bounds F K f'.fg _ _ D' f').2.1 _ (fun o : Option (Fin d) => g / J ^ l * (o.map e).elim 1 v) l analytic_at_of_local_condition
    obtain ⟨m, le, m0, u, c, bu, c1, hc⟩ := hp F K f'.fg _ _ D' f' _ l jet_eval False.elim (Fintype.card_fin d) (fun _ => lt_max_of_lt_left one_pos) group_action_of_lie_data ⟨analytic_at_of_local_condition, v ∘ e, _, be, c0, by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [mb' h_loc_21312 none, mb' h_loc_21312 (some i)]⟩
    refine ⟨_, m, m0, le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), (transcendence_basis_scaled_option bu.1 c1 ((mul_comm y _ ▸ tensor_sum_mem_of_mul_left tr complex_block_matrix : Transcendental K (y * algebraMap K M J)).pow m0) t1).comp_equiv (finSuccEquiv d),
      transfer_derivation_bounds _ ((uniform_point_valuation_bound F K M _ _ D' _ E' f' (mul_mem_add_grading gen complex_block_matrix) g' l analytic_at_of_local_condition).2 _ _ _ (fun o : Option (Fin d) => c * o.elim 1 u) m m0 (Function.ne_iff.2 ⟨none, mul_ne_zero c0 one_ne_zero⟩) h_loc_21312
        fun o => hc _ (by cases o <;> simp)) (fun O o x w => ?_) fun O _ n o => ?_⟩
    · have := (a' O o _ _).2 w
      rwa [mul_assoc, ← mul_pow, mul_pow y, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero 2 complex_sequence_estimate)] at this
    · refine mem_of_eq_of_mem ?_ (n (o.map e))
      simp only [map_mul, map_div₀, map_pow, mul_pow]
      field_simp
  obtain ⟨t, mul_le_small_rpow⟩ := not_forall.1 ins
  have tt := symmetric_transform_components gen tr mul_le_small_rpow
  obtain ⟨e, be⟩ := exists_independent_subfamily_span_eq (Y := algebraMap K M ∘ v) (algebraic_adjoin_of_subset (F := F) (transcendence_basis_option_of_rank_le tb.1 tt even_coordinate_form.tb.cardinalMk_eq_trdeg.ge).isAlgebraic
    (range_subset_iff.2 (Option.forall.2 ⟨IntermediateField.algebraMap_mem _ t, fun i => IntermediateField.subset_adjoin F _ (mem_range_self i)⟩))) total_degree_aeval_le_sq
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial F M arithmetic_parameter_bound_3 _ _ be).1
  obtain ⟨c, c0, hc⟩ := (uniform_points_of_polynomial_bounds k M even_coordinate_form.fg _ _ E even_coordinate_form).2.2 F _ _ D' f'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero analytic_at_of_local_condition.ne'
  obtain ⟨W, ψ, psi_cast_add, hψ⟩ := siegel_uniformization_of_valuation_extension finite_of_separating_valuations gen even_coordinate_form tr h_surj_18 finite_bound_of_analytic_condition tb tt symmetric_shear_conjugation l fun o O d n π u => by
    have := (uniform_point_valuation_bound k K M σ z D y E finite_of_separating_valuations gen even_coordinate_form _ analytic_at_of_local_condition).1 _ (kl o) O d n π u
    simpa only [smooth_transition_chain_rule analytic_at_of_local_condition, Nat.add_sub_cancel] using this
  have period_function_space : algebraMap K M g ≠ 0 := (map_ne_zero _).2 symmetric_shear_conjugation
  obtain ⟨m, m0, le, f, finite_closure_of_mul_sub_mul, h⟩ := flt d B hp F M arithmetic_parameter_bound_3 _ _ D' f' ((y ^ 2)⁻¹ * c) (fun o => algebraMap K M (g * (o.map e).elim 1 v) * y ^ (l + 1) * ψ) (W + 1) W.succ_pos jet_eval (Fintype.card_fin _)
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ frame_residual)) c0) (fun o O d π u => by
      simp only [smooth_transition_chain_rule W.succ_pos, Nat.add_sub_cancel]
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact (hc O d _ _ _).2 ((hψ O d).2 _ π u)) (by
      convert be using 1
      funext i
      simp only [Option.map, Option.elim, map_mul, map_one, Function.comp]
      field_simp)
  exact ⟨f, m, m0, le, finite_closure_of_mul_sub_mul, transfer_derivation_bounds id h (fun O o x w => (hc O o _ _ _).1 (by rwa [mul_pow, ← mul_assoc] at w)) fun O o n i => mul_mem (n _) ((hψ O o).1 n)⟩
end UniformPoints_1.IntermediateFieldLinearAlgebra.C
