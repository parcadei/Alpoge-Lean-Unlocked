import Mathlib
import P.HomogeneousIdealVanishesSmul_M92753
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem analytic_bound_of_height (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (analytic_map_condition_holds : matrix_translation_half_bound) (h_arg_9854 : analytic_continuity_condition_1) (h_arg_10100 : analytic_continuity_condition_11) (h_arg_5111 : annihilator_analytic_extension_condition) (h_arg_4394 : annihilator_continuity_condition) (germ : analytic_continuity_condition_56)
    (tan : dedekind_arithmetic_condition_68) (least : complex_analytic_condition) (fin : number_field_polynomial_height_condition_6) (local_test_mul_left : analytic_continuity_condition_10) (h_arg_3486 : continuous_analytic_hypothesis) (h_arg_183 : algebraic_value_of_local_polynomial_relation) (regular_function_field_self : regular_function_field_of_defined_over) (matrix_condition_of_eq_one : analytic_continuity_criterion) (local_analytic_condition_holds : has_sum_coeff_and_polyradius_norm_le)
    (h_arg_3407 : eval_conjugate_eq_zero_of_eval_eq_zero) (derivation_aeval_eq_sum_mul_aeval_pderiv : analytic_regularity_hypothesis_1) {g r M L : ℕ} {c₀ : is_admissible_complex_matrix g r M} (X : HomogeneousConePresentation g r M L c₀) (hΛ : ∀ γ ∈ iterated_ratio_analytic_criterion g r M, laurent_series_compatible γ)
    {K : Subfield ℂ} (hKc : IsAlgClosed K) {𝒢 : Set (MvPolynomial (Fin X.n) ℂ)} (h𝒢 : 𝒢.Finite)
    (h_arg_8874 : ∀ P ∈ 𝒢, Over K P) (h_arg_4117 : Ideal.span 𝒢 = X.P)
    (hR : ∀ j, ∃ R, R ≠ 0 ∧ polynomial_subfield_condition K R ∧ ∀ v ∈ X.U.Ω, residue_weighted_subobject R (fun p => X.U.x v (X.C.f p)) (X.U.x v j) = 0)
    {z : ℕ} (D : Fin z → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (σ : double_block_equiv (g + r) → ℂ)
    {v : invariant_forms_submodule (g + r)} (wed_100 : v ∈ X.U.Ω) {y : upper_half_plane_relation (g + r) ℂ} (hy : y.det ≠ 0)
    (h_loc_10960 : y.toBlocks₁₂ = sym (fun p => σ p.1) * y.toBlocks₂₂)
    (hlo_117 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v)
    (hind : LinearIndependent ℂ fun j k => D j (X.U.x v (X.ι k))) :
    ∃ 𝔫, is_admissible_matrix.lie_subspace_compatible 𝔫 (sym v) ∧
      (∀ j, ∃ Δ ∈ eval_eq_sum_of_degree_cover 𝔫 (sym v), differentiable_on_fderiv_apply (F.exists_intermediate_field_with_indep_generators (co M) c₀) (sym v) Δ = fun k => D j (X.U.x v (X.ι k))) ∧
      is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔫 (sym v) + z ≤ complex_coordinate_degree_over_subfield K σ + exi_111 K (co M (sym v)) ∧
      (∃ T₀ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 (sym v), ∀ c k, co M T₀ k / co M T₀ c ∈ K) ∧
      ∀ 𝔮 T₁, is_admissible_matrix.SmallRangeSequence 𝔮 T₁ → F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) K (sym v) ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔮 T₁) →
        ∃ γ ∈ iterated_ratio_analytic_criterion g r M, ∃ h_arg_8307, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔫 h_arg_8307 ∧ h_arg_8307 ≤ 𝔮 ∧ is_admissible_matrix.SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 (sym v)) := by
  classical
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  have h_analytic_50 : ∀ u ∈ X.U.Ω, ∀ j, AnalyticAt ℂ (fun u => X.U.x u j) u := fun u hu => analyticAt_pi_iff.1 (X.U.ana_103 u hu)
  obtain ⟨n₁, n₂, a, hai, hn₁, h_loc_16776, h_arg_730⟩ := h_arg_3486 _ _ _ K σ (fun k => co M (sym v) k / co M (sym v) c₀)
    fun q : coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r) => y q.1 q.2
  obtain ⟨Q, auxiliary_matrix_minor, s, exists_congruent_lift_of_small_coordinates, hS, hsa, hga, hQ, h_le_3333, h_loc_9241, h_arg_5653, h_loc_5497, hδ⟩ := derivation_aeval_eq_sum_mul_aeval_pderiv _ _ _ _ X.U X.v1 X.C K 𝒢 a
    (fun p => σ p.1) y v wed_100 X.mu.sep X.full h𝒢 h_arg_8874 (h_arg_4117 ▸ X.analytic_coordinates_of_injective_deriv) hai
    (fun p => h_loc_16776 _ (isAlgebraic_algebraMap (⟨σ p.1, (le_sup_right : _ ≤ K ⊔ _)
      (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))⟩ : ↥(K ⊔ Subfield.closure _))))
    (fun j => h_loc_16776 _ (by
      obtain ⟨R, h1, h2, h3⟩ := hR j
      refine is_algebraic_of_subalgebra_inclusion (sup_le_sup_left (Subfield.closure_mono ?_) K) (h_arg_183 _ K (fun u p => X.U.x u (X.C.f p))
        (fun u => X.U.x u j) v R (analyticAt_pi_iff.2 fun p => h_analytic_50 v wed_100 _) (X.C.exists_chart_for_parameter_fiber v (hW v wed_100))
        (h_analytic_50 v wed_100 j).continuousAt h1 h2 (Filter.mem_of_superset (X.U.isOpen.mem_nhds wed_100) h3))
      rintro _ ⟨p, rfl⟩
      obtain ⟨k, hk⟩ := X.cf p
      exact Or.inr ⟨k, by simp only [hk, (X.rat v wed_100).2]; rfl⟩)) (fun i j => h_arg_730 (i, j)) hy h_loc_10960
  obtain ⟨⟨h_loc_19411, h_loc_1476, ha⟩, ⟨hs, hg⟩, hme_100, bounded_field_representation_one⟩ := id hS
  have h_mem_2487 : ∀ w ∈ auxiliary_matrix_minor, s w ∈ X.U.Ω := fun w hw => (hme_100 w hw).1.2.1
  have h_loc_19712 : ∀ u ∈ X.U.Ω, (X.C.extended_automorphy_subgroup u).det ≠ 0 := fun u hu => (X.C.ne _ (hW u hu)).2
  set c0 : (Fin n₁ ⊕ Fin n₂ → ℂ) → upper_half_plane_relation (g + r) ℂ := fun w => exists_congruent_lift_of_small_coordinates w * (X.C.extended_automorphy_subgroup (s w))⁻¹ with h_loc_10536
  have hc0 : matrix_analytic_on ℂ c0 auxiliary_matrix_minor := fun i j w hw => analytic_at_entry_mul (fun i j => hg i j w hw)
    (analytic_at_inv_entry (fun i j => AnalyticAt.comp (g := fun u => X.C.extended_automorphy_subgroup u i j) (X.C.analytic_domain i j _ (h_mem_2487 w hw)) (hs w hw))
      (h_loc_19712 _ (h_mem_2487 w hw))) i j
  have hcd : ∀ w ∈ auxiliary_matrix_minor, (c0 w).det ≠ 0 := fun w hw => by
    simp only [c0, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (hme_100 w hw).2 (inv_ne_zero (h_loc_19712 _ (h_mem_2487 w hw)))
  have hD0 : ∀ j, matrix_directional_derivative ℂ c0 a (fun i => D j (a i)) = 0 := fun j => hδ (D j) (fun t ht => (hK t).1 ht j) (hlo_117 j)
  obtain ⟨sk, μ, h_loc_23653, hμ⟩ := regular_function_field_self _ _ K a (exists_integral_adjoint_separator c0) hai h_arg_5653
  have hdn := matrix_condition_of_eq_one _ _ _ K a c0 D sk μ hai hK
    (fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hc0 i j a ha) (hcd a ha) h_loc_23653 hμ hD0
  obtain ⟨h_linIndep_16, hom⟩ := local_analytic_condition_holds _ _ c0 auxiliary_matrix_minor a sk μ h_loc_19411 h_loc_1476.isPreconnected ha hc0 hcd (fun i p q => by
    obtain ⟨-, P, hP, -, h⟩ := h_arg_5653 i p q
    exact ⟨_, h, P, hP, fun w hw => hw⟩) h_loc_23653 (fun i k => (hμ i k).1) hdn
  set A := X.C.extended_automorphy_subgroup v * y⁻¹ with valuation_test_element
  have h_loc_19519 : A * y = X.C.extended_automorphy_subgroup v := by rw [← hga, bounded_field_representation_one, hsa]
  have hA : A.det ≠ 0 := fun h0 => h_loc_19712 v wed_100 (by rw [← h_loc_19519, det_mul, h0, zero_mul])
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := analytic_matrix_of_det_ne_zero h_loc_19411 ha hc0 hA hdn h_linIndep_16 hom
  have product_index_transfer := fin g r _ _ X.U X.v1 X.C Q auxiliary_matrix_minor a s exists_congruent_lift_of_small_coordinates A X.mu X.full hS
  have hc : (fun w => A * exists_congruent_lift_of_small_coordinates w * (X.C.extended_automorphy_subgroup (s w))⁻¹) = fun w => A * c0 w := funext fun w => Matrix.mul_assoc _ _ _
  simp only [hc] at product_index_transfer
  obtain ⟨S, Γ, 𝔩, 𝔫, hM, hn, h_loc_2874, h_le_3771⟩ := product_index_transfer e2 spe_100 finite_prime_condition_of_max_valuation_diff
  rw [hsa] at h_le_3771
  obtain ⟨𝒩, h_arg_9084, hKN, -, hN⟩ := local_test_mul_left _ K a hai
  have hch : ∀ j n, D j (X.U.x v n) = fderiv ℂ (fun u => X.U.x u n) v (fderiv ℂ s a fun i => D j (a i)) := fun j n => by
    have := (hN _ ((h_arg_9084 _).2 (h_le_3333 n))).2.2.2 (D j) fun t ht => (hK t).1 ht j
    rw [fderiv_fun_comp (g := fun u => X.U.x u n) a (h_analytic_50 _ (h_mem_2487 a ha) n).differentiableAt (hs a ha).differentiableAt,
      hsa] at this
    exact this
  obtain ⟨E, hE, exi_115⟩ := (h_arg_3407 _).1 _ _ z (sym v) (fun i => exists_integral_adjoint_separator (fun w => A * c0 w) i a) (fun j i => D j (a i))
    (fun i => by
      rw [e1]
      exact (h_arg_3407 _).2 _ _ A y _ (h_loc_19519 ▸ h_loc_19712 v wed_100) h_loc_10960 (h_loc_19519 ▸ X.C.flag v wed_100) (h_loc_5497 i))
    (fun j => by rw [directional_log_deriv_eq, matrix_directional_derivative_const_mul A fun i j => hc0 i j a ha, hD0, Matrix.mul_zero, Matrix.zero_mul])
    (Fintype.linearIndependent_iff.2 fun l hl => Fintype.linearIndependent_iff.1 hind l (funext fun k => by
      have h1 := congrArg (fderiv ℂ (fun u => X.U.x u (X.ι k)) v)
        (h_loc_9241 (∑ j, l j • fun i => D j (a i)) fun i => by simpa using congrFun hl i)
      simp only [map_sum, map_smul, map_zero, ← hch] at h1
      simpa using h1))
  obtain ⟨h_loc_12790, hsub, -⟩ := hn.exists_spanning_field_generators _ ⟨_, h_loc_2874 a ha, congrArg sym hsa⟩
  have hws : ∀ w ∈ auxiliary_matrix_minor, sym (s w) ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 (sym v) := fun w hw => hsub ⟨_, h_loc_2874 w hw, rfl⟩
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ u ∈ X.U.Ω, co M (sym u) = co M (sym u) c₀ • fun k => X.U.x u (X.ι k) := fun u hu => funext fun k => by
    rw [Pi.smul_apply, (X.rat u hu).2, smul_eq_mul, F.exists_intermediate_field_with_indep_generators, mul_div_cancel₀ _ (X.rat u hu).1]
  refine ⟨𝔩, h_loc_12790, fun j => ⟨sym (fderiv ℂ s a fun i => D j (a i)), ?_, funext fun k => ?_⟩, ?_, ?_,
    fun 𝔮 T₁ hq hloc => ?_⟩
  · have h0 : a + (0 : ℂ) • (fun i => D j (a i)) = a := by simp
    have hl : HasDerivAt (fun t : ℂ => a + t • fun i => D j (a i)) (fun i => D j (a i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const fun i => D j (a i)).const_add a
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    have := tan g r 𝔩 (fun t => s (a + t • fun i => D j (a i)))
      (AnalyticAt.comp_of_eq (g := s) (f := fun t : ℂ => a + t • fun i => D j (a i)) (hs a ha)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) h0) (by
        rw [h0, hsa]
        exact (ht.eventually (h_loc_19411.mem_nhds ha)).mono fun t h => hws _ h)
    rw [h0, hsa, show deriv (fun t : ℂ => s (a + t • fun i => D j (a i))) 0 = _ from
      ((hs a ha).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm).deriv] at this
    exact this
  · set w := fderiv ℂ s a fun i => D j (a i) with hw
    have h1 := deriv_sym_line (h_analytic_50 v wed_100 (X.ι k)).differentiableAt (sym w)
    rw [comparison_sym] at h1
    rw [hch, ← h1]
    have ht : Tendsto (fun t : ℂ => v + t • w) (𝓝 0) (𝓝 v) := by
      simpa using (show Continuous fun t : ℂ => v + t • w by fun_prop).tendsto 0
    refine Filter.EventuallyEq.deriv_eq ((ht.eventually (X.U.isOpen.mem_nhds wed_100)).mono fun t h => ?_)
    have h2 : sym v + t • sym w = sym (v + t • w) :=
      ((invariant_form_coordinates_1.map_add v (t • w)).trans (congrArg _ (invariant_form_coordinates_1.map_smul t w))).symm
    simp only [h2, comparison_sym, (X.rat _ h).2]
  · have h1 := h_le_3771 E exi_115
    have h2 := normalized_coordinate_dimension_le K (co M (sym v)) c₀
    rw [Fintype.card_fin] at hE
    omega
  · obtain ⟨w, hwK, hw⟩ := (dense_pi Set.univ fun _ _ => dense_of_algebraically_closed hKc).exists_mem_open h_loc_19411 ⟨a, ha⟩
    have hxK : ∀ n, X.U.x (s w) n ∈ K := fun n => root_eq_zero_or_mem hKc (p := (Q.P (.inl n)).map (MvPolynomial.eval w))
      (fun h0 => by
        obtain ⟨t, ht⟩ := Q.lc (.inl n)
        have h1 := congrArg (fun p => p.coeff (Q.P (.inl n)).natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
        exact (hme_100 w hw).1.1 (by rw [ht, map_mul, h1, zero_mul]))
      (fun k => by rw [Polynomial.coeff_map]; exact eval_mem_of_sup_inf_closed (hQ _ k) fun i => hwK i trivial) ((hme_100 w hw).1.2.2 (.inl n))
    refine ⟨_, hws w hw, fun c k => ?_⟩
    rw [co_mul_vec_eq_map_of_real_mul_vec _ (h_mem_2487 w hw), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (X.rat _ (h_mem_2487 w hw)).1]
    exact div_mem (hxK _) (hxK _)
  · have := analytic_continuity_of_finite_data exists_square_decomposition_of_quartic lie_compatible_arithmetic_action analytic_map_condition_holds h_arg_9854 h_arg_10100 h_arg_5111 h_arg_4394 germ least hM hn hΛ
      (σ := fun w => (s w, fun x => (A * exists_congruent_lift_of_small_coordinates w) x.1 x.2)) h_loc_19411 h_loc_1476 ha
      (fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun x => analytic_at_entry_mul (f := fun _ => A)
        (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) _ _)) h_loc_2874 hq fun w hw =>
      hloc ⟨X.mu.mem _ (h_mem_2487 w hw), by
        rintro _ ⟨k, P, hP, hPK, rfl⟩ h0
        let ψ : (Fin n₁ ⊕ Fin n₂ → ℂ) → ℂ := fun w => MvPolynomial.eval (fun k => X.U.x (s w) (X.ι k)) P
        have h1 : ψ ∈ 𝒩 := by
          have : ψ = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, (fun w => X.U.x (s w) (X.ι i)) ^ m i := by
            funext w
            simp [ψ, MvPolynomial.eval_eq']
          rw [this]
          exact sum_mem fun m _ => mul_mem (hKN _ (hPK m)) (prod_mem fun i _ => pow_mem ((h_arg_9084 _).2 (h_le_3333 _)) _)
        have h2 : AnalyticOnNhd ℂ ψ auxiliary_matrix_minor := fun w hw => AnalyticAt.aeval_mvPolynomial
          (fun k => AnalyticAt.comp (g := fun u => X.U.x u (X.ι k)) (h_analytic_50 _ (h_mem_2487 w hw) _) (hs w hw)) P
        beta_reduce at h0 ⊢
        rw [co_mul_vec_eq_map_of_real_mul_vec v wed_100, homogeneous_ideal_vanishes_smul hP, mul_eq_zero_iff_left (pow_ne_zero _ (X.rat v wed_100).1), ← hsa] at h0
        rw [co_mul_vec_eq_map_of_real_mul_vec _ (h_mem_2487 w hw), homogeneous_ideal_vanishes_smul hP, show MvPolynomial.eval _ P = 0 from
          h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero h_loc_1476.isPreconnected ha ((hN ψ h1).2.2.1 h0) hw, mul_zero]⟩
    rwa [hsa] at this

end is_admissible_matrix.holds_for_admissible_forms
