import P.ExistsSubstHomPreservingConstant_M02626
set_option autoImplicit false
set_option pp.maxSteps 9
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.block_matrix_data
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}

theorem coeff_single_one_pow {σ : Type} (b : σ) (F : MvPowerSeries σ ℂ) (n : ℕ) : coeff (.single b 1) (F ^ (n + 1)) =
    (n + 1 : ℕ) * constantCoeff F ^ n * coeff (.single b 1) F := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeff_single_one_mul_2, ih, map_pow]; push_cast; ring
theorem valuation_restriction_of_extension_hypotheses (parabolic_conjugation_integrality : exists_adjoint_weight_projector) (valuation_intermediate_field_1 : valued_extension_condition_9) (ptr : differential_height_field_valuation_condition) : valuation_restriction_principle := by
  intro T m V p G s g Φ x I τ A π s' θ Θ σ exists_integral_commutator_expansion mp x1 dt o le compatible_lift_of_unit_eval pi pb fx polynomial_index_of_pair projective_realization_bound variable_degree_and_coeff_le hσ b
  obtain ⟨c, bounded_relation_complexity_of_section_coordinate⟩ := exists_integral_commutator_expansion.exists_maximal_ideal_of_valuation
  obtain ⟨lt, h_loc_21154, h_loc_14093⟩ := valuation_prime_and_root_lt_one G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have rational_matrix_bound_of_similitude := (valuation_intermediate_field_1 T m V p G x I τ c).1 bounded_relation_complexity_of_section_coordinate
  have valuation_subring_coordinate_criterion : ∀ i, m.z i ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := fun i => (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = σ π / π := ⟨_, rfl⟩
  have h_loc_3400 : ω ∈ V := (root_eq_zero_or_mem V G.1.one_lt (by
    rw [← mul_pow_sub_one G.1.ne_zero, hω, div_pow, ← map_pow, pi, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), mul_one])).1
  have h_mem_1723 : π ∈ Alg_100 := mem_algebraicClosure_iff.2 (.of_pow (Nat.sub_pos_of_lt G.1.one_lt) (pi ▸ (isAlgebraic_nat p).neg))
  rw [← hω]
  refine height_pair_log_bound V G.1 lt _ (fun b d => ⟨?_, mul_mem (inv_mem (natCast_mem _ p)) (sub_mem (rational_matrix_bound_of_similitude _ _) (mul_mem (bounded_relation_complexity_of_section_coordinate _) (rational_matrix_bound_of_similitude _ _)))⟩) dt _
    (fun d => sub_mem (sub_mem (polynomial_index_of_pair _ _) (mul_mem (c.1.1 _) (polynomial_index_of_pair _ _))) (ite_mem.2 ⟨fun _ => h_loc_3400, fun _ => zero_mem _⟩)) fun S hS => ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.1.ne_zero
    have m0 := mp (I b.succ) (I 0) 0
    have m1 := mp (I b.succ) (I 0) (.single d.succ 1)
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_pow, coeff_single_one_mul_2, coeff_single_one_pow, c.2.2.1, exists_integral_commutator_expansion.pb.1 x, exists_integral_commutator_expansion.pb.2, x1,
      linear_coeff_coordinate c _ 0, if_neg (Fin.succ_ne_zero d)] at m0 m1
    refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem m1 (mul_mem (pow_mem (c.1.1 (I b.succ)) n) (compatible_lift_of_unit_eval _ (mem_subgroup_space_of_mem_top (le.trans inf_le_left)
      (projective_filtration_family m V (I b.succ)).2) (.single d.succ 1)))) (mul_mem m0 ((exists_integral_commutator_expansion.fr (I 0)).1 (.single d.succ 1))))
    simp only [Matrix.smul_apply, smul_eq_mul, mollify_support_and_fderiv, of_apply, projective_filtration_family]
    field_simp
    ring
  obtain ⟨y, ⟨a, ha, t, e⟩, ry, pairing_bound_of_geometric_decay⟩ := ptr T m V p G s g Φ x I τ A π S exists_integral_commutator_expansion mp x1 dt o (le.trans inf_le_left) compatible_lift_of_unit_eval pi hS
  obtain ⟨t', ht⟩ := hσ a ha
  rw [← e, T.adjoint_commutator_estimate, inv_smul_smul, T.adjoint_commutator_estimate] at ht
  obtain ⟨u, hu⟩ : ∃ u : T.R → ℂ, ∀ f, u f = (T.ev y f - T.ev x f) / π := ⟨_, fun _ => rfl⟩
  simp only [← hu] at pairing_bound_of_geometric_decay
  have h_loc_9419 : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, CompatibleRingLift V (τ f) → u f ∈ V := fun f h i => sub_add_cancel (u f) _ ▸ add_mem (smul_mem_subring_matrix (pairing_bound_of_geometric_decay f h i))
    (sum_mem fun d _ => mul_mem (i _) (hS d).1)
  have map_zeta_ratio_inv_action : ∀ i, m.z i ∈ T.exists_base_coordinates_of_galois_stable_line A := fun i a k => valuation_subring_coordinate_criterion i a (le k).1
  have determinant_product_equations_of_fintype : ∀ i, CompatibleRingLift V (τ (m.z i)) := fun i => compatible_lift_of_unit_eval _ (mem_subgroup_space_of_mem_top (le.trans inf_le_left) (projective_filtration_family m V i).2)
  have unit_equation_ratio_height_le : ∀ i, Θ (m.z i) ∈ T.exists_base_coordinates_of_galois_stable_line A := fun i a k => fixed_of_conjugate_fixed parabolic_conjugation_integrality pb (valuation_subring_coordinate_criterion i _ (le k).2)
  have exists_injective_matrix_extension : ∀ i, V.valuation (σ (u (m.z i)) - u (m.z i)) < 1 := fun i => by
    simpa only [pow_one] using projective_realization_bound _ (h_loc_9419 _ (map_zeta_ratio_inv_action i) (determinant_product_equations_of_fintype i)) (mem_algebraicClosure_iff.1 (hu _ ▸ div_mem (sub_mem (ry i) (bounded_relation_complexity_of_section_coordinate i)) h_mem_1723))
  have sV : ∀ i, σ (u (m.z i)) ∈ V := fun i => sub_add_cancel (σ (u (m.z i))) _ ▸ add_mem (smul_mem_subring_matrix (exists_injective_matrix_extension i)) (h_loc_9419 _ (map_zeta_ratio_inv_action i) (determinant_product_equations_of_fintype i))
  have h_mem_587 := fun i => h_loc_9419 _ (unit_equation_ratio_height_le i) (polynomial_index_of_pair i)
  have shifted_commutator_sandwich_eq_zero : ∀ i, σ t.1 * (T.ev x (m.z i) + ω * π * σ (u (m.z i))) * s'.1 = t' * t.1 * (T.ev x (m.z i) + π * u (Θ (m.z i))) := fun i => by
    have a1 : T.ev (t • y) (m.z i) = _ := m.map_zeta_ratio_inv_action i t y
    have a2 : T.ev (t • θ • y) (m.z i) = _ := m.map_zeta_ratio_inv_action i t _
    have a3 : T.ev (s' • θ • y) (m.z i) = _ := m.map_zeta_ratio_inv_action i s' _
    have := ht i
    rw [a1, a2, map_mul, pow_one] at this
    rw [hω, div_mul_cancel₀ _ h_loc_21154, ← map_mul, hu, hu, mul_div_cancel₀ _ h_loc_21154, mul_div_cancel₀ _ h_loc_21154, map_sub, variable_degree_and_coeff_le, pb x, fx,
      add_sub_cancel, add_sub_cancel, this, pb, a3]
    ring
  have mul_106 := shifted_commutator_sandwich_eq_zero (I 0)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := shifted_commutator_sandwich_eq_zero (I b.succ)
  have e0 := pairing_bound_of_geometric_decay _ (map_zeta_ratio_inv_action (I 0)) (determinant_product_equations_of_fintype _)
  have antilinear_part_eq := pairing_bound_of_geometric_decay _ (map_zeta_ratio_inv_action (I b.succ)) (determinant_product_equations_of_fintype _)
  simp only [linear_coeff_coordinate c, Fin.succ_ne_zero, Fin.succ_inj, if_false, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, sub_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e0 antilinear_part_eq
  have weighted_basis_element := c.1.1 (I b.succ)
  refine Eq.trans_lt (congrArg _ ?_) (V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt
    (weighted_bounds_mul (pairing_bound_of_geometric_decay _ (unit_equation_ratio_height_le (I 0)) (polynomial_index_of_pair _)) weighted_basis_element) (pairing_bound_of_geometric_decay _ (unit_equation_ratio_height_le (I b.succ)) (polynomial_index_of_pair _))) (weighted_bounds_mul (V.valuation.map_add_lt (exists_injective_matrix_extension (I b.succ)) antilinear_part_eq) h_loc_3400))
    (weighted_bounds_mul (V.valuation.map_add_lt (exists_injective_matrix_extension (I 0)) e0) (mul_mem weighted_basis_element h_loc_3400))) (weighted_bounds_mul h_loc_14093 (mul_mem h_loc_3400 (sub_mem
      (mul_mem (sV (I b.succ)) (h_mem_587 (I 0))) (mul_mem (sV (I 0)) (h_mem_587 (I b.succ)))))))
  simp only [dotProduct, mollify_support_and_fderiv, of_apply, sub_mul _ _ (S _), Finset.sum_sub_distrib, mul_assoc (T.ev x _), ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 t.ne_zero) s'.ne_zero) h_loc_21154) ?_
  rw [x1] at mul_106
  linear_combination (T.ev x (m.z (I b.succ)) + π * u (Θ (m.z (I b.succ)))) * mul_106 - (1 + π * u (Θ (m.z (I 0)))) * ad_mul_vec_eq_inclusion_mul_ad_mul_projection

end finite_scale_index.ValuationLinearAlgebra.block_matrix_data
