import P.DerivationFinsetProd_M26840

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.PrimeMatrixOrbits
open Matrix Finset finite_scale_index.L Adj_101 ModularMatrix_2
section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {h y z : complex_coordinate_condition n K} {g : GL (Fin n) K} {i j : ℤ}
theorem local_subgroup_bounds_mono (o : i ≤ j) : lo L h i ≤ lo L h j := iSup₂_le fun _ p _ => mem_lo_of_mem_wt_of_le (p.trans o)
theorem ad_mem_graded_sum (p : y ∈ lo L h i) (q : z ∈ lo L h j) : ad L K y *ᵥ z ∈ lo L h (i + j) :=
  weight_space_sup_induction (ad L K · *ᵥ z ∈ _) (by simp [ad_zero_2]) (fun x y p q => by rw [ad_add_3, add_mulVec]; exact add_mem p q) (fun _ a y p =>
    weight_space_sup_induction (ad L K y *ᵥ · ∈ _) (by simp) (fun x z p q => mulVec_add (ad L K y) x z ▸ add_mem p q)
      (fun _ b _ q => mem_lo_of_mem_wt_of_le (add_le_add a b) (mul_vec_mem_of_weight_add p q)) q) p
theorem extension_apply_lower [CharZero K] (e : determinant_product_equations L y g) (p : y ∈ lo L h j) (o : j ≤ 0) (q : z ∈ lo L h i) : g.1 *ᵥ z - z ∈ lo L h (j + i) := by
  have k : ∀ w ∈ lo L h (j + i), ad L K y *ᵥ w ∈ lo L h (j + i) := fun w m => local_subgroup_bounds_mono (by omega) (ad_mem_graded_sum p m)
  simpa [sub_add] using add_mem (action_mod_subspace_eq_linear_term e _ k (k _ (ad_mem_graded_sum p q))) (ad_mem_graded_sum p q)
end
theorem exists_prime_power_inverse_data {n l : ℕ} [Fact l.Prime] (g : rational_transform_condition_1 n l) : ∃ i : ℕ, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ i) g := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖fun i j => (g.1 i j, g⁻¹.1 i j)‖ (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  have k := fun i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (g.1 i j, g⁻¹.1 i j)) i)).trans hi.le
  exact ⟨i, fun i j => (norm_fst_le _).trans (k i j), fun i j => (norm_snd_le _).trans (k i j)⟩

set_option maxHeartbeats 800000 in
theorem iterated_ratio_analytic_criterion (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) (parabolic_conjugation_integrality : exists_adjoint_weight_projector) (lie_102 : count_of_invariant_set_family) : stabilizer_index_and_conjugate_bounds := by
  intro c
  obtain ⟨ind_102, definable_of_coordinate_preservation⟩ := exists_uniform_conjugation_bound quadratic_form_le_of_weight_bound c
  obtain ⟨_, exists_padic_projection_decomposition⟩ := exists_padic_projection_decomposition parabolic_conjugation_integrality c
  obtain ⟨ConjugatePeriodLattice, parabolic_conjugation_integrality⟩ := parabolic_conjugation_integrality c
  refine ⟨0, fun C _ => ⟨ind_102 + 3 + 2 * ConjugatePeriodLattice, fun n L l _ a β B δ w t d hB u ⟨sl, _, hu, hs⟩ => ?_⟩⟩
  obtain ⟨exists_alg_equiv_of_fixed_values, definable_of_coordinate_preservation⟩ := definable_of_coordinate_preservation d.ok.1
  obtain ⟨π, p1, p2⟩ := exists_padic_projection_decomposition d
  obtain ⟨-, -, joint_observable_filtration, estimate_le_of_index_le, m, hm⟩ := d.ty.1.two hB
  have inu_100 : ∀ {i y}, y ∈ wt L d.x i → t⁻¹.1 *ᵥ y = _ := fun m => (congrArg (·⁻¹.1 *ᵥ _) (d.tt.2.1 hB)).trans (inverse_action_on_weight d m)
  have maps_to_sup := mem_intersection_of_projection_stabilizers d d.tt.1.1 d.tt.1.2
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ derivation_finset_prod 1
  have antilinear_part_eq : ∀ y y', d.e *ᵥ y = y → d.e *ᵥ y' = y' → d.e *ᵥ ad L _ y *ᵥ y' = ad L _ y *ᵥ y' := fun y y' p p' => by
    rw [mulVec_mulVec, ← (d.ty.1.clear_denominators_of_polynomial_relation.2.2 y p).1, ← mulVec_mulVec, p']
  have lattice_span_locus_mono : ∀ y ∈ lo L d.h (-1), d.e *ᵥ y = y → y ∈ wt L d.h (-m) ∧ (m = 0 → y = 0) := fun y p q => q ▸
    weight_space_sup_induction (fun y => d.e *ᵥ y ∈ wt L d.h (-m) ∧ (m = 0 → d.e *ᵥ y = 0)) (by simp) (fun x y p q => mulVec_add d.e x y ▸
      ⟨add_mem p.1 q.1, fun o => by rw [p.2 o, q.2 o, add_zero]⟩) (fun j o y p => by
        by_cases z : d.e *ᵥ y = 0
        · exact ⟨z ▸ zero_mem _, fun _ => z⟩
        have k := mul_vec_mem_weight (d.ty.1.clear_denominators_of_polynomial_relation.2.2 _ d.ty.1.mem.1).1.symm p
        obtain rfl := (hm _ j (by rw [mulVec_mulVec, d.ty.1.clear_denominators_of_polynomial_relation.1]) k z).resolve_left (by omega)
        rw [abs_of_neg (by omega), neg_neg]
        exact ⟨k, by omega⟩) p
  have norm_bound_operator_action : ∀ y ∈ lo L d.h (-1), ∀ y' ∈ lo L d.h (-1), d.e *ᵥ y = y → d.e *ᵥ y' = y' → ad L _ y *ᵥ y' = 0 := fun y p y' p' q q' =>
    by_contra fun z => z (by
      rw [(lattice_span_locus_mono y' p' q').2 ((hm _ _ (antilinear_part_eq y y' q q') (mul_vec_mem_of_weight_add (lattice_span_locus_mono y p q).1 (lattice_span_locus_mono y' p' q').1) z).elim (by omega) fun o => by
        rcases abs_cases (-m + -m) with k | k <;> omega), mulVec_zero])
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ : ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 y ∧ determinant_product_equations L y u := hu ▸
    List.prod_induction (fun u => ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 y ∧ determinant_product_equations L y u)
      (fun _ _ ⟨y, a1, a2, a3, le_one_sub_inv_mul⟩ ⟨y', evr_100, blm_100, def_100, par_102⟩ => ⟨_, add_mem a1 evr_100, by rw [mulVec_add, a2, blm_100], a3.add def_100,
        determinant_product_equations_add le_one_sub_inv_mul par_102 (norm_bound_operator_action y a1 y' evr_100 a2 blm_100)⟩) ⟨0, zero_mem _, mulVec_zero _, fun _ => by simp, exists_int_of_ex_eq_one_1⟩ fun g q => by
      obtain ⟨_, ⟨⟨y, rfl⟩, mixed_anticommutator_eq_scaled_delta⟩, y2, h_le_4472⟩ := hs g q
      exact ⟨_, neg_neg d.h ▸ mixed_anticommutator_eq_scaled_delta, (mulVec_mulVec y d.e d.e).trans (congrArg (· *ᵥ y) d.ty.1.clear_denominators_of_polynomial_relation.1),
        arithmetic_family_mono_2 y2 (inv_le_one_of_one_le₀ (derivation_finset_prod _)), h_le_4472⟩
  have st : ∀ s, s ∈ MulAction.stabilizer (rational_transform_condition_1 n l) (↑(u * t) : rational_transform_condition_1 n l ⧸ d.K') ↔ (u * t)⁻¹ * (s * (u * t)) ∈ d.K' := fun s =>
    eq_comm.trans QuotientGroup.eq
  intro S
  have norm_sq_mul_pow_le_sum_of_squares : ∀ s ∈ S, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ (2 * ConjugatePeriodLattice * β)) (t⁻¹ * s * t) := by
    choose ρ _ r2 add_le_mul_add_div using fun k => parabolic_conjugation_integrality _ L _ _ _ d.ok.1 d.h d.ty.1.conjugate_matrix_action_bound.1 (d.norm_sq_mul_pow_le_sum_of_squares.1 _ (by simp)) {k}
    have û := exists_alg_equiv_of_fixed_values y u t d.tt.1.1 distinguished_value_2
    have ŷ := intertwiner_maps_lower_filtration (commute_ad_of_fixed (inv_mem d.tt.1.1) (inv_mem maps_to_sup.1)) mixed_anticommutator_eq_scaled_delta
    obtain ⟨X, hX⟩ := exists_bounded_integral_realization û.1
    have h_loc_6615 := (hX (0 - 1)).1
    rw [← (hX 0).2, exp_ad_and_neg_eq (hX 0).1 (g' := 1) (by rw [zero_smul]; exact exists_int_of_ex_eq_one_1), exp_ad_and_neg_eq (hX 1).1 (g' := t⁻¹ * u * t) (by rwa [one_smul]), mul_one] at h_loc_6615
    have : ∀ s ∈ S, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ (2 * ConjugatePeriodLattice * β)) (t⁻¹ * s * t).1 := fun s k i j => by
      have f := commute_ad_of_fixed (mul_mem (mul_mem (inv_mem d.tt.1.1) k.1.1) d.tt.1.1)
        (mul_mem (mul_mem (inv_mem maps_to_sup.1) (mem_intersection_of_projection_stabilizers d k.1.1 k.1.2).1) maps_to_sup.1)
      rw [show (t⁻¹ * s * t).1 = ∑ i ∈ Icc (-c : ℤ) c, ρ i * ((u * t)⁻¹ * (s * (u * t))).1 * ρ i from exists_approx_of_decomposition_invariant d.ty.1.conjugate_matrix_action_bound.1 fun i o v p => by
        have q := intertwiner_maps_lower_filtration f (extension_apply_lower û ŷ (by omega) (mem_lo_of_mem_wt_of_le le_rfl p))
        have q' := add_mem (extension_apply_lower h_loc_6615 (Submodule.smul_mem _ _ ŷ) (by omega) (add_mem (local_subgroup_bounds_mono (by omega) q)
          (mem_lo_of_mem_wt_of_le le_rfl (mul_vec_mem_weight f p)))) q
        rw [mulVec_sub, sub_add_cancel, sub_add_sub_cancel] at q'
        have := weight_space_sup_induction (ρ i *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
          (fun j o y p => (add_le_mul_add_div i j y p).2 (by rintro rfl; omega)) q'
        rw [mulVec_sub, (add_le_mul_add_div i i _ (mul_vec_mem_weight f p)).1 rfl, sub_eq_zero] at this
        rw [sum_mulVec, sum_eq_single i (fun k _ o => by rw [← mulVec_mulVec, (add_le_mul_add_div k i v p).2 o.symm, mulVec_zero])
          fun k => (k (mem_Icc.2 o)).elim, ← mulVec_mulVec, (add_le_mul_add_div i i v p).1 rfl, ← this, ← mulVec_mulVec, mulVec_mulVec v,
          mulVec_mulVec v, ← Units.val_mul, ← Units.val_mul]
        congr 3
        group, Matrix.sum_apply]
      exact log_sum_le_weighted_fibre_sum _ (by positivity) fun q _ => (((r2 q).mul ((st s).1 k.2).1.2.1.1 (by positivity) one_pos.le).mul (r2 q)
        (by positivity) (by positivity) i j).trans_eq (by ring)
    exact fun s k => ⟨this s k, by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this _ (inv_mem k)⟩
  refine ⟨?_, fun s k => NumberFieldPrimes.normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares s k) (prime_pow_le_pow (Nat.mul_le_mul_right _ (by omega)))⟩
  obtain ⟨s, j₀, e1, e2⟩ := exists_normalized_smul (exists_homogeneous_polynomial_over_algebra l) (y := d.F) fun z => d.ty.1.mem.2.2.2.2.2 (by
    have := mem_weight_space_iff_ad_mul_vec_eq_smul.1 (d.ty.1.two hB).2.1
    rw [← estimate_le_of_index_le, z, mulVec_zero, ad_zero_2, zero_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num))
  have h_loc_5462 : d.e *ᵥ s • d.F = s • d.F := by rw [mulVec_smul, d.ty.1.mem.2.2.1]
  have h_loc_15689 := (wt L d.h 0).smul_mem s d.ty.1.conjugate_matrix_action_bound.2.2.2.2
  replace joint_observable_filtration := (wt L d.x (-2)).smul_mem s joint_observable_filtration
  generalize s • d.F = F at e1 e2 h_loc_5462 h_loc_15689 joint_observable_filtration
  obtain ⟨X, hX⟩ := exists_bounded_integral_realization (nilpotent_ad_of_nonzero_weight d.ty.1.conjugate_matrix_action_bound.2.1 joint_observable_filtration (by omega))
  have NondegenerateThetaFrame : ad L _ F *ᵥ y ∈ wt L d.x (-1) := by
    rw [← one_mulVec y, ← p1, sum_mulVec, mulVec_sum]
    refine sum_mem fun k _ => ?_
    by_cases z : ad L _ F *ᵥ π k *ᵥ y = 0
    · exact z ▸ zero_mem _
    obtain ⟨r1, r2, add_le_mul_add_div⟩ := (p2 k).2 y
    have m0 : -m ≠ 0 := fun o => z (by rw [(lattice_span_locus_mono y mixed_anticommutator_eq_scaled_delta y2).2 (by omega), mulVec_zero, mulVec_zero])
    have q := abs_le.1 (d.ty.1.differential_bound_of_chart_power _ _ _ (r2 y2) (add_le_mul_add_div _ (lattice_span_locus_mono y mixed_anticommutator_eq_scaled_delta y2).1) r1 (fun o => z (by rw [o, mulVec_zero])) m0).1
    have q' := abs_le.1 (d.ty.1.differential_bound_of_chart_power _ _ _ (antilinear_part_eq _ _ h_loc_5462 (r2 y2)) (mul_vec_mem_of_weight_add h_loc_15689 (add_le_mul_add_div _ (lattice_span_locus_mono y mixed_anticommutator_eq_scaled_delta y2).1)) (mul_vec_mem_of_weight_add joint_observable_filtration r1) z (by omega)).1
    exact (show -2 + k = -1 by omega) ▸ mul_vec_mem_of_weight_add joint_observable_filtration r1
  obtain ⟨Y, hY⟩ := exists_bounded_integral_realization (nilpotent_ad_of_nonzero_weight d.ty.1.conjugate_matrix_action_bound.2.1 NondegenerateThetaFrame (by omega))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (l : ℚ_[l]) ^ ((ind_102 * β + β : ℕ) - a : ℤ) := ⟨_, rfl⟩
  have analytic_at_of_local_condition : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have submodule_size_bound : ∀ (j : ℕ) (k : ℤ) z g, k ≤ -1 → z ∈ wt L d.x k → d.e *ᵥ z = z → Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 z → determinant_product_equations L ((j * σ) • z) g →
      t⁻¹ * g * t ∈ d.K' := fun j k z g o p q r e => by
    have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection d le_rfl (definable_of_coordinate_preservation _ _ β (exists_alg_equiv_of_fixed_values _ g t d.tt.1.1 e) (by
      rw [mulVec_smul, inu_100 p, smul_smul, hσ, mul_assoc, ← zpow_add₀ analytic_at_of_local_condition, ← mul_one (_⁻¹ : ℝ)]
      refine arithmetic_function_family_smul ?_ r
      rw [map_mul, padic_value_prime_zpow, ← zpow_natCast, ← _root_.zpow_neg]
      exact (mul_le_of_le_one_left (by positivity) (valuation_nat_cast_le_one_12 _ j)).trans (zpow_le_zpow_right₀ l1 (by nlinarith))))
    exact ⟨this, mem_product_preservers_of_projection (norm_nonneg _) this (mul_mem (mul_mem (inv_mem maps_to_sup.2) (mem_of_determinant_product_equations d e (by rw [mulVec_smul, q])).2.2.1) maps_to_sup.2)⟩
  have finite_scale_index : ∀ j : ℕ, X (j * σ) ∈ S := fun j => by
    have e := (hX (j * σ)).1
    have k := exists_alg_equiv_of_fixed_values y u _ (inv_mem (exp_mem_growth_group e)) distinguished_value_2
    rw [inv_inv, action_eq_add_ad e (by
      rw [ad_smul_of_comm_ring, smul_mulVec, smul_mulVec, mulVec_smul, eq_zero_of_weight_gt_bound d.ty.1.conjugate_matrix_action_bound.2.1 (mul_vec_mem_of_weight_add joint_observable_filtration NondegenerateThetaFrame) (by norm_num), smul_zero, smul_zero]),
      ad_smul_of_comm_ring, smul_mulVec] at k
    have := exp_ad_and_neg_eq k (determinant_product_equations_add distinguished_value_2 (hY (j * σ)).1 (by
      rw [mulVec_smul, norm_bound_operator_action y mixed_anticommutator_eq_scaled_delta _ (zero_add (-1 : ℤ) ▸ ad_mem_graded_sum (mem_lo_of_mem_wt_of_le le_rfl h_loc_15689) mixed_anticommutator_eq_scaled_delta) y2 (antilinear_part_eq _ _ h_loc_5462 y2), smul_zero]))
    refine ⟨⟨exp_mem_growth_group e, ((mem_of_determinant_product_equations d e (by rw [mulVec_smul, h_loc_5462])).2.2.2 (Submodule.smul_mem _ _ h_loc_15689)).2⟩, (st _).2 ?_⟩
    rw [← mul_assoc (X _), mul_inv_eq_iff_eq_mul.1 this]
    simpa [mul_assoc] using mul_mem (submodule_size_bound j _ _ _ le_rfl NondegenerateThetaFrame (antilinear_part_eq _ _ h_loc_5462 y2) (one_mul (1 : ℝ) ▸ (ad_separating_coordinates _ L one_pos.le e2).exi_110 h_le_4472
      one_pos.le one_pos.le) (hY _).1) (submodule_size_bound j _ _ _ (by omega) joint_observable_filtration h_loc_5462 e2 e)
  obtain ⟨i, hi⟩ := exists_prime_power_inverse_data t
  obtain ⟨T, -, hT⟩ := lie_102 _ L l (i + 2 * ConjugatePeriodLattice * β + i) β
  have : Finite (S ⧸ (prime_level_subgroup_1 L l).subgroupOf S) := (Subgroup.index_ne_zero_iff_finite).1 (exists_common_coordinate_indexing S.subtype (prime_level_subgroup_1 L l) T fun s => (hT s s.2.1.1 (by
    have := normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 hi (norm_sq_mul_pow_le_sum_of_squares s s.2) (by positivity) (by positivity)) ⟨hi.2, hi.1⟩ (by positivity) (by positivity)
    rwa [← pow_add, ← pow_add, show t * (t⁻¹ * s * t) * t⁻¹ = s by group] at this)).imp fun _ k => ⟨k.1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection d le_rfl k.2⟩).1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun j : Fin (l ^ (a - (ind_102 + 3 + 2 * ConjugatePeriodLattice) * β)) =>
    ((⟨_, finite_scale_index j⟩ : S) : S ⧸ (prime_level_subgroup_1 L l).subgroupOf S)) fun j' j e => Fin.ext (congruence_of_matrix_intertwining j.2 j'.2 (p := (ind_102 + 3) * β)
      (Nat.mul_le_mul_right _ (by omega)) ?_).symm))
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)
  have k : (X ((j' : ℕ) * σ))⁻¹ * X ((j : ℕ) * σ) ∈ prime_level_subgroup_1 L l :=
    Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (s := (prime_level_subgroup_1 L l).subgroupOf S) (a := ⟨_, finite_scale_index j'⟩) (b := ⟨_, finite_scale_index j⟩)).1 e)
  have filtration_height_data := d.norm_sq_mul_pow_le_sum_of_squares.1 d.x (by simp)
  have ThetaLevelHypotheses : ∀ r : ℚ_[l], ad L _ (r • F) *ᵥ d.x = (r * (2 : ℕ)) • F := fun r => by
    rw [ad_smul_of_comm_ring, smul_mulVec, ad_mul_vec_eq_neg_swap, mem_weight_space_iff_ad_mul_vec_eq_smul.1 joint_observable_filtration, ← neg_smul, smul_smul]; norm_num
  rw [(hX _).2] at k
  have := (arithmetic_family_neg_3 filtration_height_data).add (one_mul ((l : ℝ) ^ β) ▸ ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 k).2.1.1.exi_110 filtration_height_data one_pos.le (by positivity)) j₀
  rw [action_eq_add_ad (hX _).1 (by rw [ThetaLevelHypotheses, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, ad_mul_vec_self_1, smul_zero, smul_zero]), neg_add_cancel_left, ThetaLevelHypotheses,
    Pi.smul_apply, e1, smul_eq_mul, mul_one, ← sub_mul, map_mul, map_mul, hσ, padic_value_prime_zpow, neg_sub, zpow_sub₀ (one_pos.trans_le l1).ne',
    zpow_natCast, zpow_natCast] at this
  have p : ∀ k, (0 : ℝ) < l ^ k := fun k => one_pos.trans_le (derivation_finset_prod k)
  have := (mul_le_mul_of_nonneg_left (polynomial_bound_by_sixth_power d (k := 2) (by omega) 2 ⟨1, rfl⟩) (mul_nonneg ((exists_homogeneous_polynomial_over_algebra l).ν.nonneg _)
    (div_pos (p _) (p _)).le)).trans this
  rw [mul_inv_le_iff₀ (p _), ← mul_div_assoc, div_le_iff₀ (p _), ← pow_add, ← pow_add] at this
  exact this.trans (prime_pow_le_pow (by linarith))

end finite_scale_index.finitary_prime_condition.PrimeMatrixOrbits
