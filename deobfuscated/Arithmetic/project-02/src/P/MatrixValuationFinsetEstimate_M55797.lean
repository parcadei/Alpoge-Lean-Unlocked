import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem fiber_sum_zero_lower_bound {ι : Type} {Pl : ι → Type} (o o' : Σ i, Pl i) (ho : o'.1 = o.1) (eva_108 : o' ≠ o) (f : (Σ i, Pl i) → ℤ)
    (fin : {P | f ⟨o.1, P⟩ ≠ 0}.Finite) (sum : ∑ᶠ P, f ⟨o.1, P⟩ = 0)
    (lo : ∀ γ, γ.1 = o.1 → (if γ = o then 1 else if γ = o' then -1 else 0) ≤ f γ) :
    ∀ γ, γ.1 = o.1 → f γ = if γ = o then 1 else if γ = o' then -1 else 0 := by
  obtain ⟨i, Q⟩ := o
  obtain ⟨_, Q'⟩ := o'
  obtain rfl := ho
  rintro ⟨_, P⟩ rfl
  have hq : Q' ≠ Q := fun h => eva_108 (h ▸ rfl)
  let s := fin.toFinset ∪ {Q, Q', P}
  rw [finsum_eq_sum_of_support_subset (s := s) _ fun x hx => by simp [s, Function.mem_support.mp hx]] at sum
  refine ((Finset.sum_eq_sum_iff_of_le (s := s) fun x _ => lo ⟨_, x⟩ rfl).mp ?_ P (by simp [s])).symm
  have : ∀ x, (if x = Q then 1 else if x = Q' then -1 else 0 : ℤ) =
      (if x = Q then 1 else 0) - if x = Q' then 1 else 0 := fun x => by
    by_cases h : x = Q
    · simp [h, hq.symm]
    · simp only [h, if_false]
      split_ifs <;> rfl
  simp only [sum, Sigma.mk.injEq, heq_eq_eq, true_and, this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [s]

theorem matrix_valuation_finset_estimate : matrix_valuation_condition_10 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht blo_104 h1
  have hC := T.exists_map_of_projective_relations.has_100
  have hR := T.exists_map_of_projective_relations.valuation_group_data.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.exists_map_of_projective_relations.transcendental_place_condition_3 L Ω F b.1 S M.toResidueValuationFamily (T.exists_map_of_projective_relations.base_witness_eq L Ω t₀ hB b) hM.toCompatibleValuationReductions
  have transfer_invariant_valuation_predicate := T.exists_map_of_projective_relations.form.valuation_independence_1 L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have commuting_span_involution_bound := T.loc.finite_valuation_condition_2 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)
  have d0 : S.d (S.adj_100 β).1 = 0 := (hS.2 _ (S.adjoint_mem_iff.mpr n1)).mpr (by rwa [S.pointwise_refl_eq_1])
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  obtain ⟨⟨extend_with_witnesses, -, G2⟩, -⟩ := T.discriminant_error_control L Ω F t₀ hB X b S M hM
  have symmetric_shear_conjugation : ∀ γ, M.gen X γ ≠ 0 := fun γ h => extend_with_witnesses.ne γ (by simp [h])
  have tendsto_inv_pow_at_top_zero : local_sections_eq_near_of_eq X M k (S.nonproportional_of_distinct_unit_residues β) t ≠ 0 := fun h => by simp [h, Place_1.valuation_eq_exp_neg_order] at h1
  have v1 := (hM.valuation_eq_one_iff_red_ne_zero (hO (S.nonproportional_of_distinct_unit_residues β)).2.1).mpr tendsto_inv_pow_at_top_zero
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have adjoint_relation_of_local_coordinates : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (symmetric_shear_conjugation γ))
  have lie_102 : ∀ γ, 0 ≤ M.height_estimate_of_quartic_duplication Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.filtration_data_of_injective_cast then M.height_estimate_of_quartic_duplication Ω (S.adj_100 γ) (t * M.gen X γ ^ k) else 0 := fun γ =>
    (M.fiber_bound_nonneg hC (adjoint_relation_of_local_coordinates γ) (hO γ).1).trans_eq (hM.embedding_weight_correction hC hR hm.group γ (adjoint_relation_of_local_coordinates γ))
  have sg : ∀ γ ∈ S.filtration_data_of_injective_cast, ∀ δ, M.height_estimate_of_quartic_duplication Ω δ (t * M.gen X (S.adj_100 γ) ^ k) = M.height_estimate_of_quartic_duplication Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(T.loc.finite_valuation_condition_8 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.translate_arithmetic_action _ _ _ ((map_ne_zero _).mpr c0) (adjoint_relation_of_local_coordinates γ), K.even_height_inequalities_zero _ _ c0, zero_add]
  obtain ⟨assemble_complex_blocks, -, level_subgroup⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ extend_with_witnesses).1 k
  have dg := (T.deg L Ω F t₀ hB X b S M hM _ assemble_complex_blocks).2.1 t t0 (S.adj_100 β).1
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at dg
  refine fiber_sum_zero_lower_bound _ _ tt (fun h => f2 (S.adjoint_relation_injective_1 h)) (fun γ : S.monodromy_comparison_condition => M.height_estimate_of_quartic_duplication Ω γ (t * M.gen X γ ^ k)) dg.1
    (dg.2.trans ?_) fun γ hγ => ?_
  · have := (level_subgroup (S.adj_100 β).1).2.1
    rw [(G2 _).1, d0, mul_zero] at this
    simpa using this
  split_ifs with a1 a2
  · rw [a1, sg β n1]
    obtain ⟨a, ha, h, hh, e⟩ := blo_104
    have s1 := (commuting_span_involution_bound _ f1 _ (hO _).1 v1).1
    rw [show (S.nonproportional_of_distinct_unit_residues β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.nonproportional_of_distinct_unit_residues β).1 (t * M.gen X (S.nonproportional_of_distinct_unit_residues β) ^ k)) = 1 from h1, Int.cast_one, one_mul,
      ← zpow_natCast, (transfer_invariant_valuation_predicate _ k t).2.1, tt, ← (transfer_invariant_valuation_predicate β k t).2.1, zpow_natCast] at s1
    have x0 : M.par β ≠ 0 := fun h => by simpa [h] using (co β).2.2.1
    have mixed_anticommutator_eq_scaled_delta := (co (S.adj_100 β)).2.2.1
    have h_loc_2974 : M.v (S.adj_100 β).1 (t * M.gen X β ^ k) ≠ 0 := (map_ne_zero _).mpr (adjoint_relation_of_local_coordinates β)
    have s2 : M.v (S.adj_100 β).1 (M.par (S.adj_100 β) * h - t * M.gen X β ^ k) < M.v (S.adj_100 β).1 (t * M.gen X β ^ k) := by
      have : M.par (S.adj_100 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
      rw [this, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' ha.2.2).trans_lt (not_le.mp fun h' => ?_)
      exact (s1.trans_lt hl).not_ge ((multiplier_le_iff ((map_ne_zero _).mpr x0) h_loc_2974).mpr h')
    have mul_vec_eq_zero_of_det_ne_zero := Valuation.map_eq_of_sub_lt _ s2
    rw [map_mul, mixed_anticommutator_eq_scaled_delta, one_mul] at mul_vec_eq_zero_of_det_ne_zero
    have h0 : h ≠ 0 := fun h' => h_loc_2974 (by rw [← mul_vec_eq_zero_of_det_ne_zero, h', map_zero])
    have determinant_product_equations_of_pos : M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) (M.par (S.adj_100 β) * h) = M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) (t * M.gen X β ^ k) :=
      hM.order_eq_of_small_difference hC hR (hm.group _) _ s2
    obtain ⟨c, hc⟩ := K.scale (S.adj_100 β).1 h h0
    rw [← determinant_product_equations_of_pos, K.translate_arithmetic_action _ _ _ (fun h' => by simp [h'] at mixed_anticommutator_eq_scaled_delta) h0, K.eq_dehomogenization_of_homogeneous_iff _ _ 1 (by rwa [one_smul]), one_smul,
      (hM.par _).2.1, K.eq_dehomogenization_of_homogeneous_iff _ _ c hc]
    have det_102 := (commuting_span_involution_bound _ (S.adjoint_mem_iff.mpr n1) (c • h) (fun x hx => by
      rw [Algebra.smul_def]
      simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.constant_regular_at_place hC.field_algebra_condition c) (hh.1 x (M.over_transform_iff.mp hx))) hc).1
    rw [K.smul, mul_vec_eq_zero_of_det_ne_zero] at hc
    have c0 : b.1 c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have dominates_ackermann_of_graded_generators := congrArg eta_100 hc
    have wei_121 : M.v β.1 h ≠ 0 := (map_ne_zero _).mpr h0
    have inv_seven_mem_valuation_subring := (multiplier_le_iff one_ne_zero wei_121).mpr hh.2.1
    rw [val_131 c0 h_loc_2974, multiplier_one] at dominates_ackermann_of_graded_generators
    rw [S.pointwise_refl_eq_1, K.smul, val_131 c0 wei_121, ((co β).2.2.2 n1).2] at det_102
    rw [multiplier_one] at inv_seven_mem_valuation_subring
    have analytic_at_of_local_condition := ((co β).2.2.2 n1).1
    have : ((-1 : ℤ) : ℝ) < (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.adj_100 β).1 (c • h)) :=
      lt_of_mul_lt_mul_right (by push_cast; linarith) analytic_at_of_local_condition.le
    have := Int.cast_lt.mp this
    omega
  · have := lie_102 (S.nonproportional_of_distinct_unit_residues β)
    rw [if_pos f1, K.eq_dehomogenization_of_homogeneous_iff _ _ 1 (by rwa [one_smul]), one_smul,
      show (S.nonproportional_of_distinct_unit_residues β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.nonproportional_of_distinct_unit_residues β).1 (t * M.gen X (S.nonproportional_of_distinct_unit_residues β) ^ k)) = 1 from h1] at this
    rw [a2, sg _ f1]
    omega
  · have := lie_102 γ
    rwa [if_neg fun h => ((lie_bracket_matrix_intertwine γ h).mp hγ).elim a1 a2, add_zero] at this

end w_arith.ValuedFieldExtensions_5.Loc
