import P.ExistsIntegralCommutatorExpansion_M88383

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
open Matrix Finset valuative_approximation RootCorootAxioms
open L (SurjectiveParabolicLieEndomorphism ad_mul_vec_eq_neg_swap ad_smul_of_comm_ring scaled_pairing_comm)
open LinearMap (range)
variable {n n' : ℕ} {L : IntegralLieBracket n} (L' : IntegralLieBracket n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T)
  (e : transform_compatible n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : complex_coordinate_condition n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}

structure BoundedCentralizerWitness : Prop where
  hy : IrreducibleChartCriterion R e
  zero_free_polydisc_iff_ring_bifiltration : ψ * e = ψ ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
  adjoin_image_eq_top_of_base_change : R.PlaneCurveParametrizationData v e ψ B ∧ R.PlaneCurveParametrizationData v e e B ∧ R.PairedRepresentationBounds v ψ B ∧ ∀ k, SeparatingLevelCoordinates v B (R.π k)
  nu : 1 ≤ B ∧ B < S ∧ 1 ≤ B * v.ν 2
  gp : ∀ k, S * sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k) < sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k) → S ^ 3 * sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k) ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k)
open Classical in
def U : Finset (Fin R.m) := univ.filter fun k => S * sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k) < sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k)
def directional_valuation_bounds : complex_coordinate_condition n K := ∑ β ∈ U v R ψ S, R.c β
def P : Submodule K (complex_coordinate_condition n K) := range e.mulVecLin ⊓ lo L (directional_valuation_bounds v R ψ S) 0
variable {L' v R e ψ B S}
theorem mem_expansion_set_iff : k ∈ U v R ψ S ↔ S * sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k) < sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k) := by simp [U]
theorem image_mem_target : directional_valuation_bounds v R ψ S ∈ T := sum_mem fun β _ => eq_zero_of_forall_lie_eq_zero R β
theorem measure_estimate_of_continuous_graph (k : Fin R.m) : R.α k (directional_valuation_bounds v R ψ S) = (∑ β ∈ U v R ψ S, R.A β k : ℤ) := by simp only [directional_valuation_bounds, map_sum, isa_101, Int.cast_sum]
theorem mem_of_automorphic_norm_identity : IntegralMatrixRealization L (n * n) (directional_valuation_bounds v R ψ S) := (conjugate_matrix_action_bound R image_mem_target).2 fun k => ⟨_, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n : ℤ)
  fun β _ => ((R.co β).2.2 k).2).trans (by
    rw [nsmul_eq_mul]; push_cast; gcongr; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (RootCorootAxioms.card R)))), measure_estimate_of_continuous_graph k⟩
theorem mem_range_iff_mul_vec_eq (h : WeightedIrreducibilityBounds L e) : y ∈ range e.mulVecLin ↔ e *ᵥ y = y :=
  ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, h.1], fun m => ⟨y, m⟩⟩
theorem ad_preserves_range_and_subspace (h : WeightedIrreducibilityBounds L e) (a : x ∈ P v R e ψ S) : (∀ w ∈ range e.mulVecLin, ad L K x *ᵥ w ∈ range e.mulVecLin) ∧
    ∀ w ∈ P v R e ψ S, ad L K x *ᵥ w ∈ P v R e ψ S :=
  have := fun w m => (mem_range_iff_mul_vec_eq h).2 (exists_integral_commutator_expansion (y := w) h ((mem_range_iff_mul_vec_eq h).1 a.1) ((mem_range_iff_mul_vec_eq h).1 m))
  ⟨this, fun w m => ⟨this w m.1, ad_mem_graded_sum a.2 m.2⟩⟩
variable [CharZero K]
theorem exists_independent_descent (σ : K ≃+* K) (i : ∀ x, v.ν (σ x) = v.ν x) (p : ψ.map σ = ψ) (t : ∀ s, σ ∘ s ∈ T ↔ s ∈ T) :
    σ ∘ directional_valuation_bounds v R ψ S = directional_valuation_bounds v R ψ S := by
  have b : ∀ x y, σ ∘ (ad L K x *ᵥ y) = ad L K (σ ∘ x) *ᵥ (σ ∘ y) := fun x y => by rw [comp_mul_vec_eq_map_mul_vec, map_matrix_ad]
  have u : ∀ s ∈ T, ∃ s' ∈ T, s = σ ∘ s' := fun s m =>
    have : s = σ ∘ σ.symm ∘ s := funext fun k => by simp
    ⟨_, (t _).1 (this ▸ m), this⟩
  have a : ∀ k, ∀ s ∈ T, ad L K (σ ∘ s) *ᵥ (σ ∘ R.z k) = σ (R.α k s) • (σ ∘ R.z k) := fun k s m => by
    rw [← b, ((R.isolate_weight_component s m).2 k).1, Adj_101.valuation_subring_smul]
  have o : ∀ k, σ ∘ R.z k ≠ 0 := fun k z => (R.proj_comp_smul_add k).1 (Adj_101.sub_mem_of_equal_images σ (z.trans (Adj_101.torsion_valuation_of_unit_order σ).symm))
  choose τ l w using fun k => (stable_under_fiber_extension R (y := σ ∘ R.z k) fun s m => let ⟨s', m', q⟩ := u s m; ⟨_, q ▸ a k s' m'⟩).resolve_left
    fun m => (R.proj_comp_smul_add k).1 ((R.proj_comp_smul_add k).2.1.symm.trans ((R.proj_comp_smul_add k).2.2.2 _ ((t _).1 m)))
  have c : ∀ k, ∀ s ∈ T, R.α (τ k) (σ ∘ s) = σ (R.α k s) := fun k s m => smul_left_injective K (o k) (show _ • _ = _ • _ by
    rw [← a k s m, ← w, mulVec_smul, ((R.isolate_weight_component _ ((t s).2 m)).2 _).1, smul_comm])
  have m : ∀ {n} (y : complex_coordinate_condition n K), sum_sq_norm_inner_matrix_mul_vec_eq v (σ ∘ y) = sum_sq_norm_inner_matrix_mul_vec_eq v y := fun y => iSup_congr fun k => i _
  rw [show σ ∘ directional_valuation_bounds v R ψ S = ∑ β ∈ U v R ψ S, σ ∘ R.c β from funext fun k => by simp [directional_valuation_bounds]]
  refine sum_bijective τ (Finite.injective_iff_bijective.1 fun j k q => R.inj _ _ fun s m => σ.injective (by
    rw [← c j s m, q, c k s m])) (fun k => ?_) fun k _ => ?_
  · rw [mem_expansion_set_iff, mem_expansion_set_iff, ← m, ← m (ψ *ᵥ R.z k), comp_mul_vec_eq_map_mul_vec, p, ← w, mulVec_smul, factorial_bound_smul, factorial_bound_smul, mul_left_comm,
      mul_lt_mul_iff_right₀ (v.ν.pos fun z => o k (by rw [← w, z, zero_smul]))]
  · have q : σ ∘ R.c k = (l (R.polynomial_family_relation_of_det_bound k) * l k) • R.c (τ k) := by
      rw [EquivariantProjection.c, b, ← w, ← w, R.inj (τ (R.polynomial_family_relation_of_det_bound k)) (R.polynomial_family_relation_of_det_bound (τ k)) fun s m => by
        obtain ⟨s, m', rfl⟩ := u s m
        rw [c _ s m', ((R.isolate_weight_component _ m).2 _).2, c k s m', ((R.isolate_weight_component s m').2 k).2, map_neg], mulVec_smul, ad_smul_of_comm_ring, smul_mulVec, smul_smul, EquivariantProjection.c]
    have := c k _ (eq_zero_of_forall_lie_eq_zero R k)
    rw [q, map_smul, exists_rescaled_parameter_bounds, exists_rescaled_parameter_bounds, map_ofNat, smul_eq_mul, mul_eq_right₀ two_ne_zero] at this
    rw [q, this, one_smul]
variable (h : BoundedCentralizerWitness L' v R e ψ B S)
include h
theorem BoundedCentralizerWitness.root_weight_of_positive_form : (∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k) ∧ ∀ k, e *ᵥ R.z k = R.z k → (k ∈ U v R ψ S ↔ 0 < ∑ β ∈ U v R ψ S, R.A β k) := by
  obtain ⟨vector_submodule_of_matrix, series_evaluation_algebra, differential_field_condition_11⟩ := h.nu
  have S1 := vector_submodule_of_matrix.trans_lt series_evaluation_algebra
  have a : ∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k := fun k m => (h.hy.specialize_integer_variables.2 k).resolve_right fun z => (mem_expansion_set_iff.1 m).not_ge (factorial_exp_bound_le_log_sum (by
    rw [← h.zero_free_polydisc_iff_ring_bifiltration.1, ← mulVec_mulVec, z, mulVec_zero]
    exact fun i => v.ν.map_zero.trans_le (mul_nonneg (by positivity) normalized_form_apply)) (mul_nonneg (by positivity) normalized_form_apply))
  refine ⟨a, fun k => h.hy.root_weight_of_positive_form (fun k m => ⟨a k m, fun m' => ?_⟩) fun β k δ w w' q b c d => ?_⟩
  · have p := (mul_le_mul (h.gp k (mem_expansion_set_iff.1 m)) (mem_expansion_set_iff.1 m').le (mul_nonneg (by positivity) normalized_form_apply) normalized_form_apply).trans
      (factorial_exp_bound_prod (h.adjoin_image_eq_top_of_base_change.1.1 k (a k m)) (by positivity))
    have q := differential_field_condition_11.trans (mul_le_mul_of_nonneg_left (((congrArg v.ν (exists_rescaled_parameter_bounds R k)).ge.trans (exists_uniform_power_bound_1 (eq_zero_of_forall_lie_eq_zero R k) k)).trans adjoint_norm_le_product) (by positivity))
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ S ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ B by positivity)
    have := pow_le_pow_right₀ S1.le (show 2 ≤ 4 by norm_num)
    nlinarith
  · obtain ⟨l, p, p'⟩ := h.hy.exists_basis_with_residue_control w q
    have a1 : v.ν l * sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z δ) ≤ S * sum_sq_norm_inner_matrix_mul_vec_eq v (R.z β) * (S * sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k)) := by
      rw [← factorial_bound_smul, ← mulVec_smul, ← p, ← w, mulVec_mulVec, h.zero_free_polydisc_iff_ring_bifiltration.2, ← mulVec_mulVec, w]
      exact adjoint_norm_le_product.trans (mul_le_mul (not_lt.1 (mt mem_expansion_set_iff.2 b)) (not_lt.1 (mt mem_expansion_set_iff.2 c)) normalized_form_apply (mul_nonneg (by positivity) normalized_form_apply))
    have a2 : sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k) ≤ v.ν l * (sum_sq_norm_inner_matrix_mul_vec_eq v (R.z (R.polynomial_family_relation_of_det_bound β)) * sum_sq_norm_inner_matrix_mul_vec_eq v (R.z δ)) := by
      rw [p', factorial_bound_smul]; exact mul_le_mul_of_nonneg_left adjoint_norm_le_product (v.ν.nonneg l)
    have a3 := factorial_exp_bound_prod (h.adjoin_image_eq_top_of_base_change.2.1.1 β w) (by positivity)
    rw [w, (h.hy.polynomial_family_relation_of_det_bound β w).1] at a3
    have le_one_sub_inv_mul : 0 < S ^ 2 * (v.ν l * sum_sq_norm_inner_matrix_mul_vec_eq v (R.z δ)) := mul_pos (by positivity) (mul_pos (v.ν.pos fun z => (R.proj_comp_smul_add k).1 (by
      rw [p', z, zero_smul])) (coordinate_bound_pos_and_attained (R.proj_comp_smul_add δ).1))
    have := mul_le_mul_of_nonneg_left (h.gp δ (mem_expansion_set_iff.1 d)) (v.ν.nonneg l)
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg S) (normalized_form_apply (v := v) (y := R.z β)))
    have := mul_lt_mul_of_pos_left (a3.trans_lt series_evaluation_algebra) le_one_sub_inv_mul
    nlinarith
theorem BoundedCentralizerWitness.aeval_option_map_of_fixed : e *ᵥ directional_valuation_bounds v R ψ S = directional_valuation_bounds v R ψ S := by
  rw [directional_valuation_bounds, mulVec_sum]; exact sum_congr rfl fun β m => exists_integral_commutator_expansion h.hy.cont_diff_at_smul_fderiv_apply (h.root_weight_of_positive_form.1 β m) (h.hy.polynomial_family_relation_of_det_bound β (h.root_weight_of_positive_form.1 β m)).1
theorem BoundedCentralizerWitness.ad_sq_sub_two_i_smul_ad_eq_zero (m : y ∈ P v R e ψ S) : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0 := fun k w => by_contra fun o =>
  ((h.root_weight_of_positive_form.2 k (h.root_weight_of_positive_form.1 k w)).1 w).not_ge (weight_le_of_projection_ne_zero image_mem_target measure_estimate_of_continuous_graph m.2 o)
theorem BoundedCentralizerWitness.weighted_derivative_sequence : IsScaledOrthogonalProjection (P v R e ψ S) (e - ∑ β ∈ U v R ψ S, R.π β) := ⟨fun y => pow_mul_mem_of_span_mul_le R ((P v R e ψ S).comap (mulVecLin _)) (by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec, sum_eq_zero (s := U v R ψ S)
      fun k _ => (R.proj_comp_smul_add k).2.2.2 _ (R.dec y).1, sub_zero]
    exact ⟨⟨_, rfl⟩, mem_lo_of_mem_wt_of_le le_rfl (wei_121 R image_mem_target (h.hy.specialize_integer_variables.1 _ (R.dec y).1))⟩) fun k _ => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec]
    by_cases m : k ∈ U v R ψ S
    · rw [sum_eq_single_of_mem k m fun j _ q => (R.proj_comp_smul_add k).2.2.1 j q, (R.proj_comp_smul_add k).2.1, h.root_weight_of_positive_form.1 k m, sub_self]; exact zero_mem _
    rw [sum_eq_zero fun j q => (R.proj_comp_smul_add k).2.2.1 j fun z => m (z ▸ q), sub_zero]
    obtain w | w := h.hy.specialize_integer_variables.2 k <;> rw [w]
    exacts [⟨⟨_, w⟩, mem_lo_of_mem_wt_of_le (not_lt.1 (mt (h.root_weight_of_positive_form.2 k w).2 m)) (siegel_geometry_of_local_estimates R image_mem_target (measure_estimate_of_continuous_graph k))⟩, zero_mem _],
  fun y m => by rw [sub_mulVec, sum_mulVec, sum_eq_zero (h.ad_sq_sub_two_i_smul_ad_eq_zero m), sub_zero, (mem_range_iff_mul_vec_eq h.hy.cont_diff_at_smul_fderiv_apply).1 m.1]⟩
omit [CharZero K] in
theorem BoundedCentralizerWitness.low (m : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0) (p : 0 ≤ s) (a : Ari_100 v s y) : Ari_100 v (S * (B * s)) (ψ *ᵥ y) := by
  obtain ⟨vector_submodule_of_matrix, series_evaluation_algebra, -⟩ := h.nu
  have S1 := vector_submodule_of_matrix.trans_lt series_evaluation_algebra
  have := h.adjoin_image_eq_top_of_base_change.1.2 _ (R.dec y).1 (B * s) (by positivity) fun k _ => (exists_uniform_power_bound_1 (R.dec y).1 k).trans
    (factorial_exp_bound_le_log_sum (arithmetic_family_sub_sum_projections h.adjoin_image_eq_top_of_base_change.2.2.2 vector_submodule_of_matrix p a) (by positivity))
  rw [mulVec_mulVec, h.zero_free_polydisc_iff_ring_bifiltration.1] at this
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_sum]
  refine (monomial_circuit_antitone this (by gcongr)).add (arithmetic_family_sum _ (by positivity) fun k _ => monomial_circuit_antitone factorial_arithmetic_family ?_)
  by_cases w : k ∈ U v R ψ S
  · rw [m k w, mulVec_zero]; exact factorial_exp_bound_le_log_sum (fun i => v.ν.map_zero.trans_le (by positivity)) (by positivity)
  have := factorial_exp_bound_le_log_sum ((h.adjoin_image_eq_top_of_base_change.2.2.2 k).exi_110 a (by positivity) p) (by positivity)
  obtain ⟨c, q⟩ := exists_smul_eq_projection R k y
  rw [← q, factorial_bound_smul] at this
  rw [← q, mulVec_smul, factorial_bound_smul]
  exact (mul_le_mul_of_nonneg_left (not_lt.1 (mt mem_expansion_set_iff.2 w)) (v.ν.nonneg c)).trans ((mul_left_comm _ _ _).trans_le (by gcongr))
theorem BoundedCentralizerWitness.mab_100 (l : Q ≤ range e.mulVecLin) (a : ∀ y ∈ Q, ∀ s, 0 ≤ s → Ari_100 v s y → Ari_100 v (S * (B * s)) (ψ *ᵥ y)) :
    SquareCornerBounds v ((B / S) ^ 2) Q (lo L (directional_valuation_bounds v R ψ S) 0) ∧ Module.finrank K Q ≤ Module.finrank K (P v R e ψ S) := by
  obtain ⟨vector_submodule_of_matrix, series_evaluation_algebra, -⟩ := h.nu
  have S1 := vector_submodule_of_matrix.trans_lt series_evaluation_algebra
  have r : (B / S) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 series_evaluation_algebra) two_ne_zero
  have b : ∀ y ∈ Q, ∀ s, 0 ≤ s → Ari_100 v s y → Ari_100 v ((B / S) ^ 2 * s) (y - (e - ∑ β ∈ U v R ψ S, R.π β) *ᵥ y) := fun y m s p q => by
    rw [sub_mulVec, (mem_range_iff_mul_vec_eq h.hy.cont_diff_at_smul_fderiv_apply).1 (l m), sub_sub_cancel, sum_mulVec]
    refine arithmetic_family_sum _ (by positivity) fun k w => monomial_circuit_antitone factorial_arithmetic_family (le_of_mul_le_mul_left ?_ (show 0 < S ^ 3 by positivity))
    have := factorial_exp_bound_le_log_sum (h.adjoin_image_eq_top_of_base_change.2.2.1 k y _ (by positivity) (a y m s p q)) (by positivity)
    obtain ⟨c, t⟩ := exists_smul_eq_projection R k y
    rw [← t, mulVec_smul, factorial_bound_smul] at this
    rw [← t, factorial_bound_smul, mul_left_comm]
    exact ((mul_le_mul_of_nonneg_left (h.gp k (mem_expansion_set_iff.1 w)) (v.ν.nonneg c)).trans this).trans_eq (by field_simp)
  refine ⟨fun y m s p q => ⟨_, (h.weighted_derivative_sequence.1 y).2, ?_, b y m s p q⟩, LinearMap.finrank_le_finrank_of_injective
    (f := (mulVecLin _).restrict fun y _ => h.weighted_derivative_sequence.1 y) ((injective_iff_map_eq_zero _).2 fun y z => Subtype.ext (by_contra fun o => ?_))⟩
  · simpa only [sub_sub_cancel] using arithmetic_family_sub_2 q (monomial_circuit_antitone (b y m s p q) (mul_le_of_le_one_left p r.le))
  · have := b y y.2 _ normalized_form_apply factorial_arithmetic_family
    rw [show _ *ᵥ y.1 = 0 from congrArg Subtype.val z, sub_zero] at this
    exact (mul_lt_of_lt_one_left (coordinate_bound_pos_and_attained o) r).not_ge (factorial_exp_bound_le_log_sum this (mul_nonneg (sq_nonneg _) normalized_form_apply))
theorem BoundedCentralizerWitness.analytic_growth_of_local_bounds (m : k ∈ U v R ψ S) (a : x ∈ P v R e ψ S) : (∀ y ∈ P v R e ψ S, directional_valuation_bounds v R ψ S ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ ad L K x *ᵥ y = 0) ∧
    ∀ g ∈ lie_subspace_stabilizer L (range e.mulVecLin), g ∈ lie_subspace_stabilizer L (P v R e ψ S) → directional_valuation_bounds v R ψ S ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ g.1 *ᵥ x = directional_valuation_bounds v R ψ S ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ x := by
  have t : ∀ y, directional_valuation_bounds v R ψ S ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = transfer_of_algebraic_independent_images R k * ((ad L K y * e).trace - (ad L K y * (e - ∑ β ∈ U v R ψ S, R.π β)).trace) :=
    fun y => by
      rw [mul_sub (ad L K y), trace_sub, sub_sub_cancel, Finset.mul_sum, trace_sum, Finset.mul_sum, directional_valuation_bounds, sum_dotProduct]
      exact sum_congr rfl fun β w => by rw [pairing_eq_mul_trace_ad, h.hy.transfer_of_algebraic_independent_images (h.root_weight_of_positive_form.1 β w) (h.root_weight_of_positive_form.1 k m)]
  have j : IsScaledOrthogonalProjection (range e.mulVecLin) e := ⟨fun y => ⟨y, rfl⟩, fun y => (mem_range_iff_mul_vec_eq h.hy.cont_diff_at_smul_fderiv_apply).1⟩
  have b := ad_preserves_range_and_subspace h.hy.cont_diff_at_smul_fderiv_apply a
  exact ⟨fun y w => by rw [t, j.exists_integral_commutator_expansion b.1 (ad_preserves_range_and_subspace h.hy.cont_diff_at_smul_fderiv_apply w).1, h.weighted_derivative_sequence.exists_integral_commutator_expansion b.2 (ad_preserves_range_and_subspace h.hy.cont_diff_at_smul_fderiv_apply w).2, sub_self, mul_zero],
    fun g p q => by rw [t, t, j.exists_alg_equiv_of_fixed_values p b.1, h.weighted_derivative_sequence.exists_alg_equiv_of_fixed_values q b.2]⟩
theorem BoundedCentralizerWitness.homogeneous_dehomogenization_bound (d : (scaled_mul_mem_filtration L K).det ≠ 0) (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, y ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ x = 0) :
    y ∈ lo L (- -directional_valuation_bounds v R ψ S) (-1) := (neg_neg (directional_valuation_bounds v R ψ S)).symm ▸ coordinate_eq_zero_of_single_mem_span d image_mem_target measure_estimate_of_continuous_graph fun x w => by
  rw [← (mem_range_iff_mul_vec_eq h.hy.cont_diff_at_smul_fderiv_apply).1 m, mulVec_mulVec, ← h.hy.cont_diff_at_smul_fderiv_apply.2.1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, scaled_pairing_comm]
  exact a _ ⟨⟨x, rfl⟩, intertwiner_maps_lower_weight_space (h.hy.cont_diff_at_smul_fderiv_apply.2.2.1 _ h.aeval_option_map_of_fixed).symm w⟩
theorem BoundedCentralizerWitness.sum_vanishes_iff_on_uniqueness_sets (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, ∀ w ∈ P v R e ψ S, y ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ ad L K x *ᵥ w = 0) :
    ∑ k, R.π k *ᵥ y ∈ range e.mulVecLin ∧ ∀ x ∈ P v R e ψ S, (∑ k, R.π k *ᵥ y) ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ x = 0 := by
  refine ⟨sum_mem fun k _ => ?_, fun x w => ?_⟩
  · obtain ⟨c, q⟩ := exists_smul_eq_projection R k y
    by_cases o : R.π k *ᵥ y = 0
    · rw [o]; exact zero_mem _
    · rw [← q]; exact Submodule.smul_mem _ _ ⟨_, h.hy.definable_coordinate_bounds ((mem_range_iff_mul_vec_eq h.hy.cont_diff_at_smul_fderiv_apply).1 m) o⟩
  rw [← (Function.Involutive.bijective (derivation_transform_involutive R)).sum_comp, sum_dotProduct]
  refine sum_eq_zero fun k _ => (exists_integral_regular_representation k y x).trans ?_
  by_cases o : R.π k *ᵥ x = 0
  · rw [o, mulVec_zero, dotProduct_zero]
  obtain ⟨c, q⟩ := exists_smul_eq_projection R k x
  have b := h.hy.definable_coordinate_bounds ((mem_range_iff_mul_vec_eq h.hy.cont_diff_at_smul_fderiv_apply).1 w.1) o
  have := a (R.c k) ⟨⟨_, exists_integral_commutator_expansion h.hy.cont_diff_at_smul_fderiv_apply b (h.hy.polynomial_family_relation_of_det_bound k b).1⟩, mem_lo_of_mem_wt_of_le le_rfl (wei_121 R image_mem_target (eq_zero_of_forall_lie_eq_zero R k))⟩ _
    ⟨⟨_, b⟩, mem_lo_of_mem_wt_of_le (weight_le_of_projection_ne_zero image_mem_target measure_estimate_of_continuous_graph w.2 o) (siegel_geometry_of_local_estimates R image_mem_target (measure_estimate_of_continuous_graph k))⟩
  rw [((R.isolate_weight_component _ (eq_zero_of_forall_lie_eq_zero R k)).2 k).1, exists_rescaled_parameter_bounds, mulVec_smul, dotProduct_smul, smul_eq_zero] at this
  rw [← q, mulVec_smul, dotProduct_smul, this.resolve_left two_ne_zero, smul_zero]
omit h
theorem doubled_coordinates_le {c : ℕ} {r r' : ℝ} (p : PeriodIsogenyData L v c Q x r g) (l : r ≤ r') : PeriodIsogenyData L v c Q x r' g :=
  let ⟨s, a, b, q⟩ := p; ⟨s, a, b, fun g m => let ⟨y, m, t, w⟩ := q g m; ⟨y, m, monomial_circuit_antitone t l, w⟩⟩

set_option maxHeartbeats 600000 in
theorem field_comparison_of_weight_bound (quadratic_form_eq_neg_trace : differential_regularity) (adjoin_image_eq_top_of_base_change : uniform_transform_bound_3) (fa : differential_coordinate_value) (un : polynomial_scale_condition_1) (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) : number_field_scalar_condition_1 := by
  intro n n'
  obtain ⟨c₀, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, quadratic_form_le_of_weight_bound⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨exi_122, d, ok⟩ := evr_100 pd.ok.1
  replace ok := ok C₃
  have add_le_of_power_bounds : b ≤ b ^ (C₃ + 1) := le_self_pow₀ exi_122 C₃.succ_ne_zero
  have bounded_constant : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ exi_122 C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have vector_submodule_of_matrix := exi_122.trans add_le_of_power_bounds
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ vector_submodule_of_matrix
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have AnalyticParametrization : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ vector_submodule_of_matrix).trans_lt AnalyticParametrization).le
  obtain ⟨k, kl, gp⟩ := field_tower_derivation_property_of_uniformity (Sum.elim (fun k => sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k) / sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k)) fun k => sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R'.z k) / sum_sq_norm_inner_matrix_mul_vec_eq v (R'.z k)) s1
  have TypeARootRelations : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := RootCorootAxioms.card R; have := RootCorootAxioms.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have complex_transform : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace AnalyticParametrization := AnalyticParametrization.trans_le complex_transform
  have series_evaluation_algebra : B < S := (le_self_pow₀ vector_submodule_of_matrix (by omega)).trans_lt AnalyticParametrization
  have S1 := vector_submodule_of_matrix.trans_lt series_evaluation_algebra
  have cont_diff_at_smul_fderiv_apply := pd.zero_free_polydisc_iff_ring_bifiltration.1.1
  have G : ∀ T T' (R : EquivariantProjection L T) (R' : EquivariantProjection L T'), BoundedMatrixComparison L' R v R' c b e e' ψ → (∀ k, S < sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k) / sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k) →
      S ^ 3 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k) / sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k)) → BoundedCentralizerWitness L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (quadratic_form_eq_neg_trace n n' L L' K T R e e' ψ d (evr_100 pd.ok.2).2.1 pd.zero_free_polydisc_iff_ring_bifiltration.1 pd.zero_free_polydisc_iff_ring_bifiltration.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.PlaneCurveParametrizationData v e φ (b ^ C₃) → R.PlaneCurveParametrizationData v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans bounded_constant, fun s t r p q => monomial_circuit_antitone (a.2 s t r p q) (by gcongr)⟩
    have := adjoin_image_eq_top_of_base_change L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨cont_diff_at_smul_fderiv_apply, pd.zero_free_polydisc_iff_ring_bifiltration.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.zero_free_polydisc_iff_ring_bifiltration.1.2.2.1, pd.zero_free_polydisc_iff_ring_bifiltration.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => monomial_circuit_antitone (pd.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => log_sup_difference_estimate (pd.norm_sq_mul_pow_le_sum_of_squares.2.2.1 k) add_le_of_power_bounds⟩, ⟨vector_submodule_of_matrix, series_evaluation_algebra, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (coordinate_bound_pos_and_attained (R.proj_comp_smul_add k).1)).1 (gp k ((lt_div_iff₀ (coordinate_bound_pos_and_attained (R.proj_comp_smul_add k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (Adj_101.abs_le_one_of_is_integral ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.zero_free_polydisc_iff_ring_bifiltration.1, pd.zero_free_polydisc_iff_ring_bifiltration.2.2, pd.zero_free_polydisc_iff_ring_bifiltration.2.1⟩, pd.norm_sq_mul_pow_le_sum_of_squares.1, pd.norm_sq_mul_pow_le_sum_of_squares.2.1, pd.norm_sq_mul_pow_le_sum_of_squares.2.2.2.1, pd.norm_sq_mul_pow_le_sum_of_squares.2.2.1, pd.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2.2,
    pd.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2.1⟩ fun k => gp (.inr k)
  have norm_sub_real_le_one_add_im : IntegralMatrixRealization L c (directional_valuation_bounds v R ψ S) := Adj_101.integral_matrix_realization_mono_2 mem_of_automorphic_norm_identity (by omega)
  have la := monomial_circuit_antitone ((adjoin_image_eq_top_of_base_change L L' K T T' R R' v b e e' ψ pd).2.2 _ image_mem_target norm_sub_real_le_one_add_im) bounded_constant
  have la' := monomial_circuit_antitone la (le_self_pow₀ vector_submodule_of_matrix (Nat.succ_ne_zero 1))
  replace quadratic_form_le_of_weight_bound := (quadratic_form_le_of_weight_bound n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).2 (exists_integral_commutator_expansion cont_diff_at_smul_fderiv_apply ((mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).1 p) ((mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).1 q))
  have weighted_basis_element := (mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).2 h.aeval_option_map_of_fixed
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have coordinate_relation_splitting : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans AnalyticParametrization.le
  have dedekind_valuation_condition_1 := (un n L K v _ ((evr_100 ok).2.2 1) _ _ S⁻¹ norm_sub_real_le_one_add_im la' sub weighted_basis_element (by positivity) (r1.le.trans (one_le_pow₀ vector_submodule_of_matrix))).2
  have matrix_inv_and_det_derivative_formulas := (un n L K v _ ((evr_100 ok).2.2 1) _ _ _ (integral_matrix_realization_neg_2 norm_sub_real_le_one_add_im) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem weighted_basis_element)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} norm_sub_real_le_one_add_im la sub weighted_basis_element (sq_nonneg _) (coordinate_relation_splitting.trans_lt r1) rfl
  clear adjoin_image_eq_top_of_base_change un G gp quadratic_form_eq_neg_trace
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (TypeARootRelations.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, PeriodIsogenyData L v c (range e.mulVecLin) (directional_valuation_bounds v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → Ari_100 v s y → Ari_100 v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((log_sup_difference_estimate (dedekind_valuation_condition_1 u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans AnalyticParametrization.le))
      (by positivity))).add separating_identity).exi_110 t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → Ari_100 v s y →
      Ari_100 v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ lie_subspace_stabilizer L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ Ari_100 v B (u.1 *ᵥ directional_valuation_bounds v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, Ari_100 v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ directional_valuation_bounds v R ψ S - a') ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = 0) →
        ∃ u u', PeriodIsogenyData L v c (range e.mulVecLin) (directional_valuation_bounds v R ψ S) S⁻¹ u ∧ PeriodIsogenyData L v c (range e.mulVecLin) (-directional_valuation_bounds v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ directional_valuation_bounds v R ψ S := fun Q a1 a2 a3 le_one_sub_inv_mul => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.mab_100 a1 a3).1, le_one_sub_inv_mul⟩
    replace p := doubled_coordinates_le p coordinate_relation_splitting
    have p' := (dedekind_valuation_condition_1 u p).2.2.1
    have t : u ∈ lie_subspace_stabilizer L (range e.mulVecLin) := ⟨quadratic_form_le_of_weight_bound (dedekind_valuation_condition_1 u p).1, fun y m => (dedekind_valuation_condition_1 u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (dedekind_valuation_condition_1 _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : directional_valuation_bounds v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem weighted_basis_element (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := matrix_inv_and_det_derivative_formulas _ ⟨m', h.homogeneous_dehomogenization_bound d m' fun x o => by
      rw [← group_preserves_bilinear_form t.1, mulVec_sub, poly_prime_of_valuation_test]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (arithmetic_family_sub_2 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, doubled_coordinates_le p' ?_, by rw [exists_bounded_conjugate_cocharacter, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, poly_prime_of_valuation_test]⟩
    rw [← pow_mul, ← pow_add]
    exact exists_uniform_valuation_bound_of_is_algebraic ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear dedekind_valuation_condition_1 matrix_inv_and_det_derivative_formulas fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.ad_sq_sub_two_i_smul_ad_eq_zero m)
  refine ⟨directional_valuation_bounds v R ψ S, S⁻¹, ⟨image_mem_target, fun z => ((h.root_weight_of_positive_form.2 β (h.root_weight_of_positive_form.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((measure_estimate_of_continuous_graph β).symm.trans (by
    rw [z, map_zero]))), h.aeval_option_map_of_fixed, norm_sub_real_le_one_add_im, fun σ i _ => exists_independent_descent σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 complex_transform _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ vector_submodule_of_matrix)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (ad_preserves_range_and_subspace cont_diff_at_smul_fderiv_apply a).2) (fun y m s => h'.low (h'.ad_sq_sub_two_i_smul_ad_eq_zero m))
      (h'.mab_100 inf_le_left lw).2
    have h_loc_9419 : u.1 *ᵥ directional_valuation_bounds v R ψ S ∈ range e.mulVecLin := t.2.1 _ weighted_basis_element
    have := h'.sum_vanishes_iff_on_uniqueness_sets h_loc_9419 fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (Adj_101.mem_weight_space_iff.1 t.1).1.exists_integral_commutator_expansion]
      exact (group_preserves_bilinear_form t.1 _ _).trans ((h.analytic_growth_of_local_bounds m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem h_loc_9419 this.1) (arithmetic_family_sub_sum_projections h'.adjoin_image_eq_top_of_base_change.2.2.2 vector_submodule_of_matrix (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have h_loc_19474 : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).2 (by
    rw [mulVec_mulVec, Adj_101.mem_centralizer_singleton_iff_1.1 (is.1 m).2, ← mulVec_mulVec, (mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).1 p])
  have polynomial_coordinate_error : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact h_loc_19474 g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (ad_preserves_range_and_subspace cont_diff_at_smul_fderiv_apply a).2 y a', (Adj_101.mem_weight_space_iff.1 polynomial_coordinate_error).1.exists_integral_commutator_expansion x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (exists_uniform_adjoint_residual_bound g y ▸ (arithmetic_family_action_bounds one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (exists_uniform_adjoint_residual_bound g)) _).finrank_eq.le
  refine f _ (h_loc_19474 g o _ weighted_basis_element) (arithmetic_family_action_bounds one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [exists_bounded_conjugate_cocharacter, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, exists_uniform_adjoint_residual_bound]
  rw [mulVecLin_apply, sub_dotProduct, group_preserves_bilinear_form polynomial_coordinate_error, ← poly_prime_of_valuation_test u (g.1 *ᵥ y), group_preserves_bilinear_form t.1, ← exists_bounded_conjugate_cocharacter, sub_eq_zero]
  exact (h.analytic_growth_of_local_bounds m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨polynomial_coordinate_error, h_loc_19474 g o, h_loc_19474 _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) polynomial_coordinate_error, c u g q.ge, c g u q.le⟩
end finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
