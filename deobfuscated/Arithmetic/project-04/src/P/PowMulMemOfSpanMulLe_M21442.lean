import P.PowerSeriesMapOfDerivations_M24136
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace ValuedFieldExtensions_6.ValuationExtension_4
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ν : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharZero k] [Fintype ν]

theorem polynomial_valuation_of_field_condition (S : DerivationEmbeddingInvariance k) {y : S.ι → Ω} (hy : theta_point_condition S y) : homogeneous_eval_sup_valuation_pow y S.F S.d :=
  ⟨lt_of_lt_of_le two_pos S.two_le, S.induced_element_map, fun _ _ _ _ O hO hz => exists_lift_preserving_sup_valuation S (power_series_eval_of_homogeneous_family S hy hz) O hO⟩

theorem frame_subset_adjoin_union (S T : DerivationEmbeddingInvariance k) (hd : T.d = S.d) {y : S.ι → Ω} {q : T.ι → Ω} (hy : theta_point_condition S y) (hq : theta_point_condition T q) {m : ℕ}
    (hs : joint_relation_ideal_1 k (S.cont_diff_at_complex_linear_apply y) (T.cont_diff_at_complex_linear_apply q) = joint_relation_ideal_1 k y q) (hr : exists_intermediate_field_with_indep_generators q ⊆ adjoin k (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply q)))
    (hm : trdeg_of_independent_coordinate_polynomials (adjoin k (exists_intermediate_field_with_indep_generators q)) (exists_intermediate_field_with_indep_generators y) = m)
    (hf : ∀ (K : Type) [Field K] [Algebra k K] (y' : S.ι → K) (q' : T.ι → K), joint_relation_ideal_1 k y q ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y' q') → q' ≠ 0 →
      trdeg_of_independent_coordinate_polynomials (adjoin k (exists_intermediate_field_with_indep_generators q')) (exists_intermediate_field_with_indep_generators y') ≤ m) :
    ∃ (Q : Quot S) (q' : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = joint_relation_ideal_1 k y q' ∧ theta_point_condition Q.T q' ∧ exists_intermediate_field_with_indep_generators q' = exists_intermediate_field_with_indep_generators q ∧
      Set.range q' = Set.range q := by
  obtain ⟨K, _, _, _, _, _, t, ht⟩ := exists_extrema_of_bounded_zpow k Ω
  have hg := joint_relation_ideal_eq (k := k) ht y q
  set Y : S.ι → K := t 0 • (algebraMap Ω K ∘ y)
  set Q : T.ι → K := t 1 • (algebraMap Ω K ∘ q)
  have hy0 := point_ne_zero_of_homogeneous_relations S hy
  have tan_101 := point_ne_zero_of_homogeneous_relations T hq
  have hY : S.GeneralPosition_1 Y := by
    unfold BigradedVariableIdeal.GeneralPosition_1
    rw [← joint_relation_comap_left S hy q, ← hg]
    ext P
    simp [eval_eq_zero_of_mapped_theta_vanishing, aeval_rename]
  have hQ : T.GeneralPosition_1 Q := by
    unfold BigradedVariableIdeal.GeneralPosition_1
    rw [← joint_ideal_comap_inr T hq y, ← hg]
    ext P
    simp [eval_eq_zero_of_mapped_theta_vanishing, aeval_rename]
  have h_ne_zero_368 : Q ≠ 0 := point_ne_zero_of_homogeneous_relations T fun m P _ => by rw [← hQ]; rfl
  obtain ⟨h1, h2⟩ := joint_relation_transfer S T hd hs hr hg
  have trace_bound_of_entry_bounds : trdeg_of_independent_coordinate_polynomials k (Set.range (Sum.elim Y Q)) = trdeg_of_independent_coordinate_polynomials k (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators q) + 2 := by
    rw [D.symplectic_transform_formula, hg, frame_dimension_add_two hy0 tan_101]
  have hn := frame_rank_add_one S hy
  have hn' := frame_rank_add_one T hq
  obtain ⟨h3, h4⟩ := frame_union_of_general_position S T hd hY hQ.ge h_ne_zero_368 (h1.trans hg.symm) h2 (by
    rw [trace_bound_of_entry_bounds, valuation_bound_union, ← hn, add_assoc, add_assoc, one_add_one_eq_two]
    gcongr
    exact le_add_self)
  have hdim : T.n + m = S.n := by
    rw [trace_bound_of_entry_bounds, Set.union_comm, valuation_bound_union, hm] at h3
    have : ((T.n + m + 1 : ℕ) : Cardinal) = (S.n + 1 : ℕ) := by
      push_cast
      rw [← h3, ← hn']
      ring
    have := Nat.cast_injective this
    omega
  refine ⟨{ T := T, b := 1, m := m, b_pos := one_pos, deg := by rw [pow_one, hd], dim := hdim, D := joint_relation_ideal_1 k y q
            prime := joint_relation_ideal_is_prime y q, left := joint_relation_comap_left S hy q, right := joint_ideal_comap_inr T hq y, scale := joint_relations_vanish_on_scaled_pair y q
            trdeg := by rw [← hg, ← D.symplectic_transform_formula, h3]
            step := fun _ _ _ _ _ h => joint_relation_transfer S T hd hs hr h
            exists_theta_mem_mul_with_smul_identity := fun _ _ _ _ y' q' hy' h => ?_
            fibre := hf }, q, rfl, rfl, rfl, hq, rfl, rfl⟩
  rw [← hg]
  refine coordinate_transfer_of_automorphism S T hY hQ.ge (fun Y' hY' he => ?_) hy' (h1.trans_le h)
  obtain ⟨φ, a, b⟩ := exists_map_of_equal_evaluations S hY.ge _ h4 hY' he
  exact ⟨φ, a, funext fun i => b _ (subset_adjoin _ _ ⟨i, rfl⟩)⟩

theorem mem_algebraic_closure_iff (φ : Ω ≃ₐ[k] Ω) {s : Set Ω} (h : exists_countable_algebraic_closure k (φ '' s) = exists_countable_algebraic_closure k s) (a : Ω) : φ a ∈ exists_countable_algebraic_closure k s ↔ a ∈ exists_countable_algebraic_closure k s := by
  rw [← mem_algebraic_closure_image_iff (φ : Ω →ₐ[k] Ω) s a]
  exact (show φ a ∈ exists_countable_algebraic_closure k (φ '' s) ↔ _ by rw [h]).symm

theorem homogeneous_family_smul_equiv (Ψ : IntermediateField k Ω) {ι : Type} [Fintype ι] (y : ι → Ω) {t : Ω} (ht : t ≠ 0) :
    homogeneous_family_principle Ψ y (t • y) ∧ homogeneous_family_principle Ψ (t • y) y :=
  ⟨homogeneous_family_smul y t, by simpa [smul_smul, ht] using homogeneous_family_smul (Ψ := Ψ) (t • y) t⁻¹⟩

theorem coefficient_relation.nor_100 {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : coefficient_relation Ψ y m C) {α} (h1 : C.coeff α = 1) (φ : Ω ≃ₐ[k] Ω)
    (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) : (∀ β, φ (C.coeff β) = C.coeff β) ↔ homogeneous_family_principle Ψ y (φ ∘ y) ∧ homogeneous_family_principle Ψ (φ ∘ y) y := by
  rw [← h.normalized_polynomial_eq_iff (h.map φ hφ) h1 (by simp [coeff_map, h1]), MvPolynomial.ext_iff]
  simp [coeff_map]

omit [IsAlgClosed k] [CharZero k] in
theorem subset_algebraic_closure {s : Set Ω} : s ⊆ exists_countable_algebraic_closure k s := fun _ h => mem_algebraic_closure_iff_3.2 (is_algebraic_of_mem (subset_adjoin _ _ h))
omit [IsAlgClosed k] [CharZero k] in
theorem algebraic_closure_mono {s s' : Set Ω} (h : s ⊆ s') : exists_countable_algebraic_closure k s ≤ exists_countable_algebraic_closure k s' := algebraic_closure_le (h.trans subset_algebraic_closure)
theorem image_eq_self_of_fixed {X : Type} (f : X → X) {s : Set X} (h : ∀ a ∈ s, f a = a) : f '' s = s :=
  (Set.image_congr h).trans (Set.image_id' s)

section
variable {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y y' : ι → Ω} {m : ℕ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
omit [IsAlgClosed k] [CharZero k] in
theorem coefficient_relation.congr (h : coefficient_relation Ψ y m C) (h' : homogeneous_family_principle Ψ y y' ∧ homogeneous_family_principle Ψ y' y) : coefficient_relation Ψ y' m C :=
  h.imp fun _ h₀ => ⟨homogeneous_family_bound_transfer h₀.1 h'.1 h'.2, h₀.2⟩
theorem coefficient_relation.exists_computable_phase_bound (h : coefficient_relation Ψ y m C) : padic_matrix_polynomial_condition y C := by
  obtain ⟨C₀, h₀, rfl⟩ := h
  haveI : Infinite Ψ := .of_injective _ (algebraMap k Ψ).injective
  exact (homogeneous_iff_padic h₀ (ne_zero_of_polynomial_condition h₀)).1 fun _ _ _ h => h
omit [IsAlgClosed k] [CharZero k] in
theorem coefficient_relation.pow_mul_mem_of_span_mul_le (h : coefficient_relation Ψ y m C) (α) : C.coeff α ∈ Ψ := by
  obtain ⟨C₀, _, rfl⟩ := h
  rw [coeff_map]
  exact (C₀.coeff α).2
theorem coefficient_relation.fixes_iff_homogeneous_equiv {e : ν → (Fin (m + 1) × ι →₀ ℕ)} {c : ν → Ω} (h : coefficient_relation Ψ y m (gram_form_eq_quadratic_of_sum e c)) (he : e.Injective)
    (h1 : ∃ i, c i = 1) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    (∀ i, φ (c i) = c i) ↔ homogeneous_family_principle Ψ y (φ ∘ y) ∧ homogeneous_family_principle Ψ (φ ∘ y) y := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨a, b⟩ := coeff_supported_on_range he c
  rw [← h.nor_100 ((a i).trans hi) φ hφ]
  refine ⟨fun H β => ?_, fun H j => by simpa [a] using H (e j)⟩
  by_cases hβ : β ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hβ
    rw [a, H]
  · rw [b β hβ, map_zero]
end

theorem exists_quartic_duplication_matrix [IsAlgClosed Ω] (S : DerivationEmbeddingInvariance k) {y : S.ι → Ω} (hy : theta_point_condition S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.cont_diff_at_complex_linear_apply y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hc : ∀ i, τ (c i) ∈ exists_countable_algebraic_closure k (Set.range c)) (hm : trdeg_of_independent_coordinate_polynomials (exists_countable_algebraic_closure k (Set.range c)) (exists_intermediate_field_with_indep_generators y) = m)
    (hC : coefficient_relation (exists_countable_algebraic_closure k (Set.range c)) y m (gram_form_eq_quadratic_of_sum e c)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = joint_relation_ideal_1 k y q ∧ theta_point_condition Q.T q ∧
      adjoin k (exists_intermediate_field_with_indep_generators q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have h_loc_9826 : exists_countable_algebraic_closure k (τ '' Set.range c) = exists_countable_algebraic_closure k (Set.range c) :=
    algebraic_closure_eq_of_height (Set.finite_range c) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hc i) (automorphic_translation_sign (τ : Ω →ₐ[k] Ω) _).ge
  have hC' : coefficient_relation (exists_countable_algebraic_closure k (Set.range c)) (S.cont_diff_at_complex_linear_apply y) m (gram_form_eq_quadratic_of_sum e (τ ∘ c)) := by
    have := hC.map τ (mem_algebraic_closure_iff τ h_loc_9826)
    rw [base_change_of_compatible_maps, hτ] at this
    exact this.congr (homogeneous_family_smul_equiv _ _ hl).symm
  have h_loc_21736 : ∃ i, (τ ∘ c) i = 1 := h1.imp fun i hi => by simp [hi]
  have hmem : ∀ i, c i ∈ adjoin k (Set.range c) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have a1 : ∀ i, τ (c i) ∈ adjoin k (Set.range c) := fun i => by
    refine mem_range_of_fixed_by_aut_1 _ (mem_algebraic_closure_iff_3.1 (hc i)) fun φ hφ => ?_
    have hs := mem_algebraic_closure_iff φ (congrArg (exists_countable_algebraic_closure k) (image_eq_self_of_fixed φ fun a (ha : a ∈ Set.range c) => hφ a (subset_adjoin _ _ ha)))
    obtain ⟨p, p'⟩ := (hC.fixes_iff_homogeneous_equiv he h1 φ hs).1 fun i => hφ _ (hmem i)
    have e1 : S.cont_diff_at_complex_linear_apply (φ ∘ y) = φ ∘ S.cont_diff_at_complex_linear_apply y := map_polynomial_action S (φ : Ω →ₐ[k] Ω) y
    exact (hC'.fixes_iff_homogeneous_equiv he h_loc_21736 φ hs).2 (e1 ▸ ⟨homogeneous_family_aeval _ S.induced_element_map p, homogeneous_family_aeval _ S.induced_element_map p'⟩) i
  have a2 : ∀ i, c i ∈ adjoin k (exists_intermediate_field_with_indep_generators y ∪ τ '' Set.range c) := fun i => by
    refine mem_range_of_fixed_by_aut_1 _ (mem_algebraic_closure_iff_3.1 (algebraic_closure_mono Set.subset_union_right (h_loc_9826 ▸ subset_algebraic_closure ⟨i, rfl⟩))) fun φ hφ => ?_
    have hs := mem_algebraic_closure_iff φ (congrArg (exists_countable_algebraic_closure k)
      (image_eq_self_of_fixed φ fun a (ha : a ∈ τ '' Set.range c) => hφ a (subset_adjoin _ _ (.inr ha))))
    rw [h_loc_9826] at hs
    obtain ⟨t, ht, e1⟩ := exists_scalar_of_fixed_ratios (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (subset_adjoin _ _ (.inl ha))
    have e2 : φ ∘ y = t • y := e1
    exact (hC.fixes_iff_homogeneous_equiv he h1 φ hs).2 (e2 ▸ homogeneous_family_smul_equiv _ _ ht) i
  have exists_weighted_homogeneous_monic_relation : (gram_form_eq_quadratic_of_sum e (τ ∘ c)).totalDegree = (gram_form_eq_quadratic_of_sum e c).totalDegree := by
    have := base_change_of_compatible_maps (τ : Ω →+* Ω) e c
    simp only [RingHom.coe_coe] at this
    rw [← this, totalDegree, totalDegree, support_map_of_injective _ τ.injective]
  obtain ⟨α, g, hα, hg, hg0, hp⟩ := coefficient_relation_substitution _ (polynomial_valuation_of_field_condition S hy) hm hC hC' exists_weighted_homogeneous_monic_relation
  simp only [valuation_polynomial_eq_sup_coeff _ he] at hp
  obtain ⟨n, g', hn, hg', h_ne_zero_260, wed_100⟩ := exists_valuation_representative_1 _ (mem_algebraic_closure_iff_3.1 hg) hg0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using h1
  have hp' : ∀ O : ValuationSubring Ω, Over k O →
      sup_coordinate_valuation O ((τ : Ω →ₐ[k] Ω) ∘ c) ^ (α * n) = sup_coordinate_valuation O c ^ (α * n * S.d) * O.valuation g' := fun O hO => by
    rw [wed_100 O fun φ hφ => ?_, pow_mul, mul_right_comm, pow_mul _ _ n, ← mul_pow, ← hp O hO]
    · rfl
    have h2 := (sup_coordinate_valuation_comap_iff (φ : Ω →+* Ω) O _ _ _ _ _).1 (hp _ fun a => by
      simpa [ValuationSubring.mem_comap] using hO a)
    have e1 : (φ : Ω →+* Ω) ∘ τ ∘ c = τ ∘ c := funext fun i => hφ _ (a1 i)
    have e2 : (φ : Ω →+* Ω) ∘ c = c := funext fun i => hφ _ (hmem i)
    rw [e1, e2, hp O hO] at h2
    obtain ⟨j, hj, hj'⟩ := exists_coordinate_attaining_sup_valuation O hc0
    exact (mul_left_cancel₀ (pow_ne_zero _ (by rw [hj']; simpa using hj)) h2).symm
  obtain ⟨T, q, r, t, hd, hq, hqm, hqa, ht, h_ne_zero_910, commuting_matrix_polynomial_relation, h_le_85⟩ :=
    adjoin_polynomial_growth_bound (τ : Ω →ₐ[k] Ω) c h1 a1 hg' h_ne_zero_260 (Nat.mul_pos hα hn) S.two_le hp'
  obtain ⟨Q, q', evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := frame_subset_adjoin_union S T hd hy hq (m := m)
    (by rw [← joint_relation_ideal_smul _ _ hl ht, ← hτ, ← h_ne_zero_910]; exact joint_relation_ideal_comp_embedding (τ : Ω →ₐ[k] Ω) y q)
    (by
      have e1 : adjoin k (exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply q)) = adjoin k (τ '' Set.range c) := by
        rw [← cartier_image_smul _ ht, ← h_ne_zero_910, representatives_comp_embedding, ← adjoin_map, hqa, adjoin_map]
        rfl
      refine (subset_adjoin k _).trans ?_
      rw [hqa, adjoin_union, e1, ← adjoin_union, SetLike.coe_subset_coe, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact a2 i)
    (by rw [hqa, ← valuation_bound_adjoin_eq, hm])
    fun K _ _ y' q' h h0 => monomial_span_criterion he hC.exists_computable_phase_bound commuting_matrix_polynomial_relation h_le_85 h h0
  refine ⟨Q, q', evr_100, blm_100, def_100, par_102, by rw [auxiliary_height_bound, hqa], fun i => ?_⟩
  obtain ⟨j, hj⟩ : q' i ∈ Set.range q := polynomial_matrix_data_1 ▸ ⟨i, rfl⟩
  exact hj ▸ hqm j

omit [IsAlgClosed k] [CharZero k] in
theorem annihilator_eq_iff_after_embedding {K σ : Type} [Field K] [Algebra k K] (j : Ω →ₐ[k] K) (y : σ → Ω) : eval_eq_zero_of_mapped_theta_vanishing k (j ∘ y) = eval_eq_zero_of_mapped_theta_vanishing k y := by
  ext P
  have : aeval (j ∘ y) P = j (aeval y P) := (comp_aeval_apply y j P).symm
  simp [eval_eq_zero_of_mapped_theta_vanishing, this]
omit [IsAlgClosed k] [CharZero k] in
theorem adjoin_frame_le_adjoin_range {σ : Type} (y : σ → Ω) : adjoin k (exists_intermediate_field_with_indep_generators y) ≤ adjoin k (Set.range y) := by
  rw [adjoin_le_iff]
  rintro _ ⟨i, j, rfl⟩
  exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩)
theorem coefficient_relation.normalized_relation_descent [IsAlgClosed Ω] {ι : Type} [Fintype ι] {s : Set Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : coefficient_relation (exists_countable_algebraic_closure k s) y m C) {α} (h1 : C.coeff α = 1) (E : IntermediateField k Ω)
    (hs : s ⊆ E) (hy : exists_intermediate_field_with_indep_generators y ⊆ E) (β) : C.coeff β ∈ E := by
  refine mem_range_of_fixed_by_aut_1 E ?_ fun φ hφ => ?_
  · have := mem_algebraic_closure_iff_3.1 (algebraic_closure_mono hs (h.pow_mul_mem_of_span_mul_le β))
    rwa [adjoin_self] at this
  obtain ⟨t, ht, e1⟩ := exists_scalar_of_fixed_ratios (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (hy ha)
  have e2 : φ ∘ y = t • y := e1
  exact (h.nor_100 h1 φ (mem_algebraic_closure_iff φ (congrArg (exists_countable_algebraic_closure k) (image_eq_self_of_fixed φ fun a ha => hφ a (hs ha))))).2 (e2 ▸ homogeneous_family_smul_equiv _ _ ht) β

theorem conjugate_field_stability (S : DerivationEmbeddingInvariance k) {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (φ : S.exists_bounded_conjugate_fields y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.cont_diff_at_complex_linear_apply y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (exists_intermediate_field_with_indep_generators y) : Set Ω))
    (hst : ∀ a : S.exists_bounded_conjugate_fields y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q) ∧ trdeg_of_independent_coordinate_polynomials k (s : Set Ω) + 1 = Q.T.n ∧
      trdeg_of_independent_coordinate_polynomials k (exists_intermediate_field_with_indep_generators q) + 1 = Q.T.n ∧ ∀ a ∈ exists_intermediate_field_with_indep_generators q, IsAlgebraic (adjoin k (s : Set Ω)) a := by
  obtain ⟨K, _, _, _, _, _, -⟩ := exists_extrema_of_bounded_zpow k Ω
  have j : Ω →ₐ[k] K := IsScalarTower.toAlgHom k Ω K
  have hY : S.GeneralPosition_1 (j ∘ y) := (annihilator_eq_iff_after_embedding j y).trans hy
  have h_loc_20723 : theta_point_condition S (j ∘ y) := fun m P _ => by rw [← hY]; rfl
  obtain ⟨τ, hτ⟩ := D.algebraic_adjoin_of_dimension_gap (hY.trans ((S.general_position_transform_iff hY.ge).2 hY).symm)
  have h_loc_1036 : (τ : _ →ₐ[k] _).comp (j.comp (S.exists_bounded_conjugate_fields y).val) = j.comp φ := by
    refine adjoin_algHom_ext k ?_
    rintro _ ⟨i, rfl⟩
    have := congrFun hτ i
    rw [map_polynomial_action] at this
    exact this.trans (congrArg j (hφ i).symm)
  have hfin : (j '' s).Finite := s.finite_toSet.image _
  have hsy : j '' s ⊆ adjoin k (exists_intermediate_field_with_indep_generators (j ∘ y)) := by
    rw [representatives_comp_embedding, ← adjoin_map]
    exact Set.image_mono hs
  have h_mem_2368 : exists_countable_algebraic_closure k (τ '' (j '' s)) = exists_countable_algebraic_closure k (j '' s) := by
    refine algebraic_closure_eq_of_height hfin ?_ (automorphic_translation_sign (τ : K →ₐ[k] K) (j '' s)).ge
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have e1 : τ (j a) = j (φ ⟨a, adjoin_frame_le_adjoin_range y (hs ha)⟩) := AlgHom.congr_fun h_loc_1036 ⟨a, adjoin_frame_le_adjoin_range y (hs ha)⟩
    rw [e1]
    exact (mem_algebraic_closure_image_iff j _ _).2 (mem_algebraic_closure_iff_3.2 (hst _ ha))
  obtain ⟨m, hm⟩ := exists_nat_height_of_finite (k := exists_countable_algebraic_closure k (j '' s)) (finite_frame_representatives (j ∘ y))
  obtain ⟨C, α, hC, h1, -⟩ := divides_of_padic_vanishing (point_ne_zero_of_homogeneous_relations S h_loc_20723) hm
  let c : C.support → K := fun β => C.coeff β
  have h_mem_2362 : ∀ β, C.coeff β ∈ adjoin k (exists_intermediate_field_with_indep_generators (j ∘ y)) :=
    hC.normalized_relation_descent h1 _ hsy (subset_adjoin _ _)
  have hcc : ∀ β, C.coeff β ∈ adjoin k (Set.range c) := fun β => by
    by_cases hβ : β ∈ C.support
    · exact subset_adjoin _ _ ⟨⟨β, hβ⟩, rfl⟩
    · rw [notMem_support_iff.1 hβ]
      exact zero_mem _
  have trace_bound_of_entry_bounds : trdeg_of_independent_coordinate_polynomials k (j '' s) ≤ trdeg_of_independent_coordinate_polynomials k (Set.range c) := by
    have h2 := ratio_field_height_le (by rintro rfl; simp at h1) hcc hC.exists_computable_phase_bound
    have h3 : trdeg_of_independent_coordinate_polynomials k (j '' s ∪ exists_intermediate_field_with_indep_generators (j ∘ y)) ≤ trdeg_of_independent_coordinate_polynomials k (Set.range c ∪ exists_intermediate_field_with_indep_generators (j ∘ y)) :=
      valuation_bound_mono_of_closure ((Set.union_subset (fun a ha => mem_algebraic_closure_iff_3.2 (is_algebraic_of_mem (hsy ha))) subset_algebraic_closure).trans
        (algebraic_closure_mono Set.subset_union_right))
    rw [valuation_bound_union, valuation_bound_union, ← valuation_bound_adjoin_eq, hm] at h3
    exact (Cardinal.add_nat_le_add_nat_iff m).1 (h3.trans (add_le_add le_rfl h2))
  have hsub : Set.range c ⊆ exists_countable_algebraic_closure k (j '' s) := by
    rintro _ ⟨β, rfl⟩
    exact hC.pow_mul_mem_of_span_mul_le _
  have h_loc_9826 := algebraic_closure_eq_of_height hfin hsub trace_bound_of_entry_bounds
  obtain ⟨Q, q', evr_100, -, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := exists_quartic_duplication_matrix S h_loc_20723 τ one_ne_zero (by rw [one_smul, hτ]) (m := m)
    (e := fun β : C.support => (β : _ →₀ ℕ)) Subtype.val_injective c ⟨⟨α, mem_support_iff.2 (by simp [h1])⟩, h1⟩
    (fun β => by rw [h_loc_9826]; exact (mem_algebraic_closure_iff τ h_mem_2368 _).2 (hC.pow_mul_mem_of_span_mul_le _)) (by rw [h_loc_9826, hm])
    (by rw [h_loc_9826, polynomial_eq_sum_support_monomials C _ subset_rfl]; exact hC)
  have hq : ∀ i, ∃ a, j a = q' i := fun i => by
    have : adjoin k (Set.range c) ≤ (adjoin k (exists_intermediate_field_with_indep_generators y)).map j := by
      rw [adjoin_map, ← representatives_comp_embedding, adjoin_le_iff]
      rintro _ ⟨β, rfl⟩
      exact h_mem_2362 _
    obtain ⟨a, -, ha⟩ := this (polynomial_matrix_data_1 i)
    exact ⟨a, ha⟩
  choose q hq using hq
  obtain rfl : q' = j ∘ q := (funext hq).symm
  have hn := frame_rank_add_one Q.T par_102
  have h0 := point_ne_zero_of_homogeneous_relations Q.T par_102
  refine ⟨Q, q, evr_100, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rintro rfl
    exact h0 (funext fun i => by simp)
  · rw [def_100, joint_relation_ideal_comp_embedding]
    exact joint_relations_vanish y q
  · rw [← hn, ← automorphic_translation_sign j, le_antisymm trace_bound_of_entry_bounds (valuation_bound_mono_of_closure hsub), trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, auxiliary_height_bound]
  · rw [← hn, representatives_comp_embedding, automorphic_translation_sign]
  · rw [← mem_algebraic_closure_iff_3, ← mem_algebraic_closure_image_iff j, ← h_loc_9826, mem_algebraic_closure_iff_3, ← auxiliary_height_bound]
    exact is_algebraic_of_mem (subset_adjoin _ _ (by rw [representatives_comp_embedding]; exact ⟨a, ha, rfl⟩))

theorem homogeneous_span_rank_bound [IsAlgClosed Ω] {ι : Type} [Fintype ι] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    trdeg_of_independent_coordinate_polynomials E (exists_intermediate_field_with_indep_generators w) = m → (∀ a ∈ E ⊔ adjoin k (exists_intermediate_field_with_indep_generators w), IsAlgebraic E a → a ∈ E) →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ (C : MvPolynomial (Fin (m + 1) × ι) Ω) (α : _), C.totalDegree ≤ B ∧ C.coeff α = 1 ∧
        Irreducible C ∧ padic_matrix_polynomial_condition w C ∧ ∀ γ, C.coeff γ ∈ E := by
  obtain ⟨B, hB⟩ := exists_polynomial_of_rank_bound (k := k) (Ω := Ω) (ι := ι) β m
  refine ⟨B, fun E w hw hm nonvanishing_on_closed_ball_of_frequently hb => ?_⟩
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := hB E w hw hb
  obtain ⟨C, α, hC, h1, hd⟩ := divides_of_padic_vanishing (Ψ := exists_countable_algebraic_closure k (E : Set Ω)) (m := m) hw (by rw [valuation_bound_adjoin_eq, adjoin_self, hm])
  refine ⟨C, α, (totalDegree_le_of_dvd_of_isDomain (hd P (fun γ => subset_algebraic_closure (projection_eq_of_bracket_eq_zero γ)) transpose_mul_form_eq_form_mul) p1).trans p2, h1, ?_, hC.exists_computable_phase_bound,
    fun γ => nonvanishing_on_closed_ball_of_frequently _ (hC.normalized_relation_descent h1 _ (fun a ha => (le_sup_left : E ≤ _) ha)
      (fun a ha => (le_sup_right : _ ≤ E ⊔ _) (subset_adjoin k _ ha)) γ) ?_⟩
  · obtain ⟨C₀, h₀, rfl⟩ := hC
    exact irreducible_map_of_is_alg_closed h₀.1
  · have := mem_algebraic_closure_iff_3.1 (hC.pow_mul_mem_of_span_mul_le γ)
    rwa [adjoin_self] at this

omit [IsAlgClosed k] [CharZero k] in
theorem range_height_eq_ratio_field_height {σ : Type} {y : σ → Ω} {i : σ} (h : y i = 1) : trdeg_of_independent_coordinate_polynomials k (Set.range y) = trdeg_of_independent_coordinate_polynomials k (exists_intermediate_field_with_indep_generators y) := by
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, le_antisymm (adjoin_frame_le_adjoin_range y) (adjoin.mono k _ _ ?_)]
  rintro _ ⟨j, rfl⟩
  exact ⟨j, i, by simp [h]⟩
omit [IsAlgClosed k] [CharZero k] in
theorem annihilator_aeval_mono {K σ σ' : Type} [Field K] [Algebra k K] {x : σ → Ω} {x' : σ → K} (h : eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k x')
    (f : σ' → MvPolynomial σ k) : eval_eq_zero_of_mapped_theta_vanishing k (fun i => aeval x (f i)) ≤ eval_eq_zero_of_mapped_theta_vanishing k fun i => aeval x' (f i) := fun P hP => by
  have := @h (bind₁ f P)
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, aeval_bind₁] at this hP ⊢
  exact this hP
omit [IsAlgClosed k] [CharZero k] in
theorem frame_div_pow_mem {A : Type} {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → Ω} {E : IntermediateField k Ω} (h : ∀ i, c i ∈ E)
    (α) : (gram_form_eq_quadratic_of_sum e c).coeff α ∈ E := by
  by_cases hα : α ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hα
    rw [(coeff_supported_on_range he c).1]
    exact h i
  · rw [(coeff_supported_on_range he c).2 α hα]
    exact zero_mem _

theorem gram_total_degree_le {A K : Type} [Field K] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K}
    {c' : ν → Ω} (h : ∀ γ, c' γ ≠ 0) : (gram_form_eq_quadratic_of_sum e c).totalDegree ≤ (gram_form_eq_quadratic_of_sum e c').totalDegree := by
  refine Finset.sup_mono fun α hα => ?_
  obtain ⟨γ, rfl⟩ : α ∈ Set.range e := by
    by_contra h0
    exact mem_support_iff.1 hα ((coeff_supported_on_range he c).2 α h0)
  exact mem_support_iff.2 ((coeff_supported_on_range he c').1 γ ▸ h γ)

theorem iterate_monomial_independence [IsAlgClosed Ω] (S : DerivationEmbeddingInvariance k) {y : S.ι → Ω} (hy : theta_point_condition S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.cont_diff_at_complex_linear_apply y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hi : Irreducible (gram_form_eq_quadratic_of_sum e c)) (wed_100 : padic_matrix_polynomial_condition y (gram_form_eq_quadratic_of_sum e c))
    (hm : (m : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (exists_intermediate_field_with_indep_generators y)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = joint_relation_ideal_1 k y q ∧ theta_point_condition Q.T q ∧
      adjoin k (exists_intermediate_field_with_indep_generators q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hy0 := point_ne_zero_of_homogeneous_relations S hy
  rw [← valuation_bound_adjoin_eq] at hm
  have hle : exists_countable_algebraic_closure k (Set.range c) ≤ exists_countable_algebraic_closure k (Set.range c ∪ Set.range (τ ∘ c)) := algebraic_closure_mono Set.subset_union_left
  obtain ⟨hC, hm₁⟩ := exists_relation_of_exact_height (Ψ := exists_countable_algebraic_closure k (Set.range c)) hy0 hi (frame_div_pow_mem he fun i => subset_algebraic_closure ⟨i, rfl⟩) wed_100 (hm.trans (height_antitone_base hle _))
  have e1 : ∀ Ψ : IntermediateField k Ω, trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators (τ ∘ y)) = trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) := fun Ψ => by
    rw [hτ, cartier_image_smul _ hl]
    exact (height_eq_ratio_height Ψ (polynomial_valuation_of_field_condition S hy) hy0).2
  have e2 : map (τ : Ω →+* Ω) (gram_form_eq_quadratic_of_sum e c) = gram_form_eq_quadratic_of_sum e (τ ∘ c) := base_change_of_compatible_maps _ _ _
  obtain ⟨hC', hm₂⟩ := exists_relation_of_exact_height (Ψ := exists_countable_algebraic_closure k (Set.range c ∪ Set.range (τ ∘ c))) (y := τ ∘ y) (C := gram_form_eq_quadratic_of_sum e (τ ∘ c))
    (fun h => hy0 (funext fun i => by simpa using congrFun h i))
    (e2 ▸ (MulEquiv.irreducible_iff (mapEquiv _ τ.toRingEquiv)).2 hi) (frame_div_pow_mem he fun i => subset_algebraic_closure (.inr ⟨i, rfl⟩))
    (e2 ▸ (padic_polynomial_map_iff (τ : Ω →+* Ω) y _).2 wed_100) (by rwa [e1])
  obtain ⟨i, hi1⟩ := h1
  refine exists_quartic_duplication_matrix S hy τ hl hτ he c ⟨i, hi1⟩ (fun j => ?_) hm₁ hC
  have := normalized_coeff_is_algebraic hle hC' (by rw [e1, hm₁]) hm₂ (α := e i) (by simp [(coeff_supported_on_range he _).1, hi1]) (e j)
  rw [(coeff_supported_on_range he _).1] at this
  exact algebraic_closure_le (s := exists_countable_algebraic_closure k (Set.range c)) subset_rfl (mem_algebraic_closure_iff_3.2 (by rwa [adjoin_self]))

theorem scaled_coordinate_relation [IsAlgClosed Ω] (S : DerivationEmbeddingInvariance k) {b : ℕ} (hb : 0 < b) {y : S.ι → Ω} (hy : theta_point_condition S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω}
    (hl : l ≠ 0) (hτ : τ ∘ y = l • fun i => aeval y (even_theta_coordinate S b i)) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)}
    (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1) (hi : Irreducible (gram_form_eq_quadratic_of_sum e c)) (wed_100 : padic_matrix_polynomial_condition y (gram_form_eq_quadratic_of_sum e c))
    (hm : (m : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (exists_intermediate_field_with_indep_generators y)) :
    ∃ (Q : Quot S) (P : Q.T.ι → MvPolynomial ν k) (i : Q.T.ι), Q.m = m ∧ aeval c (P i) ≠ 0 ∧
      Q.D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y fun j => aeval c (P j)) := by
  obtain ⟨Q, q, -, blm_100, def_100, par_102, -, polynomial_matrix_data_1⟩ := iterate_monomial_independence (rescale_even_theta_relations S b hb) hy τ hl hτ he c h1 hi wed_100 hm
  obtain ⟨P, t, ht, hP⟩ := exists_common_aeval_denominator_1 polynomial_matrix_data_1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (point_ne_zero_of_homogeneous_relations _ par_102)
  have h2 := Q.scale _ _ _ 1 t (def_100.trans_le (joint_relations_vanish _ _))
  erw [one_smul, hP] at h2
  exact ⟨theta_quotient_projection S b hb Q, P, i, blm_100, fun h0 => mul_ne_zero ht hi ((congrFun hP i).trans h0), h2⟩

section exists_independent_iterated_preimage
variable {K : Type} [Field K] [Algebra k K] {S : DerivationEmbeddingInvariance k} {v v' : ℕ → S.ι → Ω} {c c' : ℕ → ν → Ω} {s : Set ℕ}
  {y y' : S.ι → K} {a a' : ν → K}
  (szp_100 : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
    ∀ u ∈ s, aeval (Sum.elim (Sum.elim (v u) (c u)) (Sum.elim (v' u) (c' u))) g = 0)
include szp_100
omit [IsAlgClosed k] [CharZero k]

omit [Fintype ν] in
theorem aeval_eq_zero_iff_family (P : S.R) : aeval y P = 0 ↔ ∀ u ∈ s, aeval (v u) P = 0 := by
  simpa [aeval_rename, Function.comp_def] using szp_100 (rename (Sum.inl ∘ Sum.inl) P)

omit [Fintype ν] in
theorem specialize_coordinate_ratio (G : S.ι → S.R) (i j : S.ι) (h : ∀ u ∈ s, v' u i * aeval (v u) (G j) = aeval (v u) (G i)) :
    y' i * aeval y (G j) = aeval y (G i) := by
  have := szp_100 (X (.inr (.inl i)) * rename (Sum.inl ∘ Sum.inl) (G j) - rename (Sum.inl ∘ Sum.inl) (G i))
  simp only [map_sub, map_mul, aeval_X, aeval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at this
  exact this.2 h

omit [Fintype ν] in
theorem specialize_normalized_coordinates {i : S.ι} {α : ν} (h : ∀ u ∈ s, v u i = 1 ∧ c u α = 1) : y i = 1 ∧ a α = 1 := by
  have h1 := szp_100 (X (.inl (.inl i)) - 1)
  have h2 := szp_100 (X (.inl (.inr α)) - 1)
  simp only [map_sub, map_one, aeval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h1 h2
  exact ⟨h1.2 fun u hu => (h u hu).1, h2.2 fun u hu => (h u hu).2⟩

theorem specialize_padic_polynomial_condition {A : Type} (e : ν → (A × S.ι →₀ ℕ)) (h : ∀ u ∈ s, padic_matrix_polynomial_condition (v u) (gram_form_eq_quadratic_of_sum e (c u))) : padic_matrix_polynomial_condition y (gram_form_eq_quadratic_of_sum e a) := by
  have := (aeval_eq_zero_iff_coefficients _ (fun i => X (.inl (.inl i))) (gram_form_eq_quadratic_of_sum e fun γ => X (.inl (.inr γ)))).2 fun γ =>
    (szp_100 _).2 fun u hu => (aeval_eq_zero_iff_coefficients _ _ _).1 (by simpa [base_change_of_compatible_maps, Function.comp_def] using h u hu) γ
  simpa [base_change_of_compatible_maps, Function.comp_def] using this

theorem specialize_dimension_lower_bound {m : Cardinal} (h : ∀ u ∈ s, m ≤ trdeg_of_independent_coordinate_polynomials (adjoin k (Set.range (c u) ∪ Set.range (c' u))) (Set.range (v u))) :
    m ≤ trdeg_of_independent_coordinate_polynomials (adjoin k (Set.range a ∪ Set.range a')) (Set.range y) := by
  obtain ⟨g, hg, H⟩ := dimension_le_of_specialization_1 (k := k) (Ω := Ω) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) (Set.range (Sum.inl ∘ Sum.inl))
    (Set.range (Sum.inl ∘ Sum.inr) ∪ Set.range (Sum.inr ∘ Sum.inr))
  have h0 := mt (szp_100 g).2 hg
  push Not at h0
  obtain ⟨u, hu, hgu⟩ := h0
  have H' := H _ (fun P hP => (szp_100 P).1 hP u hu) hgu
  rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp, ← Set.range_comp] at H'
  exact (h u hu).trans H'

omit [Fintype ν] in
theorem exists_specialization_preserving_relations_1 {σ : Type} (P : σ → MvPolynomial ν k) {u} (hu : u ∈ s) :
    eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y fun j => aeval a (P j)) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (v u) fun j => aeval (c u) (P j)) ∧ eval_eq_zero_of_mapped_theta_vanishing k a ≤ eval_eq_zero_of_mapped_theta_vanishing k (c u) := by
  have h0 : eval_eq_zero_of_mapped_theta_vanishing k _ ≤ eval_eq_zero_of_mapped_theta_vanishing k _ := fun P hP => (szp_100 P).1 hP u hu
  refine ⟨?_, by simpa using annihilator_aeval_mono h0 fun γ => X (.inl (.inr γ))⟩
  convert annihilator_aeval_mono h0 (Sum.elim (fun i => X (.inl (.inl i))) fun j => rename (Sum.inl ∘ Sum.inr) (P j)) using 2 <;>
    ext (a | a) <;> simp [aeval_rename, Function.comp_def]
end exists_independent_iterated_preimage

theorem generic_homogeneous_nonvanishing [IsAlgClosed Ω] (S : DerivationEmbeddingInvariance k) (w : ℕ → S.ι → Ω) (hw : ∀ u, S.power_series_evaluation_condition (w u) ∧ w u ≠ 0 ∧ S.cont_diff_at_complex_linear_apply (w (u + 1)) = w u)
    (h_loc_13536 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → operator_compatibility {u | aeval (w u) P = 0})
    {s : Set ℕ} (hs : ¬ operator_compatibility s) (E : ℕ → IntermediateField k Ω) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective)
    (c : ℕ → ν → Ω) (i₀ : S.ι) (α : ν) (h : ∀ u ∈ s, trdeg_of_independent_coordinate_polynomials (E u) (exists_intermediate_field_with_indep_generators (w u)) = m ∧ w u i₀ ≠ 0 ∧ c u α = 1 ∧
      (∀ γ, c u γ ∈ E u ∧ c u γ ≠ 0) ∧ Irreducible (gram_form_eq_quadratic_of_sum e (c u)) ∧ padic_matrix_polynomial_condition (w u) (gram_form_eq_quadratic_of_sum e (c u)))
    (hle : ∀ b, operator_compatibility {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ operator_compatibility s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (w u) q) ∧ exists_intermediate_field_with_indep_generators q ⊆ E u := by
  obtain ⟨v, wed_100⟩ : ∃ v : ℕ → S.ι → Ω, ∀ u, v u = (w u i₀)⁻¹ • w u := ⟨_, fun _ => rfl⟩
  obtain ⟨b, s', K, _, _, _, z, z', hb, hs', hz, commuting_matrix_polynomial_relation, hnl⟩ :=
    exists_incompatible_operator (k := k) (fun u => Sum.elim (v u) (c u)) hs _ hle
  obtain ⟨y, a, rfl⟩ : ∃ y a, z = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  obtain ⟨y', a', rfl⟩ : ∃ y a, z' = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z').symm⟩
  have szp_100 : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
      ∀ u ∈ s', aeval (Sum.elim (Sum.elim (v (u + b)) (c (u + b))) (Sum.elim (v u) (c u))) g = 0 := fun g =>
    ⟨fun hg u hu => (commuting_matrix_polynomial_relation u hu).2.2.2 hg, fun hg => by_contra fun h0 => hs' ((hnl g h0).mono fun u hu => ⟨hu, hg u hu⟩)⟩
  have hh := fun u hu => h (u + b) (commuting_matrix_polynomial_relation u hu).2.1
  have hh' := fun u hu => h u (commuting_matrix_polynomial_relation u hu).1
  have hwv : ∀ u ∈ s', w (u + b) i₀ • v (u + b) = w (u + b) := fun u hu => by
    rw [wed_100, smul_smul, mul_inv_cancel₀ (hh u hu).2.1, one_smul]
  have hv1 : ∀ u ∈ s', v (u + b) i₀ = 1 := fun u hu => by
    rw [wed_100]
    exact inv_mul_cancel₀ (hh u hu).2.1
  obtain ⟨u₀, h_mem_1062⟩ : s'.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs' (h ▸ operator_compatibility.operator_compatibility_of_finite Set.finite_empty)
  obtain ⟨τ, hτ⟩ := D.algebraic_adjoin_of_dimension_gap hz
  have h_loc_18371 : τ ∘ y = y' := congrArg (· ∘ Sum.inl) hτ
  have h_loc_878 : τ ∘ a = a' := congrArg (· ∘ Sum.inr) hτ
  have hy : theta_point_condition S y := fun n P hP => by
    rw [aeval_eq_zero_iff_family szp_100]
    refine ⟨fun hI u _ => wed_100 _ ▸ homogeneous_family_smul _ _ n P hP ((hw _).1 hI), fun h0 => by_contra fun hI => ?_⟩
    refine hs' (((operator_compatibility_shift _ b).2 (h_loc_13536 n P hP hI)).mono fun u hu => ?_)
    have h2 := homogeneous_family_smul (Ψ := k) _ (w (u + b) i₀) n P hP (h0 u hu)
    rwa [hwv u hu] at h2
  have hwb : ∀ n u, S.cont_diff_at_complex_linear_apply^[n] (w (u + n)) = w u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ← add_assoc, (hw _).2.2, ih]
  have hG : ∀ u i, aeval (v (u + b)) (even_theta_coordinate S b i) = (w (u + b) i₀)⁻¹ ^ S.d ^ b * w u i := fun u i => by
    rw [wed_100, ← hwb b u, ← aeval_iterate_coordinates]
    exact aeval_homogeneous_scale_1 (iterate_coordinate_homogeneous S b i) _ _
  have hl : aeval y (even_theta_coordinate S b i₀) ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hh u₀ h_mem_1062).2.1)) (hh' u₀ h_mem_1062).2.1
      ((hG u₀ i₀).symm.trans ((aeval_eq_zero_iff_family szp_100 _).1 h0 u₀ h_mem_1062))
  obtain ⟨mixed_anticommutator_eq_scaled_delta, a1⟩ := specialize_normalized_coordinates szp_100 fun u hu => ⟨hv1 u hu, (hh u hu).2.2.1⟩
  have h1 : τ ∘ y = (aeval y (even_theta_coordinate S b i₀))⁻¹ • fun i => aeval y (even_theta_coordinate S b i) := by
    rw [h_loc_18371]
    funext i
    refine (eq_inv_mul_iff_mul_eq₀ hl).2 ((mul_comm _ _).trans (specialize_coordinate_ratio szp_100 _ i i₀ fun u hu => ?_))
    have := (hh' u hu).2.1
    rw [hG, hG, wed_100, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : (m : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials (adjoin k (Set.range a ∪ Set.range (τ ∘ a))) (exists_intermediate_field_with_indep_generators y) := by
    rw [h_loc_878, ← range_height_eq_ratio_field_height mixed_anticommutator_eq_scaled_delta]
    refine specialize_dimension_lower_bound szp_100 fun u hu => ?_
    rw [range_height_eq_ratio_field_height (hv1 u hu), wed_100, cartier_image_smul _ (inv_ne_zero (hh u hu).2.1), ← (hh u hu).1]
    refine height_antitone_base (adjoin_le_iff.2 ?_) _
    rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact ((hh u hu).2.2.2.1 γ).1
    · exact not_not.1 (fun hn => (commuting_matrix_polynomial_relation u hu).2.2.1 ⟨(commuting_matrix_polynomial_relation u hu).1, (commuting_matrix_polynomial_relation u hu).2.1, hn⟩) ((hh' u hu).2.2.2.1 γ).1
  obtain ⟨Q, P, i, blm_100, hi, hD⟩ := scaled_coordinate_relation S hb hy τ (inv_ne_zero hl) h1 he a ⟨α, a1⟩
    (irreducible_of_degree_specialization he (exists_specialization_preserving_relations_1 szp_100 X h_mem_1062).2
      (gram_total_degree_le he fun γ => ((hh u₀ h_mem_1062).2.2.2.1 γ).2) (hh u₀ h_mem_1062).2.2.2.2.1)
    (specialize_padic_polynomial_condition szp_100 e fun u hu => wed_100 _ ▸ padic_condition_smul_iff (hh u hu).2.2.2.2.2 _) h2
  refine ⟨Q, {n | ∃ u ∈ s', n = u + b ∧ aeval (c n) (P i) ≠ 0}, blm_100, ?_, fun h0 => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl, -⟩
    exact (commuting_matrix_polynomial_relation u hu).2.1
  · refine hs' ((((operator_compatibility_shift _ b).2 h0).homogeneous_ideal_linear_specialization (hnl (rename (Sum.inl ∘ Sum.inr) (P i)) fun h0 =>
      hi ((aeval_rename (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) _).symm.trans h0))).mono fun u hu => ?_)
    by_cases h1 : aeval (c (u + b)) (P i) = 0
    · exact .inr ⟨hu, (aeval_rename _ _ _).trans h1⟩
    · exact .inl ⟨u, hu, rfl, h1⟩
  rintro _ ⟨u, hu, rfl, h1⟩
  refine ⟨fun j => aeval (c (u + b)) (P j), fun h0 => h1 (congrFun h0 i), ?_, ?_⟩
  · have h4 := Q.scale Ω _ _ (w (u + b) i₀) 1 (hD.trans (exists_specialization_preserving_relations_1 szp_100 P hu).1)
    rwa [hwv u hu, one_smul] at h4
  · have h2 : ∀ j, aeval (c (u + b)) (P j) ∈ E (u + b) := fun j => by
      rw [aeval_intermediate_field_coe (E (u + b)) (fun γ => ⟨_, ((hh u hu).2.2.2.1 γ).1⟩)]
      exact Subtype.prop _
    rintro _ ⟨j, j', rfl⟩
    exact div_mem (h2 j) (h2 j')

theorem zero_locus_compatibility [IsAlgClosed Ω] (S : DerivationEmbeddingInvariance k) (w : ℕ → S.ι → Ω)
    (hw : ∀ u, S.power_series_evaluation_condition (w u) ∧ w u ≠ 0 ∧ S.cont_diff_at_complex_linear_apply (w (u + 1)) = w u)
    (h_loc_13536 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → operator_compatibility {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ operator_compatibility s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (trace_bound_of_entry_bounds : ∀ u ∈ s, trdeg_of_independent_coordinate_polynomials (E u) (exists_intermediate_field_with_indep_generators (w u)) = m)
    (nonvanishing_on_closed_ball_of_frequently : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (exists_intermediate_field_with_indep_generators (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, operator_compatibility {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ operator_compatibility s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (w u) q) ∧ (∀ a ∈ exists_intermediate_field_with_indep_generators q, IsAlgebraic (E u) a) ∧ (S.GeneralPosition_1 (w u) → exists_intermediate_field_with_indep_generators q ⊆ E u) := by
  classical
  obtain ⟨B, hB⟩ := homogeneous_span_rank_bound (k := k) (Ω := Ω) (ι := S.ι) β m
  let M := (Finsupp.finite_of_degree_le (σ := Fin (m + 1) × S.ι) B).toFinset
  obtain ⟨⟨t, α, i₀⟩, hs₁⟩ := exists_large_fiber_of_finite_cover (F := M.powerset × M × S.ι) hs (fun u v => w u v.2.2 ≠ 0 ∧
      ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = v.1 ∧ C.coeff v.2.1 = 1 ∧ Irreducible C ∧ padic_matrix_polynomial_condition (w u) C ∧
        ∀ γ, C.coeff γ ∈ E u) fun u hu => by
    obtain ⟨C, α, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := hB (E u) (w u) (hw u).2.1 (trace_bound_of_entry_bounds u hu) (nonvanishing_on_closed_ball_of_frequently u hu) (hb u hu)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hw u).2.1
    have hM : C.support ⊆ M := fun γ hγ => by
      simpa [M] using! (le_totalDegree hγ).trans a1
    exact ⟨(⟨C.support, Finset.mem_powerset.2 hM⟩, ⟨α, hM (mem_support_iff.2 (by simp [a2]))⟩, i), hi, C, rfl, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩
  set s₁ := {u | u ∈ s ∧ _}
  have hC : ∀ u ∈ s₁, ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = t ∧ C.coeff α = 1 ∧ Irreducible C ∧
      padic_matrix_polynomial_condition (w u) C ∧ ∀ γ, C.coeff γ ∈ E u := fun u hu => hu.2.2
  choose! C c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds using hC
  obtain ⟨u₀, h_mem_1062⟩ : s₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs₁ (h ▸ operator_compatibility.operator_compatibility_of_finite Set.finite_empty)
  have hα : (α : _ →₀ ℕ) ∈ t.1 := c1 u₀ h_mem_1062 ▸ mem_support_iff.2 (by simp [c2 u₀ h_mem_1062])
  have hf : ∀ u ∈ s₁, gram_form_eq_quadratic_of_sum (fun γ : t.1 => (γ : _ →₀ ℕ)) (fun γ => (C u).coeff γ) = C u := fun u hu =>
    polynomial_eq_sum_support_monomials _ _ (c1 u hu).subset
  obtain ⟨Q, s', evr_100, blm_100, def_100, par_102⟩ := generic_homogeneous_nonvanishing S w hw h_loc_13536 hs₁ E (e := fun γ : t.1 => (γ : _ →₀ ℕ)) Subtype.val_injective
    (fun u γ => (C u).coeff γ) i₀ ⟨α, hα⟩ (fun u hu => ⟨trace_bound_of_entry_bounds u hu.1, hu.2.1, c2 u hu, fun γ => ⟨curve_point_bound_of_auxiliary_bounds u hu _,
      mem_support_iff.1 ((c1 u hu).superset γ.2)⟩, (hf u hu).symm ▸ curve_point_vanishing_of_fiber_hypotheses u hu, (hf u hu).symm ▸ integer_ring_criterion_of_saturation u hu⟩)
    fun b => (hle b).mono fun u hu => ⟨hu.1.1, hu.2.1.1, hu.2.2⟩
  refine ⟨Q, s', evr_100, fun u hu => (blm_100 hu).1, def_100, fun u hu => ?_⟩
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := par_102 u hu
  exact ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, fun a ha => is_algebraic_of_mem (eva_104 ha), fun _ => eva_104⟩

end
end ValuedFieldExtensions_6.ValuationExtension_4
