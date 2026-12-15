import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.ideal_sequence_condition

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem divisor_eq_of_valuation_bounds {ι : Type} [Fintype ι] (s : ι → F) (D : CartierDivisor Ω F)
    (has_independent_restrictions : ∀ (P : Place_1 Ω F) i, P.finrank_le_sum_local_contributions (-(D P)) (s i))
    (hex : ∀ P : Place_1 Ω F, ∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) ≤ -(D P)) : exists_linear_derivation_matrix Ω s = D := by
  have hei_109 : ∀ P : Place_1 Ω F, low s P = -(D P) := by
    intro P
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, hle⟩ := hex P
      rcases has_independent_restrictions P i with h | h
      · exact absurd h hi
      · exact ⟨i, hi, le_antisymm hle h⟩
    · rintro m ⟨i, hi, rfl⟩
      rcases has_independent_restrictions P i with h | h
      · exact absurd h hi
      · exact h
  have h_loc_24996 : (fun P => -low s P) = ⇑D := by
    funext P
    rw [hei_109 P, neg_neg]
  unfold exists_linear_derivation_matrix
  rw [h_loc_24996]
  ext P
  exact CartierDivisor.divisor_of_function_apply _ (D.support.finite_toSet.subset fun P hP => Finsupp.mem_support_iff.2 hP) P

theorem valuation_exponent_eq_of_agree (hC : Bou_101) (P : Place_1 Ω F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : P.R.valuation a = P.R.valuation b) : P.valuation_pow_degree_le_of_total_degree_le a = P.valuation_pow_degree_le_of_total_degree_le b := by
  have h1 := (valuation_le_iff_order_bound hC P hb).1 h.le
  have h2 := (valuation_le_iff_order_bound hC P ha).1 h.ge
  rw [P.filtration_iff_le_valuation ha] at h1
  rw [P.filtration_iff_le_valuation hb] at h2
  omega

theorem large_degree_power_bounds (hC : Bou_101) (P : Place_1 Ω F) {ι : Type} (d : Finset ι) (g : ι → F) {w : F}
    (hw : w ≠ 0) (e : ℤ) (hwe : P.valuation_pow_degree_le_of_total_degree_le w = 3 * e)
    (h : (d.sup fun i => P.R.valuation (g i)) ^ 3 = P.R.valuation w) :
    (∃ i ∈ d, g i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (g i) = e) ∧ ∀ i ∈ d, P.finrank_le_sum_local_contributions e (g i) := by
  rcases d.eq_empty_or_nonempty with rfl | hd
  · rw [Finset.sup_empty, bot_eq_zero, zero_pow three_ne_zero] at h
    exact absurd ((Valuation.zero_iff _).1 h.symm) hw
  obtain ⟨j, hj, hsup⟩ := d.exists_mem_eq_sup hd fun i => P.R.valuation (g i)
  rw [hsup, ← map_pow] at h
  have hj0 : g j ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, map_zero] at h
    exact hw ((Valuation.zero_iff _).1 h.symm)
  have h_loc_11950 := valuation_exponent_eq_of_agree hC P (pow_ne_zero 3 hj0) hw h
  rw [P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 hj0, hwe] at h_loc_11950
  have h_le_7686 : P.valuation_pow_degree_le_of_total_degree_le (g j) = e := by push_cast at h_loc_11950; omega
  refine ⟨⟨j, hj, hj0, h_le_7686⟩, fun i hi => ?_⟩
  have hle : P.R.valuation (g i) ≤ P.R.valuation (g j) :=
    hsup ▸ Finset.le_sup (f := fun i => P.R.valuation (g i)) hi
  rw [← h_le_7686]
  exact (valuation_le_iff_order_bound hC P hj0).1 hle

theorem pro_100 (hC : Bou_101) {ι : Type} (s : ι → F) (d : Finset ι) (m : ℤ) (K : CartierDivisor Ω F)
    (hP : ∀ P : Place_1 Ω F, (∃ i ∈ d, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = -(m * K P)) ∧ ∀ i ∈ d, P.finrank_le_sum_local_contributions (-(m * K P)) (s i)) :
    ((fun i : d => s i.1) ≠ 0 ∧ exists_linear_derivation_matrix Ω (fun i : d => s i.1) = m • K) ∧ ∀ i ∈ d, s i ∈ galois_double_theta_translate Ω (m • K + 0) := by
  have : Infinite (Place_1 Ω F) := hC.algebraic_field_condition_1 Ω F
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place_1 Ω F))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, mul_vec_mem_kernel, -⟩ := (hP P₀).1
    intro h
    exact mul_vec_mem_kernel (congrFun h ⟨i, hi⟩)
  · apply divisor_eq_of_valuation_bounds
    · intro P i
      simpa using (hP P).2 i.1 i.2
    · intro P
      obtain ⟨i, hi, mul_vec_mem_kernel, h_loc_3846⟩ := (hP P).1
      exact ⟨⟨i, hi⟩, mul_vec_mem_kernel, by simp [h_loc_3846]⟩
  · intro i hi
    rw [hC.algebraic_extension_condition_1]
    intro P
    simpa using (hP P).2 i hi

theorem exists_prime_lt_one_of_log_sum {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : AbsoluteValueExtensionPoint L t) :
    ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
  have key : ∀ a : Ω, eta_100 (b.1 a) ≠ 0 → ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
    intro a ha
    have h0 : b.1 a ≠ 0 := fun h => ha (by simp [h, eta_100])
    have h1 : b.1 a ≠ 1 := fun h => ha (by simp [h, eta_100])
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨a, ha0, h⟩
    · exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · exact key t (by rw [h]; norm_num)
  · exact key _ (by rw [h]; norm_num)

omit [IsCurveFunctionField Ω F] in
theorem exists_small_entry_of_triangle_sum_le (X : Frame Ω F) (n : ℤ) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : AbsoluteValueExtensionPoint L t)
    (q : F) : ∃ c : Ω, c ≠ 0 ∧ frame_valuation X n b.1 (c • q) ≤ 1 := by
  obtain ⟨u, hu0, hu1⟩ := exists_prime_lt_one_of_log_sum b
  by_cases hB : BddAbove {s | ∃ w z, IntegralValuationPresentation b.1 w z ∧ s = w (q / X.D z ^ n)}
  · obtain ⟨M, hM⟩ := hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ≥0) < (M + 1)⁻¹ by positivity) hu1
    refine ⟨u ^ N, pow_ne_zero N hu0, ?_⟩
    unfold frame_valuation
    apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    have hx : w (q / X.D z ^ n) ≤ M := hM ⟨w, z, hw, rfl⟩
    rw [Algebra.smul_def, mul_div_assoc, map_mul, (hw (u ^ N)).1, map_pow]
    calc b.1 u ^ N * w (q / X.D z ^ n) ≤ (M + 1)⁻¹ * M := mul_le_mul' hN.le hx
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        simp
  · refine ⟨1, one_ne_zero, ?_⟩
    unfold frame_valuation
    simp only [one_smul]
    rw [csSup_of_not_bddAbove hB, csSup_empty]
    exact zero_le
theorem exists_section_with_prescribed_order (k : NormalLevelSubgroup) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (hb : TrivialPolynomialReduction L t)
    (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (X : Frame Ω F) (l : Finset F) (m : ℕ) (hl : frame_valuation_condition_1 L t X l m) (P : Place_1 Ω F) :
    (∃ q ∈ l, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q = -(3 * X.K P)) ∧ ∀ q ∈ l, P.finrank_le_sum_local_contributions (-(3 * X.K P)) q := by
  have hC := k.has_100
  obtain ⟨b, -⟩ := exists_of_uniform_extension k hb (p := fun _ => True) ⟨1, one_ne_zero, fun _ _ => trivial⟩
  have hE : ∀ Q : Place_1 Ω F, ((3 : ℤ) • X.K + 0) Q = 3 * X.K Q := fun Q => by simp
  have has_independent_restrictions : ∀ q ∈ l, P.finrank_le_sum_local_contributions (-(3 * X.K P)) q := by
    intro q hq
    have h := (hC.algebraic_extension_condition_1 Ω F _ q).1 ((hl b).1 q hq).1 P
    rwa [hE] at h
  refine ⟨?_, has_independent_restrictions⟩
  set E : CartierDivisor Ω F := (3 : ℤ) • X.K + 0 with h_loc_18443
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels := by
    have hK := hC.algebraic_extension_condition_2 Ω F X
    have h0 : (0 : CartierDivisor Ω F).finrank_adjoin_le_card_of_galois_labels = 0 := by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
    rw [h_loc_18443, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hK, h0]
    have : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    omega
  have hnb := hC.finsupp_condition Ω F E P exists_weighted_homogeneous_monic_relation
  have hle : E - Finsupp.single P 1 ≤ E := fun Q => by
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have eva_108 : galois_double_theta_translate Ω (E - Finsupp.single P 1) ≠ galois_double_theta_translate Ω E := fun h => by
    rw [h] at hnb
    omega
  obtain ⟨v, h_le_3177, coordinate_pair_polynomial_1⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (theta_translate_mono hC.algebraic_extension_condition_1 hle) eva_108)
  have h_loc_25105 : ¬ P.finrank_le_sum_local_contributions (-(E P) + 1) v := by
    intro h
    apply coordinate_pair_polynomial_1
    rw [hC.algebraic_extension_condition_1]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have : (E - Finsupp.single Q 1 : CartierDivisor Ω F) Q = E Q - 1 := by simp
      rw [this]
      convert h using 1
      ring
    · have : (E - Finsupp.single P 1 : CartierDivisor Ω F) Q = E Q := by simp [hQ]
      rw [this]
      exact (hC.algebraic_extension_condition_1 Ω F E v).1 h_le_3177 Q
  have height_cons_one_le_sum : v ≠ 0 := fun h => h_loc_25105 (Or.inl h)
  have h_loc_22222 : P.valuation_pow_degree_le_of_total_degree_le v ≤ -(E P) := by
    rw [P.filtration_iff_le_valuation height_cons_one_le_sum] at h_loc_25105
    omega
  obtain ⟨c, hc0, uniform_point_valuation_bound⟩ := exists_small_entry_of_triangle_sum_le X 3 b v
  have h_le_1258 : c • v ∈ X.R 3 0 := Submodule.smul_mem _ c h_le_3177
  obtain ⟨cartier_operator_of_perfect_field, -, hsum⟩ := (hl b).2 (c • v) h_le_1258 (uniform_point_valuation_bound.trans (one_le_pow₀ (le_max_left _ _)))
  by_contra hno
  simp only [not_exists, not_and] at hno
  have szp_100 : ∀ q ∈ l, P.finrank_le_sum_local_contributions (-(3 * X.K P) + 1) (cartier_operator_of_perfect_field q • q) := by
    intro q hq
    have tangent_size_one_of_height_axioms : P.finrank_le_sum_local_contributions (-(3 * X.K P) + 1) q := by
      by_cases tan_101 : q = 0
      · exact Or.inl tan_101
      · have h1 := has_independent_restrictions q hq
        rw [P.filtration_iff_le_valuation tan_101] at h1 ⊢
        have h2 := hno q hq tan_101
        omega
    rw [Algebra.smul_def]
    simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place hC.field_algebra_condition (cartier_operator_of_perfect_field q)) tangent_size_one_of_height_axioms
  have hs := P.local_bound_sum hC.to_add_valuation_1 l _ _ szp_100
  rw [← hsum, Algebra.smul_def, P.filtration_iff_le_valuation (mul_ne_zero ((map_ne_zero _).2 hc0) height_cons_one_le_sum),
    P.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition hc0] at hs
  rw [hE] at h_loc_22222
  omega

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.ideal_sequence_condition

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open IntermediateFieldIndependence_2 ideal_sequence_condition

theorem valuation_submodule_criterion_1 : ideal_sequence_of_normal_level_subgroup := by
  unfold ideal_sequence_of_normal_level_subgroup ideal_sequence_condition frame_base_change_condition
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE
  have hC := k.has_100
  have hcan := exists_section_with_prescribed_order k hb hg E.X E.l E.k hE.can
  obtain ⟨hl, -⟩ := pro_100 hC (fun q : F => q) E.l 3 E.X.K fun P => by simpa using hcan P
  refine ⟨hl, fun n d hA => ?_⟩
  have h_loc_5752 : ∀ P : Place_1 Ω F,
      ((∃ i ∈ d, i.s ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le i.s = -(n * E.X.K P)) ∧ ∀ i ∈ d, P.finrank_le_sum_local_contributions (-(n * E.X.K P)) i.s) ∧
      ((∃ i ∈ d, i.g.2 ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le i.g.2 = -((n + 1 : ℤ) * E.X.K P)) ∧
        ∀ i ∈ d, P.finrank_le_sum_local_contributions (-((n + 1 : ℤ) * E.X.K P)) i.g.2) := by
    intro P
    obtain ⟨⟨q, hq, tan_101, h_loc_22326⟩, has_independent_restrictions⟩ := hcan P
    have hsup : E.l.sup P.R.valuation = P.R.valuation q :=
      le_antisymm (Finset.sup_le fun q' hq' => (valuation_le_iff_order_bound hC P tan_101).2 (by rw [h_loc_22326]; exact has_independent_restrictions q' hq'))
        (Finset.le_sup (f := P.R.valuation) hq)
    obtain ⟨finite_family_of_valuation_bound, hsg, -⟩ := hA.sec P.R P.coefficient_map_eq
    rw [hsup, ← map_pow] at finite_family_of_valuation_bound hsg
    refine ⟨large_degree_power_bounds hC P d ValuedLinearData.s (pow_ne_zero n tan_101) _ ?_ finite_family_of_valuation_bound,
      large_degree_power_bounds hC P d (fun i => i.g.2) (pow_ne_zero (n + 1) tan_101) _ ?_ hsg⟩
    · rw [P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 tan_101, h_loc_22326]
      ring
    · rw [P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 tan_101, h_loc_22326]
      push_cast
      ring
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := pro_100 hC ValuedLinearData.s d n E.X.K fun P => (h_loc_5752 P).1
  obtain ⟨hg1, hg2⟩ := pro_100 hC (fun i => i.g.2) d (n + 1) E.X.K fun P => (h_loc_5752 P).2
  exact ⟨hs1, hg1, fun i hi => ⟨det_eq_weight_two_minor i hi, hg2 i hi⟩⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
