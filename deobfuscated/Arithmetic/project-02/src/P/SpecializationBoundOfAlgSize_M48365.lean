import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical


namespace bilinear_form_fiber_pairing_identities

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]

omit [IsCurveFunctionField Ω F] in
theorem frame_coordinate_ne_constant (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem finrank_frame_ne_zero (hC : Bou_101) (X : Frame Ω F) : finrank Ω⟮X.x⟯ F ≠ 0 := by
  have := (hC.divisor_degree_1 Ω F X.x (frame_coordinate_ne_constant X)).1
  exact (Module.finrank_pos).ne'

theorem constant_pair_vanishes (hC : Bou_101) {t : Ω} (ht : t ≠ 0) : exists_linear_derivation_matrix Ω ![(1 : F), algebraMap Ω F t] = 0 := by
  have hei_109 : ∀ P : Place_1 Ω F, low ![(1 : F), algebraMap Ω F t] P = 0 := by
    intro P
    unfold low
    have e : {n | ∃ i, ![(1 : F), algebraMap Ω F t] i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (![(1 : F), algebraMap Ω F t] i) = n} =
        {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, -, rfl⟩
        fin_cases i
        · simpa using P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6
        · simpa using hC.field_algebra_condition Ω F P t ht
      · rintro rfl
        exact ⟨0, by simp, by simpa using P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6⟩
    rw [e, csInf_singleton]
  unfold exists_linear_derivation_matrix CartierDivisor.witt_vector_of_family
  simp only [hei_109, neg_zero]
  ext P
  split_ifs <;> rfl

theorem mul_104 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : eta_100 (x ⊔ y) = min (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, min_eq_right (fin_104 hx h)]
  · rw [sup_eq_left.mpr h, min_eq_left (fin_104 hy h)]

theorem eventually_bounded_ratio_multiplier_2 {t : Ω} (exi_136 : ValuationActionHypotheses L t) {ι : Type} [Fintype ι] (a : ι → Ω) :
    Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (Finset.univ.sup fun i => b.1 (a i))) := by
  have key : ∀ A : Finset Ω, 0 ∉ A → Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (A.sup b.1)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sup_empty, bot_eq_zero', ratio_multiplier_zero]
      exact nonsingular_zero_1
    | insert x A hx ih =>
      intro h0
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self x A)
      have h_ne_zero_861 : 0 ∉ A := fun e => h0 (Finset.mem_insert_of_mem e)
      have hpx := (exi_136.product x hx0).1
      rcases A.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simpa using hpx
      have e : (fun b : AbsoluteValueExtensionPoint L t => eta_100 ((insert x A).sup b.1)) =
          fun b => min (eta_100 (b.1 x)) (eta_100 (A.sup b.1)) := by
        funext b
        rw [Finset.sup_insert]
        have h1 : 0 < b.1 x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0)
        have hy0 : y ≠ 0 := fun e => h_ne_zero_861 (e ▸ hy)
        have h2 : 0 < A.sup b.1 :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy0)) (Finset.le_sup hy)
        exact mul_104 h1 h2
      rw [e]
      exact exi_136.map₂ (fun u v => min u v) _ _ (by simp) hpx (ih h_ne_zero_861)
  have e : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (Finset.univ.sup fun i => b.1 (a i))) =
      fun b => eta_100 (((Finset.univ.image a).filter (· ≠ 0)).sup b.1) := by
    funext b
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact Finset.le_sup (f := b.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩)
    · apply Finset.sup_le
      intro y hy
      obtain ⟨hy1, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
      exact Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i)
  rw [e]
  exact key _ (by simp)

omit [IsCurveFunctionField Ω F] in
theorem frame_valuation_smul_le (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (c : Ω) {q : F} {a : ℝ≥0}
    (hq : frame_valuation X n b q ≤ a) : frame_valuation X n b (c • q) ≤ b c * a := by
  unfold frame_valuation at hq ⊢
  have key : ∀ w z, IntegralValuationPresentation b w z → w ((c • q) / X.D z ^ n) = b c * w (q / X.D z ^ n) := by
    intro w z hw
    rw [smul_div_assoc, hw.valuation_smul_1]
  by_cases noe_100 : BddAbove {s | ∃ w z, IntegralValuationPresentation b w z ∧ s = w (q / X.D z ^ n)}
  · apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    rw [key w z hw]
    exact mul_le_mul_of_nonneg_left ((le_csSup noe_100 ⟨w, z, hw, rfl⟩).trans hq) zero_le
  · by_cases hc : b c = 0
    · apply csSup_le'
      rintro s ⟨w, z, hw, rfl⟩
      simp [key w z hw, hc]
    · have hnb : ¬BddAbove {s | ∃ w z, IntegralValuationPresentation b w z ∧ s = w ((c • q) / X.D z ^ n)} := by
        rintro ⟨M, hM⟩
        apply noe_100
        refine ⟨M / b c, ?_⟩
        rintro s ⟨w, z, hw, rfl⟩
        rw [le_div_iff₀ (pos_iff_ne_zero.mpr hc), mul_comm, ← key w z hw]
        exact hM ⟨w, z, hw, rfl⟩
      rw [csSup_of_not_bddAbove hnb, csSup_empty]
      exact bot_le

theorem quotient_cube_local_bound (hC : Bou_101) (X : Frame Ω F) (P : Place_1 Ω F) {q : F} (hq : q ∈ X.R 3 0) :
    P.finrank_le_sum_local_contributions 0 (q / X.D P.exists_bounded_homogeneous_reduction ^ 3) := by
  have hz := P.rec_101 hC.algebraic_extension_condition_3
  have hw := X.deriv_ne_zero_of_order_one_1 hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 P hz
  have hK := hC.field_extension_condition_11 Ω F X P P.exists_bounded_homogeneous_reduction hz
  by_cases tan_101 : q = 0
  · left
    simp [tan_101]
  right
  rw [P.ord_div hC.intermediate_field_polynomial_condition_holds_6 tan_101 (pow_ne_zero 3 hw), P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 hw]
  have h := (hC.algebraic_extension_condition_1 Ω F (3 • X.K + 0) q).mp hq P
  rw [P.filtration_iff_le_valuation tan_101] at h
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hK] at h
  push_cast
  linarith

theorem constant_coefficient_eq_value (hC : Bou_101) (P : Place_1 Ω F) (z : F) {f : F} (hf : P.finrank_le_sum_local_contributions 0 f) :
    P.exists_nonzero_coeff_expansion z 0 f = P.val f := by
  unfold Place_1.exists_nonzero_coeff_expansion
  rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
  · simp [Place_1.valuation_eq_exp_neg_order, Place_1.exists_extension_of_bounded_punctured]
  have ho : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le f := (P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).mp hf
  rcases ho.lt_or_eq with h | h
  · simp only [h, ↓reduceIte]
    exact (P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
      (Or.inr (by rw [map_zero, sub_zero]; omega))).symm
  · simp only [show ¬(0 < P.valuation_pow_degree_le_of_total_degree_le f) by omega, ↓reduceIte, show (0 - P.valuation_pow_degree_le_of_total_degree_le f).toNat = 0 by omega]
    simp [Place_1.exists_extension_of_bounded_punctured, ← h]

theorem place_val_linear_combination (hC : Bou_101) (P : Place_1 Ω F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.finrank_le_sum_local_contributions 0 (f i)) : P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
      (h a (Finset.mem_insert_self a s))
      (P.local_bound_sum hC.to_add_valuation_1 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem specialization_bound_of_alg_size (hC : Bou_101) (P : Place_1 Ω F) {f : F} (hf : f ≠ 0) (h0 : P.valuation_pow_degree_le_of_total_degree_le f = 0) :
    P.val f ≠ 0 := by
  intro wed_100
  have h := P.sub_residue_mem_next hC.field_extension_condition_31 (Or.inr h0.ge)
  rw [wed_100, map_zero, sub_zero] at h
  rcases h with h | h
  · exact hf h
  · omega

theorem reduction_zero_iff_order (hC : Bou_101) (P : Place_1 Ω F) {f : F} (h : 0 < P.valuation_pow_degree_le_of_total_degree_le f) : P.val f = 0 :=
  P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr (by rw [map_zero, sub_zero]; omega))

theorem affine_height_lower_bound (k : NormalLevelSubgroup) (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) {t : Ω} (ht : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) {ρ r : ℕ}
    (E : Ext Ω F ρ r) (hc : frame_valuation_condition_1 L t E.X E.l E.k) (P : Place_1 Ω F) :
    (E.k : ℝ) ≤ affineHeight_1 L (fun q : E.l => q.1) t P := by
  have hC := k.has_100
  have exi_136 := k.valuation_matrix_of_block_normal_form ht
  have hz := P.rec_101 hC.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  have hw := E.X.deriv_ne_zero_of_order_one_1 hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 P hz
  set w := E.X.D P.exists_bounded_homogeneous_reduction with h_arg_482
  obtain ⟨b₀⟩ := k.exists_weighted_extension ht
  have hR : ∀ q ∈ E.l, q ∈ E.X.R 3 0 := fun q hq => ((hc b₀).1 q hq).1
  have has_independent_restrictions : ∀ q ∈ E.X.R 3 0, P.finrank_le_sum_local_contributions 0 (q / w ^ 3) := fun q hq => quotient_cube_local_bound hC E.X P hq
  have h_loc_11950 : ∀ q : F, q ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (q / w ^ 3) = P.valuation_pow_degree_le_of_total_degree_le q - 3 * P.valuation_pow_degree_le_of_total_degree_le w := by
    intro q hq
    rw [P.ord_div hC.intermediate_field_polynomial_condition_holds_6 hq (pow_ne_zero 3 hw), P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 hw]
    push_cast
    ring
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  obtain ⟨h, hh⟩ := k.height L Ω F t ht hg C P
  have log_height_linear_family : 0 ≤ h := (k.sign L Ω F t ht hg C).2 P h hh
  obtain ⟨μ, hμ, hμs, rfl⟩ := hh
  rw [hCX] at hμ
  have hμ0 : ∀ b, μ b ≠ 0 := by
    intro b h0
    obtain ⟨s₀, -, -, hu⟩ := (hμ b).unit
    rw [h0] at hu
    simp at hu
  have hpos : ∀ b : AbsoluteValueExtensionPoint L t, 0 < max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 := fun b =>
    mul_pos (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
      (pow_pos (inv_pos.mpr (pos_iff_ne_zero.mpr (hμ0 b))) _)
  have S1 : ∀ b : AbsoluteValueExtensionPoint L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      Finset.univ.sup fun q : E.l => b.1 (P.val (q.1 / w ^ 3)) := by
    intro b
    obtain ⟨s₀, hs₀, hn, hu⟩ := (hμ b).unit
    have hcf : uniform_ideal_estimate.eval_two_relation_of_algebraic_coefficients E.X 3 P.exists_bounded_homogeneous_reduction P 0 s₀ = P.val (s₀ / w ^ 3) := by
      unfold uniform_ideal_estimate.eval_two_relation_of_algebraic_coefficients
      rw [zpow_ofNat]
      exact constant_coefficient_eq_value hC P _ (has_independent_restrictions s₀ hs₀)
    have com_102 : b.1 (P.val (s₀ / w ^ 3)) = (μ b)⁻¹ ^ 3 := by
      rw [← hcf, inv_pow]
      exact eq_inv_of_mul_eq_one_left hu
    set c : Ω := if 1 < b.1 t then t ^ E.k else 1 with h_arg_3144
    have hbc : b.1 c = max 1 (b.1 t) ^ E.k := by
      rw [h_arg_3144]
      split_ifs with h1
      · rw [map_pow, max_eq_right h1.le]
      · rw [map_one, max_eq_left (not_lt.mp h1), one_pow]
    have hcs : c • s₀ ∈ E.X.R 3 0 := Submodule.smul_mem _ c hs₀
    have uniform_point_valuation_bound : frame_valuation E.X 3 b.1 (c • s₀) ≤ max 1 (b.1 t) ^ E.k := by
      have h' := frame_valuation_smul_le E.X 3 b.1 c hn
      rwa [mul_one, hbc] at h'
    obtain ⟨cartier_operator_of_perfect_field, h_loc_4405, hsum⟩ := (hc b).2 (c • s₀) hcs uniform_point_valuation_bound
    have e1 : P.val ((c • s₀) / w ^ 3) = c * P.val (s₀ / w ^ 3) := by
      rw [smul_div_assoc, Algebra.smul_def, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
        (P.constant_regular_at_place hC.field_algebra_condition c) (has_independent_restrictions s₀ hs₀), P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
    have e2 : P.val ((c • s₀) / w ^ 3) = ∑ q ∈ E.l, cartier_operator_of_perfect_field q * P.val (q / w ^ 3) := by
      have h_loc_5629 : ∀ q ∈ E.l, P.finrank_le_sum_local_contributions 0 (cartier_operator_of_perfect_field q • q / w ^ 3) := by
        intro q hq
        rw [smul_div_assoc, Algebra.smul_def]
        simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place hC.field_algebra_condition (cartier_operator_of_perfect_field q)) (has_independent_restrictions q (hR q hq))
      rw [hsum, Finset.sum_div, place_val_linear_combination hC P _ _ h_loc_5629]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [smul_div_assoc, Algebra.smul_def, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
        (P.constant_regular_at_place hC.field_algebra_condition _) (has_independent_restrictions q (hR q hq)), P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
    calc max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 = b.1 (P.val ((c • s₀) / w ^ 3)) := by
          rw [e1, map_mul, hbc, com_102]
      _ ≤ _ := by
          rw [e2]
          apply Valuation.map_sum_le
          intro q hq
          rw [map_mul]
          calc b.1 (cartier_operator_of_perfect_field q) * b.1 (P.val (q / w ^ 3)) ≤ 1 * b.1 (P.val (q / w ^ 3)) :=
                mul_le_mul_of_nonneg_right (h_loc_4405 q) zero_le
            _ = b.1 (P.val (q / w ^ 3)) := one_mul _
            _ ≤ _ := Finset.le_sup (f := fun q : E.l => b.1 (P.val (q.1 / w ^ 3)))
                (Finset.mem_univ ⟨q, hq⟩)
  have hei_109 : low (fun q : E.l => q.1) P = 3 * P.valuation_pow_degree_le_of_total_degree_le w := by
    obtain ⟨q, -, hq⟩ := Finset.lt_sup_iff.mp (lt_of_lt_of_le (hpos b₀) (S1 b₀))
    have wed_100 : P.val (q.1 / w ^ 3) ≠ 0 := fun e => by simp [e] at hq
    have h_loc_3417 : P.val (0 : F) = 0 := by simpa using P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 0
    have tan_101 : q.1 ≠ 0 := fun e => wed_100 (by rw [e, zero_div, h_loc_3417])
    have tangent_size_one_of_height_axioms : P.valuation_pow_degree_le_of_total_degree_le q.1 = 3 * P.valuation_pow_degree_le_of_total_degree_le w := by
      have h0 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (q.1 / w ^ 3) :=
        (P.filtration_iff_le_valuation (div_ne_zero tan_101 (pow_ne_zero 3 hw))).mp (has_independent_restrictions q.1 (hR q.1 q.2))
      have h1 : ¬0 < P.valuation_pow_degree_le_of_total_degree_le (q.1 / w ^ 3) := fun h1 => wed_100 (reduction_zero_iff_order hC P h1)
      have := h_loc_11950 q.1 tan_101
      omega
    unfold low
    refine IsLeast.csInf_eq ⟨⟨q, tan_101, tangent_size_one_of_height_axioms⟩, ?_⟩
    rintro n ⟨i, hi, rfl⟩
    dsimp only at hi ⊢
    have h0 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (i.1 / w ^ 3) :=
      (P.filtration_iff_le_valuation (div_ne_zero hi (pow_ne_zero 3 hw))).mp (has_independent_restrictions i.1 (hR i.1 i.2))
    have := h_loc_11950 i.1 hi
    omega
  set v := P.exists_bounded_homogeneous_reduction ^ low (fun q : E.l => q.1) P / w ^ 3 with h_arg_13349
  have height_cons_one_le_sum : v ≠ 0 := div_ne_zero (zpow_ne_zero _ h_loc_8439) (pow_ne_zero 3 hw)
  have h_loc_22222 : P.valuation_pow_degree_le_of_total_degree_le v = 0 := by
    rw [h_arg_13349, P.ord_div hC.intermediate_field_polynomial_condition_holds_6 (zpow_ne_zero _ h_loc_8439) (pow_ne_zero 3 hw), P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 h_loc_8439,
      P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 hw, hz, hei_109]
    push_cast
    ring
  have h_loc_20525 : P.val v ≠ 0 := specialization_bound_of_alg_size hC P height_cons_one_le_sum h_loc_22222
  have paired_coordinate_locus_1 : ∀ b : AbsoluteValueExtensionPoint L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      exists_column_choice_for_det_product (fun q : E.l => q.1) P b.1 * b.1 (P.val v) := by
    intro b
    refine (S1 b).trans (Finset.sup_le fun q _ => ?_)
    have rat_norm_inv_two_le_one : P.finrank_le_sum_local_contributions 0 (q.1 / P.exists_bounded_homogeneous_reduction ^ low (fun q : E.l => q.1) P) := by
      by_cases tan_101 : q.1 = 0
      · left
        simp [tan_101]
      right
      have h0 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (q.1 / w ^ 3) :=
        (P.filtration_iff_le_valuation (div_ne_zero tan_101 (pow_ne_zero 3 hw))).mp (has_independent_restrictions q.1 (hR q.1 q.2))
      rw [P.ord_div hC.intermediate_field_polynomial_condition_holds_6 tan_101 (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz, hei_109]
      have := h_loc_11950 q.1 tan_101
      omega
    have e : q.1 / w ^ 3 = q.1 / P.exists_bounded_homogeneous_reduction ^ low (fun q : E.l => q.1) P * v := by
      rw [h_arg_13349]
      field_simp
    rw [e, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 rat_norm_inv_two_le_one (Or.inr h_loc_22222.ge), map_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := fun i : E.l => b.1 (P.val (i.1 / P.exists_bounded_homogeneous_reduction ^ low (fun q : E.l => q.1) P)))
        (Finset.mem_univ q)) zero_le
  have TypeARootRelations : ∀ b : AbsoluteValueExtensionPoint L t, eta_100 (exists_column_choice_for_det_product (fun q : E.l => q.1) P b.1) + eta_100 (b.1 (P.val v)) ≤
      E.k * eta_100 (max 1 (b.1 t)) - 3 * eta_100 (μ b) := by
    intro b
    have h1 := fin_104 (hpos b) (paired_coordinate_locus_1 b)
    have eva_108 : exists_column_choice_for_det_product (fun q : E.l => q.1) P b.1 * b.1 (P.val v) ≠ 0 := (lt_of_lt_of_le (hpos b) (paired_coordinate_locus_1 b)).ne'
    rw [val_131 (left_ne_zero_of_mul eva_108) (right_ne_zero_of_mul eva_108),
      val_131 (pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
        (pow_ne_zero _ (inv_ne_zero (hμ0 b))), matrix_bounds_of_pow, matrix_bounds_of_pow, val_102] at h1
    push_cast at h1
    linarith
  have hA : Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product (fun q : E.l => q.1) P b.1)) := eventually_bounded_ratio_multiplier_2 exi_136 _
  obtain ⟨hB, weight_le⟩ := exi_136.product _ h_loc_20525
  obtain ⟨hT, hTm, -⟩ := transcendence_basis_specialization_step.discriminant_error_condition L Ω t ht
  have hT' : Isn_100 ((E.k : ℝ) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t))) :=
    exi_136.map₂ (fun x _ => (E.k : ℝ) * x) _ _ (by simp) hT hT
  have hμ' : Isn_100 ((3 : ℝ) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (μ b)) :=
    exi_136.map₂ (fun x _ => (3 : ℝ) * x) _ _ (by simp) hμs hμs
  have hφ := exi_136.map₂ (· + ·) _ _ (by simp) hA hB
  have hψ := exi_136.map₂ (· - ·) _ _ (by simp) hT' hμ'
  have hmono := exi_136.valuation_extension_condition_77.mono exi_136.both hφ hψ fun b => by
    simpa [Pi.smul_apply, smul_eq_mul] using TypeARootRelations b
  have e1 := exi_136.valuation_extension_condition_77.add _ _ hA hB
  have e2 := exi_136.valuation_extension_condition_77.fg_adjoin_and_is_transcendence_basis exi_136.both hT' hμ'
  have spe_100 := exi_136.valuation_extension_condition_77.smul (E.k : ℝ) _ hT
  have finite_prime_condition_of_max_valuation_diff := exi_136.valuation_extension_condition_77.smul (3 : ℝ) _ hμs
  simp only [Pi.add_def, Pi.sub_def] at e1 e2
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, hTm, weight_le] at hmono
  unfold affineHeight_1
  nlinarith

end bilinear_form_fiber_pairing_identities

open bilinear_form_fiber_pairing_identities in
theorem relative_valuation_condition_holds : valuation_tower_condition_3 := by
  intro k transcendence_basis_specialization_step hH
  unfold bilinear_form_fiber_pairing_identities metric_interpolation_principle frame_base_change_condition
  intro L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE K _ _ _ _ hx B hB
  obtain ⟨⟨hlo_200, hl⟩, -⟩ := hH L Ω F t ht hg ρ r E η ξ hE
  have exc_101 : t ≠ 0 := fun h => ht.trans.ne_zero (h ▸ rfl)
  have nonvanishing_on_closed_ball_of_frequently : exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ ![(1 : F), algebraMap Ω F t]) = exi_113 K t := by
    unfold exi_113
    congr 1
    ext i
    fin_cases i <;> simp [IsScalarTower.algebraMap_apply Ω F K]
  have hlo_133 := (hB.has_100 F E.X.x rfl (Fin 2) ![(1 : F), algebraMap Ω F t]
    (fun h => one_ne_zero (congrFun h 0))).fibre
  rw [nonvanishing_on_closed_ball_of_frequently, constant_pair_vanishes k.has_100 exc_101, CartierDivisor.finrank_adjoin_le_card_of_galois_labels] at hlo_133
  have hff : B (exi_113 K t) (exi_113 K t) = 0 := by
    have h0 : (finrank Ω⟮E.X.x⟯ F : ℝ) ≠ 0 := by exact_mod_cast finrank_frame_ne_zero k.has_100 E.X
    simpa [h0] using hlo_133
  have hon := hB.has_100 F E.X.x rfl E.l (fun q : E.l => q.1) hlo_200
  have coefficient_linear_map_3 : ∀ D, B (extension_set_of_finset t K E) D = (1 / 3 : ℝ) * (B (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun q : E.l => q.1)) D -
      (E.k : ℝ) * B (exi_113 K t) D) := by
    intro D
    simp only [extension_set_of_finset, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def]
    push_cast
    ring
  refine ⟨fun D hD => ?_, hff, ?_⟩
  · have h := hon.affine_height_lower_bound_transfer (E.k : ℝ) (affine_height_lower_bound k transcendence_basis_specialization_step ht hg E hE.can) D hD
    rw [coefficient_linear_map_3]
    linarith
  · rw [hB.symm, coefficient_linear_map_3, hB.symm (exi_113 K t) (exi_113 K t), hff, hB.symm]
    have h := hon.fibre
    rw [hl, CartierDivisor.integral_relation_over_fraction_field, k.has_100.algebraic_extension_condition_2 Ω F E.X] at h
    push_cast at h
    linear_combination (1 / 3 : ℝ) * h

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
