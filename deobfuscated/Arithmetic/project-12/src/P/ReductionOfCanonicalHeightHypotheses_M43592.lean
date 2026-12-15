import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace local_valuation_condition_holds_5

theorem four_term_expression_smul {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    four_term_expression (c • u) = c ^ 8 * four_term_expression u := by
  simp only [four_term_expression, theta_quartic_addition_formula, Pi.smul_apply, smul_eq_mul]
  ring

theorem pair_perm_zero (j : Fin 3) : conjugate_dual_list_criterion j 0 = 0 := by
  fin_cases j <;> decide

theorem finite_normalized_quadruples_of_height_le (F : Type) [Field F] [NumberField F] (B : ℝ) :
    {a : Fin 4 → F | a 0 = 1 ∧ logHeight a ≤ B}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 4 => {x : F | logHeight₁ x ≤ B})
    (fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)).subset ?_
  rintro a ⟨h0, hB⟩
  refine Set.mem_univ_pi.2 fun i => ?_
  show logHeight₁ (a i) ≤ B
  have e : (![a i, 1] : Fin 2 → F) = a ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [h0]
  rw [logHeight₁_eq_logHeight, e]
  exact (logHeight_comp_le _ a).trans hB

theorem finite_four_term_solutions (F : Type) [Field F] [CharZero F] (hD : polynomial_relation_condition_1) (hC : (cubic_coeff_nonneg F).Finite)
    (j : Fin 3) :
    {a : Fin 4 → F | a 0 = 1 ∧ system_label_condition a ∧ four_term_expression (a ∘ conjugate_dual_list_criterion j) = 0}.Finite := by
  let φ : (Fin 4 → F) → Fin 4 → F := fun a => (-32 / a (conjugate_dual_list_criterion j 3)) • (a ∘ conjugate_dual_list_criterion j)
  refine Set.Finite.of_finite_image (f := φ) (((hD F).union (hC.image exists_bounded_integral_realization)).subset ?_) ?_
  · rintro _ ⟨a, ⟨h0, hP, hO⟩, rfl⟩
    by_cases hm : φ a ∈ exists_bounded_integral_realization '' cubic_coeff_nonneg F
    · exact Or.inr hm
    · refine Or.inl ⟨?_, ?_, ?_, hm⟩
      · show -32 / a (conjugate_dual_list_criterion j 3) * a (conjugate_dual_list_criterion j 3) = -32
        exact div_mul_cancel₀ _ (hP.2.1 _)
      · show ∑ i, -32 / a (conjugate_dual_list_criterion j 3) * a (conjugate_dual_list_criterion j i) = 0
        rw [← Finset.mul_sum, Equiv.sum_comp (conjugate_dual_list_criterion j) a, hP.1, mul_zero]
      · simp only [φ, four_term_expression_smul, hO, mul_zero]
  · intro a ha b hb hab
    have h0 := congrFun hab 0
    simp only [φ, Pi.smul_apply, Function.comp_apply, pair_perm_zero, ha.1, hb.1, smul_eq_mul,
      mul_one] at h0
    have hc : (-32 / a (conjugate_dual_list_criterion j 3)) ≠ 0 := div_ne_zero (by norm_num) (ha.2.1.2.1 _)
    funext i
    have hi := congrFun hab ((conjugate_dual_list_criterion j).symm i)
    simp only [φ, Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply, smul_eq_mul] at hi
    rw [← h0] at hi
    exact mul_left_cancel₀ hc hi

theorem forward (hA : four_term_equation_condition) (hD : polynomial_relation_condition_1) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (h : {a : Fin 4 → F | a 0 = 1 ∧ system_label_condition a ∧ Full_1 S a}.Infinite) : (cubic_coeff_nonneg F).Infinite := by
  intro hC
  apply h
  refine ((finite_normalized_quadruples_of_height_le F (ack 13 28 * count_1 (· ∈ S) +
      ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|))).union
    (Set.finite_iUnion fun j => finite_four_term_solutions F hD hC j)).subset ?_
  rintro a ⟨h0, hP, hF⟩
  rcases hA F S hS a hP hF with ⟨j, hj⟩ | hb
  · exact Or.inr (Set.mem_iUnion.2 ⟨j, h0, hP, hj⟩)
  · exact Or.inl ⟨h0, hb⟩

theorem finite_square_fiber {F : Type} [Field F] (c : F) : {y : F | y ^ 2 = c}.Finite := by
  classical
  exact ((Polynomial.nthRoots 2 c).toFinset.finite_toSet).subset fun y hy => by
    simpa [Polynomial.mem_nthRoots] using hy

theorem finite_cubic_fibers {F : Type} [Field F] (X : Set F) (hX : X.Finite) :
    {P : F × F | P ∈ cubic_coeff_nonneg F ∧ P.1 ∈ X}.Finite := by
  refine (hX.biUnion fun x _ =>
    (Set.finite_singleton x).prod (finite_square_fiber (x ^ 3 + x + 2))).subset ?_
  rintro ⟨x, y⟩ ⟨hP, hx⟩
  exact Set.mem_biUnion hx (Set.mk_mem_prod rfl hP)

theorem finite_shifted_fourth_fiber {F : Type} [Field F] (d : F) : {x : F | (x + 1) ^ 4 = d}.Finite := by
  classical
  refine (((Polynomial.nthRoots 4 d).toFinset.finite_toSet).image fun z => z - 1).subset ?_
  intro x hx
  refine ⟨x + 1, ?_, by ring⟩
  simpa [Polynomial.mem_nthRoots] using hx

def reduction_of_canonical_height_hypotheses {F : Type} [Field F] (x : F) : F :=
  (x - 1) * (x + 1) * ((x + 1) ^ 4 + 16) * ((x - 1) ^ 8 - 64 * (x + 1) ^ 4)

theorem finite_exceptional_places_div_frame_pow {F : Type} [Field F] [CharZero F] : {x : F | reduction_of_canonical_height_hypotheses x = 0}.Finite := by
  let q : Polynomial F := (Polynomial.X - 1) * (Polynomial.X + 1) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 8 - 64 * (Polynomial.X + 1) ^ 4)
  have exi_115 : ∀ x, q.eval x = reduction_of_canonical_height_hypotheses x := by intro x; simp [q, reduction_of_canonical_height_hypotheses]
  refine (w_arith.LevelSeven_1.Field.number_field_finiteness_condition_holds.finite_roots_of_eval_zero_ne_zero q ?_).subset ?_
  · rw [exi_115]; norm_num [reduction_of_canonical_height_hypotheses]
  · intro x hx
    show q.eval x = 0
    rw [exi_115]
    exact hx

section Val
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valuation_three_le_one (h2 : v.valuation F 2 = 1) : v.valuation F 3 ≤ 1 := by
  have h3 : (3 : F) = 1 + 2 := by norm_num
  rw [h3]
  exact Valuation.map_add_le _ (by rw [map_one]) h2.le

theorem valuation_four_of_valuation_two (h2 : v.valuation F 2 = 1) : v.valuation F 4 = 1 := by
  rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]

theorem exists_fourfold_exponents (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2) (h2 : v.valuation F 2 = 1)
    (hX : x + 1 ≠ 0) (hm : x ^ 2 + 3 - 2 * y ≠ 0) (hp : x ^ 2 + 3 + 2 * y ≠ 0) :
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 - 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 + 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x + 1) = WithZero.exp (2 * n)) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have h3 := valuation_three_le_one v h2
  have h4 := valuation_four_of_valuation_two v h2
  have height_bound_prod : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hx1 : x - 1 ≠ 0 := fun h => mul_ne_zero hp hm (by rw [height_bound_prod, h]; ring)
  have h_loc_5628 : v.valuation F (2 * y) = v.valuation F y := by rw [Valuation.map_mul, h2, one_mul]
  rcases lt_or_ge 1 (v.valuation F x) with hA | hB
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hA
    obtain ⟨admissible_of_bounded_matrix_tests, hkx⟩ := number_field_finiteness_condition_holds.exists_valuation_eq_exp v hx0
    have hk : 0 < admissible_of_bounded_matrix_tests := by rw [hkx, e0, WithZero.exp_lt_exp] at hA; exact hA
    have h_loc_3325 : v.valuation F (x + 1) = WithZero.exp admissible_of_bounded_matrix_tests := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hA), hkx]
    have hx3 : v.valuation F (x ^ 3) = WithZero.exp (3 * admissible_of_bounded_matrix_tests) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hx2 : v.valuation F (x ^ 2) = WithZero.exp (2 * admissible_of_bounded_matrix_tests) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hlt : v.valuation F (x + 2) < v.valuation F (x ^ 3) := by
      rw [hx3]
      refine lt_of_le_of_lt (Valuation.map_add_le _ hkx.le (h2.le.trans ?_)) ?_
      · rw [e0, WithZero.exp_le_exp]; omega
      · rw [WithZero.exp_lt_exp]; omega
    have h_loc_2947 : v.valuation F (y ^ 2) = WithZero.exp (3 * admissible_of_bounded_matrix_tests) := by
      rw [hy, show x ^ 3 + x + 2 = x ^ 3 + (x + 2) by ring,
        Valuation.map_add_eq_of_lt_left _ hlt, hx3]
    have hy0 : y ≠ 0 := by rintro rfl; simp at h_loc_2947; exact WithZero.exp_ne_zero h_loc_2947.symm
    obtain ⟨eventually_residue_span_bound, h_loc_646⟩ := number_field_finiteness_condition_holds.exists_valuation_eq_exp v hy0
    have hyk : 2 * eventually_residue_span_bound = 3 * admissible_of_bounded_matrix_tests := by
      rw [map_pow, h_loc_646, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at h_loc_2947
      push_cast at h_loc_2947
      exact h_loc_2947
    have hsq : v.valuation F (x ^ 2 + 3) = WithZero.exp (2 * admissible_of_bounded_matrix_tests) := by
      rw [Valuation.map_add_eq_of_lt_left _
        (lt_of_le_of_lt h3 (by rw [hx2, e0, WithZero.exp_lt_exp]; omega)), hx2]
    have h_loc_12698 : v.valuation F (2 * y) < v.valuation F (x ^ 2 + 3) := by
      rw [h_loc_5628, h_loc_646, hsq, WithZero.exp_lt_exp]; omega
    have h_lt_1057 : v.valuation F (-(2 * y)) < v.valuation F (x ^ 2 + 3) := by
      rwa [Valuation.map_neg]
    refine ⟨⟨admissible_of_bounded_matrix_tests / 2, ?_⟩, ⟨admissible_of_bounded_matrix_tests / 2, ?_⟩, ⟨admissible_of_bounded_matrix_tests / 2, ?_⟩⟩
    · rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ h_lt_1057, hsq, WithZero.exp_inj]; omega
    · rw [Valuation.map_add_eq_of_lt_left _ h_loc_12698, hsq, WithZero.exp_inj]; omega
    · rw [h_loc_3325, WithZero.exp_inj]; omega
  · have h_le_6400 : v.valuation F (x + 1) ≤ 1 := Valuation.map_add_le _ hB (by rw [map_one])
    have h_loc_15048 : v.valuation F y ≤ 1 := by
      by_contra hc
      push Not at hc
      have hy0 : y ≠ 0 := by rintro rfl; simp at hc
      obtain ⟨eventually_residue_span_bound, h_loc_646⟩ := number_field_finiteness_condition_holds.exists_valuation_eq_exp v hy0
      have hk : 0 < eventually_residue_span_bound := by rw [h_loc_646, e0, WithZero.exp_lt_exp] at hc; exact hc
      have hle : v.valuation F (x ^ 3 + x + 2) ≤ 1 :=
        Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 3) hB) h2.le
      rw [← hy, map_pow, h_loc_646, ← WithZero.exp_nsmul, e0, WithZero.exp_le_exp,
        nsmul_eq_mul] at hle
      push_cast at hle
      omega
    rcases lt_or_eq_of_le h_le_6400 with hX1 | hX1
    · obtain ⟨kX, h_loc_312⟩ := number_field_finiteness_condition_holds.exists_valuation_eq_exp v hX
      have hk : kX < 0 := by rw [h_loc_312, e0, WithZero.exp_lt_exp] at hX1; exact hX1
      have hX2 : v.valuation F ((x + 1) ^ 2) < 1 := by
        rw [map_pow, h_loc_312, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
        push_cast
        omega
      have h_subset_83 : ∀ c : F, v.valuation F c ≤ 1 → v.valuation F (c * (x + 1)) < 1 := by
        intro c hc
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hX1
      have hq : v.valuation F ((x + 1) ^ 2 + (-3) * (x + 1) + 4) = 1 := by
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ hX2 (h_subset_83 _ (by rw [Valuation.map_neg]; exact h3))), h4]
      have hfac : y ^ 2 = (x + 1) * ((x + 1) ^ 2 + (-3) * (x + 1) + 4) := by
        linear_combination hy
      have hy2 : v.valuation F (y ^ 2) = WithZero.exp kX := by
        rw [hfac, Valuation.map_mul, hq, mul_one, h_loc_312]
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact WithZero.exp_ne_zero hy2.symm
      obtain ⟨eventually_residue_span_bound, h_loc_646⟩ := number_field_finiteness_condition_holds.exists_valuation_eq_exp v hy0
      have hyk : 2 * eventually_residue_span_bound = kX := by
        rw [map_pow, h_loc_646, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hy2
        push_cast at hy2
        exact hy2
      have hylt : v.valuation F (2 * y) < 1 := by
        rw [h_loc_5628, h_loc_646, e0, WithZero.exp_lt_exp]; omega
      have hg : ∀ s : F, v.valuation F s < 1 →
          v.valuation F ((x + 1) ^ 2 + (-2) * (x + 1) + s + 4) = 1 := by
        intro s hs
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hX2
            (h_subset_83 _ (by rw [Valuation.map_neg]; exact h2.le))) hs), h4]
      refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨eventually_residue_span_bound, ?_⟩⟩
      · rw [show x ^ 2 + 3 - 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + -(2 * y) + 4 by ring,
          hg _ (by rwa [Valuation.map_neg])]
        simp
      · rw [show x ^ 2 + 3 + 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + 2 * y + 4 by ring, hg _ hylt]
        simp
      · rw [h_loc_312, WithZero.exp_inj]; omega
    · have h_le_472 : ∀ s : F, v.valuation F s ≤ 1 → v.valuation F (x ^ 2 + 3 + s) ≤ 1 :=
        fun s hs => Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 2) h3) hs
      have h_le_4818 : v.valuation F (x ^ 2 + 3 - 2 * y) ≤ 1 := by
        rw [sub_eq_add_neg]; exact h_le_472 _ (by rw [Valuation.map_neg, h_loc_5628]; exact h_loc_15048)
      have h_loc_22142 : v.valuation F (x ^ 2 + 3 + 2 * y) ≤ 1 := h_le_472 _ (by rw [h_loc_5628]; exact h_loc_15048)
      obtain ⟨shifted_commutator_sandwich_eq_zero, val_151⟩ := number_field_finiteness_condition_holds.exists_valuation_eq_exp v hx1
      have ten_101 : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) =
          WithZero.exp (4 * shifted_commutator_sandwich_eq_zero) := by
        rw [← Valuation.map_mul, height_bound_prod, map_pow, val_151, ← WithZero.exp_nsmul, nsmul_eq_mul]
        norm_num
      have bounded_field_representation_one : v.valuation F (x ^ 2 + 3 + 2 * y) = 1 ∨
          v.valuation F (x ^ 2 + 3 - 2 * y) = 1 := by
        by_contra hc
        push Not at hc
        have h_lt_1311 := lt_of_le_of_ne h_loc_22142 hc.1
        have h_lt_1267 := lt_of_le_of_ne h_le_4818 hc.2
        have hsum : v.valuation F (x ^ 2 + 3) < 1 := by
          have := Valuation.map_add_lt _ h_lt_1311 h_lt_1267
          rwa [show x ^ 2 + 3 + 2 * y + (x ^ 2 + 3 - 2 * y) = 2 * (x ^ 2 + 3) by ring,
            Valuation.map_mul, h2, one_mul] at this
        have h_loc_5511 : shifted_commutator_sandwich_eq_zero < 0 := by
          have : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left' h_loc_22142) h_lt_1267
          rw [ten_101, e0, WithZero.exp_lt_exp] at this
          omega
        have h_le_7972 : v.valuation F ((x - 1) ^ 2) < 1 := by
          rw [map_pow, val_151, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
          push_cast
          omega
        have coefficient_linear_map_3 : v.valuation F (2 * (x - 1)) < 1 := by
          rw [Valuation.map_mul, h2, one_mul, val_151, e0, WithZero.exp_lt_exp]; exact h_loc_5511
        have h1 : v.valuation F ((x - 1) ^ 2 + 2 * (x - 1) + 4) = 1 := by
          rw [Valuation.map_add_eq_of_lt_right _ (by
            rw [h4]; exact Valuation.map_add_lt _ h_le_7972 coefficient_linear_map_3), h4]
        rw [show (x - 1) ^ 2 + 2 * (x - 1) + 4 = x ^ 2 + 3 by ring] at h1
        rw [h1] at hsum
        exact lt_irrefl _ hsum
      rcases bounded_field_representation_one with h1 | h1
      · refine ⟨⟨shifted_commutator_sandwich_eq_zero, ?_⟩, ⟨0, by rw [h1]; simp⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, one_mul] at ten_101
        exact ten_101
      · refine ⟨⟨0, by rw [h1]; simp⟩, ⟨shifted_commutator_sandwich_eq_zero, ?_⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, mul_one] at ten_101
        exact ten_101

end Val

theorem system_label_smul {F : Type} [Field F] {c : F} (hc : c ≠ 0) {s : Fin 4 → F} (hs : system_label_condition s) :
    system_label_condition (c • s) := by
  refine ⟨?_, fun i => mul_ne_zero hc (hs.2.1 i), fun i j hij => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs.1, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_ne_zero hc (hs.2.2 i j hij)

theorem full_smul_of_valuation_multiple {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (u : Fin 4 → F)
    (h_loc_9582 : ∀ v ∉ S, ∀ i, ∃ n : ℤ, v.valuation F (u i) = WithZero.exp (8 * n))
    {c : F} (hc : c ≠ 0) : Full_1 S (c • u) := by
  intro v wed_100 k hk i
  obtain ⟨integral_matrix_hypotheses_of_growth, hni⟩ := h_loc_9582 v wed_100 i
  obtain ⟨local_test_mul_left, hnk⟩ := h_loc_9582 v wed_100 k
  obtain ⟨dot_product_ad_eq, h_cont_126⟩ := number_field_finiteness_condition_holds.exists_valuation_eq_exp v hc
  have hik := hk i
  simp only [Pi.smul_apply, smul_eq_mul, Valuation.map_mul] at hik
  rw [hni, hnk, h_cont_126, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp] at hik
  have hr : (c • u) i / (c • u) k = u i / u k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  rw [hr, map_div₀, hni, hnk, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le (show integral_matrix_hypotheses_of_growth ≤ local_test_mul_left by omega) with h | h
  · left
    rw [h, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem lie_word_functional_of_index_bounds {F : Type} [Field F] [NumberField F] (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2)
    (hb : reduction_of_canonical_height_hypotheses x ≠ 0) : system_label_condition (exists_bounded_integral_realization (x, y)) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = 1 →
        ∀ i, ∃ n : ℤ, v.valuation F (exists_bounded_integral_realization (x, y) i) = WithZero.exp (8 * n) := by
  simp only [reduction_of_canonical_height_hypotheses, mul_ne_zero_iff] at hb
  obtain ⟨⟨⟨hx1, hX⟩, h3⟩, h4⟩ := hb
  have e0 : exists_bounded_integral_realization (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have e1 : exists_bounded_integral_realization (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have e2 : exists_bounded_integral_realization (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have spe_100 : exists_bounded_integral_realization (x, y) 3 = -32 := rfl
  have height_bound_prod : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hm : x ^ 2 + 3 - 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← height_bound_prod, h, mul_zero])
  have hp : x ^ 2 + 3 + 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← height_bound_prod, h, zero_mul])
  refine ⟨⟨?_, fun i => ?_, fun i j hij => ?_⟩, fun v h2 i => ?_⟩
  · rw [Fin.sum_univ_four, e0, e1, e2, spe_100]
    linear_combination 8 * hy
  · fin_cases i
    · exact pow_ne_zero 2 hm
    · exact pow_ne_zero 2 hp
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hX)
    · show (-32 : F) ≠ 0
      norm_num
  · have hei_103 : exists_bounded_integral_realization (x, y) 0 + exists_bounded_integral_realization (x, y) 1 ≠ 0 := by
      rw [e0, e1]; intro h; apply h3; linear_combination (1 / 2) * h - 4 * hy
    have h23 : exists_bounded_integral_realization (x, y) 2 + exists_bounded_integral_realization (x, y) 3 ≠ 0 := by
      rw [e2, spe_100]; intro h; apply h3; linear_combination (-1 / 2) * h
    have h_ne_143 : exists_bounded_integral_realization (x, y) 0 + exists_bounded_integral_realization (x, y) 2 ≠ 0 := by
      rw [e0, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 - 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 - 2 * y) ^ 2) * h
    have h13 : exists_bounded_integral_realization (x, y) 1 + exists_bounded_integral_realization (x, y) 3 ≠ 0 := by
      rw [e1, spe_100]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 - 2 * y) ^ 2 - 32) * h
    have h_loc_5483 : exists_bounded_integral_realization (x, y) 0 + exists_bounded_integral_realization (x, y) 3 ≠ 0 := by
      rw [e0, spe_100]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 + 2 * y) ^ 2 - 32) * h
    have h12 : exists_bounded_integral_realization (x, y) 1 + exists_bounded_integral_realization (x, y) 2 ≠ 0 := by
      rw [e1, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 + 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 + 2 * y) ^ 2) * h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact hei_103 | exact h23 | exact h_ne_143 | exact h13 | exact h_loc_5483 | exact h12
      | exact (add_comm _ _).trans_ne hei_103 | exact (add_comm _ _).trans_ne h23
      | exact (add_comm _ _).trans_ne h_ne_143 | exact (add_comm _ _).trans_ne h13
      | exact (add_comm _ _).trans_ne h_loc_5483 | exact (add_comm _ _).trans_ne h12
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := exists_fourfold_exponents v x y hy h2 hX hm hp
    fin_cases i
    · refine ⟨a, ?_⟩
      show v.valuation F ((x ^ 2 + 3 - 2 * y) ^ 2) = _
      rw [map_pow, ha, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨b, ?_⟩
      show v.valuation F ((x ^ 2 + 3 + 2 * y) ^ 2) = _
      rw [map_pow, hb, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨c, ?_⟩
      show v.valuation F (-2 * (x + 1) ^ 4) = _
      rw [Valuation.map_mul, Valuation.map_neg, h2, one_mul, map_pow, hc, ← WithZero.exp_nsmul,
        WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      show v.valuation F (-32) = _
      rw [Valuation.map_neg, show (32 : F) = 2 ^ 5 by norm_num, map_pow, h2, one_pow]
      simp

theorem backward (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS2 : ∀ v ∉ S, v.valuation F 2 = 1) (h : (cubic_coeff_nonneg F).Infinite) :
    {a : Fin 4 → F | a 0 = 1 ∧ system_label_condition a ∧ Full_1 S a}.Infinite := by
  let G : Set (F × F) := {P | P ∈ cubic_coeff_nonneg F ∧ reduction_of_canonical_height_hypotheses P.1 ≠ 0}
  have hG : G.Infinite := by
    intro hGf
    apply h
    refine (hGf.union (finite_cubic_fibers _ finite_exceptional_places_div_frame_pow)).subset ?_
    intro P hP
    by_cases hb : reduction_of_canonical_height_hypotheses P.1 = 0
    · exact Or.inr ⟨hP, hb⟩
    · exact Or.inl ⟨hP, hb⟩
  let f : F × F → Fin 4 → F := fun P => (exists_bounded_integral_realization P 0)⁻¹ • exists_bounded_integral_realization P
  have hmem : ∀ P ∈ G, f P ∈ {a : Fin 4 → F | a 0 = 1 ∧ system_label_condition a ∧ Full_1 S a} := by
    rintro ⟨x, y⟩ ⟨hP, hb⟩
    obtain ⟨hpr, h_loc_9582⟩ := lie_word_functional_of_index_bounds x y hP hb
    have hc : (exists_bounded_integral_realization (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    refine ⟨?_, system_label_smul hc hpr, full_smul_of_valuation_multiple S _ (fun v wed_100 => h_loc_9582 v (hS2 v wed_100)) hc⟩
    show (exists_bounded_integral_realization (x, y) 0)⁻¹ * exists_bounded_integral_realization (x, y) 0 = 1
    exact inv_mul_cancel₀ (hpr.2.1 0)
  have hlo_133 : ∀ a : Fin 4 → F, {P | P ∈ G ∧ f P = a}.Finite := by
    intro a
    refine (finite_cubic_fibers _ (finite_shifted_fourth_fiber (16 * a 2 / a 3))).subset ?_
    rintro ⟨x, y⟩ ⟨⟨hP, hb⟩, rfl⟩
    refine ⟨hP, ?_⟩
    obtain ⟨hpr, -⟩ := lie_word_functional_of_index_bounds x y hP hb
    have hc : (exists_bounded_integral_realization (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    show (x + 1) ^ 4 = 16 * ((exists_bounded_integral_realization (x, y) 0)⁻¹ * (-2 * (x + 1) ^ 4)) /
      ((exists_bounded_integral_realization (x, y) 0)⁻¹ * -32)
    have h0 := hpr.2.1 0
    field_simp
    ring
  intro hA
  apply hG
  have h_loc_2541 : (f '' G).Finite := hA.subset (by rintro _ ⟨P, hP, rfl⟩; exact hmem P hP)
  refine (h_loc_2541.biUnion fun a _ => hlo_133 a).subset ?_
  intro P hP
  exact Set.mem_biUnion (Set.mem_image_of_mem f hP) ⟨hP, rfl⟩

end local_valuation_condition_holds_5

theorem local_valuation_condition_holds_5 : local_valuation_condition_10 := by
  intro hA hD F _ _ S hS hS2
  exact ⟨local_valuation_condition_holds_5.forward hA hD F S hS, local_valuation_condition_holds_5.backward F S hS2⟩

end w_arith.PlaneOctic_1
