import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

namespace matrix_inverse_valuation_condition

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem exists_exact_ideal_order (hC : Bou_101) (E : CartierDivisor k F) (P : Place_1 k F)
    (h : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels) : ∃ f ∈ galois_double_theta_translate k E, f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le f = -E P := by
  have hn := hC.finsupp_condition k F E P h
  have := hC.field_algebra_condition_18 k F (E - Finsupp.single P 1)
  have hnot : ¬ galois_double_theta_translate k E ≤ galois_double_theta_translate k (E - Finsupp.single P 1) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp hnot
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h0 => hf' (h0 ▸ Submodule.zero_mem _)
  have hI := hC.algebraic_extension_condition_1
  have hE := (hI k F E f).mp hf
  have hle_121 : ¬ ∀ Q : Place_1 k F, Q.finrank_le_sum_local_contributions (-((E - Finsupp.single P 1 : CartierDivisor k F) Q)) f :=
    fun h' => hf' ((hI k F _ f).mpr h')
  push Not at hle_121
  obtain ⟨Q, hQ⟩ := hle_121
  have hQP : Q = P := by
    by_contra eva_108
    apply hQ
    have hs : (E - Finsupp.single P 1 : CartierDivisor k F) Q = E Q := by
      have hPQ : P ≠ Q := fun h => eva_108 h.symm
      simp [hPQ]
    rw [hs]
    exact hE Q
  subst hQP
  refine ⟨f, hf, eq_zero_of_rat_mul_integral, ?_⟩
  have h1 := (Q.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).mp (hE Q)
  have h2 : ¬ (-((E - Finsupp.single Q 1 : CartierDivisor k F) Q) ≤ Q.valuation_pow_degree_le_of_total_degree_le f) := fun h' => hQ (Or.inr h')
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
  omega

theorem value_eq_zero_of_positive_order (hC : Bou_101) (Q : Place_1 k F) {a : F} (h : Q.finrank_le_sum_local_contributions 1 a) : Q.val a = 0 :=
  Q.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (by simpa using h)

theorem specialization_bound_of_alg_size (hC : Bou_101) (Q : Place_1 k F) {a : F} (ha : a ≠ 0) (h : Q.valuation_pow_degree_le_of_total_degree_le a = 0) :
    Q.val a ≠ 0 := by
  intro wed_100
  have h1 := Q.sub_residue_mem_next hC.field_extension_condition_31 ((Q.filtration_iff_le_valuation ha).mpr h.ge)
  rw [wed_100, map_zero, sub_zero, Q.filtration_iff_le_valuation ha] at h1
  omega

omit [IsCurveFunctionField k F] in
theorem weight_single_1 (P : Place_1 k F) (a : ℤ) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P a : CartierDivisor k F) = a := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  simp [Finsupp.sum_single_index]

end matrix_inverse_valuation_condition

open matrix_inverse_valuation_condition in
theorem inverse_valuation_condition_holds : matrix_inverse_valuation_condition := by
  intro T L _ S γ n hd
  have hC := T.exists_map_of_projective_relations.has_100
  obtain ⟨-, h_arg_10342, hgen, -, -, h_loc_2874, -⟩ := T.loc.skel L S
  obtain ⟨i, P⟩ := γ
  set G : CartierDivisor L (S.K i) := n • (S.X i).K + n • S.component_divisor i with hG
  have h_loc_5163 : ∀ Q, G Q = n * (S.X i).K Q + n * S.component_divisor i Q := fun Q => by simp [hG]
  have hc : ∀ Q, S.component_divisor i Q = if (⟨i, Q⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast then 1 else 0 := h_arg_10342 i
  have h_loc_4641 : ∀ (Q : Place_1 L (S.K i)) (f : S.K i), f ≠ 0 →
      Q.valuation_pow_degree_le_of_total_degree_le (f * S.gen ⟨i, Q⟩ ^ n) = Q.valuation_pow_degree_le_of_total_degree_le f + G Q := by
    intro Q f hf
    have hg := hgen ⟨i, Q⟩
    rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ Q f _ hf (zpow_ne_zero n hg.1), Q.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hg.1, hg.2, h_loc_5163]
    ring
  have h_loc_24172 : ∀ (E : CartierDivisor L (S.K i)) (f : S.K i), f ∈ galois_double_theta_translate L E → f ≠ 0 → ∀ Q,
      -E Q ≤ Q.valuation_pow_degree_le_of_total_degree_le f := fun E f hf eq_zero_of_rat_mul_integral Q => (Q.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).mp ((hC.algebraic_extension_condition_1 _ _ E f).mp hf Q)
  have build : ∀ f : S.K i, f ∈ galois_double_theta_translate L (n • (S.X i).K + (n • S.component_divisor i + 0)) →
      (∀ Q : Place_1 L (S.K i), (⟨i, Q⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast → Q.finrank_le_sum_local_contributions 1 (f * S.gen ⟨i, Q⟩ ^ n)) →
      (Pi.single i f : ∀ j, S.K j) ∈ S.FilteredRationalSection n 0 := by
    intro f hf wed_100
    have mem_zero_locus_iff : ∀ β ∈ S.filtration_data_of_injective_cast,
        β.2.val ((Pi.single i f : ∀ j, S.K j) β.1 * S.gen β ^ n) = 0 := by
      rintro ⟨j, Q⟩ hβ
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact value_eq_zero_of_positive_order hC Q (wed_100 Q hβ)
      · simp only [Pi.single_eq_of_ne hj, zero_mul]
        exact value_eq_zero_of_positive_order hC Q (Or.inl rfl)
    rw [h_loc_2874 n 0 _ (fun _ _ => rfl)]
    refine ⟨fun j => ?_, fun β hβ => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact hf
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · rw [mem_zero_locus_iff β hβ, mem_zero_locus_iff (S.adj_100 β) (S.adjoint_mem_iff.mpr hβ), mul_zero]
  have hK := hC.algebraic_extension_condition_2 L (S.K i) (S.X i)
  have hdi : S.d i = (S.X i).K.finrank_adjoin_le_card_of_galois_labels + (S.component_divisor i).finrank_adjoin_le_card_of_galois_labels := CartierDivisor.support_partial_degree_add _ _
  have h_loc_19712 : G.finrank_adjoin_le_card_of_galois_labels = n * (S.X i).K.finrank_adjoin_le_card_of_galois_labels + n * (S.component_divisor i).finrank_adjoin_le_card_of_galois_labels := by
    rw [hG, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.integral_relation_over_fraction_field]
  have hd' : 0 < S.d i := hd
  have h_loc_24894 : ∀ Q, 0 ≤ S.component_divisor i Q ∧ S.component_divisor i Q ≤ 1 := fun Q => by rw [hc Q]; split_ifs <;> simp
  refine ⟨fun h3 hP => ?_, fun h7 => ?_⟩
  ·
    obtain ⟨f, hfE, eq_zero_of_rat_mul_integral, hfP⟩ := exists_exact_ideal_order hC (G - S.component_divisor i) P (by
      rw [CartierDivisor.total_degree_aeval_le_of_affine_1, h_loc_19712]
      nlinarith)
    have h_loc_21733 : S.component_divisor i P = 0 := by simp [hc P, hP]
    have hei_109 := h_loc_24172 _ f hfE eq_zero_of_rat_mul_integral
    refine ⟨Pi.single i f, build f ?_ ?_, ?_⟩
    · rw [hC.algebraic_extension_condition_1]
      intro Q
      rw [Q.filtration_iff_le_valuation eq_zero_of_rat_mul_integral]
      have h1 : -(G Q - S.component_divisor i Q) ≤ Q.valuation_pow_degree_le_of_total_degree_le f := by simpa using hei_109 Q
      have h2 := (h_loc_24894 Q).1
      have h4 : (n • (S.X i).K + (n • S.component_divisor i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      linarith
    · intro Q hQ
      rw [Q.filtration_iff_le_valuation (mul_ne_zero eq_zero_of_rat_mul_integral (zpow_ne_zero n (hgen ⟨i, Q⟩).1)), h_loc_4641 Q f eq_zero_of_rat_mul_integral]
      have h1 := hei_109 Q
      have h2 : S.component_divisor i Q = 1 := by simp [hc Q, hQ]
      simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
      linarith
    · show P.val ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) ≠ 0
      rw [Pi.single_eq_same]
      apply specialization_bound_of_alg_size hC P (mul_ne_zero eq_zero_of_rat_mul_integral (zpow_ne_zero n (hgen ⟨i, P⟩).1))
      rw [h_loc_4641 P f eq_zero_of_rat_mul_integral, hfP]
      simp [h_loc_21733]
  ·
    set E : CartierDivisor L (S.K i) := G - (2 : ℤ) • S.component_divisor i + Finsupp.single P (2 * S.component_divisor i P - 1)
      with hE
    have h_le_784 : ∀ Q, E Q = G Q - 2 * S.component_divisor i Q + if P = Q then 2 * S.component_divisor i P - 1 else 0 :=
      fun Q => by by_cases h : P = Q <;> simp [hE, h]
    obtain ⟨f, hfE, eq_zero_of_rat_mul_integral, hfP⟩ := exists_exact_ideal_order hC E P (by
      rw [hE, CartierDivisor.support_partial_degree_add, CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.integral_relation_over_fraction_field, weight_single_1, h_loc_19712]
      have := (h_loc_24894 P).1
      have h_loc_9734 : 7 * S.d i ≤ n * S.d i := by nlinarith
      nlinarith)
    have hei_109 := h_loc_24172 _ f hfE eq_zero_of_rat_mul_integral
    have h_loc_11950 : ∀ Q, Q.valuation_pow_degree_le_of_total_degree_le (f * S.gen ⟨i, Q⟩ ^ n) = Q.valuation_pow_degree_le_of_total_degree_le f + G Q := fun Q => h_loc_4641 Q f eq_zero_of_rat_mul_integral
    have h_loc_10913 : P.valuation_pow_degree_le_of_total_degree_le (f * S.gen ⟨i, P⟩ ^ n) = 1 := by
      rw [h_loc_11950, hfP, h_le_784]
      simp only [↓reduceIte]
      ring
    have h_loc_1754 : ∀ Q, (⟨i, Q⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast → Q ≠ P → 2 ≤ Q.valuation_pow_degree_le_of_total_degree_le (f * S.gen ⟨i, Q⟩ ^ n) := by
      intro Q hQ eva_108
      have h1 := hei_109 Q
      have hPQ : P ≠ Q := fun h => eva_108 h.symm
      rw [h_le_784] at h1
      simp only [hPQ, ↓reduceIte, add_zero] at h1
      have h2 : S.component_divisor i Q = 1 := by simp [hc Q, hQ]
      rw [h_loc_11950]
      linarith
    have hg0 : ∀ Q, f * S.gen ⟨i, Q⟩ ^ n ≠ 0 := fun Q => mul_ne_zero eq_zero_of_rat_mul_integral (zpow_ne_zero n (hgen ⟨i, Q⟩).1)
    refine ⟨Pi.single i f, build f ?_ ?_, ?_, ?_⟩
    · rw [hC.algebraic_extension_condition_1]
      intro Q
      rw [Q.filtration_iff_le_valuation eq_zero_of_rat_mul_integral]
      have h1 := hei_109 Q
      have h2 := h_loc_24894 Q
      have h3 := h_loc_24894 P
      rw [h_le_784] at h1
      have h4 : (n • (S.X i).K + (n • S.component_divisor i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      split_ifs at h1 with hPQ
      · subst hPQ
        linarith
      · linarith
    · intro Q hQ
      rw [Q.filtration_iff_le_valuation (hg0 Q)]
      by_cases hQP : Q = P
      · subst hQP
        rw [h_loc_10913]
      · linarith [h_loc_1754 Q hQ hQP]
    · show P.valuation_pow_degree_le_of_total_degree_le ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) = 1
      rw [Pi.single_eq_same]
      exact h_loc_10913
    · rintro ⟨j, Q⟩ hβ eva_108
      by_cases hj : j = i
      · subst hj
        have hQP : Q ≠ P := fun h => eva_108 (by rw [h])
        show Q.finrank_le_sum_local_contributions 2 ((Pi.single j f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_same, Q.filtration_iff_le_valuation (hg0 Q)]
        exact h_loc_1754 Q hβ hQP
      · show Q.finrank_le_sum_local_contributions 2 ((Pi.single i f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_of_ne hj, zero_mul]
        exact Or.inl rfl

end w_arith.ValuedFieldExtensions_5.Loc
