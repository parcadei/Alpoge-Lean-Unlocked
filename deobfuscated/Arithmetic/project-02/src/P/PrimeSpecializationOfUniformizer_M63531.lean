import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace rational_exponent_condition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {X : Frame Ω F} {b : Valuation Ω ℝ≥0}

omit [Algebra L Ω] in
theorem valuation_div_generator {i : S.ι} {β : S.monodromy_comparison_condition} (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) (g : F) :
    M.v i (g / M.gen X β) = M.v i (g * X.D (M.z i)) := by
  have h0 : M.gen X β * X.D (M.z i) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have e : g / M.gen X β = g * X.D (M.z i) / (M.gen X β * X.D (M.z i)) := by
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]
  rw [e, map_div₀, h1, div_one]

theorem reduction_div_mul_cancel (hV : CompatibleValuationReductions b M.toResidueValuationFamily) {i : S.ι} {β : S.monodromy_comparison_condition}
    (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) {g : F} (hg : M.v i (g * X.D (M.z i)) ≤ 1) :
    M.red i (g / M.gen X β) * M.red i (M.gen X β * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
  have h0 : M.gen X β ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  rw [← hV.reduce_prime_pow_mul i _ _ ((valuation_div_generator h1 g).trans_le hg) h1.le]
  congr 1
  field_simp

variable [IsCurveFunctionField Ω F]

theorem comp (hC : Bou_101) (hsk : directional_valuation_condition_2) (hM : IntegralProjectiveFamily X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.monodromy_comparison_condition, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.adj_100 β).1 (M.gen X β * X.D (M.z (S.adj_100 β).1)) = 1 ∧
      β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) {g : F} (hg1 : ∀ i, M.v i (g * X.D (M.z i)) ≤ 1)
    (hH : ∀ β : S.monodromy_comparison_condition, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.adj_100 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.finrank_le_sum_local_contributions 0 ((g - f') / M.gen X β))
    {i : S.ι} (hi : M.v i (g * X.D (M.z i)) = 1) :
    S.d i ≤ 0 ∧ ∀ P : Place_1 L (S.K i), (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast →
      M.v (S.adj_100 ⟨i, P⟩).1 (g * X.D (M.z (S.adj_100 ⟨i, P⟩).1)) = 1 := by
  have hV := hM.toCompatibleValuationReductions
  have hr0 : M.red i (g * X.D (M.z i)) ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero (hg1 i)).1 hi
  have hdi : S.d i = ((S.X i).K + S.component_divisor i).finrank_adjoin_le_card_of_galois_labels := rfl
  have loc : ∀ P : Place_1 L (S.K i), ∃ a ∈ M.Pol_101 ⟨i, P⟩,
      M.v (S.adj_100 ⟨i, P⟩).1 (a - g / M.gen X ⟨i, P⟩) < 1 ∧ P.finrank_le_sum_local_contributions 0 (M.red i a) ∧
      M.red i a * M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
    intro P
    obtain ⟨f', h1, h2, h3⟩ := hH ⟨i, P⟩
    obtain ⟨e1, e2, -⟩ := hF ⟨i, P⟩
    have hgi : M.v i (g / M.gen X ⟨i, P⟩) ≤ 1 := (valuation_div_generator e1 g).trans_le (hg1 i)
    have h_ne_zero_181 : M.v (S.adj_100 ⟨i, P⟩).1 (g / M.gen X ⟨i, P⟩) ≤ 1 := (valuation_div_generator e2 g).trans_le (hg1 _)
    have ha : (g - f') / M.gen X ⟨i, P⟩ ∈ M.Pol_101 ⟨i, P⟩ := by
      refine ⟨h3, ?_, ?_⟩
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hgi h1.le)
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le h_ne_zero_181 h2.le)
    refine ⟨_, ha, ?_, (hM.value ⟨i, P⟩ _ ha).1, ?_⟩
    · rw [sub_div, sub_sub_cancel_left, Valuation.map_neg]
      exact h2
    · have h_loc_10644 : M.red i ((g - f') / M.gen X ⟨i, P⟩) = M.red i (g / M.gen X ⟨i, P⟩) := by
        rw [hV.witt_reduction_eq_iff ha.2.1 hgi, sub_div, sub_sub_cancel_left, Valuation.map_neg]
        exact h1
      rw [h_loc_10644]
      exact reduction_div_mul_cancel hV e1 (hg1 i)
  have hρ : ∀ P : Place_1 L (S.K i), M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 ∧
      P.valuation_pow_degree_le_of_total_degree_le (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) = ((S.X i).K + S.component_divisor i) P := by
    intro P
    obtain ⟨e1, -, spe_100⟩ := hF ⟨i, P⟩
    obtain ⟨s0, s1⟩ := (hsk L S).2.2.1 ⟨i, P⟩
    have h0 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero e1.le).1 e1
    refine ⟨h0, ?_⟩
    have h_loc_11365 : P.valuation_pow_degree_le_of_total_degree_le (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) / S.gen ⟨i, P⟩) = 0 := spe_100
    have s1' : P.valuation_pow_degree_le_of_total_degree_le (S.gen ⟨i, P⟩) = (S.X i).K P + S.component_divisor i P := s1
    rw [P.ord_div hC.intermediate_field_polynomial_condition_holds_6 h0 s0] at h_loc_11365
    rw [Finsupp.add_apply]
    omega
  have h_loc_11950 : ∀ P : Place_1 L (S.K i), ((S.X i).K + S.component_divisor i) P ≤ P.valuation_pow_degree_le_of_total_degree_le (M.red i (g * X.D (M.z i))) := by
    intro P
    obtain ⟨a, -, -, has_independent_restrictions, hm⟩ := loc P
    obtain ⟨h0, h_loc_654⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    rw [← hm, hC.intermediate_field_polynomial_condition_holds_6 L (S.K i) P _ _ ha0 h0, h_loc_654]
    have := (P.filtration_iff_le_valuation ha0).1 has_independent_restrictions
    omega
  have h_le_2234 : ∀ D : CartierDivisor L (S.K i), (∀ P, -(D P) ≤ P.valuation_pow_degree_le_of_total_degree_le (M.red i (g * X.D (M.z i)))) → 0 ≤ D.finrank_adjoin_le_card_of_galois_labels := by
    intro D hD
    by_contra hneg
    have hmem : M.red i (g * X.D (M.z i)) ∈ galois_double_theta_translate L D :=
      (hC.algebraic_extension_condition_1 L (S.K i) D _).2 fun P => (P.filtration_iff_le_valuation hr0).2 (hD P)
    rw [hC.field_algebra_compatibility L (S.K i) D (by omega), Submodule.mem_bot] at hmem
    exact hr0 hmem
  refine ⟨?_, ?_⟩
  · have h := h_le_2234 (-((S.X i).K + S.component_divisor i)) fun P => by
      rw [Finsupp.neg_apply, neg_neg]
      exact h_loc_11950 P
    rw [CartierDivisor.neg_label_value, ← hdi] at h
    omega
  · intro P hP
    obtain ⟨a, ha, hlt, has_independent_restrictions, hm⟩ := loc P
    obtain ⟨h0, h_loc_654⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    have hex : P.valuation_pow_degree_le_of_total_degree_le (M.red i (g * X.D (M.z i))) = ((S.X i).K + S.component_divisor i) P := by
      refine le_antisymm ?_ (h_loc_11950 P)
      by_contra hgt
      have h := h_le_2234 (-((S.X i).K + S.component_divisor i) - Finsupp.single P 1) fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_of_ne hQ]
          have := h_loc_11950 Q
          omega
      have h1 : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P (1 : ℤ) : CartierDivisor L (S.K i)) = 1 := by
        simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
      rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.neg_label_value, ← hdi, h1] at h
      have := hd i
      omega
    have h_le_4113 : P.valuation_pow_degree_le_of_total_degree_le (M.red i a) = 0 := by
      rw [← hm, hC.intermediate_field_polynomial_condition_holds_6 L (S.K i) P _ _ ha0 h0, h_loc_654] at hex
      omega
    have com_102 : P.val (M.red i a) ≠ 0 := (P.value_ne_zero_iff_order_eq_zero hC ha0 has_independent_restrictions).2 h_le_4113
    have h_loc_8599 := hM.reduction_val_transport hb ha
    have hj0 : M.red (S.adj_100 ⟨i, P⟩).1 a ≠ 0 := by
      intro h
      apply com_102
      rw [h] at h_loc_8599
      exact h_loc_8599.trans (((S.adj_100 ⟨i, P⟩).2.place_val_eq_zero_iff hC (Place_1.local_contribution_bound_zero _ 0)).2
        (Place_1.local_contribution_bound_zero _ 1))
    have h_loc_9170 : M.v (S.adj_100 ⟨i, P⟩).1 a = 1 := (hV.valuation_eq_one_iff_red_ne_zero ha.2.2).2 hj0
    rw [← valuation_div_generator (hF ⟨i, P⟩).2.1 g]
    have e : g / M.gen X ⟨i, P⟩ = a + -(a - g / M.gen X ⟨i, P⟩) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_loc_9170]; exact hlt), h_loc_9170]

theorem prime_specialization_of_uniformizer (hC : Bou_101) (hsk : directional_valuation_condition_2) (hM : IntegralProjectiveFamily X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.monodromy_comparison_condition, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.adj_100 β).1 (M.gen X β * X.D (M.z (S.adj_100 β).1)) = 1 ∧
      β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) (hconn : S.LocalSiegelChart) (exists_weighted_homogeneous_monic_relation : ∑ i, S.d i = 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2)
    (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) {f : F}
    (hf : ∀ β : S.monodromy_comparison_condition, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.adj_100 β).1 (f' / M.gen X β) ≤ 1 ∧
      ∀ y, M.Over y β → y.finrank_le_sum_local_contributions 0 ((f - f') / M.gen X β)) (i : S.ι) :
    M.v i (f * X.D (M.z i)) ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have := S.pos
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_max_image Finset.univ (fun j => M.v j (f * X.D (M.z j)))
    Finset.univ_nonempty
  obtain ⟨c, hc⟩ := hM.group i0 (f * X.D (M.z i0))
  have h_loc_15676 : 1 < b c := hc ▸ lt_of_lt_of_le hlt (mul_vec_mem_kernel i (Finset.mem_univ _))
  have hbc : b c ≠ 0 := (zero_lt_one.trans h_loc_15676).ne'
  have h_loc_4404 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = (b c)⁻¹ * M.v j (f * X.D (M.z j)) := by
    intro j
    rw [mul_assoc, Valuation.map_mul, hM.ext, map_inv₀]
  have hg1 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) ≤ 1 := by
    intro j
    rw [h_loc_4404, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbc), mul_one, ← hc]
    exact mul_vec_mem_kernel j (Finset.mem_univ _)
  have h_le_8294 : M.v i0 (algebraMap Ω F c⁻¹ * f * X.D (M.z i0)) = 1 := by
    rw [h_loc_4404, hc, inv_mul_cancel₀ hbc]
  have h_loc_18716 : ∀ j (q : F), M.v j q ≤ 1 → M.v j (algebraMap Ω F c⁻¹ * q) < 1 := by
    intro j q hq
    rw [Valuation.map_mul, hM.ext, map_inv₀]
    calc (b c)⁻¹ * M.v j q ≤ (b c)⁻¹ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one]
        exact inv_lt_one_of_one_lt₀ h_loc_15676
  have hH : ∀ β : S.monodromy_comparison_condition, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.adj_100 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.finrank_le_sum_local_contributions 0 ((algebraMap Ω F c⁻¹ * f - f') / M.gen X β) := by
    intro β
    obtain ⟨f', h1, h2, h3⟩ := hf β
    refine ⟨algebraMap Ω F c⁻¹ * f', ?_, ?_, ?_⟩
    · rw [mul_div_assoc]
      exact h_loc_18716 _ _ h1
    · rw [mul_div_assoc]
      exact h_loc_18716 _ _ h2
    · intro y hy
      have e : (algebraMap Ω F c⁻¹ * f - algebraMap Ω F c⁻¹ * f') / M.gen X β =
          algebraMap Ω F c⁻¹ * ((f - f') / M.gen X β) := by ring
      rw [e]
      simpa using y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (y.constant_regular_at_place hC.field_algebra_condition c⁻¹) (h3 y hy)
  have hT : {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} = Set.univ := by
    refine hconn _ ⟨i0, h_le_8294⟩ ?_
    rintro ⟨j, P⟩ hj
    by_cases hn : (⟨j, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast
    · exact (comp hC hsk hM hb hF hd hg1 hH hj).2 P hn
    · rw [S.not_mem_iff_fixed.1 hn]
      exact hj
  have hsum : ∑ j, S.d j ≤ 0 := Finset.sum_nonpos fun j _ =>
    (comp hC hsk hM hb hF hd hg1 hH (show j ∈ {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} by
      rw [hT]
      trivial)).1
  omega

end rational_exponent_condition

theorem ring_condition_holds : ring_structure_condition := by
  intro K _ hT L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP f hf β
  have hF : ∀ β : S.monodromy_comparison_condition, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.adj_100 β).1 (M.gen X β * X.D (M.z (S.adj_100 β).1)) = 1 ∧
      β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0 := fun β => by
    obtain ⟨e1, e2, spe_100⟩ := (K.form.filtered_piece_le_homogeneous_image L Ω F t hB hg X b S M hM).2.2.1 β
    simp only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, AnalyticLocalSection.cusp_norm_bounds, zpow_neg_one, div_inv_eq_mul] at e1 e2 spe_100
    exact ⟨e1, e2, spe_100⟩
  have hm := rational_exponent_condition.prime_specialization_of_uniformizer K.has_100 K.model.skel hM b.2.1 hF (hT L Ω F t hB hg X b S M hM P hP).1
    (K.conn L Ω F t hB hg X b S M hM) (K.model.degree L Ω F t hB X b S M hM.pre) hg hf
  exact (rational_exponent_condition.valuation_div_generator (hF β).1 f).trans_le (hm β.1)

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
