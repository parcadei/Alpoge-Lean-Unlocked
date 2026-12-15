import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_specialization_condition_holds_1

variable {L : Type} [Field L] {S : FiniteFieldFamily L}

def field_range_le_of_ratios_generate (β : S.monodromy_comparison_condition) (i : S.ι) : CartierDivisor L (S.K i) :=
  CartierDivisor.witt_vector_of_family fun P => if (⟨i, P⟩ : S.monodromy_comparison_condition) = β then 1 else 0

theorem single_divisor_apply (β : S.monodromy_comparison_condition) (i : S.ι) (P : Place_1 L (S.K i)) :
    field_range_le_of_ratios_generate β i P = if (⟨i, P⟩ : S.monodromy_comparison_condition) = β then 1 else 0 := by
  unfold field_range_le_of_ratios_generate
  rw [CartierDivisor.divisor_of_function_apply]
  refine Set.Subsingleton.finite ?_
  intro P hP Q hQ
  have hP' : (⟨i, P⟩ : S.monodromy_comparison_condition) = β := by
    by_contra h
    exact hP (if_neg h)
  have hQ' : (⟨i, Q⟩ : S.monodromy_comparison_condition) = β := by
    by_contra h
    exact hQ (if_neg h)
  exact eq_of_heq (Sigma.mk.inj (hP'.trans hQ'.symm)).2

theorem monodromy_ratio_self (β : S.monodromy_comparison_condition) : field_range_le_of_ratios_generate β β.1 β.2 = 1 := by
  rw [single_divisor_apply]
  exact if_pos rfl

theorem comparison_weight_nonneg (β : S.monodromy_comparison_condition) (i : S.ι) : 0 ≤ field_range_le_of_ratios_generate β i := by
  intro P
  rw [single_divisor_apply]
  split_ifs <;> simp

theorem monodromy_ratio_degree_le_one (β : S.monodromy_comparison_condition) (i : S.ι) : (field_range_le_of_ratios_generate β i).finrank_adjoin_le_card_of_galois_labels ≤ 1 := by
  obtain ⟨j, Q⟩ := β
  by_cases h : i = j
  · subst h
    have e : field_range_le_of_ratios_generate ⟨i, Q⟩ i = Finsupp.single Q 1 := by
      ext P
      rw [single_divisor_apply, Finsupp.single_apply]
      by_cases hP : P = Q
      · subst hP
        simp
      · have h1 : ¬((⟨i, P⟩ : S.monodromy_comparison_condition) = ⟨i, Q⟩) :=
          fun h' => hP (eq_of_heq (Sigma.mk.inj h').2)
        have h2 : ¬(Q = P) := fun h' => hP h'.symm
        rw [if_neg h1, if_neg h2]
    rw [e, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index rfl]
  · have e : field_range_le_of_ratios_generate ⟨j, Q⟩ i = 0 := by
      ext P
      have h1 : ¬((⟨i, P⟩ : S.monodromy_comparison_condition) = ⟨j, Q⟩) := fun h' => h (congrArg Sigma.fst h')
      rw [single_divisor_apply, if_neg h1]
      rfl
    rw [e, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_zero_index]
    norm_num

theorem component_divisor_nonneg (i : S.ι) (P : Place_1 L (S.K i)) : 0 ≤ S.component_divisor i P := by
  unfold FiniteFieldFamily.component_divisor
  by_cases h : (Function.support fun P : Place_1 L (S.K i) =>
      (if (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast then (1 : ℤ) else 0)).Finite
  · rw [CartierDivisor.divisor_of_function_apply _ h]
    split_ifs <;> simp
  · unfold CartierDivisor.witt_vector_of_family
    rw [dif_neg h]
    simp

theorem component_divisor_eq_one {β : S.monodromy_comparison_condition} (hβ : β ∈ S.filtration_data_of_injective_cast) : S.component_divisor β.1 β.2 = 1 := by
  unfold FiniteFieldFamily.component_divisor
  rw [CartierDivisor.divisor_of_function_apply]
  · exact if_pos hβ
  · refine (Set.Finite.preimage sigma_mk_injective.injOn S.filtration_data_of_injective_cast.finite_toSet).subset ?_
    intro Q hQ
    by_contra h
    exact hQ (if_neg h)

end valuation_specialization_condition_holds_1

theorem valuation_specialization_condition_holds_1 : valuation_specialization_condition_12 := by
  intro k hR hO blo_104 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG β
  have hC : Bou_101 := k.has_100
  have hMod : IntegralProjectiveFamily X b.1 M := k.relation_height_data hB X hM
  have hV := hM.toCompatibleValuationReductions
  have h_mem_949 := hG.ne β
  have h_le_351 := hG.ne (S.adj_100 β)
  have h_mem_1979 : G β / G (S.adj_100 β) ∈ M.Pol_101 (S.adj_100 β) := by
    have h := hG.adj_100 (S.adj_100 β)
    rwa [S.pointwise_refl_eq_1] at h
  have hA : ∀ c ∈ M.Pol_101 β, ∀ γ : S.monodromy_comparison_condition,
      (if γ = β ∨ γ = S.adj_100 β then c * G β else 0) / G γ ∈ M.Pol_101 γ ∧
      (if S.adj_100 γ = β ∨ S.adj_100 γ = S.adj_100 β then c * G β else 0) =
        (if γ = β ∨ γ = S.adj_100 β then c * G β else 0) := by
    intro c hc γ
    have hsym : (S.adj_100 γ = β ∨ S.adj_100 γ = S.adj_100 β) ↔ (γ = β ∨ γ = S.adj_100 β) := by
      constructor
      · rintro (h | h)
        · right
          rw [← h, S.pointwise_refl_eq_1]
        · left
          exact S.adjoint_relation_injective_1 h
      · rintro (h | h)
        · right
          rw [h]
        · left
          rw [h, S.pointwise_refl_eq_1]
    by_cases h : γ = β ∨ γ = S.adj_100 β
    · rw [if_pos h, if_pos (hsym.mpr h)]
      refine ⟨?_, rfl⟩
      rcases h with rfl | rfl
      · rw [mul_div_assoc, div_self h_mem_949, mul_one]
        exact hc
      · rw [mul_div_assoc]
        exact (M.ring hC (S.adj_100 β)).mul_mem
          (show c ∈ M.Pol_101 (S.adj_100 β) by rw [M.atlas_invariant_under_adjoint]; exact hc) h_mem_1979
    · rw [if_neg h, if_neg (mt hsym.mp h), zero_div]
      exact ⟨(M.ring hC γ).zero_mem, rfl⟩
  constructor
  · intro hd
    obtain ⟨φ, hφ, h_ne_zero_603⟩ := blo_104 L Ω F t hB X b S M hM G (valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate β)
      (fun γ => if γ = β ∨ γ = S.adj_100 β then 1 * G β else 0) hG
      (fun i => ⟨valuation_specialization_condition_holds_1.comparison_weight_nonneg β i, by
        have h1 := valuation_specialization_condition_holds_1.monodromy_ratio_degree_le_one β i
        have h2 := hd i
        omega⟩)
      (hA 1 ((M.ring hC β).one_mem))
    refine ⟨φ, hφ, ?_⟩
    have h1 := h_ne_zero_603 β
    simp only [true_or, if_true, one_mul] at h1
    rw [sub_div, div_self h_mem_949] at h1
    have hi : (1 : ℤ) ≤ valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate β β.1 β.2 + S.component_divisor β.1 β.2 := by
      have := valuation_specialization_condition_holds_1.component_divisor_nonneg β.1 β.2
      rw [valuation_specialization_condition_holds_1.monodromy_ratio_self]
      omega
    show β.2.val (M.red β.1 (φ / G β)) = 1
    apply β.2.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
    rw [map_one, ← hV.pow_succ_le_sup β.1, ← hV.red_sub (hφ β).2.1 (by simp)]
    exact β.2.place_order_antitone hi h1
  · intro hd
    have to_homogeneous_elimination_data := hM.par β
    obtain ⟨φ, hφ, h_ne_zero_603⟩ := blo_104 L Ω F t hB X b S M hM G
      (fun i => valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate β i + valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate (S.adj_100 β) i)
      (fun γ => if γ = β ∨ γ = S.adj_100 β then M.par β * G β else 0) hG
      (fun i => ⟨add_nonneg (valuation_specialization_condition_holds_1.comparison_weight_nonneg β i) (valuation_specialization_condition_holds_1.comparison_weight_nonneg _ i), by
        have h1 := valuation_specialization_condition_holds_1.monodromy_ratio_degree_le_one β i
        have h2 := valuation_specialization_condition_holds_1.monodromy_ratio_degree_le_one (S.adj_100 β) i
        have h3 := hd i
        show S.d i + (valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate β i + valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate (S.adj_100 β) i).finrank_adjoin_le_card_of_galois_labels < valuation_exponent M G i
        rw [CartierDivisor.support_partial_degree_add]
        omega⟩)
      (hA _ to_homogeneous_elimination_data.1)
    refine ⟨φ, hφ, ?_, ?_⟩
    · have h1 := h_ne_zero_603 β
      simp only [true_or, if_true, Finsupp.coe_add, Pi.add_apply] at h1
      have hi : (2 : ℤ) ≤
          valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate β β.1 β.2 + valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate (S.adj_100 β) β.1 β.2 + S.component_divisor β.1 β.2 := by
        have e1 := valuation_specialization_condition_holds_1.monodromy_ratio_self β
        have e2 := valuation_specialization_condition_holds_1.comparison_weight_nonneg (S.adj_100 β) β.1 β.2
        have spe_100 := valuation_specialization_condition_holds_1.component_divisor_nonneg β.1 β.2
        by_cases hn : β ∈ S.filtration_data_of_injective_cast
        · have finite_prime_condition_of_max_valuation_diff := valuation_specialization_condition_holds_1.component_divisor_eq_one hn
          simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
          omega
        · have ho : S.adj_100 β = β := S.not_mem_iff_fixed.mp hn
          rw [ho, e1]
          omega
      rw [sub_div, mul_div_assoc, div_self h_mem_949, mul_one,
        hV.red_sub (hφ β).2.1 to_homogeneous_elimination_data.1.2.1] at h1
      have rea_104 := β.2.place_order_antitone hi h1
      have hp1 : β.2.finrank_le_sum_local_contributions 1 (M.red β.1 (M.par β)) := Or.inr to_homogeneous_elimination_data.2.1.ge
      have hs1 : β.2.finrank_le_sum_local_contributions 1 (M.red β.1 (φ / G β)) := by
        have h := hC.to_add_valuation_1 _ _ β.2 1 _ _ (β.2.place_order_antitone (by norm_num) rea_104) hp1
        rwa [sub_add_cancel] at h
      have hp0 : M.red β.1 (M.par β) ≠ 0 := by
        intro h
        have h' := to_homogeneous_elimination_data.2.1
        rw [h, Place_1.valuation_eq_exp_neg_order] at h'
        norm_num at h'
      by_contra eva_108
      have det_eq_weight_two_minor : β.2.finrank_le_sum_local_contributions 2 (M.red β.1 (φ / G β)) := by
        rcases hs1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have h := β.2.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 det_eq_weight_two_minor rea_104
      rw [sub_sub_cancel] at h
      rcases h with h | h
      · exact hp0 h
      · have h' := to_homogeneous_elimination_data.2.1
        omega
    · intro hn
      obtain ⟨c, hc0, hcb, commute_adjoin_of_commute_pow⟩ := to_homogeneous_elimination_data.2.2 hn
      have hpo := hM.par (S.adj_100 β)
      have hvo : M.v (S.adj_100 β).1 (M.par (S.adj_100 β)) = 1 := by
        have hle := hpo.1.2.1
        rcases hle.lt_or_eq with h | h
        · exfalso
          have h0 := (hV.ad_mul_vec_eq_zero_map _ _ hle).mpr h
          have h' := hpo.2.1
          rw [h0, Place_1.valuation_eq_exp_neg_order] at h'
          norm_num at h'
        · exact h
      have hvp : M.v (S.adj_100 β).1 (M.par β) < 1 := by
        have h := congrArg (M.v (S.adj_100 β).1) commute_adjoin_of_commute_pow
        rw [Valuation.map_mul, hvo, mul_one, hV.ext] at h
        rw [h]
        exact hcb
      have h2 := h_ne_zero_603 (S.adj_100 β)
      simp only [or_true, if_true, Finsupp.coe_add, Pi.add_apply] at h2
      have hi : (2 : ℤ) ≤ valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate β (S.adj_100 β).1 (S.adj_100 β).2 +
          valuation_specialization_condition_holds_1.field_range_le_of_ratios_generate (S.adj_100 β) (S.adj_100 β).1 (S.adj_100 β).2 + S.component_divisor (S.adj_100 β).1 (S.adj_100 β).2 := by
        have e1 := valuation_specialization_condition_holds_1.monodromy_ratio_self (S.adj_100 β)
        have e2 := valuation_specialization_condition_holds_1.comparison_weight_nonneg β (S.adj_100 β).1 (S.adj_100 β).2
        have finite_prime_condition_of_max_valuation_diff := valuation_specialization_condition_holds_1.component_divisor_eq_one (S.adjoint_mem_iff.mpr hn)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
        omega
      have hq : M.v (S.adj_100 β).1 ((φ - M.par β * G β) / G (S.adj_100 β)) ≤ 1 := by
        rw [sub_div, mul_div_assoc]
        exact hV.valuation_sub_le_one (hφ (S.adj_100 β)).2.1 (hV.valuation_mul_le_one_1 to_homogeneous_elimination_data.1.2.2 h_mem_1979.2.1)
      have hu : M.v (S.adj_100 β).1 (G (S.adj_100 β) / G β) ≤ 1 := (hG.adj_100 β).2.2
      have h_mem_540 : G (S.adj_100 β) / G β ∈ M.Pol_101 (S.adj_100 β) := by
        rw [M.atlas_invariant_under_adjoint]
        exact hG.adj_100 β
      have heq : φ / G β =
          M.par β + (φ - M.par β * G β) / G (S.adj_100 β) * (G (S.adj_100 β) / G β) := by
        field_simp
        ring
      rw [heq, hV.residue_reduction_add _ _ _ to_homogeneous_elimination_data.1.2.2 (hV.valuation_mul_le_one_1 hq hu), hV.reduce_prime_pow_mul _ _ _ hq hu,
        (hV.ad_mul_vec_eq_zero_map _ _ hvp.le).mpr hvp, zero_add]
      have h := (S.adj_100 β).2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((S.adj_100 β).2.place_order_antitone hi h2)
        (hMod.value (S.adj_100 β) _ h_mem_540).1
      rwa [add_zero] at h

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
