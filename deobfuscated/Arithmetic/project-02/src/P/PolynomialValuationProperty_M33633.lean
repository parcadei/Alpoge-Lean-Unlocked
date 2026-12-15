import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem polynomial_valuation_property_4 : polynomial_extension_condition_1 := by
  intro cl hm blo_104 L _ S n m t hsum
  obtain ⟨h_loc_17015, hcusp, hgen, -, -, h_loc_2874, -⟩ := hm.skel L S
  let E : ∀ v, CartierDivisor L (S.K v) := fun v => n • (S.X v).K + (n - 1) • S.component_divisor v
  let T : ∀ v, Finset (Place_1 L (S.K v)) := fun v =>
    (S.level_seven_fiber_relations.filter fun β => β.1 = v).preimage (fun P : Place_1 L (S.K v) => (⟨v, P⟩ : S.monodromy_comparison_condition))
      (fun a _ b _ h => by simpa using h)
  have hT : ∀ v P, P ∈ T v ↔ (⟨v, P⟩ : S.monodromy_comparison_condition) ∈ S.level_seven_fiber_relations := by
    intro v P
    exact ⟨fun h => (Finset.mem_filter.1 (Finset.mem_preimage.1 h)).1,
      fun h => Finset.mem_preimage.2 (Finset.mem_filter.2 ⟨h, rfl⟩)⟩
  have h_mem_596 : ∀ v P, P ∈ T v → (⟨v, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast := fun v P h =>
    (Finset.mem_filter.1 ((hT v P).1 h)).1
  have hE : ∀ v (P : Place_1 L (S.K v)), (⟨v, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast → E v P + 1 = n * ((S.X v).K P + 1) := by
    intro v P hP
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, if_pos hP]
    ring
  have h_loc_17954 : ∀ β : S.monodromy_comparison_condition, β ∈ S.filtration_data_of_injective_cast → β.2.valuation_pow_degree_le_of_total_degree_le (S.gen β ^ n) = n * ((S.X β.1).K β.2 + 1) := by
    intro β hβ
    rw [β.2.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 (hgen β).1, (hgen β).2, hcusp, if_pos hβ]
  have h_lt_451 : ∀ v, 0 < S.d v → ∃ f ∈ galois_double_theta_translate L (E v), ∀ P ∈ T v, ∀ N ∈ Finset.Icc 1 (m ⟨v, P⟩),
      P.exists_nonzero_coeff_expansion P.exists_bounded_homogeneous_reduction N (f * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N := by
    intro v wed_100
    refine blo_104 L (S.K v) (S.X v) (E v) (T v) (fun P => m ⟨v, P⟩) (fun P => S.gen ⟨v, P⟩ ^ n)
      (fun P N => t ⟨v, P⟩ N) ?_ ?_
    · intro P hP
      have ind_103 := h_mem_596 v P hP
      refine ⟨zpow_ne_zero _ (hgen ⟨v, P⟩).1, ?_⟩
      show P.valuation_pow_degree_le_of_total_degree_le (S.gen ⟨v, P⟩ ^ n) = E v P + 1
      rw [h_loc_17954 ⟨v, P⟩ ind_103, hE v P ind_103]
    · have exists_weighted_homogeneous_monic_relation : (E v).finrank_adjoin_le_card_of_galois_labels = 2 * (prime_matrix_condition_of_siegel_geometry L (S.K v) : ℤ) - 2 + (n - 1) * S.d v := by
        have hd : S.d v = ((S.X v).K + S.component_divisor v).finrank_adjoin_le_card_of_galois_labels := rfl
        rw [support_partial_degree_add, cl.algebraic_extension_condition_2] at hd
        show (n • (S.X v).K + (n - 1) • S.component_divisor v).finrank_adjoin_le_card_of_galois_labels = _
        rw [support_partial_degree_add, galois_rank_mul, galois_rank_mul, cl.algebraic_extension_condition_2, hd]
        ring
      have hs : ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) = ∑ β ∈ S.level_seven_fiber_relations with β.1 = v, (m β : ℤ) := by
        refine Finset.sum_preimage (fun P : Place_1 L (S.K v) => (⟨v, P⟩ : S.monodromy_comparison_condition)) _ _ (fun β => (m β : ℤ)) fun β hβ hr => absurd ?_ hr
        obtain ⟨w, P⟩ := β
        have hw : w = v := (Finset.mem_filter.1 hβ).2
        subst hw
        exact ⟨P, rfl⟩
      have key : 2 * (prime_matrix_condition_of_siegel_geometry L (S.K v) : ℤ) - 2 < (E v).finrank_adjoin_le_card_of_galois_labels - ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) := by
        rw [exists_weighted_homogeneous_monic_relation, hs]
        linarith [hsum v wed_100]
      exact_mod_cast key
  choose f h_mem_99 hfc using h_lt_451
  let y : ∀ i, S.K i := fun v => if h : 0 < S.d v then f v h else 0
  have h_loc_3417 : ∀ β ∈ S.filtration_data_of_injective_cast, β.2.val (y β.1 * S.gen β ^ n) = 0 := by
    intro β hβ
    apply β.2.transfer_of_surjective_reindexing cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31
    rw [map_zero, sub_zero]
    by_cases h : 0 < S.d β.1
    · have hy : y β.1 = f β.1 h := dif_pos h
      rw [hy]
      have hf := h_mem_99 β.1 h
      rw [cl.algebraic_extension_condition_1] at hf
      have hg : β.2.finrank_le_sum_local_contributions (n * ((S.X β.1).K β.2 + 1)) (S.gen β ^ n) := Or.inr (h_loc_17954 β hβ).ge
      have h1 := β.2.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (hf β.2) hg
      refine β.2.place_order_antitone (le_of_eq ?_) h1
      have := hE β.1 β.2 hβ
      linarith
    · have hy : y β.1 = 0 := dif_neg h
      rw [hy, zero_mul]
      exact β.2.local_contribution_bound_zero 1
  refine ⟨y, (h_loc_2874 n 0 y (fun β _ => by simp)).2 ⟨fun v => ?_, fun β hβ => ?_⟩, fun β hβ N hN => ?_⟩
  · by_cases h : 0 < S.d v
    · have hy : y v = f v h := dif_pos h
      rw [hy]
      have hle : E v ≤ n • (S.X v).K + (n • S.component_divisor v + (0 : ∀ i, CartierDivisor L (S.K i)) v) := fun P => by
        simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, Pi.zero_apply,
          add_zero]
        split_ifs <;> linarith
      exact theta_translate_mono cl.algebraic_extension_condition_1 hle (h_mem_99 v h)
    · have hy : y v = 0 := dif_neg h
      rw [hy]
      exact Submodule.zero_mem _
  · rw [h_loc_3417 β hβ, h_loc_3417 (S.adj_100 β) (S.adjoint_mem_iff.2 hβ), mul_zero]
  · obtain ⟨v, P⟩ := β
    have wed_100 : 0 < S.d v := (Finset.mem_filter.1 hβ).2
    have h_le_7061 : P ∈ T v := (hT v P).2 hβ
    have hy : y v = f v wed_100 := dif_pos wed_100
    show P.exists_nonzero_coeff_expansion P.exists_bounded_homogeneous_reduction N (y v * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N
    rw [hy]
    exact hfc v wed_100 P h_le_7061 N hN

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
