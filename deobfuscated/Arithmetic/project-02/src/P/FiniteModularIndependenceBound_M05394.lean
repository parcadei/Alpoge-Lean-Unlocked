import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem finite_modular_independence_bound : modular_independence_criterion_2 := by
  intro hA hM hSt h_loc_8730 hR hP h_loc_14659 hQ hT h_loc_23339 hD h_loc_20630 L Ω F _ _ _ _ _ _ t hb hg C h_loc_15676 b r q c hq
  have left_mul_linear_map := hA.mean L Ω t hb
  obtain ⟨S, M, hm, h_arg_5286, hk⟩ := hSt L Ω F t hb hg C b
  obtain ⟨N₀, h0⟩ := hQ L Ω F t hb hg C b S M hm h_arg_5286 hk
  have hc : ∀ β : S.monodromy_comparison_condition, ∃ x : Ω, β ∈ S.filtration_data_of_injective_cast → M.par β * M.par (S.adj_100 β) = algebraMap Ω F x := fun β => by
    by_cases h : β ∈ S.filtration_data_of_injective_cast
    · obtain ⟨x, -, -, hx⟩ := (hm.par β).2.2 h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using hc
  obtain ⟨N', hle, hmem, -⟩ := left_mul_linear_map.level N₀ (univ.image c ∪ S.filtration_data_of_injective_cast.image x)
  have hq' : local_section_bound C b M N' := fun γ h1 h2 => h0 γ h1 fun a ha => h2 a (hle ha)
  obtain ⟨e, u, ζ, γ, ht⟩ := (hT L Ω t hb C.N N' b).1
  obtain ⟨G, h_loc_10644, hlen⟩ := h_loc_23339 L Ω F t hb hg C b S M hm h_arg_5286 hk γ ht.mat_109
  obtain ⟨⟨lam, D, hch⟩, hlo_168⟩ := hD L Ω F t hb hg C b S M hm h_arg_5286 hk N' e u ζ γ G hq' ht h_loc_10644 hlen fun β hβ =>
    ⟨x β, hmem _ (mem_union_right _ (mem_image_of_mem _ hβ)), hx β hβ⟩
  obtain ⟨e1, e2⟩ := h_loc_20630 L Ω F t hb hg C b S M hm h_arg_5286 hk N' e u ζ γ G r q c ht (by simpa using h_loc_10644 1)
    (hR L S G e ζ lam D).1 hq fun j => hmem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu := (left_mul_linear_map.eventually_norm_sub_fderiv_le_second_variable C.N b).1
  have hδ := (h_loc_8730 L Ω F t hb hg C).2.1 b S M hm h_arg_5286
  have hl : ∀ β ∈ S.filtration_data_of_injective_cast, 0 ≤ M.sum_nat_abs_coeff_le β := fun β hβ =>
    ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1.le
  have prime_bound_le : 0 ≤ delta L C.X b.1 := hδ ▸ div_nonneg (sum_nonneg hl) zero_le_two
  have h_cont_63 := (hP L S G e ζ lam D).1
  refine ⟨fun p hp => ⟨S, M, hm, h_arg_5286, .inl ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_, by simpa using hp⟩⟩, prime_bound_le,
    ?_, fun h_loc_9509 => ?_⟩
  · simpa using (h_arg_5286.1 i).1
  · rw [← e1, ← e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h_cont_63 hu.le
  have exists_weighted_homogeneous_monic_relation : ∑ i, S.d i = 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 := hM.degree L Ω F t hb C.X b S M hm.pre
  obtain ⟨h_loc_21325, h2⟩ := h_loc_14659 L S G e ζ lam D (by rw [exists_weighted_homogeneous_monic_relation]; omega) (by
    by_contra h
    push Not at h
    exact h_loc_9509 (hlo_168 h.1 h.2))
  rw [← e1]
  refine ⟨fun p hp => ⟨S, M, hm, h_arg_5286, ?_⟩, ?_⟩
  · rcases h_loc_21325 with ⟨τ, h1, h3, h4⟩ | ⟨β, hβ, h1, h3, h4⟩
    · refine .inl ⟨τ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [sum_mul] at h5
      rw [sum_congr rfl fun β hβ => show (2 * τ β - τ β ^ 2) * M.value_direct_sum_ge_log_card β / 2 =
        (2 * τ β - τ β ^ 2) * exists_monic_annihilator_of_commute S e lam β / 2 * b.exists_adjoin_coeffs_of_valuation_cover C.N by rw [hch β hβ]; ring]
      linarith
    · refine .inr ⟨β, hβ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [hch β hβ]
      linarith
  · have h_ne_zero_861 : 0 ≤ G.A e ζ := by
      unfold ProductFieldAutomorphism.A submodule_spectral_weight
      positivity
    rcases h2 with h | ⟨β, hβ, h⟩
    · have := mul_le_mul_of_nonneg_right h hu.le
      linarith
    · have hn := (mem_filter.1 hβ).1
      have hf := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 h_arg_5286 β hn).2 hβ).2).1
      have h1 := single_le_sum hl hn
      have h3 := single_le_sum hl hf
      have h4 := mul_le_mul_of_nonneg_right h hu.le
      have h5 := mul_nonneg h_ne_zero_861 hu.le
      rw [← hch β hβ, AnalyticLocalSection.value_direct_sum_ge_log_card] at h4
      rw [hδ, AnalyticLocalSection.lie_word_functional_of_graph_condition]
      linarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
