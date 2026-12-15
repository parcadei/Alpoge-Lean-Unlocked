import P.MarkedFiberDichotomyOfValLeTwo_M96539

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem finitely_supported_valuation_bound_2 : divisor_valuation_condition := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 a c c' hc hc'
  have hC := G.has_100
  have hR := G.valuation_group_data.mean L Ω t hB
  have hV := hM.toCompatibleValuationReductions
  have g1 := (K.fill L Ω F t hB X b S M hM).group
  have ha : a ≠ 0 := fun h => by simp [h] at hc
  rw [← hV.order_eq_of_normalized hC hR _ hc, ← hV.order_eq_of_normalized hC hR _ hc']
  have two := fun γ => marked_fiber_dichotomy_of_val_le_two K.skel hβ h2 (γ := γ)
  have f1 := FiniteFieldSet.residue_comparison_fst_eq S β
  have f2 : S.nonproportional_of_distinct_unit_residues β ∈ S.filtration_data_of_injective_cast := (FiniteFieldSet.residue_partner_eq_or_mem S β).elim (fun h => h.symm ▸ hβ) id
  generalize hi : (S.adj_100 β).1 = i at *
  obtain ⟨e, -, he⟩ := hV.exists_period_endomorphism (g1 i) ha
  have frame_residual := (hV.valuation_eq_one_iff_red_ne_zero he.le).mp he
  let Z := (hC.algebraic_relation Ω F a ha).toFinset
  let ι : Place_1 L (S.K i) ↪ S.monodromy_comparison_condition := .sigmaMk (β := fun i => Place_1 L (S.K i)) i
  let B₀ := (S.filtration_data_of_injective_cast ∪ Z.image M.sp).preimage ι ι.injective.injOn ∪ (hol_100 L (M.red i (e • a))).support
  have evr_100 : ∀ γ ∈ B₀.map ι, γ.1 = i := fun γ h => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp h
    rfl
  have blm_100 : ∀ γ : S.monodromy_comparison_condition, γ.1 = i → γ ∈ S.filtration_data_of_injective_cast ∪ Z.image M.sp → γ ∈ B₀.map ι := by
    rintro ⟨_, P⟩ rfl h
    exact Finset.mem_map.mpr ⟨P, Finset.mem_union_left _ (Finset.mem_preimage.mpr h), rfl⟩
  have s1 : eq_zero_of_infinite_zeros_fwd_diff (M.DirectionalValuationData i) a = ∑ γ ∈ B₀.map ι, M.lie_102 γ a := by
    rw [restricted_sum_eq_sum_ite _ a Z fun x _ h => by simpa [Z] using h, Finset.sum_congr rfl fun γ _ => M.sum_over_fiber hC γ ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · obtain ⟨γ, h1, h3⟩ := h
      rw [Finset.sum_eq_single_of_mem γ (blm_100 γ h1 ?_), if_pos h3]
      · refine fun δ hδ eva_108 => if_neg fun h4 => ?_
        rcases M.prime_extension_unique h3 h4 with h5 | rfl
        · exact eva_108 h5
        · exact S.other γ eva_108 ((evr_100 _ hδ).trans h1.symm)
      · by_cases hn : γ ∈ S.filtration_data_of_injective_cast
        · exact Finset.mem_union_left _ hn
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, hx, h3.elim id fun h => h.trans (S.not_mem_iff_fixed.mp hn)⟩)
    · exact (Finset.sum_eq_zero fun γ hγ => if_neg fun h3 => h ⟨γ, evr_100 γ hγ, h3⟩).symm
  have s2 : ∑ γ ∈ B₀.map ι, M.toResidueValuationFamily.o Ω γ.1 γ.2 a = 0 := by
    rw [Finset.sum_map, ← hC.algebra_condition_12 L _ _ frame_residual, CartierDivisor.finrank_adjoin_le_card_of_galois_labels,
      Finsupp.sum_of_support_subset _ (s := B₀) Finset.subset_union_right _ fun _ _ => rfl]
    exact Finset.sum_congr rfl fun P _ => (hV.order_eq_of_normalized hC hR P he).trans (holomorphic_order_eq_valuation_exponent hC.algebraic_relation frame_residual P).symm
  have mul_vec_eq_zero_of_det_ne_zero : (B₀.map ι).filter (· ∈ S.filtration_data_of_injective_cast) = {S.adj_100 β, S.adj_100 (S.nonproportional_of_distinct_unit_residues β)} := by
    ext γ
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => two γ h.2 (evr_100 γ h.1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨blm_100 _ hi (Finset.mem_union_left _ (S.adjoint_mem_iff.mpr hβ)), S.adjoint_mem_iff.mpr hβ⟩
    · exact ⟨blm_100 _ f1 (Finset.mem_union_left _ (S.adjoint_mem_iff.mpr f2)), S.adjoint_mem_iff.mpr f2⟩
  refine s1.trans ?_
  rw [Finset.sum_congr rfl fun γ _ => hM.embedding_weight_correction hC hR g1 γ ha, Finset.sum_add_distrib, s2, zero_add,
    ← Finset.sum_filter, mul_vec_eq_zero_of_det_ne_zero]
  split_ifs with h
  · rw [Finset.sum_pair fun e => h (S.adjoint_relation_injective_1 e).symm, S.pointwise_refl_eq_1, S.pointwise_refl_eq_1]
  · rw [not_not.mp h, Finset.pair_eq_singleton, Finset.sum_singleton, S.pointwise_refl_eq_1, add_zero]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
