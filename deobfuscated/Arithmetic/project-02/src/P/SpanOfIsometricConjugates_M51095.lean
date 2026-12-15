import P.CutOutInWeight_M09808
import P.LeMajorantOfLePow_M76857

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : IterateUpperBound L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0} {e : Fin r → V}

theorem span_of_isometric_conjugates (h_loc_18930 : ValuationNormMeanHypotheses) (hG : WeightedRingFiltration) (hbase : TrivialPolynomialReduction L t) (hlo_166 : SemilinearNormComparison N σ j ν ν' e)
    (h_arg_12010 : LinearIndependent Ω (j ∘ e)) (b : AbsoluteValueExtensionPoint L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (tag_map_of_disjoint_indices N σ j ν ν' e b) = both Ω j e ∧ PeriodPairCorrespondence b.1 (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) = r * extension_weight_1 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ paired_coordinate_norm N σ j ν ν' e b p ∧
        Real.exp (-extension_weight_1 N σ b) * paired_coordinate_norm N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have hM := h_loc_18930.mean L Ω t hbase
  obtain ⟨H, hH, h_loc_1051⟩ := adapted_family_period_correspondence N (h_loc_18930.degree L Ω t hbase V V V) b hlo_166.ind hlo_166.exists_bounded_rational_representation
    (hlo_166.valuation_group_data.1 b) (hlo_166.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have pairing_sub_left := span_range_eq h_loc_1051 hlo_166.ind hfe
  have h_loc_6880 := valued_family_linear_combination hM hlo_166 hcol hH h_loc_1051
  have h_loc_24372 := span_range_eq h_loc_6880 h_arg_12010 fun i => map_mem_span_range hlo_166 (hfe i)
  have residue_injective_outside_exception : extension_weight_1 N σ b = b.exists_adjoin_coeffs_of_valuation_cover N := by
    unfold extension_weight_1
    split_ifs with h
    · rfl
    · exact absurd hcol h
  obtain ⟨-, ⟨w, -, hw⟩, -⟩ := hM.eventually_norm_sub_fderiv_le_second_variable N b
  obtain ⟨h_loc_10126, hw1, h_loc_18312⟩ := exists_coordinate_with_prescribed_norm hM hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at h_loc_10126
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-extension_weight_1 N σ b) := by rw [residue_injective_outside_exception, h_loc_18312]
  refine span_eq_of_change_of_basis pairing_sub_left h_loc_24372 parabolic_lie_automorphism_exp_of_nilpotent_ad (by rw [residue_injective_outside_exception, hw])
    (splitting_coordinates_mem_span hG (h_loc_18930.norm Ω (V × V') (V × V') b.1) h_loc_1051 h_loc_6880 hw0 hw1.le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [splitting_coordinates, Fin.append_left]
      exact exists_bounded_span_pair.mpr (Or.inl ⟨⟨H i, hH i, rfl⟩, rfl, (h_loc_1051.apply i).le, (h_loc_6880.apply i).le⟩)
    | right i =>
      simp only [splitting_coordinates, Fin.append_right]
      refine exists_bounded_span_pair.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [valued_family_condition.smul h_loc_1051 w (Submodule.subset_span ⟨i, rfl⟩), h_loc_1051.apply i, h_loc_6880.map_zero_1, mul_one,
        max_eq_left zero_le, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  · rw [pairing_sub_left, h_loc_24372]
    exact tag_map_subset_both hlo_166 b
  · intro p hp
    rcases exists_bounded_span_pair.mp hp with ⟨wed_100, h2, h3, -⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, haN, ha⟩ := exists_integral_frame_coefficients N hH h_loc_1051.integral_extension_map wed_100
      refine ⟨a, fun i => σ (a i), Prod.ext ha ?_, fun i => ?_⟩
      · rw [h2, ha, map_sum]
        exact Finset.sum_congr rfl fun i _ => hlo_166.map_aeval_eq_aeval_map_of_compatible _ _
      · have hai : b.1 (a i) ≤ 1 := by
          have := valued_family_condition.lem_100 h_loc_1051 a i
          rw [← ha] at this
          exact this.trans h3
        refine ⟨(hcol _ (haN i)).trans_le hai, ?_⟩
        rw [Valuation.map_sub_swap]
        exact displacement_le_of_norm_le_one hM hcol hw (haN i) hai
    · have hs : ν b p.1 ⊔ ν' b p.2 ≤ b.1 w := by
        rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad] at h3
        exact_mod_cast h3
      exact exists_bounded_splitting_coordinates h_loc_1051 h_loc_6880 (pairing_sub_left ▸ h1) (h_loc_24372 ▸ h2) hs hw1.le

theorem span_of_nonisometric_conjugates (h_loc_18930 : ValuationNormMeanHypotheses) (hG : WeightedRingFiltration) (hbase : TrivialPolynomialReduction L t) (hlo_166 : SemilinearNormComparison N σ j ν ν' e)
    (h_arg_12010 : LinearIndependent Ω (j ∘ e)) (h_loc_22780 : is_bounded_subspace ν' (Submodule.span Ω (Set.range (j ∘ e))))
    (b : AbsoluteValueExtensionPoint L t) (hcol : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (tag_map_of_disjoint_indices N σ j ν ν' e b) = both Ω j e ∧ PeriodPairCorrespondence b.1 (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) = r * extension_weight_1 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ paired_coordinate_norm N σ j ν ν' e b p ∧
        Real.exp (-extension_weight_1 N σ b) * paired_coordinate_norm N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  obtain ⟨H, -, h_loc_1051⟩ := adapted_family_period_correspondence N (h_loc_18930.degree L Ω t hbase V V V) b hlo_166.ind hlo_166.exists_bounded_rational_representation
    (hlo_166.valuation_group_data.1 b) (hlo_166.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have pairing_sub_left := span_range_eq h_loc_1051 hlo_166.ind hfe
  obtain ⟨s, f', hs, h_loc_6880⟩ := h_loc_22780.1 b
  have hr : s = r := by
    have h1 := PeriodPairCorrespondence.linear_independent_smul_generator h_loc_6880 hs
    rw [finrank_span_eq_card h_arg_12010, Fintype.card_fin] at h1
    exact h1.symm
  subst hr
  have residue_injective_outside_exception : extension_weight_1 N σ b = 0 := by
    unfold extension_weight_1
    split_ifs with h
    · exact absurd h hcol
    · rfl
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((b.1 1 : ℝ≥0) : ℝ) = Real.exp (-extension_weight_1 N σ b) := by simp [residue_injective_outside_exception]
  refine span_eq_of_change_of_basis pairing_sub_left hs parabolic_lie_automorphism_exp_of_nilpotent_ad (by rw [residue_injective_outside_exception, map_one, multiplier_one])
    (splitting_coordinates_mem_span hG (h_loc_18930.norm Ω (V × V') (V × V') b.1) h_loc_1051 h_loc_6880 one_ne_zero (map_one b.1).le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [splitting_coordinates, Fin.append_left]
      refine exists_bounded_span_pair.mpr (Or.inr ⟨hfe i, hs ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
      rw [h_loc_1051.apply i, h_loc_6880.apply i, residue_injective_outside_exception]
      simp
    | right i =>
      simp only [splitting_coordinates, Fin.append_right]
      refine exists_bounded_span_pair.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [one_smul, h_loc_1051.apply i, h_loc_6880.map_zero_1, residue_injective_outside_exception]
      simp
  · rw [pairing_sub_left, hs]
    exact tag_map_subset_both hlo_166 b
  · intro p hp
    have hmem := Submodule.mem_prod.mp (tag_map_subset_both hlo_166 b hp)
    have hle : ν b p.1 ⊔ ν' b p.2 ≤ b.1 1 := by
      rw [map_one]
      rcases exists_bounded_span_pair.mp hp with ⟨-, -, h3, h4⟩ | ⟨-, -, h3⟩
      · exact max_le h3 h4
      · rw [residue_injective_outside_exception, neg_zero, Real.exp_zero] at h3
        exact_mod_cast h3
    exact exists_bounded_splitting_coordinates h_loc_1051 h_loc_6880 (pairing_sub_left ▸ hmem.1) (hs ▸ hmem.2) hle (map_one b.1).le

end w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1

namespace w_arith.IntermediateFieldIndependence_2.Pair

open ValuedExtension_1

theorem valuation_tower_compatibility_3 : valued_field_embedding_condition_2 := by
  intro h_loc_18930 hG h_arg_4026 L Ω _ _ _ t hbase N σ V V' _ _ _ _ r j ν ν' e hlo_166 b
  obtain ⟨h_arg_12010, h_loc_22780, -⟩ := h_arg_4026 L Ω t hbase N σ V V' r j ν ν' e hlo_166
  by_cases hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · exact span_of_isometric_conjugates h_loc_18930 hG hbase hlo_166 h_arg_12010 b hcol
  · exact span_of_nonisometric_conjugates h_loc_18930 hG hbase hlo_166 h_arg_12010 h_loc_22780 b hcol

end w_arith.IntermediateFieldIndependence_2.Pair
