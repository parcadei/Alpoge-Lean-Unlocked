module

public import P.ExistsIterateCloseToConstant_M86898
public import P.DifferentBound_M83818
public import P.UniformizationExtendCoordinate_M20626
public import P.WeightSequenceBounds_M17198
public import P.BilinearFormLowerBound_M42036
public import P.PolarFamilyComparison_M02951
public import P.FinsetSumMemCone_M52545
public import P.BoundedParameterSetAtZero_M21725

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem bounded_parameter_set_zero (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : w.W.M.F) :=
  fun g _ => pri_109 g

private theorem zero_mem_polar_cone_2 (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) : mem_polar_cone_1 (0 : w.W.M.F) :=
  com_125.Field.Quantitative_1.PlaceMass.zero_mem_polar_cone w

private theorem bilinear_zero_left {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} (x : w.W.M.F) : matrix_family_bilinear_form (0 : w.W.M.F) x = 0 := by
  simp [matrix_family_bilinear_form, isi_100, dist_comm]

theorem frame_error_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    |matrix_family_bilinear_form F.B (exists_iterate_close_to_constant F 0) - galois_weight_pairing_2 F.m' (E.frame_vanishing_and_independence F.v) (F.e 0)| ≤ E.sc.e * E.sc.T ^ 2 := by
  classical
  refine ⟨2, fun E h_loc_852 F => ?_⟩
  have nor_101 : 2 ≤ E.nat_matrix_to_real := h_loc_852.1
  have hc : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) nor_101
  have hm' : 1 ≤ F.m' := le_trans F.one_le_m F.nat_abs_le_level_bound
  have h_mem_1067 : galois_weight_type.power_series_evaluation_condition E.g F.m' (E.frame_vanishing_and_independence F.v) := fun τ => by
    obtain ⟨h1, h2, h3⟩ := F.exists_uniform_encoding_bounds.2.2.2.1 τ
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (le_trans F.nat_abs_le_level_bound hk)⟩, h2, h3⟩
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (E.frame_vanishing_and_independence F.v) :=
    ⟨hm', F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_mem_1067⟩
  have hte : ∀ j, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) := fun j =>
    ⟨hm', F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, FinitePlaceMeasure.weight_sequence_power_series_condition F j⟩
  have tan_101 : SmallRangeSequence E.w E.sc F.m' (F.S.N 0) := F.adm 0 (Nat.zero_le _)
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    have h1 := ((uniform_pair_iff.1 h).2.1)
    have h2 := (uniform_pair_iff.1 h1).1
    exact (joint_iff_marginals_and_independence (E := fun (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)))).1 h2 |>.1 ⟨0, by omega⟩
  have key : matrix_family_bilinear_form F.B (exists_iterate_close_to_constant F 0) = matrix_family_bilinear_form F.B (E.ℛ.pow_100 (F.e 0) (F.S.N 0) (F.X.X 0)) := by
    rcases Nat.eq_zero_or_pos F.r with hr | hr
    · have hS : F.S.r = 0 := F.r_eq.trans hr
      have h_loc_6512 : exists_iterate_close_to_constant F 0 = 0 := by
        have : IsEmpty (Fin F.S.r) := by rw [hS]; infer_instance
        simp [exists_iterate_close_to_constant, BlowupSequenceOpenCover.residue_family_element, Finset.univ_eq_empty, prime_power_fiber_scaling_finset_sum]
      have he : F.e 0 = 0 := FinitePlaceMeasure.weight_eq_zero_of_rank_le F (by omega)
      rw [h_loc_6512, he, E.ℛ.zero]
    · rw [FinitePlaceMeasure.different_bound F (k := 0) (transfer_of_algebraic_independent_images := 0) hr (Or.inl rfl)]
      set prepend_coordinate_pair : ∀ α : Option (FinitePlaceMeasure.Spec 0 F.S.r ⊕ Unit), characteristic_locus → mem_of_coordinate_extension E.w.D (F.S.N (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α)) :=
        fun α => FinitePlaceMeasure.integer_constraint_entry F 0 (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α) with h_loc_16121
      have blo_104 : siegel_uniformization_1 (fun o α => prepend_coordinate_pair α o) := by
        have h3 := FinitePlaceMeasure.uniformization_extend_coordinate F hr
        have hp := uniform_pair_iff.1 h3
        have hN := FinitePlaceMeasure.uniformization_pair_of_ne_1 F hr
        have hind := hp.2.2.mono (Y' := fun ω (γ : FinitePlaceMeasure.Spec 0 F.S.r ⊕ Unit) => FinitePlaceMeasure.weight_sequence_coordinate F 0 γ ω)
          (FiniteMeasureModels.random_variable_relation_refl _) (by
          intro ω ω' h
          have h1 : FinitePlaceMeasure.T₀ F 0 ω = FinitePlaceMeasure.T₀ F 0 ω' := congrArg Prod.fst h
          have h2 : F.X.X (0 + 1) ω = F.X.X (0 + 1) ω' := congrArg Prod.snd h
          funext γ
          beta_reduce
          rcases γ with (i | i) | ⟨⟩
          · exact i.elim0
          · rw [FinitePlaceMeasure.weight_sequence_coordinate_inl_inr]
            exact congrFun (congrArg Prod.snd h1) i
          · rw [FinitePlaceMeasure.weight_sequence_coordinate_inr]
            exact h2)
        have h_loc_7251 := uniform_pair_iff.2 ⟨hp.1, hN, hind⟩
        have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251
          (Equiv.piOptionEquivProd (β := fun α => mem_of_coordinate_extension E.w.D (F.S.N (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α)))).symm
        convert h using 2 with ω
        funext α
        cases α with
        | none =>
          simp only [h_loc_16121, FinitePlaceMeasure.integer_constraint_entry, FinitePlaceMeasure.localized_indicator_weight_sub_eq]
          rfl
        | some γ => rfl
      have hU : ∀ α, siegel_uniformization_1 (prepend_coordinate_pair α) := fun α => ((joint_iff_marginals_and_independence (E := prepend_coordinate_pair)).1 blo_104).1 α
      have hadm : ∀ α, SmallRangeSequence E.w E.sc F.m' (F.S.N (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α)) := fun α =>
        F.adm _ (FinitePlaceMeasure.indicator_index_le_rank F hr α)
      set y : ∀ α : Option (FinitePlaceMeasure.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        E.ℛ.pow_100 (F.e (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α)) (F.S.N (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α)) (prepend_coordinate_pair α) with hy
      set y' : ∀ α : Option (FinitePlaceMeasure.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        if α = none then F.B else 0 with hy'
      have h_le_6780 : prepend_coordinate_pair none = F.X.X 0 := by simp [h_loc_16121, FinitePlaceMeasure.integer_constraint_entry, FinitePlaceMeasure.localized_indicator_weight_sub_eq]
      have hB : F.B = prime_power_fiber_scaling_finset_sum Finset.univ y' := by
        rw [com_125.finset_sum_character_eq_single Finset.univ y' (j := none) (Finset.mem_univ _)]
        · simp [hy']
        · intro i _ hi; simp [hy', hi]
      have h_le_2894 : ∀ α, mem_polar_cone_1 (y α) := fun α => E.ℛ.preserved_under_nonneg_shift (prepend_coordinate_pair α) (hte _) (hadm α) (hU α)
      have definable_irreducible_chart_criterion : ∀ α, bou_100 (prepend_coordinate_pair α) (y α) := fun α => E.ℛ.fix (prepend_coordinate_pair α) (hte _) (hadm α) (hU α)
      have hBN : mem_polar_cone_1 F.B := E.ℛ.preserved_under_nonneg_shift (F.X.X 0) global_bound_of_local_estimates tan_101 h_loc_24386
      have automorphic_norm_condition_holds : bou_100 (prepend_coordinate_pair none) F.B := by rw [h_le_6780]; exact E.ℛ.fix (F.X.X 0) global_bound_of_local_estimates tan_101 h_loc_24386
      have h_loc_1155 : ∀ α, mem_polar_cone_1 (y' α) := fun α => by
        by_cases h : α = none
        · simp only [hy', h, if_true]; exact hBN
        · simp only [hy', h, if_false]; exact zero_mem_polar_cone_2 E.w
      have h_loc_21706 : ∀ α, bou_100 (prepend_coordinate_pair α) (y' α) := fun α => by
        by_cases h : α = none
        · subst h; simp only [hy', if_true]; exact automorphic_norm_condition_holds
        · simp only [hy', h, if_false]; exact bounded_parameter_set_zero E.w _
      have hsum := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 blo_104 y' y h_loc_1155 h_le_2894 h_loc_21706 definable_irreducible_chart_criterion
      have h_loc_4347 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α : Option (FinitePlaceMeasure.Spec 0 F.S.r ⊕ Unit) =>
          E.ℛ.pow_100 (F.e (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α)) (F.S.N (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α))
            (FinitePlaceMeasure.integer_constraint_entry F 0 (FinitePlaceMeasure.localized_indicator_weight_sub_eq 0 F.S.r α))) = prime_power_fiber_scaling_finset_sum Finset.univ y := rfl
      rw [h_loc_4347]
      conv_lhs => rw [hB]
      rw [hsum, Fintype.sum_option]
      have h_mem_588 : ∑ a : FinitePlaceMeasure.Spec 0 F.S.r ⊕ Unit, matrix_family_bilinear_form (y' (some a)) (y (some a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp only [hy', Option.some_ne_none, if_false]
        exact bilinear_zero_left _
      rw [h_mem_588, add_zero]
      simp only [hy', if_true, hy]
      rw [h_le_6780]
      rfl
  rw [key]
  exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound (R := E.ℛ) hc nor_101 global_bound_of_local_estimates (hte 0) tan_101 h_loc_24386

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7

end
