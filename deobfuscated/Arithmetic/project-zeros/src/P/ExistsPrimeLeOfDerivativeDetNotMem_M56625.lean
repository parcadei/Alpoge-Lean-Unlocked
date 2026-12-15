module

public import P.LeSuccIterateOfAbsLe_M19124
public import P.SquareCornerBounds_M08298
public import P.IndepCoordRestrict_M21759
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.UniformizationCoord_M01095
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.DisjointAverageNormDistBounds_M28661
public import P.BoundedAndZeroSmul_M44795
public import P.FiniteCoordinateStabilizerFinite_M94947
public import P.MatrixFamilyPairingComm_M10674
public import P.LieRepresentationOfAdjointGeneration_M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

def up {κ m k : ℕ} (global_bound_of_local_estimates_1 : k ≤ m) (β : NormalizedWeightCoordinates κ k) : NormalizedWeightCoordinates κ m :=
  (β.1, ⟨β.2, Nat.lt_of_lt_of_le β.2.isLt (Nat.succ_le_succ global_bound_of_local_estimates_1)⟩)

section Helpers

variable {w : com_125.FlatUltrafilterModel} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q']

private def exists_prime_le_of_derivative_det_not_mem (α : NormalizedWeightCoordinates κ m) (h : (α.2 : ℕ) ≤ k) : NormalizedWeightCoordinates κ k := (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩)

private theorem up_injective_1 (global_bound_of_local_estimates_1 : k ≤ m) : Function.Injective (up (κ := κ) global_bound_of_local_estimates_1) := by
  intro i j hij
  simp only [up, Prod.mk.injEq, Fin.mk.injEq] at hij
  exact Prod.ext hij.1 (Fin.ext hij.2)

private def bounded_indices_equiv_normalized_weights (global_bound_of_local_estimates_1 : k ≤ m) : {α : NormalizedWeightCoordinates κ m // (α.2 : ℕ) ≤ k} ≃ NormalizedWeightCoordinates κ k where
  toFun a := exists_prime_le_of_derivative_det_not_mem a.1 a.2
  invFun β := ⟨up global_bound_of_local_estimates_1 β, Nat.lt_succ_iff.mp β.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem uniform_comp_injective (global_bound_of_local_estimates_1 : k ≤ m) {R : characteristic_locus → (NormalizedWeightCoordinates κ m → ZMod q')} (hR : siegel_uniformization_1 R) :
    siegel_uniformization_1 fun o β => R o (up global_bound_of_local_estimates_1 β) := by
  have h := siegel_uniformization_comp_equiv hR ((Equiv.piEquivPiSubtypeProd (fun α : NormalizedWeightCoordinates κ m => (α.2 : ℕ) ≤ k)
    fun _ => ZMod q').trans (Equiv.prodCongr (Equiv.arrowCongr (bounded_indices_equiv_normalized_weights global_bound_of_local_estimates_1) (Equiv.refl _)) (Equiv.refl _)))
  exact siegel_uniformization_fst_of_prod_1 (E' := fun o (a : {α : NormalizedWeightCoordinates κ m // ¬ (α.2 : ℕ) ≤ k}) => R o a.1) h

private def residue_fst (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem padic_coefficient_modulus (n m : ℕ) [NeZero n] [NeZero m] : padic_coefficient_condition (residue_fst n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // residue_fst n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [residue_fst]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [residue_fst] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def zmod_pair_shear_equiv (n m : ℕ) : ZMod n × ZMod m ≃ ZMod n × ZMod m where
  toFun p := (p.1 - ((p.2.val : ℕ) : ZMod n), p.2)
  invFun p := (p.1 + ((p.2.val : ℕ) : ZMod n), p.2)
  left_inv p := Prod.ext (sub_add_cancel _ _) rfl
  right_inv p := Prod.ext (add_sub_cancel_right _ _) rfl

private theorem bounded_filtration_map_nnreal_smul {Γ : Type} (Z : characteristic_locus → Γ) (c : ℝ≥0) (z : w.A.M.F) : filtration_level_condition_bounded_filtration_map Z (c • z) = c • filtration_level_condition_bounded_filtration_map Z z := by
  have hp := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 z
  have hp1 : bou_100 Z (filtration_level_condition_bounded_filtration_map Z z) := hp.1
  have hp2 : matrix_family_bilinear_form z (filtration_level_condition_bounded_filtration_map Z z) = isi_100 (filtration_level_condition_bounded_filtration_map Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, bou_100 Z u → matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map Z z) u := fun u hu => hp.2.2.1 u hu
  refine FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul c _ hp1)
    (fun v wed_100 => ?_) ?_
  · rw [MetricCone.bilinear_form_smul_left, MetricCone.bilinear_form_smul_left]
    exact mul_le_mul_of_nonneg_left (hp3 v wed_100) (NNReal.coe_nonneg c)
  · rw [MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_invariant, hp2]
    exact le_of_eq (by ring)

private theorem bounded_add_assoc {Γ Δ : Type} {L : characteristic_locus → Γ} {L' : characteristic_locus → Δ} (h_mem_1872 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hxL : bou_100 L x) (hy : bou_100 L' y) (hy' : bou_100 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : mem_polar_cone_1 (0 : w.A.M.F) := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.projection_eq_zero_of_galois])
  have h_loc_13379 : mem_polar_cone_1 (x ⊞₂ 0) := by rw [box_zero_eq_top]; exact mem_polar_cone_of_action_eq_zero hx
  have h := (polar_cone_of_indep (W := w.A.toNormalizedMeasureAction) h_mem_1872 (mem_polar_cone_of_action_eq_zero hx) i0 h_loc_13379 hxL (PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero L) hy hy').2.2
  simpa only [zero_box_add_1, box_zero_eq_top] using h

private def invariant_residue_pair (lam c' : ℝ≥0) (F : NormalizedWeightCoordinates κ m → Inv_100 w (ZMod Q)) (G : NormalizedWeightCoordinates κ k → Inv_100 w (ZMod q'))
    (α : NormalizedWeightCoordinates κ m) : Inv_100 w (ZMod Q × ZMod q') :=
  if h : (α.2 : ℕ) ≤ k then
    FiniteIndexData.add (FiniteIndexData.exi_108 (residue_fst Q q') (padic_coefficient_modulus Q q') (F α))
      (FiniteIndexData.add (FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition (Inv_100.differential_height_data_of_coordinates_2 lam))
        (FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition (Inv_100.smul c' (G (exists_prime_le_of_derivative_det_not_mem α h)))))
  else FiniteIndexData.exi_108 Prod.fst FiniteIndexData.fst_satisfies_prime_condition (F α)

private theorem normalized_weight_residue_estimate (global_bound_of_local_estimates_1 : k ≤ m) (lam c' : ℝ≥0) {F H : NormalizedWeightCoordinates κ m → Inv_100 w (ZMod Q)}
    {G : NormalizedWeightCoordinates κ k → Inv_100 w (ZMod q')} {e : NormalizedWeightCoordinates κ m → ℝ}
    (hei_109 : ∀ (β : NormalizedWeightCoordinates κ k) (Z : characteristic_locus → ZMod Q) (X' : characteristic_locus → ZMod q'), siegel_uniformization_1 (fun o => (Z o, X' o)) →
      dist (filtration_level_condition_bounded_filtration_map Z (((F (up global_bound_of_local_estimates_1 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) ((H (up global_bound_of_local_estimates_1 β)).Y Z) ≤ e (up global_bound_of_local_estimates_1 β))
    (h_loc_13721 : ∀ α : NormalizedWeightCoordinates κ m, k < (α.2 : ℕ) → FiniteIndexData.SquareCornerBounds (F α) (H α) (e α)) (α : NormalizedWeightCoordinates κ m) :
    FiniteIndexData.SquareCornerBounds (FiniteIndexData.push (invariant_residue_pair lam c' F G α)) (H α) (e α) := by
  intro Z int_109
  obtain ⟨X', hX', h_loc_10636⟩ := exists_independent_subset_rank_bound (ZMod q') int_109.1
  have h_loc_11117 : siegel_uniformization_1 (exi_114 Z X') := uniform_pair_iff.2 ⟨int_109, hX', h_loc_10636.symm⟩
  rw [FiniteIndexData.push_family_apply_1 _ Z X' h_loc_11117]
  by_cases h : (α.2 : ℕ) ≤ k
  · have hL : siegel_uniformization_1 (exi_114 (fun o => Z o - ((X' o).val : ZMod Q)) X') := siegel_uniformization_comp_equiv h_loc_11117 (zmod_pair_shear_equiv Q q')
    obtain ⟨h_loc_4062, -, h_loc_11844⟩ := uniform_pair_iff.1 hL
    have com_102 : (invariant_residue_pair lam c' F G α).Y (exi_114 Z X') =
        ((F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G (exists_prime_le_of_derivative_det_not_mem α h)).Y X') ⊞₂
          lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' := by
      unfold invariant_residue_pair
      rw [dif_pos h]
      show (F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂
        (lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂ c' • (G (exists_prime_le_of_derivative_det_not_mem α h)).Y X') = _
      rw [binary_sum_comm (lam • _) (c' • _)]
      exact (bounded_add_assoc h_loc_11844 ((F α).mean _ h_loc_4062) ((F α).fix _ h_loc_4062)
        ((Inv_100.smul c' (G (exists_prime_le_of_derivative_det_not_mem α h))).fix X' hX') ((Inv_100.differential_height_data_of_coordinates_2 lam).fix X' hX')).symm
    rw [com_102]
    exact hei_109 (exists_prime_le_of_derivative_det_not_mem α h) Z X' h_loc_11117
  · have com_102 : (invariant_residue_pair lam c' F G α).Y (exi_114 Z X') = (F α).Y Z := by
      unfold invariant_residue_pair
      rw [dif_neg h]
      rfl
    rw [com_102, WeightFiltrationSplitting.filtration_map_eq_self ((F α).fix Z int_109)]
    exact h_loc_13721 α (by omega) Z int_109

private def exists_finite_field_reduction (global_bound_of_local_estimates_1 : k ≤ m) (F : NormalizedWeightCoordinates κ m → Inv_100 w (ZMod Q)) (X : characteristic_locus → NormalizedWeightCoordinates κ m → ZMod Q)
    (R : characteristic_locus → NormalizedWeightCoordinates κ m → ZMod q') (α : NormalizedWeightCoordinates κ m) : w.A.M.F :=
  if (α.2 : ℕ) ≤ k then (F α).Y (fun o => X o α - (((R o α).val : ℕ) : ZMod Q)) else (F α).Y fun o => X o α

private def residue_coordinate_element (global_bound_of_local_estimates_1 : k ≤ m) (lam c' : ℝ≥0) (G : NormalizedWeightCoordinates κ k → Inv_100 w (ZMod q')) (R : characteristic_locus → NormalizedWeightCoordinates κ m → ZMod q')
    (β : NormalizedWeightCoordinates κ k) : w.A.M.F :=
  lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => R o (up global_bound_of_local_estimates_1 β)) ⊞₂ c' • (G β).Y fun o => R o (up global_bound_of_local_estimates_1 β)

private def weight_coordinate_observable (global_bound_of_local_estimates_1 : k ≤ m) (lam c' : ℝ≥0) (G : NormalizedWeightCoordinates κ k → Inv_100 w (ZMod q')) (R : characteristic_locus → NormalizedWeightCoordinates κ m → ZMod q')
    (α : NormalizedWeightCoordinates κ m) : w.A.M.F :=
  if h : (α.2 : ℕ) ≤ k then residue_coordinate_element global_bound_of_local_estimates_1 lam c' G R (exists_prime_le_of_derivative_det_not_mem α h) else 0

private theorem filtration_estimate_of_indep (global_bound_of_local_estimates_1 : k ≤ m) (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    (F : NormalizedWeightCoordinates κ m → Inv_100 w (ZMod Q)) (G : NormalizedWeightCoordinates κ k → Inv_100 w (ZMod q'))
    (X : characteristic_locus → NormalizedWeightCoordinates κ m → ZMod Q) (R : characteristic_locus → NormalizedWeightCoordinates κ m → ZMod q') (hV : siegel_uniformization_1 fun o α => (X o α, R o α))
    (hU : siegel_uniformization_1 fun o β => R o (up global_bound_of_local_estimates_1 β)) :
    (FiniteIndexData.exi_108 (split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q') (FiniteIndexData.uniform_fibers_of_equiv _)
      (pair_weight_coordinates (Inv_100.smul c (Inv_100.wei_100 F)) (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 a) (Inv_100.smul b (Inv_100.wei_100 G))))).Y
        (exi_114 X fun o β => R o (up global_bound_of_local_estimates_1 β)) =
      c • (Inv_100.wei_100 (invariant_residue_pair lam c' F G)).Y fun o α => (X o α, R o α) := by
  obtain ⟨h_loc_10340, h_ne_5⟩ := (joint_iff_marginals_and_independence (E := fun α o => (X o α, R o α))).1 hV
  obtain ⟨hlo_105, h_loc_24473⟩ := (joint_iff_marginals_and_independence (E := fun β o => R o (up global_bound_of_local_estimates_1 β))).1 hU
  have hC := fun α : NormalizedWeightCoordinates κ m => box_cone_of_observable w.A (fun o => (X o α, R o α))
  have h_loc_7275 : ∀ α, siegel_uniformization_1 fun o => R o α := fun α => uniformization_right (h_loc_10340 α)
  have h_loc_20584 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α => siegel_uniformization_fst_of_prod_1 (h_loc_10340 α)
  have h_loc_6245 : ∀ α o, ((((lift_weight_function (m := m) k fun β => (((R o (up global_bound_of_local_estimates_1 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q) =
      if (α.2 : ℕ) ≤ k then (((R o α).val : ℕ) : ZMod Q) else 0 := by
    intro α o
    unfold lift_weight_function
    split_ifs with h
    · exact Int.cast_natCast _
    · exact Int.cast_zero
  have hf : (fun α => (F α).Y fun o => X o α -
      ((((lift_weight_function (m := m) k fun β => (((R o (up global_bound_of_local_estimates_1 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) = exists_finite_field_reduction global_bound_of_local_estimates_1 F X R := by
    funext α
    unfold exists_finite_field_reduction
    split_ifs with h
    · congr 1; funext o; rw [h_loc_6245, if_pos h]
    · congr 1; funext o; rw [h_loc_6245, if_neg h, sub_zero]
  have h_mem_2149 : ∀ α, exists_finite_field_reduction global_bound_of_local_estimates_1 F X R α ∈ parameter_fiber_set w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold exists_finite_field_reduction
    split_ifs with h
    · have hS : siegel_uniformization_1 fun o => residue_fst Q q' (X o α, R o α) :=
        FiniteIndexData.uniformization_comp_1 (padic_coefficient_modulus Q q') _ (h_loc_10340 α)
      exact ⟨bou_100.mono ((F α).fix _ hS) (fun ω ω' h => congrArg (residue_fst Q q') h), (F α).mean _ hS⟩
    · exact ⟨bou_100.mono ((F α).fix _ (h_loc_20584 α)) (fun ω ω' h => congrArg Prod.fst h), (F α).mean _ (h_loc_20584 α)⟩
  have h_mem_549 : ∀ α, weight_coordinate_observable global_bound_of_local_estimates_1 lam c' G R α ∈ parameter_fiber_set w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold weight_coordinate_observable
    split_ifs with h
    · have h_loc_17884 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => R o α) ∈ parameter_fiber_set w.A (fun o => (X o α, R o α)) :=
        ⟨bou_100.mono (bounded_parameter_set_of_loc (h_loc_7275 α).1) (fun ω ω' h => congrArg Prod.snd h), FiniteIndexData.projection_coloring_eq_zero_2 _ (h_loc_7275 α).1⟩
      have hG : (G (exists_prime_le_of_derivative_det_not_mem α h)).Y (fun o => R o α) ∈ parameter_fiber_set w.A (fun o => (X o α, R o α)) :=
        ⟨bou_100.mono ((G _).fix _ (h_loc_7275 α)) (fun ω ω' h => congrArg Prod.snd h), (G _).mean _ (h_loc_7275 α)⟩
      exact (hC α).box _ ((hC α).smul lam _ h_loc_17884) _ ((hC α).smul c' _ hG)
    · exact ⟨FiniteIndexData.bounded_parameter_set_zero_2 _, FiniteIndexData.projection_zero⟩
  have h1 : prime_power_fiber_scaling_finset_sum Finset.univ (residue_coordinate_element global_bound_of_local_estimates_1 lam c' G R) = prime_power_fiber_scaling_finset_sum Finset.univ (weight_coordinate_observable global_bound_of_local_estimates_1 lam c' G R) := by
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar h_ne_5 (x := weight_coordinate_observable global_bound_of_local_estimates_1 lam c' G R)
      fun α => ⟨mem_polar_cone_of_action_eq_zero (h_mem_549 α).2, (h_mem_549 α).1⟩
    have e1 := metric_cone_finite_family_bound hK (weight_coordinate_observable global_bound_of_local_estimates_1 lam c' G R) hmem (up global_bound_of_local_estimates_1) Finset.univ
      fun i _ j _ hij => up_injective_1 global_bound_of_local_estimates_1 hij
    have e2 := finset_difference_induction hK (weight_coordinate_observable global_bound_of_local_estimates_1 lam c' G R) hmem _ Finset.univ (Finset.univ.image (up global_bound_of_local_estimates_1)) rfl
      (Finset.subset_univ _) fun α _ hα => by
        unfold weight_coordinate_observable
        rw [dif_neg]
        intro h
        exact hα (Finset.mem_image.2 ⟨exists_prime_le_of_derivative_det_not_mem α h, Finset.mem_univ _, rfl⟩)
    rw [e2, ← e1]
    congr 1
    funext β
    unfold weight_coordinate_observable
    rw [dif_pos (show ((up global_bound_of_local_estimates_1 β).2 : ℕ) ≤ k from Nat.lt_succ_iff.mp β.2.isLt)]
    rfl
  have h2 : lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o β => R o (up global_bound_of_local_estimates_1 β)) ⊞₂
      c' • prime_power_fiber_scaling_finset_sum Finset.univ (fun β => (G β).Y fun o => R o (up global_bound_of_local_estimates_1 β)) = prime_power_fiber_scaling_finset_sum Finset.univ (residue_coordinate_element global_bound_of_local_estimates_1 lam c' G R) := by
    have h_loc_24323 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o β => R o (up global_bound_of_local_estimates_1 β)) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun β => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => R o (up global_bound_of_local_estimates_1 β) :=
      (sum_character_eq_joint_condition w.A h_loc_24473 fun β => (hlo_105 β).1).symm
    rw [h_loc_24323, PrimeLocalAnalysis.smul_finset_sum_character, PrimeLocalAnalysis.smul_finset_sum_character]
    exact (dist_character_sum_le_1 w.A h_loc_24473
      (fun β => (box_cone_of_observable w.A _).smul lam _ ⟨bounded_parameter_set_of_loc (hlo_105 β).1, FiniteIndexData.projection_coloring_eq_zero_2 _ (hlo_105 β).1⟩)
      (fun β => (box_cone_of_observable w.A _).smul c' _ ⟨(G β).fix _ (hlo_105 β), (G β).mean _ (hlo_105 β)⟩)).2
  have h3 := (dist_character_sum_le_1 w.A h_ne_5 h_mem_2149 h_mem_549).2
  have h4 : (fun α => exists_finite_field_reduction global_bound_of_local_estimates_1 F X R α ⊞₂ weight_coordinate_observable global_bound_of_local_estimates_1 lam c' G R α) =
      fun α => (invariant_residue_pair lam c' F G α).Y fun o => (X o α, R o α) := by
    funext α
    unfold exists_finite_field_reduction weight_coordinate_observable invariant_residue_pair
    split_ifs with h
    · rfl
    · rw [box_zero_eq_top]; rfl
  show c • prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (F α).Y fun o => X o α -
      ((((lift_weight_function (m := m) k fun β => (((R o (up global_bound_of_local_estimates_1 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) ⊞₂
      (a • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o β => R o (up global_bound_of_local_estimates_1 β)) ⊞₂
        b • prime_power_fiber_scaling_finset_sum Finset.univ (fun β => (G β).Y fun o => R o (up global_bound_of_local_estimates_1 β))) = _
  rw [hf, ha, hb, mul_smul, mul_smul, ← smul_metric_cone_box, ← smul_metric_cone_box, h2, h1, h3, h4]
  rfl

end Helpers

theorem invariant_family_modulus_transfer {w : com_125.FlatUltrafilterModel} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (global_bound_of_local_estimates_1 : k ≤ m)
    (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    {F H : NormalizedWeightCoordinates κ m → Inv_100 w (ZMod Q)} {G : NormalizedWeightCoordinates κ k → Inv_100 w (ZMod q')} {e : NormalizedWeightCoordinates κ m → ℝ} (he : ∀ α, 0 ≤ e α)
    (hei_109 : ∀ (β : NormalizedWeightCoordinates κ k) (Z : characteristic_locus → ZMod Q) (X' : characteristic_locus → ZMod q'), siegel_uniformization_1 (fun o => (Z o, X' o)) →
      dist (filtration_level_condition_bounded_filtration_map Z (((F (up global_bound_of_local_estimates_1 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) ((H (up global_bound_of_local_estimates_1 β)).Y Z) ≤ e (up global_bound_of_local_estimates_1 β))
    (h_loc_13721 : ∀ α : NormalizedWeightCoordinates κ m, k < (α.2 : ℕ) → FiniteIndexData.SquareCornerBounds (F α) (H α) (e α)) :
    FiniteIndexData.SquareCornerBounds (normalized_coordinate_family (Inv_100.smul c (Inv_100.wei_100 F)) (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 a) (Inv_100.smul b (Inv_100.wei_100 G))))
      (Inv_100.smul c (Inv_100.wei_100 H)) (c * √(∑ α, e α ^ 2)) := by
  have hN := FiniteIndexData.SquareCornerBounds.smul c (FiniteIndexData.SquareCornerBounds.wei_100 fun α => normalized_weight_residue_estimate (F := F) (H := H) (G := G) global_bound_of_local_estimates_1 lam c' hei_109 h_loc_13721 α)
  intro X hX
  obtain ⟨R, hR, h_loc_10636⟩ := exists_independent_subset_rank_bound (NormalizedWeightCoordinates κ m → ZMod q') hX.1
  have hXR : siegel_uniformization_1 (exi_114 X R) := uniform_pair_iff.2 ⟨hX, hR, h_loc_10636.symm⟩
  have hV : siegel_uniformization_1 fun o α => (X o α, R o α) := siegel_uniformization_comp_equiv hXR FiniteIndexData.prod_fun_equiv
  have hU := uniform_comp_injective global_bound_of_local_estimates_1 hR
  have h_le_5808 : siegel_uniformization_1 (exi_114 X fun o β => R o (up global_bound_of_local_estimates_1 β)) :=
    uniform_pair_iff.2 ⟨hX, hU, Indep.mono h_loc_10636.symm (fun _ _ h => h) fun ω ω' h => by simp only [h]⟩
  have com_102 : (normalized_coordinate_family (Inv_100.smul c (Inv_100.wei_100 F)) (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 a) (Inv_100.smul b (Inv_100.wei_100 G)))).Y X =
      ((Inv_100.wei_100 fun α => FiniteIndexData.push (invariant_residue_pair lam c' F G α)).smul c).Y X := by
    show (FiniteIndexData.push _).Y X = c • (Inv_100.wei_100 fun α => FiniteIndexData.push (invariant_residue_pair lam c' F G α)).Y X
    rw [FiniteIndexData.push_family_apply_1 _ X _ h_le_5808, filtration_estimate_of_indep global_bound_of_local_estimates_1 c a b lam c' ha hb F G X R hV hU, bounded_filtration_map_nnreal_smul,
      ← FiniteIndexData.push_weighted_product_apply (invariant_residue_pair lam c' F G) X hX, FiniteIndexData.push_family_apply_1 _ X R hXR]
    rfl
  rw [com_102]
  exact hN X hX

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum
