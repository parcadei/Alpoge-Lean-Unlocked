module

public import P.ValCombineDigits_M82504
import P.ExistsBoundAfterMatrixMap_M59365
import P.IndepCoordRestrict_M21759
import P.WeightedProductMap_M63307
import P.SumCharacterEqJointCondition_M70864
import P.BoundedMultiplierOfCellBounds_M26407
import P.AdjointRelationOfTraceSqEq_M88747
import P.DisjointAverageNormDistBounds_M28661
import P.BoundedParameterSetOfLoc_M68071
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.FinsetSumCharacterCongr_M81169
import P.ExistsUniformTraceBound_M30734
import P.FiniteCoordinateStabilizerFinite_M94947
import P.ExistsColumnChoiceForDetProduct_M70893
import P.MatrixFamilyPairingComm_M10674
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.LogarithmicResidueSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace ResidueDistribution_1

variable {w : com_125.FlatUltrafilterModel}

theorem bounded_filtration_map_nnreal_smul {Γ : Type} (X : characteristic_locus → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    filtration_level_condition_bounded_filtration_map X (K • z) = K • filtration_level_condition_bounded_filtration_map X z := by
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) X
  have hp := closed_cone_projection_spec hc.1 hc.2 z
  refine FiniteWeights_9.projection_eq_of_optimality hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [bilinear_form_smul_left, bilinear_form_smul_left]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [gauss_valuation_smul, bilinear_form_smul_invariant, show filtration_level_condition_bounded_filtration_map X z = Had_100.proj {y | bou_100 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem push_eq_of_joint_agreement {Γ Φ : Type} [Fintype Γ] [Fintype Φ] {y y' : Inv_100 w (Γ × Φ)} (X : characteristic_locus → Γ)
    (h : ∀ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 X U) → y.Y (exi_114 X U) = y'.Y (exi_114 X U)) :
    (FiniteIndexData.push y).Y X = (FiniteIndexData.push y').Y X := by
  show FiniteIndexData.siegel_family_projection y X = FiniteIndexData.siegel_family_projection y' X
  unfold FiniteIndexData.siegel_family_projection
  split_ifs with h1
  · rw [h _ h1.choose_spec]
  · rfl

theorem exists_joint_uniformization {Γ Φ : Type} [Fintype Γ] [Fintype Φ] [Nonempty Φ] {X : characteristic_locus → Γ}
    (hX : siegel_uniformization_1 X) : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 X U) := by
  obtain ⟨U, hU, hi⟩ := exists_independent_subset_rank_bound Φ hX.1
  exact ⟨U, uniform_pair_iff.2 ⟨hX, hU, hi.symm⟩⟩

theorem digit_pair_cast {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (((polynomial_matrix_induction_step n j p).val : ℕ) : ZMod (2 ^ n)) = p.1 := by
  rw [val_combine_digits hnj, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem digit_pair_div {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (polynomial_matrix_induction_step n j p).val / 2 ^ n = p.2.val := by
  have hP : 0 < 2 ^ n := by positivity
  rw [val_combine_digits hnj, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]

def exists_geometric_bound_of_generators {n j : ℕ} (hnj : n ≤ j) (θ ρ : ℝ≥0) (F : Inv_100 w (ZMod (2 ^ j))) :
    Inv_100 w (ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :=
  FiniteIndexData.square_corner_bounds_map ρ Prod.snd
    (FiniteIndexData.exi_108 _ (FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective _ (polynomial_matrix_step_bijective hnj))) (Inv_100.smul θ F))

theorem dyadic_filtration_dist_bound {sc : RationalUltrascale} {j : ℕ} (hj : sc.n ≤ j) (F : Inv_100 w (ZMod (2 ^ j))) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ B : characteristic_locus → ZMod (2 ^ j), siegel_uniformization_1 B →
      dist (filtration_level_condition_bounded_filtration_map (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (F.Y B ⊞₂ (sc.T ^ 2).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (B o).val / 2 ^ sc.n))
        (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    FiniteIndexData.SquareCornerBounds (FiniteIndexData.push (exists_geometric_bound_of_generators hj θ (θ * (sc.T ^ 2).toNNReal) F)) (Inv_100.differential_height_data_of_coordinates_2 θ) (θ * Real.sqrt E) := by
  intro A hA
  have hex := exists_joint_uniformization (Φ := ZMod (2 ^ (j - sc.n))) hA
  have hU : siegel_uniformization_1 (exi_114 A hex.choose) := hex.choose_spec
  have h_loc_12400 : (FiniteIndexData.push (exists_geometric_bound_of_generators hj θ (θ * (sc.T ^ 2).toNNReal) F)).Y A =
      filtration_level_condition_bounded_filtration_map A ((exists_geometric_bound_of_generators hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (exi_114 A hex.choose)) := by
    show FiniteIndexData.siegel_family_projection _ A = _
    rw [FiniteIndexData.siegel_family_projection, dif_pos hex]
  have hB : siegel_uniformization_1 fun o => polynomial_matrix_induction_step sc.n j (A o, hex.choose o) :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective _ (polynomial_matrix_step_bijective hj))) _ hU
  have hei_109 : (fun o => ((polynomial_matrix_induction_step sc.n j (A o, hex.choose o)).val : ZMod (2 ^ sc.n))) = A :=
    funext fun o => digit_pair_cast hj (A o, hex.choose o)
  have h_loc_13721 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (polynomial_matrix_induction_step sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction hex.choose := by
    have e : (fun o => (polynomial_matrix_induction_step sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) = fun o => (hex.choose o).val :=
      funext fun o => digit_pair_div hj (A o, hex.choose o)
    rw [e]
    exact valuation_matrix_eq_of_same_fibers (fun _ _ h => congrArg ZMod.val h) (fun _ _ h => ZMod.val_injective _ h)
  have h1 := htop _ hB
  rw [hei_109, h_loc_13721] at h1
  have hY : (exists_geometric_bound_of_generators hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (exi_114 A hex.choose) =
      θ • (F.Y (fun o => polynomial_matrix_induction_step sc.n j (A o, hex.choose o)) ⊞₂
        (sc.T ^ 2).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction hex.choose) := by
    rw [smul_metric_cone_box, ← mul_smul]
    rfl
  rw [h_loc_12400, hY, bounded_filtration_map_nnreal_smul]
  show dist (θ • _) (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ≤ _
  rw [MetricCone.dist_smul_smul_1]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

def exists_embedding_tensor_retraction {sc : RationalUltrascale} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i) (θ ρ : ℝ≥0)
    (F : ∀ i, Inv_100 w (ZMod (2 ^ k i))) :
    ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (2 ^ sc.n) × ZMod (2 ^ (k α.2 - sc.n))) :=
  fun α => exists_geometric_bound_of_generators (hk α.2) θ ρ (F α.2)

theorem sqrt_sum_const_sq_2 {σ : Type} [Fintype σ] (θ : ℝ≥0) (E : ℝ) :
    Real.sqrt (∑ _α : σ, ((θ : ℝ) * Real.sqrt E) ^ 2) = θ * Real.sqrt (Fintype.card σ * E) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hE : 0 ≤ E
  · rw [mul_pow, Real.sq_sqrt hE, ← mul_assoc, mul_comm (Fintype.card σ : ℝ), mul_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg θ)]
  · push_neg at hE
    have h2 : (Fintype.card σ : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE.le
    rw [Real.sqrt_eq_zero'.2 hE.le, Real.sqrt_eq_zero'.2 h2]
    simp

end ResidueDistribution_1

theorem dyadic_uniformization_family {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i)
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.InvariantPairApproximation sc (2 ^ k i) a) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ i, ∀ B : characteristic_locus → ZMod (2 ^ k i), siegel_uniformization_1 B →
      dist (filtration_level_condition_bounded_filtration_map (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          ((J i).Y B ⊞₂ (sc.T ^ 2).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (B o).val / 2 ^ sc.n))
        (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    FiniteIndexData.SquareCornerBounds
      (FiniteIndexData.push (FiniteIndexData.add
        (FiniteIndexData.exi_108 (subspace_top_equiv (κ := κ) hk) (FiniteIndexData.uniform_fibers_of_equiv (subspace_top_equiv (κ := κ) hk))
          (Inv_100.smul θ (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100)))
        (FiniteIndexData.square_corner_bounds_map (θ * (sc.T ^ 2).toNNReal) Prod.snd FiniteIndexData.exists_bounded_local_ideal_expansion)))
      (Inv_100.differential_height_data_of_coordinates_2 θ) (θ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m) * E)) := by
  have hN := FiniteIndexData.SquareCornerBounds.wei_100 (F := fun α => FiniteIndexData.push (ResidueDistribution_1.exists_embedding_tensor_retraction (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal)
      (fun i => (J i).toEquivariantApproximation.toInv_100) α))
    (F' := fun _ : NormalizedWeightCoordinates κ m => Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := ZMod (2 ^ sc.n)) θ)
    fun α => ResidueDistribution_1.dyadic_filtration_dist_bound (hk α.2) _ θ (htop α.2)
  rw [ResidueDistribution_1.sqrt_sum_const_sq_2] at hN
  intro X hX
  obtain ⟨h_loc_2770, h_loc_15161⟩ := (joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX
  have hR : (Inv_100.differential_height_data_of_coordinates_2 (w := w) θ).Y X =
      (Inv_100.wei_100 fun _ : NormalizedWeightCoordinates κ m => Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := ZMod (2 ^ sc.n)) θ).Y X := by
    show θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = prime_power_fiber_scaling_finset_sum Finset.univ fun α => θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => X o α
    rw [← PrimeLocalAnalysis.smul_finset_sum_character, com_125.sum_character_eq_joint_condition w.A h_loc_15161 fun α => (h_loc_2770 α).1]
  rw [ResidueDistribution_1.push_eq_of_joint_agreement (y' := FiniteIndexData.exi_108 FiniteIndexData.prod_fun_equiv (FiniteIndexData.uniform_fibers_of_equiv FiniteIndexData.prod_fun_equiv)
      (Inv_100.wei_100 (ResidueDistribution_1.exists_embedding_tensor_retraction (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal) fun i => (J i).toEquivariantApproximation.toInv_100))) X ?_,
    FiniteIndexData.push_weighted_product_apply _ X hX, hR]
  · exact hN X hX
  intro U hU
  have hV : siegel_uniformization_1 fun o => FiniteIndexData.prod_fun_equiv (exi_114 X U o) :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv FiniteIndexData.prod_fun_equiv) _ hU
  have hlo_105 : siegel_uniformization_1 U := (uniform_pair_iff.1 hU).2.1
  obtain ⟨-, h_loc_24473⟩ := (joint_iff_marginals_and_independence (E := fun α o => U o α)).1 hlo_105
  have hP := ModularAverages.weighted_product_map
    (fun α : NormalizedWeightCoordinates κ m => FiniteIndexData.exi_108 _ (FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective _ (polynomial_matrix_step_bijective (hk α.2))))
      (Inv_100.smul θ (J α.2).toEquivariantApproximation.toInv_100))
    (fun _ => Prod.snd) (θ * (sc.T ^ 2).toNNReal) _ hV h_loc_24473
  refine Eq.trans ?_ hP.symm
  change (θ • Inv_100.evaluate_siegel_family _ _) ⊞₂ ((0 : w.A.M.F) ⊞₂ (θ * (sc.T ^ 2).toNNReal) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction _) = _
  rw [zero_box_add_1]
  unfold Inv_100.evaluate_siegel_family
  rw [PrimeLocalAnalysis.smul_finset_sum_character]
  rfl

end ExtendedRiemannHypothesis_1.Filter.LogarithmicResidueSums
