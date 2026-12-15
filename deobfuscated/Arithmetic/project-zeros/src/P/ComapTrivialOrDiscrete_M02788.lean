module

public import P.IntegralMatrixRealization_M20465
public import P.PairingPolynomialEqConstMul_M84403
public import P.WeightSequenceBounds_M17198
public import P.ExistsUniformTraceBound_M30734

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1 FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldVolume_4

theorem fold_box_mem {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X} (h : BoxCone 𝒦) {σ : Type}
    (u : σ → X) : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | a :: l, hl => h.box _ (hl a List.mem_cons_self) _
      (fold_box_mem h u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

section invariant_pair_family

variable {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D]

theorem invariant_pair_iterate_eq (X : invariant_pair_family S D) {ω ω' : characteristic_locus} (h0 : X.indexed_characteristic_locus ω = X.indexed_characteristic_locus ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω'
  | 0 => by funext c; simp [invariant_pair_family.T, h0]
  | j + 1 => by
    have ih := invariant_pair_iterate_eq X h0 h1 h2 j
    have ha : X.level_integer_value j ω = X.level_integer_value j ω' := by funext c; simp [invariant_pair_family.level_integer_value, h1, h2]
    funext c
    simp only [invariant_pair_family.T]
    rw [ih, ha]

theorem coordinate_eq_of_data_eq (X : invariant_pair_family S D) {ω ω' : characteristic_locus} (h0 : X.indexed_characteristic_locus ω = X.indexed_characteristic_locus ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  have hX : ∀ i, X.X i ω = X.X i ω' := by
    intro i
    have ha : X.level_integer_value i ω = X.level_integer_value i ω' := by funext c; simp [invariant_pair_family.level_integer_value, h1, h2]
    funext c
    simp only [invariant_pair_family.X]
    rw [ha, invariant_pair_iterate_eq X h0 h1 h2 i]
  funext c
  simp only [invariant_pair_family.X']
  rw [hX j, hX (j + 1)]

def com_108 (X : invariant_pair_family S D) (k : Fin S.r) :=
  exi_114 (exi_114 X.indexed_characteristic_locus (exi_114 X.V X.A)) fun ω (j : {j : Fin S.r // j ≠ k}) => X.U ω j.1

theorem siegel_uniformization_coordinate_pair (X : invariant_pair_family S D) (k : Fin S.r) : siegel_uniformization_1 (exi_114 (fun ω => X.U ω k) (com_108 X k)) := by
  have hU : siegel_uniformization_1 (exi_114 X.indexed_characteristic_locus (exi_114 X.V (exi_114 X.A X.U))) := X.eventually_norm_sub_fderiv_le_second_variable
  have key := PrimeIndexedMeasures.uniform_comp_bijective hU
    (f := fun x => (x.2.2.2 k, ((x.1, x.2.1, x.2.2.1), fun j : {j : Fin S.r // j ≠ k} => x.2.2.2 j.1)))
  refine key ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hk, ⟨rfl, rfl, rfl⟩, hd⟩ := h
    have h_diff_20 : d = d' := by
      funext j
      by_cases hj : j = k
      · subst hj; exact hk
      · exact congrFun hd ⟨j, hj⟩
    rw [h_diff_20]
  · rintro ⟨u, ⟨a, b, c⟩, d⟩
    refine ⟨(a, b, c, fun j => if hj : j = k then u else d ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem observable_relation_of_ne (X : invariant_pair_family S D) {j k : Fin S.r} (hj : j ≠ k) : observable_relation (fun ω => X.U ω j) (com_108 X k) := by
  intro ω ω' h
  simp only [com_108, exi_114, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

theorem observable_indexed_of_coordinate (X : invariant_pair_family S D) (k : Fin S.r) (j : ℕ) : observable_relation (X.X' j) (com_108 X k) := by
  intro ω ω' h
  simp only [com_108, exi_114, Prod.mk.injEq] at h
  exact coordinate_eq_of_data_eq X h.1.1 h.1.2.1 h.1.2.2 j

theorem observable_joint_of_coordinate (X : invariant_pair_family S D) (k : Fin S.r) : observable_relation (exi_114 X.indexed_characteristic_locus X.V) (com_108 X k) := by
  intro ω ω' h
  simp only [com_108, exi_114, Prod.mk.injEq] at h
  simp only [exi_114, h.1.1, h.1.2.1]

theorem observable_coordinate_of_joint (X : invariant_pair_family S D) (k : Fin S.r) : observable_relation (fun ω => X.U ω k) (exi_114 X.A X.U) := by
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h
  simp only [h.2]

end invariant_pair_family

variable {E : BlowupSequenceOpenCover L}

theorem pairing_add_weight_eq (F : E.WeightSequenceData) :
    E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent ((weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) ⊞₂ weight_sequence_element_1 F)) = E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element)) := by
  have hU : siegel_uniformization_1 (exi_114 F.X.indexed_characteristic_locus (exi_114 F.X.V (exi_114 F.X.A F.X.U))) := F.X.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨h_loc_23015, h_arg_1734, h_arg_7877⟩ := uniform_pair_iff.1 hU
  obtain ⟨hV, hAU, h_arg_11823⟩ := uniform_pair_iff.1 h_arg_1734
  obtain ⟨-, h_loc_12483, -⟩ := uniform_pair_iff.1 hAU
  have h_loc_9499 : Ari_102.PrimeLocalAnalysis.Indep (exi_114 F.X.indexed_characteristic_locus F.X.V) (exi_114 F.X.A F.X.U) := (Indep.indep_pair_reassoc h_arg_7877 h_arg_11823).1
  have h_loc_3583 : ∀ j : Fin F.S.r, siegel_uniformization_1 fun ω => F.X.U ω j :=
    ((joint_iff_marginals_and_independence (E := fun j ω => F.X.U ω j)).1 h_loc_12483).1
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (h_loc_3583 j).1
  have h_loc_10456 : ∀ j : ℕ, Loc (F.X.X' j) := by
    intro j
    refine hU.1.smooth_curve_pair_function ?_
    intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    exact coordinate_eq_of_data_eq F.X h.1 h.2.1 h.2.2.1 j
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h0 := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    have h1 := (uniform_pair_iff.1 (uniform_pair_iff.1 h0).2.1).1
    exact (joint_iff_marginals_and_independence.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_loc_3113 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have hBN : mem_polar_cone_1 F.B := E.ℛ.preserved_under_nonneg_shift (F.X.X 0) h_loc_3113 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386
  have automorphic_norm_condition_holds : bou_100 (exi_114 F.X.indexed_characteristic_locus F.X.V) F.B :=
    bou_100.mono (E.ℛ.fix (F.X.X 0) h_loc_3113 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386) (GaloisMeasures_1.initial_observable_relation F.X)
  have hle_103 := Ext.polar_cone_smul_add E.w.toExt
  have h_loc_798 : BoxCone {x : E.w.W.M.F | mem_polar_cone_1 x} := ⟨by
      have h0 := mem_polar_cone_of_local (W := E.w.W) (Loc.smooth_curve_pair_function h_loc_23015.1 (Z' := fun _ : characteristic_locus => ()) (fun _ _ _ => rfl))
      rwa [valuation_matrix_const] at h0, fun c x hx => hle_103.2.2 c x hx, fun x hx y hy => hle_103.2.1 x y hx hy⟩
  have h_loc_5609 : ∀ j : Fin F.S.r, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.one_le_m F.nat_abs_le_level_bound, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j⟩
  have h_mem_710 : ∀ j : Fin F.S.r, mem_polar_cone_1 (E.ℛ.pow_100 (F.e j) F.S.nilpotent_period_map_det_norm_criterion fun ω => F.X.U ω j) := fun j =>
    E.ℛ.preserved_under_nonneg_shift _ (h_loc_5609 j) F.small_range_sequence (h_loc_3583 j)
  have h_loc_21359 : ∀ j : Fin F.S.r, bou_100 (fun ω => F.X.U ω j) (E.ℛ.pow_100 (F.e j) F.S.nilpotent_period_map_det_norm_criterion fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (h_loc_5609 j) F.small_range_sequence (h_loc_3583 j)
  have h_loc_6433 : mem_polar_cone_1 (weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) :=
    h_loc_798.box _ (h_loc_798.smul _ _ (h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_mem_710 j)) _
      (h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_loc_798.smul _ _ (mem_polar_cone_of_local (h_loc_10456 j)))
  have : E.w.W.IsDense := Ext.is_dense_of_hypotheses E.w.toExt
  have exists_residue_derivation_bounds : ∀ l : List (Fin F.S.r), l.Nodup →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent ((weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) ⊞₂
        (l.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0)) =
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element)) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil, box_zero_eq_top]
    | cons k t ih =>
      intro hl
      obtain ⟨hk, ht⟩ := List.nodup_cons.1 hl
      have ih := ih ht
      simp only [List.map_cons, List.foldr_cons]
      by_cases hσ : (F.σ k).toNNReal = 0
      · rw [hσ, GaloisMeasures_1.zero_nnreal_smul, zero_box_add_1]
        exact ih
      have h_loc_7251 := siegel_uniformization_coordinate_pair F.X k
      obtain ⟨u', hu', h_loc_8599, h_loc_19227, h_loc_21313⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_loc_7251 (F.σ k).toNNReal
      have hu : Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds ((F.σ k).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω k) :=
        ⟨(configuration_space.F (Setoid.ker fun ω => F.X.U ω k)).eval_weighted_homogeneous_scale (F.σ k).toNNReal,
          eventual_residue_model_closure.scale (eventual_residue_model_of_local (h_loc_3583 k).1)
            (lt_of_le_of_ne (F.σ k).toNNReal.2 (Ne.symm (by exact_mod_cast hσ))),
          E.w.W.scale _ _ hσ (eventual_residue_model_of_local (h_loc_3583 k).1)⟩
      have h_loc_17132 := (box_cone_and_is_closed_of_bounded_parameters (X := E.w.W.M.F) (com_108 F.X k)).1
      have hK : BoxCone {y : E.w.W.M.F | Mri_100.weighted_witt_matrix_condition ((F.σ k).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω k) u' y} :=
        ⟨h_loc_21313 0 h_loc_798.zero h_loc_17132.zero, fun c x hx => h_loc_8599.weighted_matrix_condition_smul_2 hx c,
          fun x hx y hy => h_loc_8599.weighted_matrix_condition_add_2 hx hy⟩
      have h_loc_17272 : Mri_100.weighted_witt_matrix_condition ((F.σ k).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω k) u' (weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) := by
        refine hK.box _ (hK.smul _ _ (hK.prime_power_fiber_scaling_finset_sum fun j _ => ?_)) _ (hK.prime_power_fiber_scaling_finset_sum fun j _ => ?_)
        · by_cases hj : j = k
          · rw [hj]; exact h_loc_19227 _ (h_loc_21359 k)
          · exact h_loc_21313 _ (h_mem_710 j) (bou_100.mono (h_loc_21359 j) (observable_relation_of_ne F.X hj))
        · exact h_loc_21313 _ (h_loc_798.smul _ _ (mem_polar_cone_of_local (h_loc_10456 j)))
            (h_loc_17132.smul _ _ (bou_100.mono (bounded_parameter_set_of_loc (h_loc_10456 j)) (observable_indexed_of_coordinate F.X k j)))
      have hTK : Mri_100.weighted_witt_matrix_condition ((F.σ k).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω k) u'
          ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) := by
        refine fold_box_mem hK _ t fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact h_loc_21313 _ (h_loc_798.smul _ _ (mem_polar_cone_of_local (hLU j)))
          (h_loc_17132.smul _ _ (bou_100.mono (bounded_parameter_set_of_loc (hLU j)) (observable_relation_of_ne F.X hjk)))
      have h_le_5949 : mem_polar_cone_1 ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        fold_box_mem h_loc_798 _ t fun j _ => h_loc_798.smul _ _ (mem_polar_cone_of_local (hLU j))
      have h_loc_6434 : mem_polar_cone_1 ((weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) ⊞₂
          (t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        h_loc_798.box _ h_loc_6433 _ h_le_5949
      have hBK : Mri_100.weighted_witt_matrix_condition ((F.σ k).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω k) u' F.B :=
        h_loc_21313 _ hBN (bou_100.mono automorphic_norm_condition_holds (observable_joint_of_coordinate F.X k))
      have h_loc_727 : Ari_102.PrimeLocalAnalysis.Indep (exi_114 F.X.indexed_characteristic_locus F.X.V) fun ω => F.X.U ω k :=
        h_loc_9499.mono (random_variable_relation_refl _) (observable_coordinate_of_joint F.X k)
      have hip : matrix_family_bilinear_form F.B ((F.σ k).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω k) = 0 := by
        rw [ContinuousWeights.matrix_family_bilinear_form_smul_right, (bilinear_pair_of_indep h_loc_727 automorphic_norm_condition_holds).2, mul_zero]
      rw [binary_sum_comm ((F.σ k).toNNReal • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω k), ← h_loc_8599.independent_sum_assoc h_loc_17272 hTK,
        ExtendedRiemannHypothesis_1.EquivariantResidueModel.scaled_distance_comparison E.S hu hu' h_loc_8599 (h_loc_8599.weighted_matrix_condition_add_2 h_loc_17272 hTK) hBK h_loc_6434.mul_volume_ball_le_lintegral_of_circle_average hBN.mul_volume_ball_le_lintegral_of_circle_average, hip, add_zero]
      exact ih
  exact exists_residue_derivation_bounds _ (Finset.nodup_toList _)

end NumberFieldVolume_4

theorem exists_galois_weight_pairing_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent ((ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) ⊞₂ ArithmeticDistribution.weight_sequence_element_1 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [NumberFieldVolume_4.pairing_add_weight_eq F]
  have hβ := E.g.beta_condition
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have : 0 < E.Z := by linarith
    positivity
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution

end
