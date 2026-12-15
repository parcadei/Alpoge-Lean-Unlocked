module

public import P.WeightSequenceData_M83083
public import P.CoordinateExtensionFamilyBound_M95133
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformizationOfEncodingBounds_M69489
public import P.FrameReciprocalIdentity_M84813
public import P.ExistsWittWeightBound_M89834
public import P.FinsetSumCharacterCongr_M90102
public import P.BoundedParameterSetOfLoc_M68071
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6.NumberFieldDistribution_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_index_val (E : BlowupSequenceOpenCover L) (F : E.WeightSequenceData) (o : characteristic_locus) (c : E.w.D) :
    (F.X.X 0 o c).val = F.S.Ω * (F.X.V o c).val + (F.X.indexed_characteristic_locus o c).val := by
  have h_loc_23015 : (F.X.indexed_characteristic_locus o c).val < F.S.Ω := ZMod.val_lt _
  have hV : (F.X.V o c).val < F.S.weighted_residue_transform := ZMod.val_lt _
  have hlt : F.S.Ω * (F.X.V o c).val + (F.X.indexed_characteristic_locus o c).val < F.S.N 0 := by
    rw [Local_1.ResidueConfigurations_1.rational_scale_bound.count_zero_eq]
    nlinarith
  have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.indexed_characteristic_locus o c).val : ℕ) : ZMod (F.S.N 0)) := by
    simp [Local_1.ResidueConfigurations_1.invariant_pair_family.X, Local_1.ResidueConfigurations_1.invariant_pair_family.level_integer_value, Local_1.ResidueConfigurations_1.invariant_pair_family.T,
      Local_1.ResidueConfigurations_1.root_weight_of_positive_form]
  rw [hX, ZMod.val_natCast_of_lt hlt]

theorem residue_error_dist_le : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.B) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W F.X.V)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k', c₁, h₁⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.coordinate_extension_family_bound_1 (L := L) 6 k
  obtain ⟨c₂, h₂⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.joint_coordinate_measure (L := L) 6
  obtain ⟨c₃, h₃⟩ := exists_witt_weight_bound (L := L)
  refine ⟨k', max c₁ (max c₂ c₃), fun E hE F hR => ?_⟩
  have number_field_polynomial_4 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have double_block_equiv_1 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have specialize_rename_eq_aeval : E.AffineRelationSystem c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨-, -, -, hVn, -, -⟩ := h₃ E specialize_rename_eq_aeval F
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have h_loc_572 : siegel_uniformization_1 (exi_114 F.X.indexed_characteristic_locus F.X.V) := by
    let f : mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+ mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact siegel_uniformization_1.comp F.X.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective f hf)
  have hV : siegel_uniformization_1 F.X.V := (uniform_pair_iff.mp h_loc_572).2.1
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → mem_of_coordinate_extension E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+
        mem_of_coordinate_extension E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact siegel_uniformization_1.comp h (prime_condition_of_surjective g hg)
  have : NeZero (E.P ^ F.r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ F.r ∣ F.S.Ω := by
    unfold Local_1.ResidueConfigurations_1.rational_scale_bound.Ω
    rw [F.exists_smul_translate_of_periodic, F.r_eq]
    exact dvd_mul_right _ _
  have h_ne_zero_348 : ((F.S.Ω : ℕ) : ZMod (E.P ^ F.r)) = 0 := (CharP.cast_eq_zero_iff (ZMod (E.P ^ F.r)) _ _).2 hdvd
  have hres : ∀ o, E.exists_residue_specialization F.r (F.X.X 0) o = E.exists_residue_specialization F.r F.X.indexed_characteristic_locus o := fun o => by
    funext j
    rw [ArithmeticVolume_5.frame_reciprocal_identity, ArithmeticVolume_5.frame_reciprocal_identity, coordinate_index_val E F o j]
    push_cast
    rw [h_ne_zero_348, zero_mul, zero_add]
  have h_le_6567 : siegel_uniformization_1 (fun ω => ((fun _ : Unit => E.exists_residue_specialization F.r (F.X.X 0) ω), F.X.V ω)) := by
    have h0 : siegel_uniformization_1 (exi_114 (E.exists_residue_specialization F.r F.X.indexed_characteristic_locus) F.X.V) :=
      ArithmeticVolume_5.residue_specialization_uniformization E F.r hdvd F.X.indexed_characteristic_locus F.X.V h_loc_572
    let f : mem_of_coordinate_extension E.w.D (E.P ^ F.r) × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform →+ (Unit → mem_of_coordinate_extension E.w.D (E.P ^ F.r)) × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform :=
      { toFun := fun p => (fun _ => p.1, p.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨(y.1 (), y.2), Prod.ext (funext fun _ => rfl) rfl⟩
    have e : (fun ω => ((fun _ : Unit => E.exists_residue_specialization F.r (F.X.X 0) ω), F.X.V ω)) =
        fun ω => f (exi_114 (E.exists_residue_specialization F.r F.X.indexed_characteristic_locus) F.X.V ω) := by
      funext ω
      rw [hres ω]
      rfl
    rw [e]
    exact siegel_uniformization_1.comp h0 (prime_condition_of_surjective f hf)
  have blo_104 : E.coordinate_extension_condition (fun _ : Unit => F.X.X 0) := by
    let g : mem_of_coordinate_extension E.w.D (F.S.N 0) →+ (Unit → mem_of_coordinate_extension E.w.D (F.S.N 0)) :=
      { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := fun y => ⟨y (), funext fun _ => rfl⟩
    exact siegel_uniformization_1.comp h_loc_24386 (prime_condition_of_surjective g hg)
  have exh_100 : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform)) ≤ E.Z ^ 6 := by
    rw [← size_sq_eq_log_card E F.X.V hV]
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (matrix_norm_nonneg _) hVn 2
  have bounded_field_representation_one : (Fintype.card Unit : ℝ) ≤ E.Z ^ 6 := by
    rw [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ map_zeta_ratio
  have hT := h₂ E double_block_equiv_1 (ν := Unit) (μ := Unit) F.m (fun _ => E.frame_vanishing_and_independence F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform) (fun _ => F.X.V) (fun _ => 0) (fun _ => 1) bounded_field_representation_one bounded_field_representation_one
    (fun _ => F.exists_uniform_encoding_bounds) (fun _ => h_loc_24386) (fun _ => hV) (fun _ => exh_100) (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [Finset.univ_unique, PrimeMeasureTheory_1.finset_sum_character_singleton, PrimeMeasureTheory_1.finset_sum_character_singleton, MetricCone.zero_smul',
    one_smul, MetricCone.zero_box_add_1] at hT
  have h_loc_17295 : bou_100 F.X.V (witt_lift_matrix_condition E.w.W F.X.V) := bounded_parameter_set_of_loc hV.1
  have hm : (F.m : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.nat_abs_le_level_bound) F.index_le_scale
  have hr : (F.r : ℝ) ≤ E.Z ^ 3 :=
    le_trans (le_trans (by exact_mod_cast F.r_le) F.index_le_scale) (le_self_pow₀ map_zeta_ratio (by norm_num))
  have h_loc_16982 : isi_100 (witt_lift_matrix_condition E.w.W F.X.V) ≤ E.Z ^ 6 := hVn.trans (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
  have hpr : ∀ i : Unit, thi_100 (fun ω => (fun _ : Unit => E.exists_residue_specialization F.r (F.X.X 0)) i ω ≠
      E.exists_residue_specialization F.r ((fun _ : Unit => F.X.X 0) i) ω) ≤ E.sc.τ / 8 := fun _ => by
    have h0 : (fun ω => E.exists_residue_specialization F.r (F.X.X 0) ω ≠ E.exists_residue_specialization F.r (F.X.X 0) ω) = fun _ => False :=
      funext fun ω => by simp
    show thi_100 (fun ω => E.exists_residue_specialization F.r (F.X.X 0) ω ≠ E.exists_residue_specialization F.r (F.X.X 0) ω) ≤ E.sc.τ / 8
    rw [h0]
    have hp0 : thi_100 (fun _ : characteristic_locus => False) = 0 := by simp [thi_100]
    rw [hp0]
    exact div_nonneg E.sc.tau_pos.le (by norm_num)
  have h := h₁ E number_field_polynomial_4 (ν := Unit) F.m F.r (fun _ => E.frame_vanishing_and_independence F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0)
    (fun _ => E.exists_residue_specialization F.r (F.X.X 0)) F.X.V (witt_lift_matrix_condition E.w.W F.X.V) bounded_field_representation_one hm hr (fun _ => F.exists_uniform_encoding_bounds) (fun _ => hR)
    (fun _ => F.side 0 (Nat.zero_le _)) blo_104 h_le_6567 hpr hT h_loc_16982 h_loc_17295
  have hs : E.residue_family_element (fun _ : Unit => E.frame_vanishing_and_independence F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0) = F.B := by
    unfold BlowupSequenceOpenCover.residue_family_element
    rw [Finset.univ_unique, PrimeMeasureTheory_1.finset_sum_character_singleton]
    rfl
  rwa [hs] at h

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6.NumberFieldDistribution_5

end
