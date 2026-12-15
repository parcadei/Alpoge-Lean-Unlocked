module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ResidueSpecializationApply_M58901
public import P.ExistsUniformEncodingBounds_M49480
public import P.SubgradientEstimateOfAntitone_M15734
public import P.BilinearFormLowerBound_M83736
public import P.PolarFamilyComparison_M02951
public import P.WeightedMatrixConditionResidue_M40657
public import P.ZeroBoundedAndMemPolar_M79256
public import P.SumCharacterEqJointCondition_M34807
public import P.BoundedParameterSetFamily_M35002
public import P.UltrascaleBounds_M01635
public import P.PreservedUnderNonnegShift_M98724
public import P.DifferentialCoverTransform_M59972
public import P.FinitePolynomialSystemEstimate_M26091
public import P.BoundedParameterSetOfLoc_M68071
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MixedRadixResidues

theorem residue_digits_injective {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem frame_reciprocal_identity (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.is_transcendence_basis_sum_elim 1).repr (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [repr_lift_apply]
  exact Int.cast_natCast _

end MixedRadixResidues

theorem exists_witt_coordinate_exponent : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
      (H : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (fun i => E.combine_residues_mod_target r (D i) (H i) E.top))) ≤ ∑ i, galois_weight_bound_2 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit.exists_uniform_encoding_bounds (L := L)
  refine ⟨k + κ + 3 + cF, ?_⟩
  intro E hE ι _ _ m r b c q _ X D G hι hr _hb hc h_le_8100 htop hU
  classical
  have hEF : E.AffineRelationSystem cF := hE.mono (by omega)
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega : k + κ + 3 + cF ≠ 0)) hE.2.1
  have h_le_5531 : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega : κ ≤ k + κ + 3 + cF)) hE.2.1
  have h_loc_18580 : 0 < E.sc.T := by linarith
  set IsHypersurfacePresentation : characteristic_locus → (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) := fun ω i => D i ω with h_loc_9617
  set extended_automorphy_subgroup : characteristic_locus → (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)) := fun ω i => G i ω with h_loc_2815
  set D2 : ι → characteristic_locus → mem_of_coordinate_extension E.w.D E.top := fun i => E.combine_residues_mod_target r (D i) (G i) E.top with analytic_norm_bound_eq
  set Z := exi_114 IsHypersurfacePresentation extended_automorphy_subgroup with h_arg_7554
  have hXZ : siegel_uniformization_1 (exi_114 (fun ω (i : ι) => X i ω) Z) := hU
  have hZU : siegel_uniformization_1 Z := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right hXZ
  have h_loc_11117 : siegel_uniformization_1 (exi_114 Z (fun ω (i : ι) => X i ω)) := siegel_uniformization_1.swap hXZ
  have h_loc_14269 : siegel_uniformization_1 extended_automorphy_subgroup := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right hZU
  have h_linIndep_34 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_le_2910 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    exact_mod_cast (hr.trans h_le_2910).trans (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.slice_count r := by
    unfold BlowupSequenceOpenCover.top BlowupSequenceOpenCover.slice_count
    rw [← pow_add, Nat.add_sub_cancel' h_linIndep_34]
  let φ : (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)) → (ι → mem_of_coordinate_extension E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, h⟩ ⟨d', h'⟩ he
      have key : ∀ i j, d i j = d' i j ∧ h i j = h' i j := fun i j =>
        MixedRadixResidues.residue_digits_injective hN (congrFun (congrFun he i) j)
      simp only [Prod.mk.injEq]
      exact ⟨funext fun i => funext fun j => (key i j).1, funext fun i => funext fun j => (key i j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN]
      ring
  have h_loc_17705 : ∀ ω, (fun i => D2 i ω) = φ (Z ω) := by
    intro ω
    funext i j
    show (((E.exists_residue_specialization r (D i) ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top) =
      (((D i ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top)
    rw [MixedRadixResidues.frame_reciprocal_identity, ZMod.natCast_zmod_val]
  have h_le_883 : observable_relation (fun ω i => D2 i ω) Z := fun ω ω' h =>
    (h_loc_17705 ω).trans ((congrArg φ h).trans (h_loc_17705 ω').symm)
  have h_loc_21201 : observable_relation Z (fun ω i => D2 i ω) := fun ω ω' h =>
    hφ.1 ((h_loc_17705 ω).symm.trans (h.trans (h_loc_17705 ω')))
  have h_loc_10988 : siegel_uniformization_1 (fun ω i => D2 i ω) := by
    have h2 := siegel_uniformization_1.comp hZU (uniform_fibers_of_equiv (Equiv.ofBijective φ hφ))
    convert h2 using 1
    funext ω
    exact h_loc_17705 ω
  obtain ⟨h_arg_8540, h_arg_10991⟩ := (Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := D2)).1 h_loc_10988
  have h_le_6670 : 1 ≤ E.Υ :=
    Nat.one_le_iff_ne_zero.2 (by unfold BlowupSequenceOpenCover.Υ; exact pow_ne_zero _ E.p.1.P.prop.ne_zero)
  have hqt : ∀ i, q i ≤ E.top := fun i => le_trans (Nat.le_mul_of_pos_right _ h_le_6670) (htop i)
  have hft : ∀ i, E.EncodingSizeBounds m (c i) E.top := fun i => by
    have hs := h_le_8100 i
    refine (hF E hEF m r (c i) (hc i).1 (hc i).2.2.1 (hc i).2.1 (hc i).2.2.2.1 hr ⟨?_, ?_, Or.inr rfl⟩).1
    · exact hs.1.trans (by exact_mod_cast hqt i)
    · exact hs.2.1.trans (hqt i)
  have h_loc_14658 : ∀ {a : galois_weight_type L} {qq : ℕ}, E.EncodingSizeBounds m a qq → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hf.2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun i => E.ℛ.pow_100 (c i) E.top (D2 i) with hy
  have h_loc_1101 : ∀ i, bou_100 (D2 i) (y i) := fun i => E.ℛ.fix (D2 i) (h_loc_14658 (hft i)) (hft i).2.2.2.2 (h_arg_8540 i)
  have h_le_2894 : ∀ i, mem_polar_cone_1 (y i) := fun i => E.ℛ.preserved_under_nonneg_shift (D2 i) (h_loc_14658 (hft i)) (hft i).2.2.2.2 (h_arg_8540 i)
  set β := prime_power_fiber_scaling_finset_sum Finset.univ y with hβ
  set F : ι → E.w.W.M.F := fun i => witt_lift_matrix_condition E.w.W (D2 i) with h_loc_13165
  have h_loc_4846 : ∀ i, bou_100 (D2 i) (F i) := fun i => bounded_parameter_set_of_loc (h_arg_8540 i).1
  have h_loc_20310 : ∀ i, mem_polar_cone_1 (F i) := fun i => (com_125.Field.Quantitative_1.valuation_condition_of_local_1 (h := E.w.toMaskedCoefficientBounds) (h_arg_8540 i).1).preserved_under_nonneg_shift
  have h_loc_17884 : witt_lift_matrix_condition E.w.W Z = prime_power_fiber_scaling_finset_sum Finset.univ F := by
    rw [Ari_102.PrimeLocalAnalysis.valuation_matrix_eq_of_same_fibers h_loc_21201 h_le_883]
    exact (com_125.Field.Quantitative_1.sum_character_eq_joint_condition E.w.toMaskedCoefficientBounds h_arg_10991 fun i => (h_arg_8540 i).1).symm
  have h_loc_18941 : matrix_family_bilinear_form β (witt_lift_matrix_condition E.w.W Z) ≤
      ∑ i, galois_weight_bound_2 m (c i) + (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    rw [h_loc_17884, ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 h_loc_10988 y F h_le_2894 h_loc_20310 h_loc_1101 h_loc_4846]
    have hi : ∀ i, matrix_family_bilinear_form (y i) (F i) ≤ galois_weight_bound_2 m (c i) + E.sc.e * E.sc.T ^ 2 := fun i => by
      have h := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticVolume_2.power_basis_pairing_error E.ℛ (by have := hE.1; omega)
        (by have := hE.1; omega) (h_loc_14658 (hft i)) (hft i).2.2.2.2 (h_arg_8540 i)
      linarith [(abs_le.1 h).2]
    calc ∑ i, matrix_family_bilinear_form (y i) (F i) ≤ ∑ i, (galois_weight_bound_2 m (c i) + E.sc.e * E.sc.T ^ 2) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_12374 : ∀ i : ι, H extended_automorphy_subgroup ≤ E.sc.T ^ 2 := fun i => by
    have hcard : (Fintype.card (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)) : ℝ) =
        ((E.slice_count r : ℝ) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [Fintype.card_fun, ZMod.card]
    rw [siegel_uniformization_1.H h_loc_14269, hcard, Real.log_pow, Real.log_pow]
    have h_le_5454 : E.slice_count r ≤ E.top := by
      unfold BlowupSequenceOpenCover.slice_count BlowupSequenceOpenCover.top
      exact Nat.pow_le_pow_right E.p.1.P.prop.pos (Nat.sub_le _ _)
    have h_loc_15012 : (0 : ℝ) < E.slice_count r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have differential_condition : Real.log (E.slice_count r) ≤ Real.log E.top :=
      Real.log_le_log h_loc_15012 (by exact_mod_cast h_le_5454)
    have hle_124 : 0 ≤ Real.log (E.slice_count r) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
    have hdl : (Fintype.card E.w.D : ℝ) * Real.log (E.slice_count r) ≤ E.sc.T :=
      le_trans (mul_le_mul_of_nonneg_left differential_condition (by positivity)) (hft i).2.2.2.2.2
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.slice_count r)) ≤ E.sc.T * E.sc.T :=
          mul_le_mul (hι.trans h_le_5531) hdl (by positivity) h_loc_18580.le
      _ = E.sc.T ^ 2 := by ring
  have hei_109 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup) β := by
    have h1 := com_125.Field.Quantitative_1.AdelicIntegration.NumberFieldMeasure_19.pairing_le_pairing_sum E.w (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup) Finset.univ y
    have h2 : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup) (y i) := fun i => by
      rw [MetricCone.matrix_family_pairing_comm]
      exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.bilinear_form_lower_bound_1 E.ℛ (by have := hE.1; omega) (h_loc_14658 (hft i))
        (hft i).2.2.2.2 (h_arg_8540 i) h_loc_14269.1 (h_loc_12374 i)
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith
  obtain ⟨u₁, hu₁, ho₁, h_loc_19227, -⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_loc_11117 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ h_loc_19227
  have h_loc_22777 : bou_100 Z β := com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.bounded_parameter_set_family E.w _ fun i _ =>
    (h_loc_1101 i).mono (fun o o' h => congrFun (h_le_883 o o' h) i)
  have h_loc_2817 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W Z) u₁ β := h_loc_19227 _ h_loc_22777
  have h_loc_6736 : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W Z) := com_125.Field.Quantitative_1.valuation_condition_of_local_1 hZU.1
  have R := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 E.S h_loc_6736 hu₁ ho₁ h_loc_2817
  have h_loc_7251 := (ExtendedRiemannHypothesis_1.EquivariantResidueModel.controlled_fiber_orthogonal E.S hZU).1
  have e1 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error β) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation)) + matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error β) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup)) ≤
      matrix_family_bilinear_form β (witt_lift_matrix_condition E.w.W Z) := by
    calc _ ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error β) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) ⊞₂ E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup)) :=
          MetricCone.pairing_box_add_of_opposite (E.S.dist_le_of_rare_residue_error β) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation)) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup))
      _ = matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error β) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W Z)) := (congrArg (matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error β)) h_loc_7251).symm
      _ = matrix_family_bilinear_form β (witt_lift_matrix_condition E.w.W Z) := R.2.1
  have h_le_4475 : matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup) β ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup)) (E.S.dist_le_of_rare_residue_error β) :=
    (Ari_102.Mri_100.pairing_le_and_norm_eq _ _ _ _ _).1
  have e2 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error β) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W extended_automorphy_subgroup)) := by
    rw [MetricCone.matrix_family_pairing_comm]
    exact hei_109.trans h_le_4475
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith
  have ten_101 : E.sc.T ^ (k + κ + 1 + 2) ≤ E.sc.T ^ E.nat_matrix_to_real :=
    pow_le_pow_right₀ pol_110 (by have := hE.1; omega)
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + κ + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.log_terms_le_fractional_powers.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + κ + 1 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ten_101) (by positivity)
      _ = (E.sc.T ^ (k + κ + 1))⁻¹ := by
          rw [pow_add _ (k + κ + 1) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + κ + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h_diff.le hZT _)
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.ramification_index_pos; positivity
  have hn : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul hι hbound he0 (pow_pos h_diff κ).le
      _ = (E.Z ^ (k + 1))⁻¹ := by
          rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_pos h_diff κ).ne', one_mul]
  have int_109 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h_loc_5685 : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.number_field_measure_eq])
    have : 0 ≤ (E.Z ^ k)⁻¹ := (inv_pos.2 (pow_pos h_diff k)).le
    nlinarith
  change matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation)) (E.S.dist_le_of_rare_residue_error β) ≤ _
  rw [MetricCone.matrix_family_pairing_comm]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7

end
