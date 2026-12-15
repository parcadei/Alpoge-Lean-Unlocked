module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.PairingActionInvariant_M21962
public import P.ExistsUniformAffineRelationBound_M42479
public import P.FinitePolynomialSystemEstimate_M26091
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1.WittReduction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_specialization_apply_1 (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, repr_lift_apply]

theorem residue_specialization_uniformization (E : BlowupSequenceOpenCover L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (h : siegel_uniformization_1 (exi_114 Y H)) :
    siegel_uniformization_1 (exi_114 (E.exists_residue_specialization r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let fueter_polya_count : mem_of_coordinate_extension E.w.D E.top →+ mem_of_coordinate_extension E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_mem_12 : Function.Surjective fueter_polya_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : mem_of_coordinate_extension E.w.D E.top × mem_of_coordinate_extension E.w.D (E.slice_count r) →+ mem_of_coordinate_extension E.w.D (E.P ^ r) × mem_of_coordinate_extension E.w.D (E.slice_count r) :=
    fueter_polya_count.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_mem_12 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := siegel_uniformization_1.comp h (prime_condition_of_surjective f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.exists_residue_specialization r Y o j = ZMod.cast (Y o j)
  rw [residue_specialization_apply_1, ZMod.cast_eq_val, Int.cast_natCast]

theorem residue_observable_decomposition (E : BlowupSequenceOpenCover L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (h : siegel_uniformization_1 (exi_114 Y H)) :
    siegel_uniformization_1 (E.exists_uniform_affine_relation_bound_1 r Y H) := by
  have hp := residue_specialization_uniformization E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.slice_count r = N →
      siegel_uniformization_1 (fun o (j : E.w.D) => ((((E.exists_residue_specialization r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (EquivariantArithmeticFamily.exists_uniform_affine_relation_bound_1 (E.exists_residue_specialization r Y) H hp).1
  exact key E.top (by simp only [BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem slice_index_le_ceil_pow (E : BlowupSequenceOpenCover L) {m r : ℕ} (hs : E.RelativeDifferentialPointData m r E.top) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hP : 1 < E.P := lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound
  have h_le_468 : 0 < E.Υ ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2
  have h1 : E.P ^ r ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := le_trans (Nat.le_mul_of_pos_right _ h_le_468) hs.2.1
  exact (Nat.pow_le_pow_iff_right hP).mp h1

theorem affine_relation_reindex (E : BlowupSequenceOpenCover L) (r : ℕ) (g : residue_coordinate_space) (X : characteristic_locus → mem_of_coordinate_extension E.w.D E.top)
    (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) : E.exists_uniform_affine_relation_bound_1 r (prime_power_lift_condition_reindex g X) (prime_power_lift_condition_reindex g H) = prime_power_lift_condition_reindex g (E.exists_uniform_affine_relation_bound_1 r X H) := by
  funext o j
  simp only [BlowupSequenceOpenCover.exists_uniform_affine_relation_bound_1, residue_specialization_apply_1, prime_power_lift_condition_reindex, Function.comp]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1.WittReduction

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem joint_slice_uniformization_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (δ : ℝ) (a : galois_weight_type L), E.EncodingSizeBounds m a E.top →
      ∀ (X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (H₀ : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), siegel_uniformization_1 (fun ω => (X₀ ω, H₀ ω)) →
        dist (E.commute_or_bounded_common_multiple a E.top X₀) (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r X₀ H₀)) ≤ δ → E.galois_weight_condition m r δ a := by
  refine ⟨0, ?_⟩
  intro E _ m r δ a h_loc_15316 X₀ H₀ hU₀ hd hs X H hU
  have hr := WittReduction.slice_index_le_ceil_pow E hs
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  obtain ⟨g, rfl, rfl⟩ := siegel_uniformization_1.weight_three_modular_form_comparison (E₀ := X₀) (h_loc_9778 := H₀) (E := X) (E' := H) hU₀ hU
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  have heqv := E.ℛ.eqv global_bound_of_local_estimates h_loc_15316.2.2.2.2
  have h_le_5730 : siegel_uniformization_1 X₀ := siegel_uniformization_1.exists_level_three_translate hU₀
  have hR₀ : siegel_uniformization_1 (E.exists_uniform_affine_relation_bound_1 r X₀ H₀) := WittReduction.residue_observable_decomposition E r hr X₀ H₀ hU₀
  rw [WittReduction.affine_relation_reindex]
  simp only [BlowupSequenceOpenCover.commute_or_bounded_common_multiple] at hd ⊢
  rw [← heqv g X₀ h_le_5730, ← heqv g _ hR₀, E.S.compatible_valuation_smul, E.S.compatible_valuation_smul, _root_.dist_smul]
  exact hd

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1

end
