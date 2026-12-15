module

public import P.ExistsResidueSpecialization_M80458
public import P.UniformSingleCoordinate_M44247
public import P.ExistsUniformAffineRelationBound_M42479
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DifferentialCoverTransform_M59972
public import P.ResidueMapPreservesInvariants_M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicIntegration_2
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

theorem small_range_of_differential_points (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem 7) {m r : ℕ} (hs : E.RelativeDifferentialPointData m r E.top) : SmallRangeSequence E.w E.sc m E.top := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hW := E.log_terms_le_fractional_powers.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ pol_110) hW.2.2.1
  have hlo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ pol_110)) hW.2.2.2.1
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [BlowupSequenceOpenCover.Υ, Nat.cast_pow]; exact E.lower_scale_sq_le_prime_pow
  have h_le_6670 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have h_le_8717 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ hlo (by norm_num)
    have a2 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ h_le_6670 (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · exact (mul_le_mul_of_nonneg_left h_le_8717 hY).trans hs.1
    · have : E.sc.Y ^ m * E.sc.lo ≤ 0 := by nlinarith
      exact this.trans (Nat.cast_nonneg _)
  · have h_loc_13041 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_loc_13041
    have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [BlowupSequenceOpenCover.top, Nat.cast_pow, Real.log_pow]
    have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ map_zeta_ratio (by norm_num)
    have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.number_field_measure_eq]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_loc_24871) (by positivity) (by positivity)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hE.2.1

theorem relative_differential_point_comparison : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.RelativeDifferentialPointData m r E.top → ∀ δ : ℝ, E.galois_weight_condition m r δ a → ∀ (Y Y' : characteristic_locus → mem_of_coordinate_extension E.w.D E.top), siegel_uniformization_1 Y → siegel_uniformization_1 Y' →
        thi_100 (fun o => E.exists_residue_specialization r Y o ≠ E.exists_residue_specialization r Y' o) ≤ E.sc.τ / 4 →
        dist (E.commute_or_bounded_common_multiple a E.top Y) (E.commute_or_bounded_common_multiple a E.top Y') ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 7, ?_⟩
  intro E hE m r a hm h_loc_17113 hmn ha hr hs δ hT Y Y' hY hY' hres
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h_loc_14692 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_le_2910 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    exact_mod_cast hr.trans (h_le_2910.trans (Nat.le_ceil _))
  obtain ⟨H, hH, hind⟩ := EquivariantArithmeticFamily.exists_independent_uniformization (fun i : Fin 2 => ![Y, Y'] i)
    (fun i => by fin_cases i; exacts [hY.1, hY'.1]) (mem_of_coordinate_extension E.w.D (E.slice_count r))
  have h_loc_24996 : ∀ i : Fin 2, observable_relation (![Y, Y'] i) (fun o (i' : Fin 2) => ![Y, Y'] i' o) :=
    fun i ω ω' h => congrFun h i
  have h_loc_20723 : siegel_uniformization_1 (exi_114 Y H) := ModularMeasure_3.uniformization_of_pair_transform hY hH (Indep.mono hind (h_loc_24996 0) (ModularMeasure_3.random_variable_relation_refl H))
  have h_loc_3662 : siegel_uniformization_1 (exi_114 Y' H) :=
    ModularMeasure_3.uniformization_of_pair_transform hY' hH (Indep.mono hind (h_loc_24996 1) (ModularMeasure_3.random_variable_relation_refl H))
  have h1 := hT hs Y H h_loc_20723
  have h2 := hT hs Y' H h_loc_3662
  have hU := residue_observable_decomposition E r h_loc_14692 Y H h_loc_20723
  have hU' := residue_observable_decomposition E r h_loc_14692 Y' H h_loc_3662
  have hsub : thi_100 (fun o => E.w.conjugate_integer_family 1 (E.exists_uniform_affine_relation_bound_1 r Y H) o ≠ E.w.conjugate_integer_family 1 (E.exists_uniform_affine_relation_bound_1 r Y' H) o) ≤
      thi_100 (fun o => E.exists_residue_specialization r Y o ≠ E.exists_residue_specialization r Y' o) :=
    ModularMeasure_3.event_functional_mono (fun o eva_108 heq => eva_108 (by
      have hx : E.exists_uniform_affine_relation_bound_1 r Y H o = E.exists_uniform_affine_relation_bound_1 r Y' H o := by
        funext j
        show ((((E.exists_residue_specialization r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top) =
          ((((E.exists_residue_specialization r Y' o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top)
        rw [heq]
      show exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (E.exists_uniform_affine_relation_bound_1 r Y H o) = exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (E.exists_uniform_affine_relation_bound_1 r Y' H o)
      rw [hx]))
  have h_loc_19329 : thi_100 (fun o => E.w.conjugate_integer_family 1 (E.exists_uniform_affine_relation_bound_1 r Y H) o ≠ E.w.conjugate_integer_family 1 (E.exists_uniform_affine_relation_bound_1 r Y' H) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.tau_pos]
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha⟩
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hadm := small_range_of_differential_points E (hE.mono (by omega)) hs
  have h_loc_19040 := E.ℛ.uniform_coordinate_extension_estimate hc1 global_bound_of_local_estimates hadm hadm hU hU' h_loc_19329
  have he : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hcR : k + 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
    have h_loc_18580 : 0 < E.sc.T := by linarith
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hcR)) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hZT k)
  have hmid : dist (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r Y H)) (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r Y' H)) ≤ E.sc.e * E.sc.T ^ 2 :=
    (E.S.res.dist_residue_map_le_1 _ _).trans h_loc_19040
  calc dist (E.commute_or_bounded_common_multiple a E.top Y) (E.commute_or_bounded_common_multiple a E.top Y')
      ≤ dist (E.commute_or_bounded_common_multiple a E.top Y) (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r Y H)) +
          dist (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r Y H)) (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r Y' H)) +
          dist (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r Y' H)) (E.commute_or_bounded_common_multiple a E.top Y') := dist_triangle4 _ _ _ _
    _ ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
        rw [dist_comm (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r Y' H))]
        linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicIntegration_2

end
