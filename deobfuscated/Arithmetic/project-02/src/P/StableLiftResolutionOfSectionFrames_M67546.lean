import P.ProjectiveTupleConditionIff_M65392
import P.ModelLiftingPrinciples_M47711
import P.ExistsBoundAfterMatrixMap_M64292
import P.ExistsProjectiveDataAtBlowupStage_M43477
import P.SmoothChartAlgebraicity_M34168
import P.AssociatedRingIdealProperty_M10805
import P.ExistsChartRatioWitness_M88406
import P.IntegralValuationStatement_M78236
import P.BombieriBoundConditionHolds_M41032
import P.RegularRingOfLocalization_M52868
import R.IsNoetherianOfAffineSections_M62918

noncomputable section

open AlgebraicGeometry w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.Log_1.SchemePrimeIdeals IsLocalRing

namespace w_arith.ValuedFieldExtensions_1

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ProjectiveImageCriterion L K} {b : Fin (X.M + 1)}

theorem field_algebra_chart_criterion : valued_field_comparison_1 := by
  intro L K _ _ _ _ Y
  obtain ⟨X₀, f₀, ι₀, h_loc_230, hc₀⟩ := scheme_field_result L K Y
  obtain ⟨t₀, ht₀, h_le_6862⟩ := exists_smooth_blowup_sequence Log_1.iterate_syzygy_pair_preserves_predicate ⟨ι₀, h_loc_230, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, -, hch₁⟩ := Log_1.finiteness_condition_holds ideal_field_criterion L K Y X₀ f₀ h_loc_230 t₀ ⟨ι₀, hc₀⟩ ht₀
  exact ⟨Y₁, fun b => smooth_chart_algebraicity hc₁ h_le_6862 b, hch₁⟩

theorem mem_ratio_relations_iff_mem_maximal_ideal (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (t : Localization.AtPrime q.asIdeal) :
    localization_to_field (X.exists_chart_for_parameter_fiber b) q t ∈ affine_ratio_relations X b q ↔ t ∈ maximalIdeal (Localization.AtPrime q.asIdeal) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localization_to_field (X.exists_chart_for_parameter_fiber b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, prime_retraction_algebra_map, prime_retraction_algebra_map] at h
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff _ q.asIdeal]
  refine ⟨fun ⟨s', a', hs', ha', h'⟩ => ?_, fun ha => ⟨s, a, s.2, ha, h⟩⟩
  have e : s' * a = s * a' := Subtype.ext (by push_cast; rw [← h, ← h']; ring)
  exact (q.isPrime.mem_or_mem (e ▸ q.asIdeal.mul_mem_left _ ha')).resolve_left hs'

theorem injective_prime_chart_map (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) : Function.Injective (localization_to_field (X.exists_chart_for_parameter_fiber b) q) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localization_to_field (X.exists_chart_for_parameter_fiber b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, ht, mul_zero, prime_retraction_algebra_map] at h
  rw [show a = 0 from Subtype.ext h.symm]
  exact IsLocalization.mk'_zero _

theorem ratio_relations_iff_span_maximal_ideal (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) {n : ℕ} (z : Fin n → Localization.AtPrime q.asIdeal) :
    is_unit_of_specialized_block_matrix (X.localRing_1 b q) (fun i => localization_to_field (X.exists_chart_for_parameter_fiber b) q (z i)) = affine_ratio_relations X b q ↔
      Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime q.asIdeal) := by
  have key : ∀ t, localization_to_field (X.exists_chart_for_parameter_fiber b) q t ∈ is_unit_of_specialized_block_matrix (X.localRing_1 b q) (fun i => localization_to_field (X.exists_chart_for_parameter_fiber b) q (z i)) ↔
      t ∈ Ideal.span (Set.range z) := fun t => by
    rw [Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc, h⟩
      choose c' hc' using fun i => (mem_germ_iff_exists_fraction X b q _).1 (hc i)
      exact ⟨c', injective_prime_chart_map q (by simp [h, hc'])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun i => localization_to_field _ q (c i), fun i => (mem_germ_iff_exists_fraction X b q _).2 ⟨_, rfl⟩, by simp⟩
  constructor
  · intro h
    ext t
    rw [← key, h, mem_ratio_relations_iff_mem_maximal_ideal]
  · intro h
    ext w
    constructor
    · rintro ⟨c, hc, hw⟩
      have hR : w ∈ exists_column_choice_for_det_product q := hw ▸ sum_mem fun i _ => (exists_column_choice_for_det_product q).mul_mem (hc i) ((mem_germ_iff_exists_fraction X b q _).2 ⟨_, rfl⟩)
      obtain ⟨t, rfl⟩ := (mem_germ_iff_exists_fraction X b q _).1 hR
      rw [mem_ratio_relations_iff_mem_maximal_ideal, ← h, ← key]
      exact ⟨c, hc, hw⟩
    · intro hw
      obtain ⟨t, rfl⟩ := (mem_germ_iff_exists_fraction X b q _).1 (affine_ratios_subset_local_ring q hw)
      rwa [key, h, ← mem_ratio_relations_iff_mem_maximal_ideal]

theorem parameter_size_condition_holds : parameter_size_condition_1 := by
  intro L K _ _ _ _ X n b q hn hX hq
  have := hX b
  have := chart_finite_type X b
  have : IsNoetherianRing (X.exists_chart_for_parameter_fiber b) := Algebra.FiniteType.isNoetherianRing L _
  obtain ⟨s, hs, hlo_136⟩ := (IsNoetherian.noetherian
    (maximalIdeal (Localization.AtPrime q.asIdeal))).exists_span_finset_card_eq_spanFinrank
  rw [localized_maximal_ideal_property X hn b q hq] at hs
  refine ⟨_, (ratio_relations_iff_span_maximal_ideal q fun i => ((s.equivFinOfCardEq hs).symm i : Localization.AtPrime q.asIdeal)).2 ?_⟩
  rw [← hlo_136]
  congr 1
  exact (Set.range_comp Subtype.val _).trans (by simp)

theorem generation_property : Generate_1 := by
  intro L K _ _ _ _ X n b q z hq hz w hw
  choose z' hz' using fun i => (mem_germ_iff_exists_fraction X b q _).1 (affine_ratios_subset_local_ring q (hz ▸ coordinate_mem_local_span q z i))
  obtain rfl : (fun i => localization_to_field (X.exists_chart_for_parameter_fiber b) q (z' i)) = z := funext hz'
  obtain ⟨t, rfl⟩ := (mem_germ_iff_exists_fraction X b q _).1 hw
  obtain ⟨c, hc⟩ := local_generators_criterion X b q hq z' ((ratio_relations_iff_span_maximal_ideal q z').1 hz) t
  exact ⟨_, fun i => (mem_germ_iff_exists_fraction X b q _).2 ⟨c i, rfl⟩, hc⟩

theorem geometric_absolute_value_condition : absolute_value_condition_12 := by
  intro L K _ _ _ _ X n hn hX b
  refine ⟨(Subalgebra.fg_iff_finiteType _).2 (chart_finite_type X b), exists_factor_of_residue_zero X b, fun q => ?_, fun q => ?_⟩
  · have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (X.exists_chart_for_parameter_fiber b)))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hX b))
    have := SchemeGeometry_7.regular_stalk_of_smooth
      (Spec.map (CommRingCat.ofHom (algebraMap L (X.exists_chart_for_parameter_fiber b)))) (show Spec (CommRingCat.of (X.exists_chart_for_parameter_fiber b)) from q)
    exact IsRegularLocalRing.of_ringEquiv (R := (Spec (CommRingCat.of (X.exists_chart_for_parameter_fiber b))).presheaf.stalk q)
      (StructureSheaf.stalkIso (X.exists_chart_for_parameter_fiber b) q).toRingEquiv.symm
  · obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hle : X.localRing_1 b ⟨m, hm.isPrime⟩ ⊆ exists_column_choice_for_det_product q := local_ring_antitone_1 hqm
    obtain ⟨z, hz⟩ := parameter_size_condition_holds L K X n b ⟨m, hm.isPrime⟩ hn hX hm
    have hD := generation_property L K X n b _ z hm hz
    refine ⟨z, fun i => hle (affine_ratios_subset_local_ring _ (hz ▸ coordinate_mem_local_span _ z i)), ?_⟩
    rintro w ⟨s, hs, ha⟩
    obtain ⟨c, hc, hca⟩ := hD _ (mem_local_ring_of_mem_ring _ ha)
    obtain ⟨c', hc', hcs⟩ := hD _ (mem_local_ring_of_mem_ring _ s.2)
    refine ⟨fun i => (s : K)⁻¹ * (c i - w * c' i), fun i => (exists_column_choice_for_det_product q).mul_mem (inv_mem_local_ring hs)
      ((exists_column_choice_for_det_product q).sub_mem (hle (hc i)) ((exists_column_choice_for_det_product q).mul_mem ⟨s, hs, ha⟩ (hle (hc' i)))), ?_⟩
    have hL := (KaehlerDifferential.D L K).leibniz (s : K) w
    rw [hca, hcs] at hL
    have : KaehlerDifferential.D L K w = (s : K)⁻¹ • ((s : K) • KaehlerDifferential.D L K w) := by
      rw [smul_smul, inv_mul_cancel₀ (coe_ne_zero_of_not_mem_prime_2 hs), one_smul]
    rw [this, eq_sub_of_add_eq hL.symm, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← sub_smul, smul_smul]

theorem stable_lift_resolution_of_section_frames : SmoothCenterResolutionWithNormalizedGap where
  extension_algebra_condition := field_algebra_chart_criterion
  PolynomialCoefficients_11 := geometric_absolute_value_condition
  parameters := parameter_size_condition_holds
  generate := generation_property
  ideal_valuation_condition_6 := bombieri_bound_condition_holds
  prime_ideal_condition_3 := integral_valuation_statement regularity_of_integral_ideals
  valuation_compatibility_12 := fun L K _ _ _ _ X Δ =>
    dyadic_derivation_condition.valuation_extension_condition_holds_6 dyadic_derivation_condition.global_valuation_condition_holds dyadic_derivation_condition.polynomial_bound_hypothesis_holds L K X Δ.transform_graded_equations
  differentials := fun L K _ _ _ _ p => ⟨dyadic_derivation_condition.ValuationIdeals.differential_basis_of_unit_det, fun _ hτ =>
    ⟨dyadic_derivation_condition.AlgebraicSubstructure.differentials_of_maximal_ideal_generators hτ, dyadic_derivation_condition.AlgebraicSubstructure.exists_pluriform_coordinate hτ⟩,
      (dyadic_derivation_condition.polynomial_bound_hypothesis_holds L K p).2⟩

end w_arith.ValuedFieldExtensions_1
