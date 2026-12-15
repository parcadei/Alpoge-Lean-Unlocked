module
public import P.ConeMemPolar_M99355
public import P.SiegelUniformizationUnit_M46797
public import P.BaseChangeCompatibility_M95510
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.WeightedFiberComparison_M05796
public import P.PrimeWeightScaleBound_M83547
public import P.UniformizationOfEncodingBounds_M73993
public import P.PolarConeSmulAdd_M19620
public import P.NumField_Galois_M37444
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.PrimeFamilyEstimate_M49943
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
import P.TendstoOfFlatValuationTransfer_M08107
import P.ExistsUniformTraceBound_M17797
import P.PrimePowerLiftConditionReindex_M74183
import P.FinitePolynomialSystemEstimate_M25480
import P.BoundedParameterSetOfLoc_M68071
import P.PairingSingletonEqIntegral_M94734
import P.DiscreteScaleBounds_M56445
import P.IntegralBoundLeOne_M09622
import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1.ResidueDistribution_8

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem BaseChangeCompatibility.exit {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : w.EncodingSizeBounds ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) β (fun _ : Unit => q) B e) :
    Nonempty (w.EquivariantApproximation ω β q n a (S ^ 3 + 1) (B + S ^ 30) (3 * (Real.sqrt (e + 1 / S) + 1 / S)) (local_component_lifting S)
      (3 * (Real.sqrt (e + 1 / S) + 1 / S))) := by
  classical
  have hS : 100 ≤ S := hreg.1.1
  have h_loc_22808 : S ^ 50 ≤ G := hreg.1.2.1
  have hω : w.GeneratedFunctionAlgebra ω := hreg.2.1
  by_cases h_le_5730 : ∃ X₀ : characteristic_locus → mem_of_coordinate_extension w.D q, siegel_uniformization_1 X₀
  swap
  · have h_loc_11052 : ∀ X₀ : characteristic_locus → mem_of_coordinate_extension w.D q, ¬ siegel_uniformization_1 X₀ := fun X₀ hX => h_le_5730 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (h_loc_11052 E), fun X hX => absurd hX (h_loc_11052 X),
      fun X hX => absurd hX (h_loc_11052 X), fun X hX => absurd hX (h_loc_11052 X), fun X hX => absurd hX (h_loc_11052 X)⟩⟩
  obtain ⟨X₀, h_le_5730⟩ := h_le_5730
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : 0 < 1 / S := one_div_pos.2 hS0
  have hne_106 : 0 ≤ G := le_trans (by positivity) h_loc_22808
  have hU₀ : siegel_uniformization_1 fun o (_ : Unit) => X₀ o := siegel_uniformization_unit_1 h_le_5730
  have hat := h (fun _ => X₀) hU₀
  have ht := uniformization_of_encoding_bounds w (β := β) (by linarith) hω ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, eq_zero_of_rat_mul_integral, pairing_sub_left, hfd⟩ := hat.prime_weight_scale_bound hreg ht (by linarith) (by linarith)
  set Z₀ : characteristic_locus → Unit → 𝓞 L := fun o _ => w.conjugate_integer_family β X₀ o with h_le_8020
  set z := filtration_level_condition_bounded_filtration_map Z₀ y with hz
  have h_loc_18088 : bou_100 Z₀ z := SiegelGeneratorStep.bounded_filtration_map_mem Z₀ y
  have h_loc_24996 : observable_relation Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [h_le_8020, FlatUltrafilterModel.conjugate_integer_family, ho]
  have hfix : bou_100 X₀ z := h_loc_18088.mono h_loc_24996
  have h_lt_573 : dist y z ≤ 1 / S := hyz
  have hrc := w.polar_projection_spec z
  have h_loc_19603 : bou_100 X₀ (w.exists_nonzero_twisted_power_sum z) := (w.bounded_parameter_image z ∅ X₀).2 hfix
  have hP₀ : ∃ P ∈ ω.S, f P ≤ e + 1 / S := by
    by_contra eva_108
    push_neg at eva_108
    have hpos : ∃ P ∈ ω.S, 0 < ω.w P := by
      by_contra h0
      push_neg at h0
      have h1 : ∑ P ∈ ω.S, ω.w P ≤ 0 := Finset.sum_nonpos h0
      rw [ω.sum_fiber_eq_sum_sigma] at h1
      norm_num at h1
    have hlt : ∑ P ∈ ω.S, ω.w P * (e + 1 / S) < ∑ P ∈ ω.S, ω.w P * f P := by
      apply Finset.sum_lt_sum
      · exact fun P hP => mul_le_mul_of_nonneg_left (eva_108 P hP).le (ω.nonneg P)
      · obtain ⟨P, hP, hw⟩ := hpos
        exact ⟨P, hP, mul_lt_mul_of_pos_left (eva_108 P hP) hw⟩
    rw [← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul] at hlt
    linarith
  obtain ⟨P₀, h_arg_10824, h_arg_12126⟩ := hP₀
  have h_mem_1547 : P₀ ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 h_arg_10824)
  obtain ⟨E₀, h_loc_16118⟩ := (ht.2.2 P₀ h_arg_10824).2.2.2
  have hd₀ := hfd P₀ h_arg_10824 E₀ h_loc_16118
  rw [unit_family_eq_cone] at hd₀
  have h_loc_6104 := ResidueDistribution_8.cone_mem_polar w.exists_derivation_over_algebraic_extension P₀ ((ha.1 P₀ h_arg_10824).1 ()) (siegel_uniformization_1.tendsto_of_flat_valuation_transfer h_loc_16118.1 ())
  have hpr : isi_100 (exi_148 z) ≤ e + 1 / S + 1 / S := by
    have h1 := w.small (w.pair_of_node_eq_some P₀ h_mem_1547) z _ h_loc_6104
    have h2 : dist (w.map_105 (w.pair_of_node_eq_some P₀ h_mem_1547) z) (w.map_105 (w.pair_of_node_eq_some P₀ h_mem_1547) y) ≤ dist z y :=
      MaskedCoefficientBounds.dist_map_to_residue_field_le _ _ z y
    have h3 : dist (w.map_105 (w.pair_of_node_eq_some P₀ h_mem_1547) y) (w.exists_derivation_over_algebraic_extension.con_100 P₀ n a (E₀ ())) ≤ f P₀ := by
      rw [← rare_residue_error_eq_residue_map w h_mem_1547]
      exact hd₀
    have h4 := dist_triangle (w.map_105 (w.pair_of_node_eq_some P₀ h_mem_1547) z) (w.map_105 (w.pair_of_node_eq_some P₀ h_mem_1547) y)
      (w.exists_derivation_over_algebraic_extension.con_100 P₀ n a (E₀ ()))
    have h5 : dist z y ≤ 1 / S := by rw [dist_comm]; exact h_lt_573
    linarith
  have h_le_3334 : dist y (w.exists_nonzero_twisted_power_sum z) ≤ e + 1 / S + 1 / S + 1 / S := by
    have h1 : dist (w.exists_nonzero_twisted_power_sum z) z = isi_100 (exi_148 z) := hrc.2.2
    have h2 := dist_triangle y z (w.exists_nonzero_twisted_power_sum z)
    rw [dist_comm z (w.exists_nonzero_twisted_power_sum z)] at h2
    linarith
  set s := Real.sqrt (e + 1 / S) with hs
  have uniform_points_of_dehomogenization : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 uniform_points_of_dehomogenization
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt uniform_points_of_dehomogenization.le
  have h_le_3512 : e ≤ s := by nlinarith [mul_nonneg he₀ (sub_nonneg.2 he)]
  have uniform_intermediate_valuation_condition_1 : ω.hol_101 s fun P => f P ≤ s := by
    unfold indexed_polynomial_family_parameter_condition.hol_101
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (eq_zero_of_rat_mul_integral P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have h_loc_15201 : w.IndexedClassPresentation ω n a β X₀ (w.exists_nonzero_twisted_power_sum z) (3 * (s + 1 / S)) (local_component_lifting S) (3 * (s + 1 / S)) := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω uniform_intermediate_valuation_condition_1 (by linarith) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (residue_condition_unit hE)
    rw [unit_family_eq_cone] at hd
    calc dist (w.dist_le_of_rare_residue_error P (w.exists_nonzero_twisted_power_sum z)) (w.exists_derivation_over_algebraic_extension.con_100 P n a E)
        ≤ dist (w.dist_le_of_rare_residue_error P (w.exists_nonzero_twisted_power_sum z)) (w.dist_le_of_rare_residue_error P y) + dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.con_100 P n a E) := dist_triangle _ _ _
      _ ≤ dist (w.exists_nonzero_twisted_power_sum z) y + f P := add_le_add (w.residue_measure_estimate P (w.exists_nonzero_twisted_power_sum z) y) hd
      _ ≤ 3 * (s + 1 / S) := by rw [dist_comm]; linarith
  have exi_115 := equivariant_extension_spec h_le_5730 h_loc_19603
  refine ⟨⟨transport_along_observable X₀ (w.exists_nonzero_twisted_power_sum z), exi_115.1, fun X hX => ?_, fun X hX => exi_115.1.exists_base_coordinates_of_galois_stable_line hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj h_le_5730 hX
    rw [residue_reindex_eq_smul h_loc_19603 g]
    have hN := (w.polar_projection_spec (g • z)).1
    rwa [w.twisted_sum_real_smul g z] at hN
  · obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj h_le_5730 hX
    rw [residue_reindex_eq_smul h_loc_19603 g]
    refine ⟨g • y, hy.aeval_preserves_congruence g, ?_⟩
    rw [_root_.dist_smul]
    linarith
  · obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj h_le_5730 hX
    rw [residue_reindex_eq_smul h_loc_19603 g]
    exact uniformization_error_bound_2 w hω (fun P hP => (ha.1 P hP).1 ()) h_le_5730 h_loc_15201 g

theorem EquivariantApproximation.prime_measure_scale_estimate_2 {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {ϱ : ℝ≥0} (h_loc_1054 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (h_loc_11213 : ∀ X : characteristic_locus → mem_of_coordinate_extension w.D q, siegel_uniformization_1 X → ∀ P ∈ ω.S, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_lift_condition_1 P n τ E (w.conjugate_integer_family β X))
    (h : Nonempty (w.EquivariantApproximation ω β q n a R B e τ ε)) :
    Nonempty (w.EquivariantApproximation ω β q n a R B (e + 4 * ϱ * int_to_lex_product (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have h_loc_8506 : 0 ≤ 4 * (ϱ : ℝ) * int_to_lex_product (2 * τ') S := by
    unfold int_to_lex_product
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.preserved_under_nonneg_shift, ζ.fix,
    fun X hX => FlatUltrafilterModel.WeightedFiberEstimate.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold FlatUltrafilterModel.IndexedClassPresentation at hN ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hN le_rfl ?_
  intro P hP hQ E' hle_121
  obtain ⟨E, hE⟩ := h_loc_11213 X hX P hP
  have d1 := hQ E hE
  have hpr := prime_power_lift_condition_1.approximation_disagreement_bound hE hle_121
  have hp0 : 0 ≤ τ := (FiniteMeasureModels.frame_weight_nonneg _).trans hE.2
  have exh_100 : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := com_125.FlatUltrafilterModel.weighted_residue_comparison w.exists_derivation_over_algebraic_extension P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast h_loc_1054 m μ) (siegel_uniformization_unit_1 hE.1) (siegel_uniformization_unit_1 hle_121.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [unit_cone_eq_1, unit_cone_eq_1] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : int_to_lex_product (τ + τ') (n * Real.log P) ≤ int_to_lex_product (2 * τ') S := by
    unfold int_to_lex_product
    apply Real.sqrt_le_sqrt
    have h1 : (τ + τ') ^ ((3 : ℝ) / 4) ≤ (2 * τ') ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (τ + τ') * (n * Real.log P) ≤ 2 * τ' * S :=
      mul_le_mul (by linarith) (hn P hP) exh_100 (by linarith)
    linarith
  have h_loc_18401 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.dist_le_of_rare_residue_error P (ζ.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P n a E')
      ≤ dist (w.dist_le_of_rare_residue_error P (ζ.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P n a E) + dist (w.exists_derivation_over_algebraic_extension.con_100 P n a E) (w.exists_derivation_over_algebraic_extension.con_100 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * int_to_lex_product (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * int_to_lex_product (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * int_to_lex_product (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
