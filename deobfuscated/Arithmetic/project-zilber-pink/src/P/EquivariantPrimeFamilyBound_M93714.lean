module
public import P.ProjectionZeroImp_M71341
public import P.ExistsWeightedFiberApproximation_M92514
public import P.DistLeOfObservableFamilyClose_M80661
public import P.EquivariantFamilyResidueBound_M95758
public import P.FinsetSumCharacterCongr_M50030
public import P.MatrixBoundsOfEntrywiseApprox_M14974

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field


namespace GaloisSubobjectMeasure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem generated_sublattice_mono {R : Type} [CommRing R] {M : int_102 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : int_102.GeneratedSublattice 𝒰 ι S) : int_102.GeneratedSublattice 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem exists_finite_variable_support_1 (h : Ext L) {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) : ∃ I : Finset prime_measure_index, supported_on_variables I y := by
  classical
  let f : h.W.M.Sub Unit → Finset prime_measure_index := fun S =>
    if hS : h.W.GeneratedSublattice S then (eventual_residue_model_bound (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, residue_model_supported_on_variables fun t => Fin_101.mem_divisor_data_of_generated ?_⟩
  have hw : h.W.GeneratedSublattice (y.step t) := hy.2 t
  have hf : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, hw, ↓reduceDIte]; exact (eventual_residue_model_bound (W := h.W) hw).choose_spec
  exact generated_sublattice_mono (residue_model_set_mono (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem extension_log_error_le (w : FlatUltrafilterModel L) {x : w.W.M.F} (hx : mem_polar_cone_1 x) {R D ε' δ : ℝ}
    (hy : ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ x ≤ ε') (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y₁, w.IsRat y₁ (w.extension_set_of_finset * R) (D + w.extension_set_of_finset * R * Real.log (2 * R / δ)) ∧
      dist y₁ x ≤ (w.extension_set_of_finset + 1) * ε' + δ ∧ isi_100 (exi_148 y₁) ≤ δ := by
  obtain ⟨y₀, hyR, h_loc_14963⟩ := hy
  obtain ⟨I, hI⟩ := exists_finite_variable_support_1 w.toExt hyR.fin
  obtain ⟨y₁, J, -, -, h_loc_25080, h_prime_12, h_ne_197, -⟩ := w.radial_contraction.extension_set_bound y₀ R D δ I ∅ hyR hI hR hδ hδ1
  refine ⟨y₁, h_loc_25080, ?_, h_ne_197⟩
  have hc : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have hx0 : exi_148 x = 0 := (Ari_102.PrimeLocalAnalysis.mem_polar_cone_iff_pairing_eq_zero x).1 hx
  have hp : isi_100 (exi_148 y₀) ≤ ε' := by
    have h0 := ModularMeasures.projector_value_le_add_dist y₀ x
    rw [hx0, prime_local_map_zero, zero_add] at h0
    exact h0.trans h_loc_14963
  calc dist y₁ x ≤ dist y₁ y₀ + dist y₀ x := dist_triangle _ _ _
    _ ≤ (w.extension_set_of_finset * isi_100 (exi_148 y₀) + δ) + ε' := add_le_add h_prime_12 h_loc_14963
    _ ≤ (w.extension_set_of_finset + 1) * ε' + δ := by nlinarith [mul_le_mul_of_nonneg_left hp hc]

def permute_local_divisors (h : MaskedCoefficientBounds L) (ν : h.LocalDivisorSpaces) (g : configuration_permutation_subgroup prime_measure_index) : h.LocalDivisorSpaces :=
  ⟨ν.supp, fun p => (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g (ν.n p), fun p => ((h.exists_universal_polynomial_system p).compact_chart_density_gluing g (ν.n p).pt.2).trans (ν.compact_chart_density_gluing p)⟩

theorem local_divisor_weight_galois (h : MaskedCoefficientBounds L) (ν : h.LocalDivisorSpaces) (g : configuration_permutation_subgroup prime_measure_index) {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) :
    h.local_divisor_weight (permute_local_divisors h ν g) (h.W.aeval_preserves_congruence g y) = h.local_divisor_weight ν y := by
  unfold MaskedCoefficientBounds.local_divisor_weight
  rw [Ext.height_invariant_of_parity h.toExt g hy]
  refine congrArg (h.height_1 y - ·) (Finset.sum_congr rfl fun p _ => ?_)
  exact congrArg (h.log_place_weight p * ·) (MaskedCoefficientBounds.pairing_action_invariant h p g y (ν.n p))

end GaloisSubobjectMeasure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem equivariant_prime_family_bound (hI : masked_coefficient_condition_1 w.toMaskedCoefficientBounds) {Γ h_arg_513 : Type} [Fintype Γ] [Fintype h_arg_513] (Θ : PadicComplexValuation L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (PadicComplexValuation L))
    (four_to_nine_index : (characteristic_locus → Γ) → w.W.M.F) (h_loc_23063 : Eqv four_to_nine_index) (h_ne_zero_772 : ∀ X, siegel_uniformization_1 X → mem_polar_cone_1 (four_to_nine_index X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, siegel_uniformization_1 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (four_to_nine_index X) ≤ ε') (hζ : ∀ X, siegel_uniformization_1 X → isi_100 (four_to_nine_index X) ≤ ζ)
    (t : PadicComplexValuation L → (characteristic_locus → Γ × h_arg_513) → w.W.M.F) (ht : ∀ p, EquivariantFiltrationAssignment (t p))
    (htp : ∀ p E, siegel_uniformization_1 E → satisfies_masked_bounds w.toMaskedCoefficientBounds (t p E))
    (r : (p : PadicComplexValuation L) → (characteristic_locus → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, siegel_uniformization_1 G → mem_polar_cone_1 (r p G)) (γ ϱ : PadicComplexValuation L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ p), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      γ p ≤ (w.exists_alg_closed_valuation_extension p).b (four_to_nine_index X) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p (exi_114 X Rx) ⊞₂ r p G)))
    (h_loc_1054 : ∀ p ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ p), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      isi_100 (t p (exi_114 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ isi_100 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (sequence_index_bound : Fin N → characteristic_locus → Γ) (h_loc_7291 : Fin N → characteristic_locus → h_arg_513)
    (hU : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω)) (ν : w.LocalDivisorSpaces) (hν : ν.supp = Ps)
    (h_loc_21403 : ∀ p ∈ Ps, ν.n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)))) :
    let ε'' : ℝ := (w.extension_set_of_finset + 1) * ε' + δ
    let S : ℝ := N * (w.extension_set_of_finset * R + 2)
    let height_margin_inequality : ℝ := 2 * N * w.extension_set_of_finset * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + height_margin_inequality) ∧
      dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.local_divisor_weight ν y ≤ N * D - ∑ p ∈ Ps, w.log_place_weight p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + height_margin_inequality := by
  intro ε'' S height_margin_inequality
  have hc : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have hR₁ : 1 ≤ w.extension_set_of_finset * R := by nlinarith
  have hy₁ : ∀ X, siegel_uniformization_1 X → ∃ y₁, w.IsRat y₁ (w.extension_set_of_finset * R) (D + w.extension_set_of_finset * R * Real.log (2 * R / δ)) ∧
      dist y₁ (four_to_nine_index X) ≤ ε'' ∧ isi_100 (exi_148 y₁) ≤ δ :=
    fun X hX => GaloisSubobjectMeasure.extension_log_error_le w (h_ne_zero_772 X hX) (hy₀ X hX) hR hδ hδ1
  obtain ⟨h_loc_24473, h_finite_46⟩ := (joint_iff_marginals_and_independence (E := fun i => exi_114 (sequence_index_bound i) (h_loc_7291 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := h_finite_46.exists_reindex_disjoint_dependencies
  have hU' : siegel_uniformization_1 fun ω i => (prime_power_lift_condition_reindex g (sequence_index_bound i) ω, prime_power_lift_condition_reindex g (h_loc_7291 i) ω) := hU.prime_power_lift_condition_reindex g
  have h_mem_2412 : ∀ p ∈ Ps, (GaloisSubobjectMeasure.permute_local_divisors w.toMaskedCoefficientBounds ν g).n p =
      (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t p (exi_114 (prime_power_lift_condition_reindex g (sequence_index_bound i)) (prime_power_lift_condition_reindex g (h_loc_7291 i)))) := by
    intro p hp
    show (w.exists_universal_polynomial_system p).ordered_iso_apply_mem g (ν.n p) = _
    rw [h_loc_21403 p hp, ← MaskedCoefficientBounds.equivariant_permutation, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, smul_finset_sum_character_1]
    congr 2
    funext i
    exact (ht p).eqv g _ (h_loc_24473 i)
  obtain ⟨y', h_arg_13517, h_arg_9143, h_arg_10959⟩ := equivariant_family_residue_bound w hI Θ Ps four_to_nine_index h_loc_23063 h_ne_zero_772 hR₁ hδ hδ1 hy₁ hζ t ht htp r hr hr0 γ ϱ
    hγ h_loc_1054 hN (fun i => prime_power_lift_condition_reindex g (sequence_index_bound i)) (fun i => prime_power_lift_condition_reindex g (h_loc_7291 i)) hU' I hIn hId (GaloisSubobjectMeasure.permute_local_divisors w.toMaskedCoefficientBounds ν g) hν h_mem_2412
  have lie_103 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : S = N * (w.extension_set_of_finset * R + 2) := rfl
  have hRS : R ≤ S := by rw [hS]; nlinarith
  have hle_124 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have exh_100 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have homogeneous_component_mem_move : N * (w.extension_set_of_finset * R * Real.log (2 * R / δ)) ≤ N * w.extension_set_of_finset * S * Real.log (2 * S / δ) := by
    have h1 : w.extension_set_of_finset * R * Real.log (2 * R / δ) ≤ w.extension_set_of_finset * S * Real.log (2 * S / δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRS (by linarith)) exh_100 hle_124 (by nlinarith)
    nlinarith
  have exists_homogeneous_specialization : height_margin_inequality = 2 * (N * w.extension_set_of_finset * S * Real.log (2 * S / δ)) := by
    show 2 * N * w.extension_set_of_finset * S * Real.log (2 * S / δ) = _; ring
  rw [hS] at homogeneous_component_mem_move exists_homogeneous_specialization
  have h_loc_5440 : w.IsRat y' (2 * S) (N * D + height_margin_inequality) := h_arg_13517.mono le_rfl (by rw [exists_homogeneous_specialization]; linarith)
  refine ⟨g⁻¹ • y', by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact h_loc_5440.aeval_preserves_congruence g⁻¹, ?_, ?_⟩
  · have hB : g • prime_power_fiber_scaling_finset_sum Finset.univ (fun i => four_to_nine_index (sequence_index_bound i)) = prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (prime_power_lift_condition_reindex g (sequence_index_bound i)) := by
      rw [smul_finset_sum_character_1]
      congr 1
      funext i
      exact h_loc_23063 g (sequence_index_bound i) (uniform_pair_iff.mp (h_loc_24473 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact h_arg_9143
  · have hfin : w.type_a_weight_parity_condition (g⁻¹ • y') := by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact (h_arg_13517.aeval_preserves_congruence g⁻¹).fin
    have he := GaloisSubobjectMeasure.local_divisor_weight_galois              w.toMaskedCoefficientBounds ν g hfin
    rw [← NormalizedMeasureAction.smul_eq_left_mul_matrix, smul_inv_smul]   at he
    change w.toMaskedCoefficientBounds.local_divisor_weight ν (g⁻¹ • y') ≤ _
    rw [← he]
    rw [exists_homogeneous_specialization]
    linarith

end com_125.Field.Quantitative_1
