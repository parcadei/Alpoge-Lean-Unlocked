module
public import P.WeightedValuationSumBound_M35944
public import P.EquivariantFamilyRestriction_M22467
public import P.WeightedSumOnCountFibre_M95182

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem equivariant_family_residue_bound (hI : masked_coefficient_condition_1 w.toMaskedCoefficientBounds) {Γ h_arg_513 : Type} [Fintype Γ] [Fintype h_arg_513] (Θ : PadicComplexValuation L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (PadicComplexValuation L))
    (four_to_nine_index : (characteristic_locus → Γ) → w.W.M.F) (h_loc_23063 : Eqv four_to_nine_index) (h_ne_zero_772 : ∀ X, siegel_uniformization_1 X → mem_polar_cone_1 (four_to_nine_index X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, siegel_uniformization_1 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (four_to_nine_index X) ≤ ε' ∧ isi_100 (exi_148 y₀) ≤ δ) (hζ : ∀ X, siegel_uniformization_1 X → isi_100 (four_to_nine_index X) ≤ ζ)
    (t : PadicComplexValuation L → (characteristic_locus → Γ × h_arg_513) → w.W.M.F) (ht : ∀ p, EquivariantFiltrationAssignment (t p))
    (htp : ∀ p E, siegel_uniformization_1 E → satisfies_masked_bounds w.toMaskedCoefficientBounds (t p E))
    (r : (p : PadicComplexValuation L) → (characteristic_locus → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, siegel_uniformization_1 G → mem_polar_cone_1 (r p G)) (γ ϱ : PadicComplexValuation L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ p), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      γ p ≤ (w.exists_alg_closed_valuation_extension p).b (four_to_nine_index X) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p (exi_114 X Rx) ⊞₂ r p G)))
    (h_loc_1054 : ∀ p ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ p), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      isi_100 (t p (exi_114 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ isi_100 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (sequence_index_bound : Fin N → characteristic_locus → Γ) (h_loc_7291 : Fin N → characteristic_locus → h_arg_513)
    (hU : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω))
    (I : Fin N → Finset prime_measure_index) (hIn : ∀ i, DependsOn (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (I i : Set prime_measure_index))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.LocalDivisorSpaces) (hν : ν.supp = Ps)
    (h_loc_21403 : ∀ p ∈ Ps, ν.n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)))) :
    let S : ℝ := N * (R + 2)
    let height_margin_inequality : ℝ := N * w.extension_set_of_finset * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + height_margin_inequality) ∧
      dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ε' + 5 * N * δ ∧
      w.local_divisor_weight ν y ≤ N * D - ∑ p ∈ Ps, w.log_place_weight p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) + height_margin_inequality := by
  intro S height_margin_inequality
  obtain ⟨y, x, h_loc_18401, hy, -, hyb, hb, hx0, hxb, hxn, h_loc_19747⟩ := equivariant_family_restriction w hI Θ Ps four_to_nine_index h_loc_23063 h_ne_zero_772 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ h_loc_1054 hN sequence_index_bound h_loc_7291 hU I hIn hId ν h_loc_21403
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_4414 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have h_loc_1248 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have h_le_5883 : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  set ε₁ : ℝ := ε' + √(N : ℝ) * δ with hε₁
  have h_le_6160 : ε' ≤ ε₁ := by rw [hε₁]; have := mul_nonneg h_le_4414 hδ.le; linarith
  have h_ne_zero_121 : dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √(N : ℝ) * ε₁ := by
    rw [hε₁, mul_add, ← mul_assoc, h_loc_1248]; exact hyb
  have h_loc_7375 : ∀ p ∈ Ps, ∀ i, γ p - ε₁ * ϱ p ≤ (w.exists_alg_closed_valuation_extension p).b (y i) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (x p)) := by
    intro p hp i
    have := hxb p hp i
    have := mul_le_mul_of_nonneg_right h_le_6160 (h_loc_18401 p hp)
    linarith
  obtain ⟨v, wed_100, h_loc_15804, h_loc_22464⟩ := weighted_valuation_sum_bound w hN Ps ν hν hR hδ hδ1 γ ϱ h_loc_18401 _ y hy h_ne_zero_121 hb x hx0 h_loc_7375 hxn h_loc_19747
  refine ⟨v, wed_100, ?_, ?_⟩
  · have : √(N : ℝ) * ε₁ + 4 * N * δ = √(N : ℝ) * ε' + 5 * N * δ := by
      rw [hε₁, mul_add, ← mul_assoc, h_loc_1248]; ring
    linarith
  · refine h_loc_22464.trans ?_
    have h_loc_5629 : ∀ p ∈ Ps, w.log_place_weight p * (N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) ≤
        w.log_place_weight p * (N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p) := by
      intro p hp
      have hl : 0 ≤ w.log_place_weight p :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hl
      have h_loc_8684 := h_loc_18401 p hp
      have h_loc_5084 : (N : ℝ) * √(N : ℝ) ≤ N ^ 2 := by nlinarith
      have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have hk : 0 ≤ δ * ϱ p := mul_nonneg hδ.le h_loc_8684
      have e1 : N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p =
          N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p
            + (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) := by
        rw [hε₁]; linear_combination (-(δ * ϱ p)) * h_loc_1248
      rw [e1]
      have : 0 ≤ (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) :=
        mul_nonneg (by nlinarith) hk
      linarith
    have := Finset.sum_le_sum h_loc_5629
    linarith

end com_125.Field.Quantitative_1
