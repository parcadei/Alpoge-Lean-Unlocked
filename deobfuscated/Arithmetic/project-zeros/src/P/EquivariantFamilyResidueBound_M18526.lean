module

public import P.WeightedValuationSumBound_M91703
public import P.EquivariantFamilyRestriction_M56080
public import P.WeightedSumOnCountFibre_M95182

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable (w : FlatUltrafilterModel)

theorem equivariant_family_residue_bound (hI : masked_coefficient_condition_1 w.A) {Γ h_arg_513 : Type} [Fintype Γ] [Fintype h_arg_513] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (four_to_nine_index : (characteristic_locus → Γ) → w.A.M.F) (h_loc_23063 : Eqv four_to_nine_index) (h_ne_zero_772 : ∀ X, siegel_uniformization_1 X → (four_to_nine_index X).mul_volume_ball_le_lintegral_of_circle_average = 0)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, siegel_uniformization_1 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (four_to_nine_index X) ≤ ε') (hζ : ∀ X, siegel_uniformization_1 X → isi_100 (four_to_nine_index X) ≤ ζ)
    (t : Nat.Primes → (characteristic_locus → Γ × h_arg_513) → w.A.M.F) (ht : ∀ P, EquivariantFiltrationAssignment (t P))
    (htp : ∀ P E, siegel_uniformization_1 E → satisfies_masked_bounds w.A (t P E))
    (r : (P : Nat.Primes) → (characteristic_locus → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, siegel_uniformization_1 G → (r P G).mul_volume_ball_le_lintegral_of_circle_average = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ P), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      γ P ≤ (w.A.pl P).b (four_to_nine_index X) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t P (exi_114 X Rx) ⊞₂ r P G)))
    (h_loc_1054 : ∀ P ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ P), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      isi_100 (t P (exi_114 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ isi_100 (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (sequence_index_bound : Fin N → characteristic_locus → Γ) (h_loc_7291 : Fin N → characteristic_locus → h_arg_513)
    (hU : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω))
    (I : Fin N → Finset prime_measure_index) (hIn : ∀ i, DependsOn (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (I i : Set prime_measure_index))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A) (hν : ν.supp = Ps)
    (h_loc_21403 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i)))) :
    let S : ℝ := N * (R + 2)
    let height_margin_inequality : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + height_margin_inequality) ∧
      dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.local_divisor_weight ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + height_margin_inequality := by
  obtain ⟨y, x, h_loc_18401, hy, hyb, hb, hx0, hxb, hxn, h_loc_19747⟩ := equivariant_family_restriction w hI Θ Ps four_to_nine_index h_loc_23063 h_ne_zero_772 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ h_loc_1054 hN sequence_index_bound h_loc_7291 hU I hIn hId ν h_loc_21403
  exact weighted_valuation_sum_bound w hN Ps ν hν hR hδ hδ1 γ ϱ h_loc_18401 _ y hy hyb hb x hx0 hxb hxn h_loc_19747

end com_125
