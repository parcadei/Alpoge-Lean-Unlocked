module
public import P.ProjectionZeroImp_M71341
public import P.ExistsWeightedFiberApproximation_M92514
public import P.DistLeOfObservableFamilyClose_M80661

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def local_divisor_spaces_of_finset (Ps : Finset (PadicComplexValuation L)) (x : PadicComplexValuation L → w.W.M.F) : w.LocalDivisorSpaces :=
  ⟨Ps, fun p => (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (x p), fun p => ((w.exists_alg_closed_valuation_extension p).filtration_projection_properties (x p) 0).2.1⟩

theorem weighted_valuation_sum_bound {N : ℕ} (hN : 1 ≤ N) (Ps : Finset (PadicComplexValuation L)) (ν : w.LocalDivisorSpaces) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : PadicComplexValuation L → ℝ) (h_loc_18401 : ∀ p ∈ Ps, 0 ≤ ϱ p)
    (b y : Fin N → w.W.M.F) (hy : ∀ i, w.IsRat (y i) R D)
    (hyb : dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ b) ≤ √N * ε')
    (hb : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ b) ≤ √N * ζ)
    (x : PadicComplexValuation L → w.W.M.F) (hx0 : ∀ p, mem_polar_cone_1 (x p))
    (hxb : ∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.exists_alg_closed_valuation_extension p).b (y i) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (x p)))
    (hxn : ∀ p ∈ Ps, isi_100 (x p) ≤ 3 * N * ϱ p)
    (h_loc_19747 : ∀ p ∈ Ps, dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (x p)) (ν.n p) ≤ ϱ p) :
    let S : ℝ := N * (R + 2)
    let height_margin_inequality : ℝ := N * w.extension_set_of_finset * S * Real.log (2 * S / δ)
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (N * D + height_margin_inequality) ∧
      dist v (prime_power_fiber_scaling_finset_sum Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.local_divisor_weight ν v ≤ N * D - ∑ p ∈ Ps, w.log_place_weight p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ p) + height_margin_inequality := by
  intro S height_margin_inequality
  obtain ⟨v, h_mem_2323, h_loc_15804, h_loc_22464⟩ := weighted_fiber_estimate_finset w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
    (fun i _ => (hy i).mean) (R := R) (δ := δ) (S := S) (E := 4 * N * δ) (fun _ => D) (fun _ => 0)
    (fun i _ => ⟨y i, hy i, by simp⟩) hδ hδ1 hR rfl (by simp)
  have h_loc_22266 : ∑ _i ∈ (Finset.univ : Finset (Fin N)), D = N * D := by simp
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [h_loc_22266] using h_mem_2323
  · calc dist v (prime_power_fiber_scaling_finset_sum Finset.univ b)
        ≤ dist v (prime_power_fiber_scaling_finset_sum Finset.univ y) + dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ b) := dist_triangle _ _ _
      _ ≤ 4 * N * δ + √N * ε' := add_le_add h_loc_15804 hyb
      _ = √N * ε' + 4 * N * δ := by ring
  · have h_loc_21870 : isi_100 v ≤ √N * ε' + 4 * N * δ + √N * ζ := by
      have h1 : dist v 0 ≤ dist v (prime_power_fiber_scaling_finset_sum Finset.univ b) + dist (prime_power_fiber_scaling_finset_sum Finset.univ b) 0 := dist_triangle _ _ _
      have h2 : dist v (prime_power_fiber_scaling_finset_sum Finset.univ b) ≤ dist v (prime_power_fiber_scaling_finset_sum Finset.univ y) + dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ b) :=
        dist_triangle _ _ _
      show dist v 0 ≤ _
      have hb' : dist (prime_power_fiber_scaling_finset_sum Finset.univ b) 0 ≤ √N * ζ := hb
      linarith
    have h1 := h_loc_22464 (local_divisor_spaces_of_finset w Ps x)
    have height_cons_one_le_sum : v.mul_volume_ball_le_lintegral_of_circle_average = 0 := h_mem_2323.mean
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have prime_bound_le : 0 ≤ δ := hδ.le
    have hP : ∀ P ∈ Ps,
        w.log_place_weight P * (w.exists_alg_closed_valuation_extension P).b v ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)) - w.log_place_weight P * (w.exists_alg_closed_valuation_extension P).b v (ν.n P)
          - ∑ i, w.log_place_weight P * (w.exists_alg_closed_valuation_extension P).b (y i) ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P))
          + 4 * N * δ * (w.log_place_weight P * isi_100 (x P))
        ≤ -(w.log_place_weight P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ w.log_place_weight P := div_nonneg (Real.log_nonneg (by exact_mod_cast (P.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      have hlip := pairing_lipschitz_on_zero_fiber (w.exists_alg_closed_valuation_extension P) height_cons_one_le_sum ((w.exists_alg_closed_valuation_extension P).filtration_projection_properties (x P) 0).2.1 (ν.compact_chart_density_gluing P)
      have h_loc_1054 := h_loc_18401 P hPs
      have hac : (w.exists_alg_closed_valuation_extension P).b v ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)) - (w.exists_alg_closed_valuation_extension P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : isi_100 v * dist ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul h_loc_21870 (h_loc_19747 P hPs) dist_nonneg (le_trans (matrix_norm_nonneg v) h_loc_21870)
        linarith
      have uniform_points_of_torsion_orbit_sum : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.exists_alg_closed_valuation_extension P).b (y i) ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hxb P hPs i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      have hxs : 4 * N * δ * isi_100 (x P) ≤ 4 * N * δ * (3 * N * ϱ P) :=
        mul_le_mul_of_nonneg_left (hxn P hPs) (by positivity)
      have hsq : √N * (ε' + ζ) = √N * ε' + √N * ζ := by ring
      have hNN : (N : ℝ) * δ * ϱ P ≤ N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ N ^ 2 := by nlinarith
        have h0 : 0 ≤ δ * ϱ P := mul_nonneg prime_bound_le h_loc_1054
        nlinarith
      have h_loc_19016 : (w.exists_alg_closed_valuation_extension P).b v ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)) - (w.exists_alg_closed_valuation_extension P).b v (ν.n P)
          - ∑ i, (w.exists_alg_closed_valuation_extension P).b (y i) ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)) + 4 * N * δ * isi_100 (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl h_loc_19016
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [MaskedCoefficientBounds.local_divisor_weight, polynomial_sum_bound, MaskedCoefficientBounds.local_divisor_measure, local_divisor_spaces_of_finset] at h1
    rw [MaskedCoefficientBounds.local_divisor_weight, hν]
    have h_le_1971 : ∀ P, dist ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)) ProjectiveKobayashiChain.o = isi_100 (x P) := fun P => by
      rw [(w.exists_alg_closed_valuation_extension P).dist_basepoint_eq_filtration_value (x P), normalize_eq_self_of_zero (hx0 P).mul_volume_ball_le_lintegral_of_circle_average]
    simp only [h_le_1971] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, w.log_place_weight P * (w.exists_alg_closed_valuation_extension P).b (y i) ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, w.log_place_weight P * (w.exists_alg_closed_valuation_extension P).b (y i) ((w.exists_alg_closed_valuation_extension P).exists_fixed_tripotent_of_idempotent (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith


end com_125.Field.Quantitative_1
