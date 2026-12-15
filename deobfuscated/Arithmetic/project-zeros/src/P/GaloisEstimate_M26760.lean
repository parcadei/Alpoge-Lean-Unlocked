module

public import P.UltrascaleBallFiniteFamilyBound_M42194

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_estimate : galois_number_field_condition_5 L := by
  obtain ⟨c₀, hc₀, hS⟩ := ultrascale_ball_finite_family_bound (L := L)
  refine ⟨c₀, hc₀, fun h extension_set_of_finset m0 hL => ⟨sum_index_at h.toExt, ?_⟩⟩
  intro p ι _ ℓ A R B ρ o E hA hρ ho ho' log_height_rat_cast_le_1 hpr hn hE hι hR hB h_loc_3018 h_loc_12641 h_loc_13249 extension_size_le
  obtain ⟨U, hlen, hb⟩ := hS h extension_set_of_finset m0 hL p ι ℓ A R B ρ o E hA hρ ho ho' log_height_rat_cast_le_1 hpr hn hE hι hR hB h_loc_3018 h_loc_12641
    h_loc_13249 extension_size_le
  have h_lt_505 : 0 < ρ := by linarith
  have hinv : ρ⁻¹ ≤ ρ / 2 := by
    rw [inv_le_iff_one_le_mul₀ h_lt_505]
    nlinarith
  exact ⟨U.s.differential_height_of_lattice_pairs, hlen, U.alg_100 (by linarith) hn (ho'.trans hinv) hb⟩

end ExtendedRiemannHypothesis_1.Sub_100
