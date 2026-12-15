module
public import P.JInvariantNeZero_M30986
public import P.NotCommuteAndAnticommute_M03164
public import P.LocalComparisonOfLargePrime_M66429
public import P.FinitePlaceOrdersEqZero_M82410
public import P.FinitePlaceOrderNatCastNonneg_M68412

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem local_weierstrass_condition_2 : bounded_power_torsion_matrix_condition := by
  intro B hB F _ _ W p d _ L _ _ f a b h_loc_10644 hd hp h_monic_25 hab h_loc_3012
  obtain ⟨hΔ, commute_adjoin_of_commute_pow, h_arg_12296, -⟩ := h_loc_10644
  have hj := j_invariant_ne_zero hΔ commute_adjoin_of_commute_pow
  have hj' := j_invariant_ne_exceptional_value hΔ commute_adjoin_of_commute_pow
  obtain ⟨X₀, h_le_5730, hgen⟩ :=
    exists_cyclic_generator_of_non_cm (fun _ hα => lattice_endomorphism_is_integer f hΔ commute_adjoin_of_commute_pow a hα) h_loc_3012
  have dif_105 := prescribed_local_factors_bound hB f hΔ commute_adjoin_of_commute_pow hd a b h_le_5730 hgen
  have hpos : 0 < X₀.det := h_le_5730.1
  have hn : 1000 * X₀.det < p := by
    have : ((1000 * B (60 * d ^ 2) : ℕ) : ℤ) < p := by exact_mod_cast h_monic_25
    push_cast at this
    linarith
  have is_unit_of_matrix_base_change : (X₀.map ((↑) : ℤ → ZMod p)).det = ((X₀.det : ℤ) : ZMod p) := by
    rw [show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [is_unit_of_matrix_base_change]
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd hpos h
    linarith
  obtain ⟨M, first_period_eq, hMp, hM⟩ :=
    exists_matrix_of_prescribed_factors f h_arg_12296 hp a b hab h_le_5730 hn
  refine ⟨X₀, X₀.map ((↑) : ℤ → ZMod p), M, rfl, hgen, hY,
    large_prime_pair_relation hB f hΔ hj hj' commute_adjoin_of_commute_pow hd hp h_monic_25 a b h_le_5730 hgen hY, first_period_eq, hMp, ?_⟩
  intro w s hw h_loc_11716 hs hsab
  refine ⟨hM w s hw h_loc_11716 hs hsab, ?_⟩
  have h_le_5332 : finite_place_order w (6 * p : L) = 0 := by
    have h := finite_place_order_left_eq_zero (w := w) (x := 6 * p) (y := M) first_period_eq.ne'
      (by push_cast; exact hw)
    push_cast at h
    exact h
  exact local_comparison_of_large_prime hB f hΔ hj hj' commute_adjoin_of_commute_pow hd hp h_monic_25 a b h_le_5730 hgen w s h_le_5332 h_loc_11716 hs hsab

end Corollaries_1.SubspaceDegree
