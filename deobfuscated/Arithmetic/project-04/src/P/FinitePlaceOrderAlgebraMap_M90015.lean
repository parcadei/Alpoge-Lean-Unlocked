module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666
public import P.MapTorsionCoordinate_M89144
public import P.FinitePlaceOrderMap_M31373
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma finite_place_order_algebra_map {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : prime_lies_over w v) (x : F) :
    finite_place_order w (algebraMap F L x) = prime_ideal_index_1 (F := F) w * finite_place_order v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold finite_place_order prime_ideal_index_1
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

omit [NumberField F] [NumberField L] in
private lemma map_point_ne_zero {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) Q).xRep 0 = σ (Q.xRep 0) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

omit [NumberField F] [NumberField L] in
private lemma torsion_coordinate_fixed {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {σ : L ≃ₐ[F] L}
    (hσ : torsion_action_compatible e σ 1) (a : Fin 2 → ZMod p) :
    σ (torsion_point_coordinate e 0 a) = torsion_point_coordinate e 0 a := by
  have hx : σ ((e a).xRep 0) = (e a).xRep 0 := by
    rw [← map_point_ne_zero σ, hσ a, Matrix.one_mulVec]
  simp only [torsion_point_coordinate, map_div₀, map_mul, map_add, AlgEquiv.commutes, map_ofNat, hx]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem modular_valuation_reduction_1
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_arg_8061 : torsion_expansion_initial_coefficients) (h_subset_63 : polynomial_valuation_principle)
    (h_loc_3705 : number_field_dedekind_condition) (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (wed_100 : 0 < -finite_place_order v (jInv_1 W) ∧ -finite_place_order v (jInv_1 W) < p) :
    ∃ y : L, y ≠ 0 ∧ (∀ σ : L ≃ₐ[F] L, torsion_action_compatible P.e σ 1 → σ y = y) ∧
      ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (p : ℤ) * finite_place_order w y = prime_ideal_index_1 (F := F) w * m := by
  have hpp : (p : ℕ).Prime := Fact.out
  have hN : 0 < prime_ideal_index_1 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h_loc_11716 : finite_place_order w (algebraMap F L (jInv_1 W)) = prime_ideal_index_1 (F := F) w * finite_place_order v (jInv_1 W) :=
    finite_place_order_algebra_map hwv _
  have h_lt_722 : finite_place_order w (algebraMap F L (jInv_1 W)) < 0 := by
    rw [h_loc_11716]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hN) (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := modular_polynomial_reduction h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851
    h_mem_1090 blo_104 h_arg_8061 h_subset_63 h_loc_3705 h_lt_508 h_le_3344 hΔ hp hζ P hwv h_le_5589 wed_100
  refine ⟨torsion_point_coordinate P.e 0 a - torsion_point_coordinate P.e 0 b, ?_, ?_,
    (p - 1) * finite_place_order v (jInv_1 W), ?_, ?_⟩
  ·
    intro h0
    rw [h0] at hab
    have h_loc_23187 : finite_place_order w (0 : L) = 0 := by simp [finite_place_order]
    rw [h_loc_23187, mul_zero] at hab
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
      omega
    nlinarith
  · intro σ hσ
    rw [map_sub, torsion_coordinate_fixed P.e hσ, torsion_coordinate_fixed P.e hσ]
  ·
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
    rintro hd
    rcases hpz.dvd_or_dvd hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : 0 < t := by nlinarith
      have h3 : t < 1 := by nlinarith
      omega
    · have h1 : t < 0 := by nlinarith
      have h3 : -1 < t := by nlinarith
      omega
  · rw [hab, h_loc_11716]
    ring

end Corollaries_1
