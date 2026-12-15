module
public import P.IsScalarMatrix_M39924
public import P.IsAlgebraicMapOfMapsTo_M79229
public import P.HeightBoundOfLocalBounds_M62939
public import P.FinsumPrimesOver_M29358
public import P.HeightOnePrimeProperty_M47420
public import P.HeightAlgebraMap_M65979

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module
open scoped Classical

theorem arithmetic_weierstrass_bound : weierstrass_reduction_condition_8 := by
  intro h_le_2234 L _ _ ι p _ τ j ξ ψ Z g hp hτ _ hψ hmo int_109
  obtain ⟨N, A, r, b, β, n, m, R, hR, h_loc_20689⟩ := h_le_2234 p ψ.det (le_trans (by norm_num) hp) hψ
  obtain ⟨e, H, M, _, _, _, _, _, κ, ζ, W, P, γ₀, M', _, _, _, κ', ρ, hζ, h_le_2181, hΔ, h_le_3896, h_loc_6163, hκ',
    h_loc_367, hρ, h_lt_505, hH, h_loc_1282, hle, h_mem_1801⟩ := modular_discriminant_family_bound ι hp τ j ξ hτ hR h_loc_20689 ψ rfl hmo
  let _ : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
  have : IsScalarTower L M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨h_loc_4271, hsize⟩ := modular_extension_estimate ι hp τ j ξ hτ hζ h_le_2181 hΔ P h_le_3896 γ₀ h_loc_6163 κ' hκ' h_loc_367 hR
    ψ rfl e hle H hH h_loc_1282 h_mem_1801 ρ hρ h_lt_505 Z g int_109
  set c : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 8 with hc
  set S : HeightOneSpectrum (𝓞 M') → ℝ := fun w' => ∑ w ∈ Z,
    if prime_lies_over w' w then g w * prime_ideal_index_1 (F := L) w' else 0 with hS
  have hS0 : ∀ w', 0 ≤ c * S w' := fun w' => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun w hw => by
      split_ifs
      · exact mul_nonneg (int_109 w hw).2.2.1.le (Nat.cast_nonneg _)
      · exact le_rfl)
  have h_loc_22416 := height_one_prime_property M' ρ (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) p (2 * N)
    A (fun w' => c * S w') Fact.out (by have := hR.pos.1; omega)
    (le_trans hR.pole (Nat.mul_le_mul_left _ (by omega))) h_lt_505 hS0 h_loc_4271 hsize
  rw [height_algebra_map, height_algebra_map] at h_loc_22416
  have hsum : (∑ᶠ w', c * S w' * log (Ideal.absNorm w'.asIdeal)) =
      c * ∑ᶠ w', S w' * log (Ideal.absNorm w'.asIdeal) := by
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_assoc _ _ _
  have key : c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L) ≤
      2 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3) := by
    rw [← finsum_primes_over_1 (M := M') Z g, ← mul_div_assoc, ← hsum]
    exact h_loc_22416
  have hlhs : (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L =
      2 * (c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L)) := by
    rw [hc]
    ring
  rw [hlhs]
  linarith

end Corollaries_1.SubspaceDegree
