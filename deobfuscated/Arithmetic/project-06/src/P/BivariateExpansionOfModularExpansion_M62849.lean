module

public import P.ExistsAlgClosedValuationExtension_M33387
public import P.PlaneInterpolationBound_M58280

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

private lemma prime_root_pow_prime : prime_subring_element p ^ p = 1 := by
  apply Subtype.ext
  have h : (p • (1 : ZMod p)) = 0 := by simp
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

private lemma prime_root_pow_mod (n : ℕ) : prime_subring_element p ^ n = prime_subring_element p ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, prime_root_pow_prime, one_pow, one_mul]

private lemma map_prime_root_pow_1 (σ : prime_complex_subring p ≃+* prime_complex_subring p) {s : ZMod p}
    (hσ : σ (prime_subring_element p) = prime_subring_element p ^ s.val) (b : ZMod p) :
    σ (prime_subring_element p ^ b.val) = prime_subring_element p ^ (s * b).val := by
  rw [map_pow, hσ, ← pow_mul, ZMod.val_mul, ← prime_root_pow_mod]

private lemma modular_expansion_condition_1.character_sum_diagonal_scale {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
    {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p} (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hψ : ψ.GeneratedFunctionAlgebra t) {s : ZMod p} (hs : s ≠ 0) (a : ℤ) (b : ZMod p) (d : ℤ) :
    residue_character_sum c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (s * b) d =
      residue_character_sum c ψ a b d := by
  have hconj := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2
  let u : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s], by
    simp [Matrix.one_fin_two, inv_mul_cancel₀ hs], by simp [Matrix.one_fin_two, mul_inv_cancel₀ hs]⟩
  have h_loc_16003 : prime_residue_element a (s * b) d = !![1, 0; 0, s⁻¹] * prime_residue_element a b d * !![1, 0; 0, s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [prime_residue_element] <;> field_simp
  rw [residue_character_sum, residue_character_sum, h_loc_16003]
  exact hconj u _ _

private lemma modular_expansion_condition_1.map_residue_character_sum {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
    {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p} (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hψ : ψ.GeneratedFunctionAlgebra t) (σ : prime_complex_subring p ≃+* prime_complex_subring p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (prime_subring_element p) = prime_subring_element p ^ s.val) :
    MvPowerSeries.map σ.toRingHom (local_bivariate_series c ψ m₀) =
      local_bivariate_series c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ := by
  simp only [local_bivariate_series, map_prod]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.mulLeft₀ s hs) _ _ fun b => ?_
  have hb : s * b = 0 ↔ b = 0 := by simp [hs]
  simp only [Equiv.mulLeft₀_apply, hb, H.character_sum_diagonal_scale hψ hs]
  split_ifs
  · exact map_one _
  · rw [← map_prime_root_pow_1 σ hσ b]
    simp [MvPowerSeries.map_X, MvPowerSeries.map_C]

theorem modular_expansion_condition_1.bivariate_expansion_of_modular_expansion (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.GeneratedFunctionAlgebra t)
    {A : ℕ}
    (σ : prime_complex_subring p ≃+* prime_complex_subring p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (prime_subring_element p) = prime_subring_element p ^ s.val) {S S' : MvPowerSeries (Fin 2) (prime_complex_subring p)}
    (hS : represents_bivariate_expansion A (two_variable_modular_kernel c ψ m₀ N₀) S)
    (hS' : represents_bivariate_expansion A (two_variable_modular_kernel c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀) S') :
    MvPowerSeries.map σ.toRingHom S = S' := by
  have hbdd : ∃ k : ℕ, ∀ φ : PairedCoordinateIndices p, φ.GeneratedFunctionAlgebra t → ∀ i, residue_pair_coefficient i c φ m₀ N₀ ≤ (A + k : ℕ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range
      fun x : PairedCoordinateIndices p × Fin 2 => residue_pair_coefficient x.2 c x.1 m₀ N₀).bddAbove
    refine ⟨B.toNat, fun φ _ i => ?_⟩
    have h := hB ⟨(φ, i), rfl⟩
    simp only at h
    omega
  obtain ⟨k, hk⟩ := hbdd
  obtain ⟨G, hG, h_arg_12112⟩ := H.modular_kernel_expansion_1 ht hk
  have hψ' : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : PairedCoordinateIndices p).GeneratedFunctionAlgebra t := hψ.conj hs
  have h₁ := (hS.diagonal_monomial_series_shift k).plane_interpolation_bound (hG ψ hψ)
  have h₂ := (hS'.diagonal_monomial_series_shift k).plane_interpolation_bound (hG _ hψ')
  have h₃ := congrArg (MvPowerSeries.map σ.toRingHom) h₁
  rw [map_mul, map_mul, H.map_residue_character_sum hψ σ hs hσ, h_arg_12112 σ s hs hσ ψ hψ, ← h₂,
    MvPowerSeries.map_monomial, map_one] at h₃
  ext1 e
  have h₄ := congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 k + e)) h₃
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using h₄

end PrimeValuations.E
