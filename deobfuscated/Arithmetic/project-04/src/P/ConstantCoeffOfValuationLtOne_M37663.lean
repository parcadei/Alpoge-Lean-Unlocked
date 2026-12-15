module
public import P.IsScalarMatrix_M39924
public import P.PrimeResidueBoundOfEstimates_M45236
import all P.LocalFactorCongruence_M58271

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : residue_ring_mod_nat p → Fin r → Fin r → prime_complex_subring p} {R : residue_ring_mod_nat p → ℍ → ℍ → ℂ}

theorem constant_coeff_of_valuation_lt_one (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0) {ψ ψ' : residue_ring_mod_nat p} (hψ : ψ.det = t)
    (hψ' : ψ'.det = t) (k : ℤ) : c ψ' k 0 = c ψ k 0 := by
  have hu : IsUnit ψ.det := (hψ ▸ ht).isUnit
  have hg : (ψ' * ψ⁻¹).det = 1 := by
    rw [det_mul, hψ', ← hψ, mul_comm, det_nonsing_inv_mul_det _ hu]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 ⟨ψ' * ψ⁻¹, hg⟩ 1 k 0
  simpa [Matrix.mul_assoc, nonsing_inv_mul _ hu] using h

theorem matrix_condition_of_kernel_expansion (hF : matrix_fourier_inversion_and_hyperplane_sum) (blo_104 : modular_discriminant_surj_and_orbit_fibers) (hO : valuation_bound_condition_7) (hS : torsion_coordinate_polynomial_valuation_condition_1)
    (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0) (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) :
    matrix_kernel_condition t R := by
  intro ψ ψ' τ₁ τ₂ hψ hψ' hX
  obtain ⟨s, hs, hsum⟩ := matrix_residue_sum_formula blo_104 hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have height_bound_prod := analytic_order_prod (Finset.univ.filter fun ψ : residue_ring_mod_nat p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.kernel_analytic_at_right (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq blo_104 H ht τ₁] at height_bound_prod
  rw [discriminant_difference_product hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at height_bound_prod
  have hle := fun (φ : residue_ring_mod_nat p) (hφ : φ.det = t) =>
    term_le_of_sum_le _ _ (fun ψ => (24 * ∑ X ∈ s, polynomial_coefficient_product c ψ X).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφ⟩)
      (fun ψ' hψ' => h.coefficient_sum_local_factors hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs) height_bound_prod.ge
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle ψ' hψ'), (hle ψ hψ).trans
    (le_trans ?_ (h.coefficient_sum_local_factors hF H hψ' τ₁ τ₂ s hs))⟩
  refine Nat.cast_le.2 (Int.toNat_le_toNat (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun X hXs => ?_) (by norm_num)))
  by_cases hM : ideal_relation_condition ψ X
  · unfold polynomial_coefficient_product
    rw [hX X (hs X hXs).1 hM, constant_coeff_of_valuation_lt_one H ht hψ hψ']
  · rw [(coefficient_product_support H hψ (hs X hXs).1.1).2 hM]
    exact (coefficient_product_support H hψ' (hs X hXs).1.1).1

theorem prime_residue_estimate_of_bounds (hE : witt_discriminant_condition) (hF : matrix_fourier_inversion_and_hyperplane_sum) (blo_104 : modular_discriminant_surj_and_orbit_fibers) (hO : valuation_bound_condition_7)
    (hSt : torsion_coordinate_polynomial_valuation_condition_1) (hI : truncated_series_prime_ideal_condition) (hL : arithmetic_orbit_condition) (hH : prime_decomposition_condition_4)
    (hD : dedekind_arithmetic_condition_8) (hS : torsion_coordinate_polynomial_valuation_condition) : exists_reduction_lift_with_matrix_kernel := by
  intro p _ t hp ht
  obtain ⟨N₀, m₀, c, F, H⟩ := hE p t hp ht
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.exists_prime_kernel_expansion hF hp ht
  exact ⟨N₀ / 50, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      modular_reindex := h.modular_reindex
      level := h.level
      tensor := h.tensor
      twist := h.twist
      filtration_transport_of_isometry := h.filtration_transport_of_isometry
      filtered_independent_frame := h.filtered_independent_frame
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.local_factor_congruence hF blo_104 hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size blo_104 hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ },
    matrix_condition_of_kernel_expansion hF blo_104 hO hSt H ht h⟩

end Corollaries_1.SubspaceDegree
