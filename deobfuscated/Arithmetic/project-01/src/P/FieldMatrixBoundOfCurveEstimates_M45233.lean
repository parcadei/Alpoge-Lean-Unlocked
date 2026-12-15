import Mathlib
import P.LogarithmicBound_M17078
set_option autoImplicit false

namespace MatrixSubmoduleGeometry
open Matrix

private lemma mixed_coordinate_pairing {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    exists_integral_adjoint_separator E (mixed_monomial_coordinate a) (mixed_monomial_coordinate b) = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
  simp [exists_integral_adjoint_separator, mixed_monomial_coordinate, dotProduct, mulVec, Matrix.map_apply]

private lemma half_vector_mem_dual {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ))
    (hL : ∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) (a : ι → ℤ) : Dual E L (exists_fraction_of_adjoin_eq 2 a) := by
  intro b hb
  obtain ⟨b', rfl⟩ := hL b hb
  refine ⟨a ⬝ᵥ E *ᵥ b', ?_⟩
  rw [← mixed_coordinate_pairing]
  have h1 : exists_fraction_of_adjoin_eq 2 a = (1 / 2 : ℝ) • mixed_monomial_coordinate a := by
    ext i; simp [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate]; ring
  have h2 : mixed_monomial_coordinate (2 • b') = (2 : ℝ) • mixed_monomial_coordinate b' := by
    ext i; simp [mixed_monomial_coordinate]
  rw [h1, h2]
  simp only [exists_integral_adjoint_separator, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem field_matrix_bound_of_curve_estimates : uniform_lie_comparison → card_common_zeros_le_of_not_dvd → exists_small_kernel_vector_3 → curve_point_bound_3 → matrix_field_extension_condition := by
  intro hA1 finite_group_eq submodule_geometry_eq submodule_geometry ι _ _ R₀ hR hκ
  obtain ⟨c, evr_100, hc⟩ := logarithmic_bound_4 (Fintype.card ι) R₀ hR hκ
  refine ⟨c, PolynomialMatrix_4.up evr_100, ?_⟩
  clear evr_100 hκ hR
  intro E J θ k _ η L N' ω W hθ hdom hN' h_loc_4797 hlo_146 hω h_loc_968 h_loc_19729 hW
  have bounded_specialize_integer_variables : mixed_monomial_coordinate ω ≠ 0 := by
    intro h
    apply h_loc_968
    funext i
    simpa [mixed_monomial_coordinate] using congrFun h i
  have hs : 0 < exists_bounded_radical_certificate E J (mixed_monomial_coordinate ω) := hθ.cont_diff_and_polynomial_of_linear_generators.pos _ bounded_specialize_integer_variables
  obtain ⟨M, hM, hineq, hbound⟩ :=
    hc (Module.finrank ℚ k) η (exists_bounded_radical_certificate E J (mixed_monomial_coordinate ω)) hdom.nonneg hs
  have h_linIndep_45 : ∀ y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ, (∀ i, Dual E L (y i)) →
      ∃ ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ, ξ ≠ 0 ∧
        ∀ x ∈ W, ∑ i, ξ i * PeriodUniformization E (y i) θ x = 0 := by
    intro y hy
    exact submodule_geometry_eq ι E J _ (fun i => PeriodUniformization E (y i) θ) L N' ω W hN' h_loc_4797
      (fun i => (hA1 ι E J).2.1 (y i) θ hθ.integral_of_derivation_valuation_bounds) hW
      (finite_group_eq ι E J θ k η L N' M ω y hθ hdom hN' h_loc_4797 hω h_loc_968 h_loc_19729 hM hy hineq)
  obtain ⟨a, ha⟩ := hdom.ne
  obtain ⟨δ, prime_bound_le, hδr, hδ⟩ :=
    submodule_geometry ι E θ L W _ hθ.cont_diff_and_polynomial_of_linear_generators.ad_kernel_stable ⟨exists_fraction_of_adjoin_eq 2 a, half_vector_mem_dual E L hlo_146 a, ha⟩ h_linIndep_45
  refine ⟨δ, prime_bound_le, ?_, hδ⟩
  have hle : δ ≤ 2 * M ^ Fintype.card ι := by omega
  calc (δ : ℝ) ≤ ((2 * M ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (M : ℝ) ^ Fintype.card ι := by push_cast; ring
    _ ≤ _ := hbound

end MatrixSubmoduleGeometry

