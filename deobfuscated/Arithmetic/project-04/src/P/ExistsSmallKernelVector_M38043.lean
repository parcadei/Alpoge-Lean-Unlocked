import Mathlib
import P.BinaryPolynomial_M57542
import P.MapPowAndAevalOfMapMulRight_M86568
import P.ExistsHomogeneousSubstitution_M87320

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial Height

theorem C.exists_small_kernel_vector : RationalBoxApproximation.exists_small_kernel_vector_3 := by
  intro L ι κ _ _ _ row J c blo_104 hR hc h_loc_24255
  obtain ⟨c', hc', hk, hh⟩ := exists_small_kernel_vector_3 row J blo_104 hR ⟨c, hc, h_loc_24255⟩
  refine ⟨c', hc', hk, hh.trans ?_⟩
  have h1 := C.Siegel_1.log_factorial_le_square_1 (Fintype.card κ)
  have h0 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  linarith

theorem C.curve_point_bound_1 : RationalBoxApproximation.curve_point_bound_3 := by
  intro L _ _ m M U characteristic_locus Z h_mem_495 h_arg_7201 hU int_109 hcard
  obtain ⟨determinant_product_equations, h_loc_4299, h⟩ := curve_point_bound_3 h_mem_495 hU Z (fun z hz => (int_109 z hz).1) (fun z hz => (int_109 z hz).2) hcard
  exact ⟨determinant_product_equations, h_loc_4299, fun z hz h_loc_8389 => by simpa using h z hz h_loc_8389⟩

theorem C.degree_bound_of_box_mem : RationalBoxApproximation.degree_bound_of_mem_box_1 := by
  intro L _ m E G B₀ B₁ h_arg_14145 B₁' hG h0 h1 h_loc_23187 h_loc_21736
  obtain ⟨H, hH, exi_115⟩ := degree_bound_of_mem_box_1 hG B₀ B₁ h_arg_14145 B₁' h0 h1 h_loc_23187 h_loc_21736
  refine ⟨H, hH, fun x y hx hy => ?_⟩
  have eva_108 : B₁.eval x ^ m * B₁'.eval y ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  show evalEval x y H = 0 ↔ evalEval (B₀.eval x / B₁.eval x) (h_arg_14145.eval y / B₁'.eval y) G = 0
  rw [exi_115 x y hx hy, mul_eq_zero, or_iff_right eva_108]

theorem C.exists_small_irreducible_factors : RationalBoxApproximation.exists_small_irreducible_factor_set_1 := by
  intro L _ m EvenAutomorphicFunctionConditions h_loc_2794 height_bound_scaled_monomial
  obtain ⟨⟨F, hcard, hF, -, -, hcov, h_loc_11649⟩, ⟨S, hS, h_le_2334⟩, -⟩ := exists_small_irreducible_factor_set_1 h_loc_2794 height_bound_scaled_monomial
  refine ⟨⟨F, hcard, fun z hz => ?_, fun characteristic_locus h_mem_495 => ⟨(hF characteristic_locus h_mem_495).2.1, fun Z int_109 h1 h2 hc =>
    h_loc_11649 characteristic_locus h_mem_495 Z (fun z hz => int_109 z (Finset.mem_coe.mp hz)) h1 h2 hc⟩⟩, S, hS,
    fun x hx h0 => hx (h_le_2334 x h0)⟩
  obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ affine_ratio_polynomial_locus EvenAutomorphicFunctionConditions from hz))
  exact ⟨f, hf, hzf⟩

end NumberFieldPolynomials_1
