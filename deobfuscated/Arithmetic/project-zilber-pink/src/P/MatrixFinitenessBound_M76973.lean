import P.ExistsRingMapsWithNilpotentImages_M58304
import P.FgAdjoinAndIsTranscendenceBasis_M63034

set_option autoImplicit false
namespace PolynomialMatrix_4
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace finite_encoding_bound

theorem le_iterate_bounded_step_1 {R j s : ℕ} (h : Le j R s) (k : ℕ) : Le (j + 3 * k) R (mem_succ_of_bounded_iteration^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.add Le.exists_exponential_counting_parameters).pow Le.exists_exponential_counting_parameters

theorem extension_test_set_le_bound {R N : ℕ} (hR : ContainsSpecialLinear_1 R) (hN : N ≤ R) : extension_test_set N ≤ E 2 R := by
  have a : ∀ j, Le j R N := fun _ => Le.measure_singleton_eq_zero hN
  have s : Le 4 R ((N + 4) * (2 * N + 9) + 1) :=
    ((((a 1).add Le.exists_exponential_counting_parameters).mul ((Le.mul Le.exists_exponential_counting_parameters (a 0)).add Le.exists_exponential_counting_parameters)).add Le.exists_exponential_counting_parameters)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ((N * N + (N * N + 3)) * (N * N) + 1 + 1) := ⟨_, rfl⟩
  have shifted_commutator_sandwich_eq_zero : Le 7 R k := hk ▸ Le.mul Le.exists_exponential_counting_parameters ((((((a 1).mul (a 1)).add (((a 0).mul (a 0)).add Le.exists_exponential_counting_parameters)).mul
    ((a 2).mul (a 2))).add Le.exists_exponential_counting_parameters).add Le.exists_exponential_counting_parameters)
  have K : Le (4 + 3 * k + 1) R (transfer_of_algebraic_independent_images N) := hk ▸ (le_iterate_bounded_step_1 s _).add Le.exists_exponential_counting_parameters
  have c : Le (4 + 3 * k + 1 + 4) R (extension_test_set N) := ((Le.pow Le.exists_exponential_counting_parameters K).add (a _)).add ((K.add Le.exists_exponential_counting_parameters).pow Le.exists_exponential_counting_parameters)
  have mul_106 : Le 11 R (4 + 3 * k + 1 + 4) := ((Le.add Le.exists_exponential_counting_parameters (Le.mul Le.exists_exponential_counting_parameters shifted_commutator_sandwich_eq_zero)).add Le.exists_exponential_counting_parameters).add Le.exists_exponential_counting_parameters
  exact ((c hR).trans (refinement_mono_left (valuation_comparison_of_relations hR mul_106.mono) R)).trans (matrix_diff_mono _ (le_expansion 1 R))

end finite_encoding_bound

theorem matrix_finiteness_bound : analytic_height_condition_2 := fun ι _ _ R hR hι => by
  refine ⟨finite_encoding_bound.extension_test_set (Fintype.card ι), finite_encoding_bound.extension_test_set_le_bound hR hι, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := finite_encoding_bound.prime_specialization_of_uniformizer 𝔫.toSubmodule δ _ U q x rfl ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end PolynomialMatrix_4
