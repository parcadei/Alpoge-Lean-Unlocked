import P.WeightedIrreducibilityBounds_M55354
import P.ExistsIntermediateFieldDescent_M74091
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuedPolynomialRing_2
open MvPolynomial Set

theorem uniform_points_polynomial_condition : UniformPoints_1.weighted_chart_height_transfer := by
  intro K _ _ n b z P h ⟨M, l, A, Q, F, dA, theta_relation_value, _, ⟨y, q, i₀, q0, entry_condition⟩, complex_auxiliary_function_1, upper_half_plane_twist, tg⟩
  have a0 : ∀ i, aeval z (A i) ≠ 0 := fun i e => mul_ne_zero i₀.2.1 (q0 i) ((i₀.2.2 i).trans (exi_145 h e i₀.1))
  refine ⟨M, l, A, dA, ?_⟩
  intro x
  have e : ∀ i, aeval x (Q (some i)) = z i * aeval x (Q none) := fun i => by
    have := up h (a0 0) A (rename Sum.inr (Q (some i)) - X (Sum.inl i) * rename Sum.inr (Q none)) fun y q m => by
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      exact sub_eq_zero.2 (complex_auxiliary_function_1 y q m i)
    rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X] at this
    exact sub_eq_zero.1 this
  have n0 : aeval x (Q none) ≠ 0 := fun t => entry_condition (by
    have := exists_prime_le_of_derivative_det_not_mem h (a0 0) A (rename Sum.inr (Q none)) (by rw [aeval_rename]; exact t) i₀
    rwa [eval_rename] at this)
  have m : ∀ o, aeval x (Q o) ∈ IntermediateField.adjoin ℂ (range x) := fun o =>
    IntermediateField.algebra_adjoin_le_adjoin ℂ _ ((Algebra.adjoin_range_eq_range_aeval ℂ x).ge ⟨Q o, rfl⟩)
  refine ⟨fun c => ⟨div_ne_zero (a0 c) (a0 0), fun r s => ?_⟩, fun i => ?_, aeval x (Q none), n0, fun O o => ?_⟩
  · have f : ∀ j, F c j ∈ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ fun i => x i / x c := fun j => by
      have := up h (a0 c) A (rename Sum.inr (F c j)) fun y q m => by
        rw [eval_rename]
        exact upper_half_plane_twist y c q m j
      rw [aeval_rename] at this
      rw [show (fun i => x i / x c) = fun i => aeval z (A i) / aeval z (A c) from funext fun i => div_div_div_cancel_right₀ (a0 0) _ _]
      exact this
    obtain ⟨J, t⟩ := tg c r fun j => s (f j)
    exact ⟨J, fun w u => t w fun j => u _ (f j)⟩
  · rw [eq_div_of_mul_eq n0 (e i).symm]
    exact div_mem (m _) (m _)
  · have v : ∀ j, O.valuation (aeval x (Q j)) ≤ UniformBounds_1.ht x O ^ b := fun j =>
      valuation_aeval_le_pow O o (le_max_left _ _) (fun i => (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)).trans (le_max_right _ _)) (theta_relation_value j)
    obtain ⟨i, -, t⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (z i)
    rcases max_choice 1 (ValuedFieldExtensions_6.sup_coordinate_valuation O z) with u | u
    · rw [show UniformBounds_1.ht z O = 1 from u, mul_one]
      exact v none
    · rw [show UniformBounds_1.ht z O = O.valuation (z i) from u.trans t, ← map_mul, mul_comm, ← e i]
      exact v _
end UniformPoints_1.ValuedPolynomialRing_2
