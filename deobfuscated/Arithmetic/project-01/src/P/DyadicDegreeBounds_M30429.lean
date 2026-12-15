import P.AffineRelationSystem_M67385
import P.ExistsExponentialCountingParameters_M01710
set_option autoImplicit false

namespace PolynomialHeightEstimates.Z
open MvPolynomial hiding funext
open ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ValuedFieldExtensions_3.Y ArithmeticPolynomials_5 ArithmeticPolynomials_5.C ValuedPolynomialAlgebra ValuedPolynomialAlgebra.Z Matrix
open Module (finrank)
attribute [local irreducible] exists_ring_maps_with_nilpotent_images

theorem le_ackermann_of_normalized_inverse {i c : ℕ} {f : ℕ → ℕ} (b : has_normalized_inverse_data i c f) (h : c ≤ 65536) (x : ℕ) : f x ≤ ack (i + 1) (ack 6 x) :=
  ((b x).trans (ack_succ_add _ _ _)).trans (ack_mono_right _ (((Nat.add_le_add_left h x).trans (term_le_fibre_bound 0 _)).trans (small_index_finset_bound 0 x)))
theorem le_kronecker_bound (k : ℕ) : k ≤ norm_kronecker_eq_mul k := iterate_le_iterate (Nat.zero_le _) le_rfl
theorem sum_height_le {k : ℕ} (h : 2 ≤ k) : (T 50 k * norm_kronecker_eq_mul k + 2) * W (norm_kronecker_eq_mul k) ≤ ack 7 k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have l : n + 2 ≤ norm_kronecker_eq_mul (n + 2) := iterate_le_iterate (Nat.zero_le _) le_rfl
  have b : has_normalized_inverse_data 5 _ fun x => T 3 (W (norm_kronecker_eq_mul x)) := (arithmetic_bound_sq (by omega) 3).comp (has_normalized_inverse_data.comp (c := 17) (f := W) (fun x => (normalized_inverse_for_real_variables x).trans
    (Monotone.le_iterate_of_le (ack_mono_right 5) (fun y => ack_mono_left y (by omega)) 17 x)) (normalized_inverse_for_real_variables.valuation_le_aeval_pow (by omega) 110))
  rw [ack_succ_succ, ack_succ_succ]
  exact ((flat_local_transfer_1 3 0 (.mul (.add (.mul (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 (weighted_residue_bound 50 l))) (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 (self_le_growth _)))) .exists_exponential_counting_parameters) (.measure_singleton_eq_zero (le_iterate 0 _)))).trans
    (le_ackermann_of_normalized_inverse b (by omega) _)).trans (ack_mono_right _ (ack_mono_right _ (by have := add_lt_ack (6 + 1) n; omega)))
theorem dyadic_degree_bounds {s δ n : ℕ} (h : 3 ≤ s) (d : δ ≤ s) (l : n ≤ W (s + ack 7 s)) : ack 7 s * δ ^ n ≤ ack 8 s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have a := (lt_ack_right 7 (m + 3)).le
  have w := (le_iterate 1 _).trans (self_le_growth (T 1 (ack 7 (m + 3))))
  replace l := l.trans (mem_pow_of_le (flat_local_transfer_1 1 0 (.add (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 a)) (.measure_singleton_eq_zero (le_iterate 0 _))) le_rfl))
  refine ((flat_local_transfer_1 3 0 (.mul (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 w)) (.pow (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 (d.trans (a.trans w)))) (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 l))))).trans
    (le_ackermann_of_normalized_inverse ((arithmetic_bound_sq (by omega) 3).comp (normalized_inverse_for_real_variables.comp (arithmetic_bound_sq (by omega) 1))) (by omega) _)).trans ?_
  rw [ack_succ_succ 7, ack_succ_succ 7, ack_succ_succ 7]
  exact ack_le_ack (by omega) (ack_le_ack (by omega) (ack_mono_right _ (by have := add_lt_ack (7 + 1) m; omega)))

end PolynomialHeightEstimates.Z
