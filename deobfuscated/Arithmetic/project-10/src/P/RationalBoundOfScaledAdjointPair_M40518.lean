module

public import P.LatticeProductComparison_M66684
public import P.ObservableFiltrationHypotheses_M24916

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixMethods
open DenseRationalPlaceSystem weighted_atlas_transform int_102.Sub

theorem sum_log_bounds_le {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    height_margin_inequality e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_le_7456 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have exi_138 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have h_le_2900 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have h_le_1853 : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have h_loc_23805 : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) exi_138 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count h_le_1853 h_le_2900 (by positivity)
  have second : scaled_observable_preserves_invariant_tensors (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (integral_bound_mono_1 (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left h_loc_23805 (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (h_le_2900.trans h_le_1853)
    rw [scaled_observable_preserves_invariant_tensors]
    push_cast at h₁ ⊢
    linarith
  rw [height_margin_inequality, Real.log_pow, ← mul_assoc]
  linarith

variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k)

abbrev rational_bound_of_scaled_adjoint_pair (e : ℕ) : A.M.Sub (Fin e ⊕ ObservableFiltrationHypotheses E.R) := is_big_o_finset_sum ⊤ (lam E.z E.R)
abbrev differential_dependence_of_paired_bounds (e : ℕ) : Matrix (ObservableFiltrationHypotheses E.R) (Fin e ⊕ ObservableFiltrationHypotheses E.R) ℤ := residue_basis_lifts_of_injective_matrix (co E.exists_factorial_unit_threshold_of_std E.R e)

theorem matrix_map_bound (e : ℕ) : E.map_111 e = (lam E.z E.R).exi_108 (cast_int_matrix ℚ (co E.exists_factorial_unit_threshold_of_std E.R e)) :=
  degree_filtration_eq_matrix_image E.toData_1 E.cast E.one e

theorem matrix_map_prime_bound {P : Nat.Primes} {E' : Data_1 (A.res P).M k} (h : E.IsValuationRingSpecialization P E') (e : ℕ) :
    E'.map_111 e = (A.red P (lam E.z E.R)).exi_108 (cast_int_matrix _ (co E.exists_factorial_unit_threshold_of_std E.R e)) := by
  rw [degree_filtration_eq_matrix_image E' h.1 E.one, map_residue_lam, h.2.2, funext h.2.1]

theorem reduction_filtration_le {P : Nat.Primes} {E' : Data_1 (A.res P).M k} (h : E.IsValuationRingSpecialization P E') (e : ℕ) :
    A.red P (E.map_111 e) ≤ E'.map_111 e := by
  rw [matrix_map_bound, matrix_map_prime_bound E h, ← top_inf_eq (exi_108 _ (lam E.z E.R))]
  exact (bound_after_specialization P _ ⊤ _).trans inf_le_right

variable (d : SubspaceDegree A)

include d in
theorem place_weight_pair_bound {P : Nat.Primes} {E' : Data_1 (A.res P).M k} (h : E.IsValuationRingSpecialization P E') (e : ℕ) :
    Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) ≤ A.prime_subspace_weight P (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e) := by
  rw [matrix_map_bound, matrix_map_prime_bound E h]
  exact generated_sublattice_prime_bound _ d (lambda_generated_sublattice E) P

theorem local_divisor_dimension_estimate (ν : LocalDivisorSpaces A) {e m : ℕ} (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) (he : e ≤ 3 * m) (hm : E.arithmetic_compatibility_of_three_comparisons ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.local_divisor_weight ν (E.z v) - d.local_divisor_weight_1 ν (prime_degree_bounds_map_cast_int_matrix (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.local_divisor_weight_1 ν (E.map_111 e) := by
  have hH := one_le_height_3 E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := sublattice_prime_weight_bound (co E.exists_factorial_unit_threshold_of_std E.R e) d ν (lambda_generated_sublattice E) one (cofactor_matrix_bound E e) s hs
  rw [local_weight_lam_eq_sum_neg, Fintype.card_fin, card_observable_filtration, ← Data_1.arithmetic_compatibility_of_three_comparisons, ← matrix_map_bound] at law
  linarith [sum_log_bounds_le he hm (hR.trans hm) hH]

theorem local_divisor_weight_lower_bound (ν : LocalDivisorSpaces A) {e : ℕ} (he : 2 * E.arithmetic_compatibility_of_three_comparisons ≤ e) :
    ∑ v, -d.local_divisor_weight ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.local_divisor_weight_1 ν (E.map_111 e) := by
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with hR | hR
  · have empty : IsEmpty (ObservableFiltrationHypotheses E.R) := Fintype.card_eq_zero_iff.1 (by rw [card_observable_filtration, ← Data_1.arithmetic_compatibility_of_three_comparisons, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← product_top_eq_top, Subsingleton.elim (fun _ : ObservableFiltrationHypotheses E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← local_weight_lam_eq_sum_neg, matrix_map_bound, top, matrix_comap_top, d.local_divisor_weight_top, d.local_divisor_weight_top, zero_sub, neg_nonpos]
    positivity
  · have law := local_divisor_dimension_estimate E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [prime_degree_bounds_map_cast_int_matrix, map_residue_lifts, map_sum_top_eq_top _ _ (map_top_cast_matrix E.toData_1 E.cast E.one he), d.local_divisor_weight_top, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem prime_weight_logarithmic_estimate (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) {e : ℕ} (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.prime_subspace_weight P (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e) * Real.log P -
      90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ d.deg (E.map_111 e) := by
  have law := local_divisor_dimension_estimate E d (LocalDivisorSpaces.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.trivial_divisor_degree, d.log_triv_eq_degree, mul_comm (Real.log _) (A.prime_subspace_weight _ _ _)] at law
  linarith [d.nonpos _ (generated_sublattice_map_2 (cast_int_matrix ℚ (differential_dependence_of_paired_bounds E e)) (generated_sublattice_combine generated_sublattice_top_1 (lambda_generated_sublattice E)))]

end PrimeMatrixMethods
end Ari_102
