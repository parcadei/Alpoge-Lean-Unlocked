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
  unfold height_margin_inequality scaled_observable_preserves_invariant_tensors
  rw [Real.log_pow]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_7456 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_le_8075 : (R : ℝ) ≤ m := by exact_mod_cast hR
  have lie_bracket_eq_zero_of_ne : ((e - 1 : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show e - 1 ≤ 3 * m by omega)
  set n := e + 2 * (2 * R)
  have hn : (n : ℝ) ≤ 7 * m := by exact_mod_cast (show n ≤ 7 * m by omega)
  set L := Real.log (2 * H * m)
  have h0 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have h_loc_530 : Real.log (2 * (H : ℝ)) ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have h4 : Real.log (2 * n) ≤ 4 * L := by
    rw [show 4 * L = Real.log ((2 * H * m) ^ 4) by rw [Real.log_pow]; norm_num; rfl]
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; exact Real.log_nonneg
        (one_le_pow₀ (by nlinarith))
    apply Real.log_le_log (by positivity)
    nlinarith [le_self_pow₀ hm' (show 4 ≠ 0 by norm_num),
      pow_le_pow_left₀ (by positivity) (show 2 * (m : ℝ) ≤ 2 * H * m by nlinarith) 4]
  have h1 := mul_le_mul (by linarith : 2 * (R : ℝ) ≤ 2 * m) (mul_le_mul lie_bracket_eq_zero_of_ne h_loc_530 h0 (by positivity))
    (by positivity) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ 4 * L))
  have h5 : (m : ℝ) * L ≤ m ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) (h0.trans h_loc_530)
  push_cast at h1 ⊢
  nlinarith

variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k)

abbrev rational_bound_of_scaled_adjoint_pair (e : ℕ) : A.M.Sub (Fin e ⊕ ObservableFiltrationHypotheses E.R) := is_big_o_finset_sum ⊤ (lam E.z E.R)
abbrev differential_dependence_of_paired_bounds (e : ℕ) : Matrix (ObservableFiltrationHypotheses E.R) (Fin e ⊕ ObservableFiltrationHypotheses E.R) ℤ := residue_basis_lifts_of_injective_matrix (co E.exists_factorial_unit_threshold_of_std E.R e)

theorem matrix_map_bound (e : ℕ) : E.map_111 e = (lam E.z E.R).exi_108 (cast_int_matrix ℚ (co E.exists_factorial_unit_threshold_of_std E.R e)) :=
    degree_filtration_eq_matrix_image E.toData_1 E.cast E.one e

theorem matrix_map_prime_bound {P : Nat.Primes} {E' : Data_1 (A.res P).M k} (h : E.IsValuationRingSpecialization P E') (e : ℕ) :
    E'.map_111 e = (A.red P (lam E.z E.R)).exi_108 (cast_int_matrix _ (co E.exists_factorial_unit_threshold_of_std E.R e)) := by
  obtain ⟨hg, hz, hR⟩ := h
  rw [degree_filtration_eq_matrix_image E' hg E.one e, map_residue_lam, show E'.z = _ from funext hz, hR]

theorem reduction_filtration_le {P : Nat.Primes} {E' : Data_1 (A.res P).M k} (h : E.IsValuationRingSpecialization P E') (e : ℕ) :
    A.red P (E.map_111 e) ≤ E'.map_111 e := by
  have key := bound_after_specialization P (co E.exists_factorial_unit_threshold_of_std E.R e) ⊤ (lam E.z E.R)
  rw [top_inf_eq, ← matrix_map_bound] at key
  exact (matrix_map_prime_bound E h e).symm ▸ key.trans inf_le_right

variable (d : SubspaceDegree A)

include d in
theorem place_weight_pair_bound {P : Nat.Primes} {E' : Data_1 (A.res P).M k} (h : E.IsValuationRingSpecialization P E') (e : ℕ) :
    Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) ≤ A.prime_subspace_weight P (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e) := by
  rw [matrix_map_prime_bound E h, matrix_map_bound]
  exact generated_sublattice_prime_bound _ d (lambda_generated_sublattice E) P

theorem local_divisor_dimension_estimate (ν : LocalDivisorSpaces A) {e m : ℕ} (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) (he : e ≤ 3 * m) (hm : E.arithmetic_compatibility_of_three_comparisons ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.local_divisor_weight ν (E.z v) - d.local_divisor_weight_1 ν (prime_degree_bounds_map_cast_int_matrix (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ
        (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.local_divisor_weight_1 ν (E.map_111 e) := by
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast one_le_height_3 E hR
  have key := sublattice_prime_weight_bound (co E.exists_factorial_unit_threshold_of_std E.R e) d ν (lambda_generated_sublattice E)
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * E.H)) (cofactor_matrix_bound E e) s hs
  rw [local_weight_lam_eq_sum_neg, ← matrix_map_bound, Fintype.card_fin, card_observable_filtration] at key
  have := sum_log_bounds_le (R := ∑ v, E.R v) (H := E.H) he hm (hR.trans hm) (by exact_mod_cast hH)
  dsimp only [differential_dependence_of_paired_bounds, rational_bound_of_scaled_adjoint_pair]
  linarith

theorem local_divisor_weight_lower_bound (ν : LocalDivisorSpaces A) {e : ℕ} (he : 2 * E.arithmetic_compatibility_of_three_comparisons ≤ e) :
    ∑ v, -d.local_divisor_weight ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.local_divisor_weight_1 ν (E.map_111 e) := by
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | hR
  ·
    have homogeneous_pred : lam E.z E.R = ⊤ := by
      have : IsEmpty (ObservableFiltrationHypotheses E.R) := ⟨fun ⟨v, j⟩ => by
        have := j.isLt; have := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v); omega⟩
      exact (congrArg weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (funext isEmptyElim : _ = fun _ => ⊤)).trans weighted_atlas_transform.product_top_eq_top
    have hs := local_weight_lam_eq_sum_neg E d ν
    rw [homogeneous_pred, d.local_divisor_weight_top] at hs
    rw [matrix_map_bound, homogeneous_pred, int_102.Sub.matrix_comap_top, d.local_divisor_weight_top, ← hs]
    have := Real.log_natCast_nonneg (2 * E.H * e)
    push_cast at this
    nlinarith [sq_nonneg (e : ℝ)]
  have h_loc_2541 : prime_degree_bounds_map_cast_int_matrix (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e) = ⊤ := by
    change int_102.Sub.map (cast_int_matrix ℚ (residue_basis_lifts_of_injective_matrix _)) _ = ⊤
    rw [map_residue_lifts]
    exact map_sum_top_eq_top _ _ (map_top_cast_matrix E.toData_1 E.cast E.one he)
  have key := local_divisor_dimension_estimate E d ν (e := e) (m := e) hR
      (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
  rw [h_loc_2541, d.local_divisor_weight_top, Finset.sum_empty] at key
  linarith

theorem prime_weight_logarithmic_estimate (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) {e : ℕ} (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.prime_subspace_weight P (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e) * Real.log P -
      90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ d.deg (E.map_111 e) := by
  have key := local_divisor_dimension_estimate E d (LocalDivisorSpaces.triv A) (e := e) (m := E.arithmetic_compatibility_of_three_comparisons) hR (by omega) le_rfl s
    (Finset.disjoint_empty_right s)
  simp only [d.trivial_divisor_degree, d.log_triv_eq_degree, mul_comm (Real.log _) (A.prime_subspace_weight _ _ _)] at key
  have h_loc_2541 : d.deg (prime_degree_bounds_map_cast_int_matrix (differential_dependence_of_paired_bounds E e) (rational_bound_of_scaled_adjoint_pair E e)) ≤ 0 :=
    d.nonpos _ (generated_sublattice_map_2 _ (generated_sublattice_combine generated_sublattice_top_1 (lambda_generated_sublattice E)))
  linarith

end PrimeMatrixMethods
end Ari_102
