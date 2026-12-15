import P.HolomorphicBoundOfPolynomialMul_M79439
import P.FinrankAdjoinLeCardOfGaloisLabels_M47853

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.DifferentialCalculus
open MvPolynomial AckermannBounds_1

theorem exists_exponential_counting_parameters {t L R a : ℕ} (b : 1000 ≤ t) (r : R ≤ t) (n : a ≤ t) (l : L ≤ t) : t * ((1000 ^ R) ^ a * ((R + 1) * (L * t ^ R))) ≤ exists_uniform_valuation_bound_of_is_algebraic^[3] t := by
  have p := translated_subobject_le t
  have p' := translated_subobject_le (exists_uniform_valuation_bound_of_is_algebraic t)
  have e1 : (1000 ^ R) ^ a ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic t) := pow_le_span_bounded_monomials ((pow_le_span_bounded_monomials (by omega) (by omega)).trans le_self_add) (by omega)
  have e2 : t ^ R ≤ exists_uniform_valuation_bound_of_is_algebraic t := pow_le_span_bounded_monomials (by omega) (by omega)
  refine le_trans ?_ (pow_le_span_bounded_monomials (a := exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic t) + 2) (b := 5) le_rfl (by omega))
  rw [pow_succ', pow_succ', pow_succ', sq]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
theorem character_bound_of_differentiable {s a R : ℕ} {ζ : V s} {F} (o : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 R) (n : a ≤ R) {f : V a → ℂ} (h : characters_agree_on_domain ζ R (BoundedMatrixComparison 1000 a) f) {σ : ℤ} (u : σ * σ = 1)
    (d : DifferentiableOn ℂ (fun y => f y ^ σ) (BoundedMatrixComparison 1000 a)) : ∀ y ∈ BoundedMatrixComparison 900 a, ‖f y ^ σ‖ * ∏ j, ‖y j‖ ^ R ≤ (F^[2] R : ℕ) := fun y m => by
  obtain ⟨Q, z, q, e⟩ := h
  have r : R ≤ F R := o.id_le_prime_power_window R
  have r' : 1000 ≤ F R := le_trans (by decide) (le_trans b r)
  have c0 : s ≤ F R := o.valuation_map_le_one_of_mem 0 R
  have l := z.homogeneous_frobenius_lift (r.trans (translated_subobject_le _)) (by rw [Fintype.card_option, Fintype.card_fin]; nlinarith [reduced_gram_coordinate_bound (F R)])
  obtain ⟨k, i, j⟩ := (optionEquivLeft ℂ _ Q).support.exists_max_image (fun i => σ * i)
    (Polynomial.support_nonempty.2 ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 q))
  have c : (optionEquivLeft ℂ _ Q).support.card ≤ R + 1 := (Polynomial.card_supp_le_succ_natDegree _).trans
    (Nat.succ_le_succ ((natDegree_optionEquivLeft ℂ Q).trans_le ((degreeOf_le_totalDegree _ _).trans z.finrank_adjoin_le_card_of_galois_labels)))
  have p : F R ≤ exists_uniform_valuation_bound_of_is_algebraic^[2] (exists_uniform_valuation_bound_of_is_algebraic (F R)) := (translated_subobject_le (F R)).trans (iterate_le_iterate_of_le (Nat.zero_le 2) (exists_uniform_valuation_bound_of_is_algebraic (F R)))
  refine (hol_100 a _ _ ((R + 1 : ℕ) * ((exists_uniform_valuation_bound_of_is_algebraic^[2] (exists_uniform_valuation_bound_of_is_algebraic (F R)) : ℕ) * (F R : ℝ) ^ R)) (Polynomial.mem_support_iff.1 i) (l.eval_two_relation_of_algebraic_coefficients k).finrank_adjoin_le_card_of_galois_labels
    (fun w => by rw [optionEquivLeft_coeff_coeff]; exact z.lo o) (Nat.cast_nonneg _) d (fun x m => (norm_leading_coeff_mul_le (n := fun i => σ * i)
      (c := fun i => eval x ((optionEquivLeft ℂ _ Q).coeff i)) i (fun l c => (j l (Finset.mem_of_mem_erase c)).lt_of_ne fun e =>
        Finset.ne_of_mem_erase c (Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) e))) ?g1 fun i => (l.eval_two_relation_of_algebraic_coefficients i).valuation_evaluation_bounded_by_coefficients
          (Nat.one_le_cast.2 (show 1 ≤ F R by omega)) (fun i => (o.up.2 i).trans (Nat.cast_le.2 (o.pair_eq_code_of_equality 0 R)))
          fun i => (m i).2.le.trans (Nat.ofNat_le_cast.2 r')).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by positivity))) y m).trans ?g2
  case g1 =>
    simp only [← zpow_mul, ← mul_assoc, u, one_mul, zpow_natCast]
    rw [← e x m, optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  case g2 =>
    have := (Nat.mul_le_mul p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p R))))).trans
      (exists_exponential_counting_parameters (r'.trans p) (r.trans p) ((n.trans r).trans p) le_rfl)
    replace this : _ ≤ F^[2] R := o.ackermann_iterate_bound (j := 6) (k := 1) b this
    exact_mod_cast this
theorem scaled_span_pow_mul_mem : analytic_field_condition := fun _ _ _ _ o b _ n f d h => by
  simpa only [zpow_one] using character_bound_of_differentiable o b n h (mul_one 1) (by simpa only [zpow_one] using d.differentiableOn)
end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.DifferentialCalculus
