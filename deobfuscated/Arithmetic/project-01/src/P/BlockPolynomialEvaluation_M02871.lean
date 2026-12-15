import P.MvPolynomialCoordinateCondition_M29530

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_coordinate_lift_of_vector_1 witt_weight_submodule_1)

namespace block_power_factorization

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem block_polynomial_evaluation (θ : WittVector p K) (e : ℕ) (y : SevenIndexConstraint r) (L U : WittVector p (Pol_101 K (block_index r m)))
    (Q : Pol_101 K (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (block_index r m) K y, U] (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_lift_of_vector_1 p K m θ e) Q) =
      ev K (exponent_vector 2 (m + 1)) ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U] Q := by
  set φ := ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (block_index r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
      (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, exists_universal_support_polynomial p (block_index r m) K y, U] l) :=
    fun l => truncate_eval_universal_witt (dep := exponent_vector 3 (m + 1)) _ l
  have hC : WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  fin_cases l
  · simpa [witt_coordinate_lift_of_vector_1, WittCoordinateLift.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (exists_universal_support_polynomial p (block_index r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
        (WittVector.map C θ * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0 +
          exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1 ^ e * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem block_pow_dvd_eval (y : SevenIndexConstraint r) (L U : WittVector p (Pol_101 K (block_index r m))) {N : ℕ} {s : ℝ}
    {Q : Pol_101 K (exponent_vector 3 (m + 1))} (hQ : Q ∈ filtered_polynomial_space p K m s) (hs : (N : ℝ) ≤ s) :
    idempotent_block_polynomial p K r m y ^ N ∣ ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (block_index r m) K y, U] Q := by
  have hb : idempotent_block_polynomial p K r m y ^ N = (exists_universal_support_polynomial p (block_index r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (relation_term_value m) := by
    have h : s ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (relation_term_value m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (relation_term_value m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, exists_universal_support_polynomial p (block_index r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end block_power_factorization

theorem block_power_factorization_holds : block_power_factorization := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P) ∈ filtered_polynomial_space p K m (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := block_power_factorization.block_pow_dvd_eval y L U hQ hN
  exact ⟨R, by rw [← block_power_factorization.block_polynomial_evaluation, hR]⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
