import P.WeightedNormMulLe_M21367
import P.RelationTermWeight_M43982

noncomputable section
namespace w_arith.Flat.One
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (eval_polynomial_on_witt_lifts)

namespace finite_place_sum_bounds

abbrev constant_multi_index (ι : Type) (m : ℕ) : ι → ℕ := fun _ => m + 1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem block_polynomial_evaluation (θ : WittVector p K) (e : ℕ) (y : ι) (L U : WittVector p (Pol_101 K (constant_multi_index ι m)))
    (Q : Pol_101 K (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (constant_multi_index ι m) K y, U] (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_lift_of_vector_1 p K m θ e) Q) =
      ev K (exponent_vector 2 (m + 1)) ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (constant_multi_index ι m) K y ^ e * U] Q := by
  set φ := ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (constant_multi_index ι m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (constant_multi_index ι m))
      (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, exists_universal_support_polynomial p (constant_multi_index ι m) K y, U] l) :=
    fun l => truncate_eval_universal_witt (dep := exponent_vector 3 (m + 1)) _ l
  have hC : WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (constant_multi_index ι m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  fin_cases l
  · simpa [witt_coordinate_lift_of_vector_1, WittCoordinateLift.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (constant_multi_index ι m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (constant_multi_index ι m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (exists_universal_support_polynomial p (constant_multi_index ι m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (constant_multi_index ι m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (constant_multi_index ι m))
        (WittVector.map C θ * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0 +
          exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1 ^ e * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + exists_universal_support_polynomial p (constant_multi_index ι m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem pow_dvd_specialization (y : ι) (L U : WittVector p (Pol_101 K (constant_multi_index ι m))) {N : ℕ} {s : ℝ}
    {Q : Pol_101 K (exponent_vector 3 (m + 1))} (hQ : Q ∈ filtered_polynomial_space p K m s) (hs : (N : ℝ) ≤ s) :
    disjoint_average_norm_dist_bounds p (constant_multi_index ι m) K (X y) ^ N ∣ ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (constant_multi_index ι m) K y, U] Q := by
  have hb : disjoint_average_norm_dist_bounds p (constant_multi_index ι m) K (X y) ^ N = (exists_universal_support_polynomial p (constant_multi_index ι m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [disjoint_average_norm_dist_bounds, aeval_X, pow_mul]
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
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, exists_universal_support_polynomial p (constant_multi_index ι m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

theorem witt_weight_divisibility (θ : WittVector p K) (e : ℕ) (g : ℝ) (P : Pol_101 K (exponent_vector 2 (m + 1))) (y : ι)
    (L U : WittVector p (Pol_101 K (constant_multi_index ι m))) (E' : WittCoordinateLift p (Fin 2) (Pol_101 K (constant_multi_index ι m))) (N : ℕ)
    (hP : P ∈ witt_weight_submodule_1 p K m θ e g) (hN : (N : ℝ) ≤ g - (e + m + 1)) :
    ∃ R, eval_polynomial_on_witt_lifts p K m P ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (constant_multi_index ι m) K y ^ e * U] E' =
      disjoint_average_norm_dist_bounds p (constant_multi_index ι m) K (X y) ^ N * R := by
  have key : ∀ I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1),
      ∃ R : Pol_101 K (constant_multi_index ι m), ev K (exponent_vector 2 (m + 1))
        ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (constant_multi_index ι m) K y ^ e * U] (D p K I P) =
          disjoint_average_norm_dist_bounds p (constant_multi_index ι m) K (X y) ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (p := p) (fun _ => zero_le_one) I
    have hQ : ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P) ∈ filtered_polynomial_space p K m (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I) :=
      (Submodule.mem_iInf _).1 hP I
    have hN' : (N : ℝ) ≤ g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I := by
      have : ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (e + m + 1) := by
        have : (0 : ℝ) ≤ e + m + 1 := by positivity
        nlinarith
      linarith
    obtain ⟨R, hR⟩ := pow_dvd_specialization y L U hQ hN'
    exact ⟨R, by rw [← block_polynomial_evaluation, hR]⟩
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1),
    (if hI : I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1) then R I hI else 0) *
      ev K (exponent_vector 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [eval_polynomial_on_witt_lifts, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end finite_place_sum_bounds
end w_arith.Flat.One
