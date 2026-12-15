import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.PolynomialFamilyCondition_M80883
import P.PolynomialNormMulLe_M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G

namespace PartialDerivation

open MvPolynomial

abbrev exists_embedding_of_dvd_discr : Type := MvPolynomial (Fin 5) ℤ

theorem derivation_eq_sum_pderiv_1 (f : exists_embedding_of_dvd_discr) : residue_matrix_condition_6.D ℤ f = pderiv 0 f - (2 * residue_matrix_condition_6.weierstrass_index_1 ℤ ^ 2 * (2 * residue_matrix_condition_6.weierstrass_coordinates ℤ - 1)) * pderiv 1 f +
    residue_matrix_condition_6.weierstrass_index_1 ℤ * ((residue_matrix_condition_6.weierstrass_aux_coordinates ℤ ^ 2 - residue_matrix_condition_6.weierstrass_coordinates_1 ℤ) * pderiv 2 f + (4 * (residue_matrix_condition_6.weierstrass_aux_coordinates ℤ * residue_matrix_condition_6.weierstrass_coordinates_1 ℤ - residue_matrix_condition_6.weierstrass_index_2 ℤ)) * pderiv 3 f +
      (6 * (residue_matrix_condition_6.weierstrass_aux_coordinates ℤ * residue_matrix_condition_6.weierstrass_index_2 ℤ - residue_matrix_condition_6.weierstrass_coordinates_1 ℤ ^ 2)) * pderiv 4 f) + residue_matrix_condition_6.weierstrass_coordinate_data ℤ * pderiv 2 f := by
  simp only [residue_matrix_condition_6.D, residue_matrix_condition_6.e, residue_matrix_condition_6.admissible_weight_valuation_bound_1, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul]

theorem total_degree_add_le_of_le_1 {a b : exists_embedding_of_dvd_discr} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem total_degree_sub_le {a b : exists_embedding_of_dvd_discr} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem total_degree_mul_le_1 {a b : exists_embedding_of_dvd_discr} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem total_degree_pow_le {a : exists_embedding_of_dvd_discr} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem variable_degree_le_one (i : Fin 5) : (X i : exists_embedding_of_dvd_discr).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem total_degree_numeral_le_zero (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : exists_embedding_of_dvd_discr).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem total_degree_one_le_zero : (1 : exists_embedding_of_dvd_discr).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem total_degree_pderiv_le_6 (i : Fin 5) (f : exists_embedding_of_dvd_discr) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases hmi : m i = 0
  · rw [hmi, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hsum : (m.sum fun _ e => e) = ((m - Finsupp.single i 1).sum fun _ e => e) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have := le_totalDegree hm
    have hb : ((m - Finsupp.single i 1).sum fun _ => id) = ((m - Finsupp.single i 1).sum fun _ e => e) := rfl
    omega

theorem total_degree_derivation_le_add_two (f : exists_embedding_of_dvd_discr) : (residue_matrix_condition_6.D ℤ f).totalDegree ≤ f.totalDegree + 2 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | hpos
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      totalDegree_zero]
    exact Nat.zero_le _
  · have hp : ∀ k : Fin 5, (pderiv k f).totalDegree ≤ f.totalDegree - 1 := fun k => total_degree_pderiv_le_6 k f
    have key : (residue_matrix_condition_6.D ℤ f).totalDegree ≤ 3 + (f.totalDegree - 1) := by
      rw [derivation_eq_sum_pderiv_1]
      refine total_degree_add_le_of_le_1 (total_degree_add_le_of_le_1 (total_degree_sub_le ?_ ?_) ?_) ?_
      · exact (hp 0).trans (by omega)
      · refine (total_degree_mul_le_1 (total_degree_mul_le_1 (total_degree_mul_le_1 (total_degree_numeral_le_zero 2) (total_degree_pow_le 2 (variable_degree_le_one 1)))
          (total_degree_sub_le (total_degree_mul_le_1 (total_degree_numeral_le_zero 2) (variable_degree_le_one 0)) (total_degree_one_le_zero.trans (Nat.zero_le 1)))) (hp 1)).trans ?_
        omega
      · refine (total_degree_mul_le_1 (variable_degree_le_one 1) (total_degree_add_le_of_le_1 (n := 2 + (f.totalDegree - 1)) (total_degree_add_le_of_le_1 ?_ ?_) ?_)).trans
          (Nat.le_of_eq (by omega))
        · exact (total_degree_mul_le_1 (total_degree_sub_le (total_degree_pow_le 2 (variable_degree_le_one 2)) ((variable_degree_le_one 3).trans (by omega))) (hp 2)).trans
            (by omega)
        · exact (total_degree_mul_le_1 (total_degree_mul_le_1 (total_degree_numeral_le_zero 4)
            (total_degree_sub_le (total_degree_mul_le_1 (variable_degree_le_one 2) (variable_degree_le_one 3)) ((variable_degree_le_one 4).trans (by omega)))) (hp 3)).trans
            (by omega)
        · exact (total_degree_mul_le_1 (total_degree_mul_le_1 (total_degree_numeral_le_zero 6)
            (total_degree_sub_le (total_degree_mul_le_1 (variable_degree_le_one 2) (variable_degree_le_one 4)) (total_degree_pow_le 2 (variable_degree_le_one 3)))) (hp 4)).trans (by omega)
      · exact (total_degree_mul_le_1 (total_degree_mul_le_1 (total_degree_mul_le_1 (variable_degree_le_one 1) (variable_degree_le_one 0)) (total_degree_sub_le (variable_degree_le_one 0)
          (total_degree_one_le_zero.trans (Nat.zero_le 1)))) (hp 2)).trans (by omega)
    omega

theorem coefficient_complexity_variable (i : Fin 5) : coefficient_complexity (X i : exists_embedding_of_dvd_discr) = 1 := by
  rw [X, WeierstrassCoordinates_2.coefficient_complexity_monomial]
  rfl

theorem coefficient_complexity_neg_3 (f : exists_embedding_of_dvd_discr) : coefficient_complexity (-f) = coefficient_complexity f := by
  unfold coefficient_complexity
  rw [support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_neg, Int.natAbs_neg]

theorem coefficient_complexity_sub_le (f g : exists_embedding_of_dvd_discr) : coefficient_complexity (f - g) ≤ coefficient_complexity f + coefficient_complexity g := by
  rw [sub_eq_add_neg, ← coefficient_complexity_neg_3 g]
  exact WeierstrassCoordinates_2.coefficient_complexity_add_le_2 _ _

theorem coefficient_complexity_of_nat (n : ℕ) [n.AtLeastTwo] : coefficient_complexity (OfNat.ofNat n : exists_embedding_of_dvd_discr) = n := by
  rw [← map_ofNat C n, WeierstrassCoordinates_2.coefficient_complexity_constant]
  rfl

theorem coefficient_complexity_mul_le {a b : exists_embedding_of_dvd_discr} {p q : ℕ} (ha : coefficient_complexity a ≤ p) (hb : coefficient_complexity b ≤ q) :
    coefficient_complexity (a * b) ≤ p * q :=
  (WeierstrassCoordinates_2.polynomial_norm_mul_le a b).trans (Nat.mul_le_mul ha hb)

theorem coefficient_complexity_add_le_3 {a b : exists_embedding_of_dvd_discr} {p q : ℕ} (ha : coefficient_complexity a ≤ p) (hb : coefficient_complexity b ≤ q) :
    coefficient_complexity (a + b) ≤ p + q :=
  (WeierstrassCoordinates_2.coefficient_complexity_add_le_2 a b).trans (Nat.add_le_add ha hb)

theorem coeff_complexity_sub_le {a b : exists_embedding_of_dvd_discr} {p q : ℕ} (ha : coefficient_complexity a ≤ p) (hb : coefficient_complexity b ≤ q) :
    coefficient_complexity (a - b) ≤ p + q :=
  (coefficient_complexity_sub_le a b).trans (Nat.add_le_add ha hb)

theorem coefficient_norm_pow_le_1 {a : exists_embedding_of_dvd_discr} {p : ℕ} (n : ℕ) (ha : coefficient_complexity a ≤ p) : coefficient_complexity (a ^ n) ≤ p ^ n :=
  (WeierstrassCoordinates_2.coefficient_complexity_pow_le a n).trans (Nat.pow_le_pow_left ha n)

theorem variable_complexity_le_one (i : Fin 5) : coefficient_complexity (X i : exists_embedding_of_dvd_discr) ≤ 1 := (coefficient_complexity_variable i).le

theorem coefficient_complexity_numeral_le (n : ℕ) [n.AtLeastTwo] : coefficient_complexity (OfNat.ofNat n : exists_embedding_of_dvd_discr) ≤ n := (coefficient_complexity_of_nat n).le

theorem coefficient_complexity_derivation_le (f : exists_embedding_of_dvd_discr) : coefficient_complexity (residue_matrix_condition_6.D ℤ f) ≤ 31 * (f.totalDegree * coefficient_complexity f) := by
  have hp : ∀ k : Fin 5, coefficient_complexity (pderiv k f) ≤ f.totalDegree * coefficient_complexity f :=
    fun k => (polynomial_derivative_property (Fin 5) k f).1
  rw [derivation_eq_sum_pderiv_1]
  have c1 : coefficient_complexity (2 * residue_matrix_condition_6.weierstrass_index_1 ℤ ^ 2 * (2 * residue_matrix_condition_6.weierstrass_coordinates ℤ - 1) : exists_embedding_of_dvd_discr) ≤ 2 * 1 ^ 2 * (2 * 1 + 1) :=
    coefficient_complexity_mul_le (coefficient_complexity_mul_le (coefficient_complexity_numeral_le 2) (coefficient_norm_pow_le_1 2 (variable_complexity_le_one 1)))
      (coeff_complexity_sub_le (coefficient_complexity_mul_le (coefficient_complexity_numeral_le 2) (variable_complexity_le_one 0)) WeierstrassCoordinates_2.coefficient_complexity_one_le)
  have c2 : coefficient_complexity (residue_matrix_condition_6.weierstrass_aux_coordinates ℤ ^ 2 - residue_matrix_condition_6.weierstrass_coordinates_1 ℤ : exists_embedding_of_dvd_discr) ≤ 1 ^ 2 + 1 :=
    coeff_complexity_sub_le (coefficient_norm_pow_le_1 2 (variable_complexity_le_one 2)) (variable_complexity_le_one 3)
  have curve_point_vanishing_of_fiber_hypotheses : coefficient_complexity (4 * (residue_matrix_condition_6.weierstrass_aux_coordinates ℤ * residue_matrix_condition_6.weierstrass_coordinates_1 ℤ - residue_matrix_condition_6.weierstrass_index_2 ℤ) : exists_embedding_of_dvd_discr) ≤ 4 * (1 * 1 + 1) :=
    coefficient_complexity_mul_le (coefficient_complexity_numeral_le 4) (coeff_complexity_sub_le (coefficient_complexity_mul_le (variable_complexity_le_one 2) (variable_complexity_le_one 3)) (variable_complexity_le_one 4))
  have integer_ring_criterion_of_saturation : coefficient_complexity (6 * (residue_matrix_condition_6.weierstrass_aux_coordinates ℤ * residue_matrix_condition_6.weierstrass_index_2 ℤ - residue_matrix_condition_6.weierstrass_coordinates_1 ℤ ^ 2) : exists_embedding_of_dvd_discr) ≤ 6 * (1 * 1 + 1 ^ 2) :=
    coefficient_complexity_mul_le (coefficient_complexity_numeral_le 6) (coeff_complexity_sub_le (coefficient_complexity_mul_le (variable_complexity_le_one 2) (variable_complexity_le_one 4)) (coefficient_norm_pow_le_1 2 (variable_complexity_le_one 3)))
  have curve_point_bound_of_auxiliary_bounds : coefficient_complexity (residue_matrix_condition_6.weierstrass_coordinate_data ℤ : exists_embedding_of_dvd_discr) ≤ 1 * 1 * (1 + 1) :=
    coefficient_complexity_mul_le (coefficient_complexity_mul_le (variable_complexity_le_one 1) (variable_complexity_le_one 0)) (coeff_complexity_sub_le (variable_complexity_le_one 0) WeierstrassCoordinates_2.coefficient_complexity_one_le)
  refine (coefficient_complexity_add_le_3 (coefficient_complexity_add_le_3 (coeff_complexity_sub_le (hp 0) (coefficient_complexity_mul_le c1 (hp 1)))
    (coefficient_complexity_mul_le (variable_complexity_le_one 1) (coefficient_complexity_add_le_3 (coefficient_complexity_add_le_3 (coefficient_complexity_mul_le c2 (hp 2)) (coefficient_complexity_mul_le curve_point_vanishing_of_fiber_hypotheses (hp 3)))
      (coefficient_complexity_mul_le integer_ring_criterion_of_saturation (hp 4))))) (coefficient_complexity_mul_le curve_point_bound_of_auxiliary_bounds (hp 2))).trans ?_
  apply Nat.le_of_eq
  ring

end PartialDerivation

open MvPolynomial PartialDerivation

theorem iterate_derivation_degree_and_coeff_bounds : polynomial_family_condition_42 := by
  intro j i
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact variable_degree_le_one i
    · simp [coefficient_complexity_variable]
  | succ j ih =>
    obtain ⟨hd, hn⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(total_degree_derivation_le_add_two _).trans (by omega), (coefficient_complexity_derivation_le _).trans ?_⟩
    have h1 : 31 * (1 + 2 * j) ≤ 100 * (j + 1 + 1) := by omega
    have h2 : (100 * (j + 1)) ^ j ≤ (100 * (j + 1 + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
    calc 31 * (((⇑(residue_matrix_condition_6.D ℤ))^[j] (X i)).totalDegree * coefficient_complexity ((⇑(residue_matrix_condition_6.D ℤ))^[j] (X i)))
        ≤ 31 * ((1 + 2 * j) * (100 * (j + 1)) ^ j) :=
          Nat.mul_le_mul_left 31 (Nat.mul_le_mul hd hn)
      _ = (31 * (1 + 2 * j)) * (100 * (j + 1)) ^ j := by ring
      _ ≤ (100 * (j + 1 + 1)) * (100 * (j + 1 + 1)) ^ j := Nat.mul_le_mul h1 h2
      _ = (100 * (j + 1 + 1)) ^ (j + 1) := by ring

end residue_matrix_condition_6.G
