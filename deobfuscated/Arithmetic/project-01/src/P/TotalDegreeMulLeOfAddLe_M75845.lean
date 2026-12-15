import Mathlib
import P.ExistsWitnessOfEquivPullbacks_M07233

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.C

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1 MvPolynomial
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

noncomputable section

abbrev field_point_data (n : ℕ) : Type := (Fin n × Fin 9) ⊕ Option (Fin n)

def field_point_coordinates {n : ℕ} (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (g : Fin n → Fin 4 → ℂ) : field_point_data n → ℂ :=
  Sum.elim (fun p => ![t p.1, P p.1, Q p.1, R p.1, coordinate_combination Q R p.1, g p.1 0, g p.1 1, g p.1 2, g p.1 3] p.2) w

def restrict_derivation {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    have h0 : D (c : ℂ) = 0 := D.map_algebraMap (⟨c, h c.2⟩ : k)
    rw [Derivation.leibniz, h0]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem restrict_derivation_apply {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) (z : ℂ) :
    restrict_derivation h D z = D z := rfl

section PolynomialGrowthFiltration
variable {σ R : Type} [CommRing R]
theorem total_degree_sub_le_3 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p - q).totalDegree ≤ a := (totalDegree_sub p q).trans (max_le hp hq)
theorem total_degree_add_le_of_le {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)
theorem total_degree_mul_le_of_add_le {p q : MvPolynomial σ R} (a b : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b)
    (h : a + b ≤ c) : (p * q).totalDegree ≤ c := (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)
theorem total_degree_pow_le_of_mul_le {p : MvPolynomial σ R} (a m : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (h : m * a ≤ c) :
    (p ^ m).totalDegree ≤ c := (totalDegree_pow p m).trans ((Nat.mul_le_mul_left m hp).trans h)
theorem total_degree_x_le [Nontrivial R] (j : σ) {c : ℕ} (h : 1 ≤ c) : (X j : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_X]
  exact h
theorem ideal_tuple_constant_of_degree_le (r : R) {c : ℕ} : (C r : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_C]
  exact Nat.zero_le _
end PolynomialGrowthFiltration

theorem power_le_exponent_bound (n δ : ℕ) (hδ : 2 ≤ δ) :
    (δ + 2 * (10 * n + 1) + 4) ^ (4 * (2 * (10 * n + 1)) + 8) ^ 2 ^ (2 * (10 * n + 1)) ≤ δ ^ ex n := by
  have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  set a := 2 * (10 * n + 1) with ha
  have prime_bound_le : 0 < δ := by omega
  have hB : δ + a + 4 ≤ δ ^ (a + 5) := by
    have h3 : a + 4 + 1 ≤ 2 ^ (a + 4) := h2 _
    calc δ + a + 4 ≤ δ * (a + 5) := by nlinarith
      _ ≤ δ * 2 ^ (a + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ δ * δ ^ (a + 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ _)
      _ = δ ^ (a + 5) := by ring
  have hn := h2 n
  have hc : 4 * a + 8 ≤ 2 ^ (n + 7) := by
    rw [pow_add]
    norm_num
    omega
  have hE : (4 * a + 8) ^ 2 ^ a ≤ 2 ^ ((n + 7) * 2 ^ a) := by
    rw [pow_mul 2 (n + 7) (2 ^ a)]
    exact Nat.pow_le_pow_left hc _
  have hd : (n + 7) * (2 ^ a + 1) ≤ 2 ^ 2 ^ (n + 8) := by
    have h4 : n + 7 ≤ 2 ^ (n + 3) := by rw [pow_add]; norm_num; omega
    have h5 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    have abv_100 : n + 3 + (a + 1) ≤ 2 ^ (n + 8) := by rw [pow_add]; norm_num; omega
    calc (n + 7) * (2 ^ a + 1) ≤ 2 ^ (n + 3) * 2 ^ (a + 1) := Nat.mul_le_mul h4 h5
      _ = 2 ^ (n + 3 + (a + 1)) := (pow_add 2 (n + 3) (a + 1)).symm
      _ ≤ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) abv_100
  have hex : AnalyticFieldExtensions_2.ex n = 2 ^ 2 ^ 2 ^ (n + 8) := rfl
  calc (δ + a + 4) ^ (4 * a + 8) ^ 2 ^ a ≤ (δ ^ (a + 5)) ^ (4 * a + 8) ^ 2 ^ a := Nat.pow_le_pow_left hB _
    _ = δ ^ ((a + 5) * (4 * a + 8) ^ 2 ^ a) := by rw [← pow_mul]
    _ ≤ δ ^ AnalyticFieldExtensions_2.ex n := Nat.pow_le_pow_right prime_bound_le (by
        rw [hex]
        calc (a + 5) * (4 * a + 8) ^ 2 ^ a ≤ 2 ^ (n + 7) * 2 ^ ((n + 7) * 2 ^ a) := Nat.mul_le_mul (by omega) hE
          _ = 2 ^ ((n + 7) * (2 ^ a + 1)) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hd)

theorem finite_field_relation_of_polynomial (h_loc_5644 : bounded_derivation_specialization) (exh_100 : polynomial_relation_condition_18) : intermediate_field_polynomial_condition := by
  intro n δ K k x J T1 I h_le_2489 pos hδ
  classical
  have h_cont_126 := pos.lie_102
  have hKc : Countable K :=
    Function.Injective.countable (f := fun c : K => (⟨c, h_le_2489 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨D, t, P, Q, R, w, a, g, hxr, hper⟩ := exh_100 n k x J T1 I pos
  have hcard : 2 * Fintype.card (field_point_data n) ≤ 2 * (10 * n + 1) := by
    simp only [field_point_data, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  obtain ⟨h_le_8259, η, D', h_loc_15644, hδ1, h_arg_7034⟩ := h_loc_5644 K (field_point_data n) (2 * (10 * n + 1)) (δ + 2 * (10 * n + 1) + 4)
    (field_point_coordinates t P Q R w g) (restrict_derivation h_le_2489 D) hKc hcard (by omega) (by omega)
  obtain ⟨fin_succ_index, D'', hC, h_loc_10948, h_loc_6063, h_arg_10547⟩ := AnalyticFieldExtensions_2.R.exists_alg_closed_constants D'
  set y := field_point_coordinates t P Q R w g with h_arg_2900
  set real_coordinate_lift : field_point_data n ⊕ field_point_data n → ℂ := Sum.elim η fun j => D' (η j) with h_loc_7458
  set adjoint_orbit_functions : field_point_data n ⊕ field_point_data n → ℂ := Sum.elim y fun j => restrict_derivation h_le_2489 D (y j) with h_loc_13196
  have fwd : ∀ G : MvPolynomial (field_point_data n ⊕ field_point_data n) K, G.totalDegree ≤ 4 → aeval adjoint_orbit_functions G = 0 → aeval real_coordinate_lift G = 0 :=
    fun G hG hz => h_arg_7034.2.1 G (hG.trans (by omega)) hz
  have bwd : ∀ G : MvPolynomial (field_point_data n ⊕ field_point_data n) K, aeval real_coordinate_lift G = 0 → aeval adjoint_orbit_functions G = 0 := fun G hz => h_arg_7034.1 G hz
  let six_row_relation_term : field_point_data n → MvPolynomial (field_point_data n ⊕ field_point_data n) K := fun j => X (Sum.inl j)
  let dX : field_point_data n → MvPolynomial (field_point_data n ⊕ field_point_data n) K := fun j => X (Sum.inr j)
  have h_loc_12185 : ∀ j, aeval real_coordinate_lift (six_row_relation_term j) = η j := fun j => by simp [six_row_relation_term, real_coordinate_lift]
  have h_le_7812 : ∀ j, aeval real_coordinate_lift (dX j) = D' (η j) := fun j => by simp [dX, real_coordinate_lift]
  have h_loc_8470 : ∀ j, aeval adjoint_orbit_functions (six_row_relation_term j) = y j := fun j => by simp [six_row_relation_term, adjoint_orbit_functions]
  have h_loc_13288 : ∀ j, aeval adjoint_orbit_functions (dX j) = D (y j) := fun j => by simp [dX, adjoint_orbit_functions, restrict_derivation_apply]
  let polynomial_elimination_of_local_criteria : Fin n → Fin 9 → field_point_data n := fun i e => Sum.inl (i, e)
  have integer_constraint_entry : ∀ i, y (polynomial_elimination_of_local_criteria i 0) = t i ∧ y (polynomial_elimination_of_local_criteria i 1) = P i ∧ y (polynomial_elimination_of_local_criteria i 2) = Q i ∧ y (polynomial_elimination_of_local_criteria i 3) = R i ∧
      y (polynomial_elimination_of_local_criteria i 4) = coordinate_combination Q R i ∧ y (polynomial_elimination_of_local_criteria i 5) = g i 0 ∧ y (polynomial_elimination_of_local_criteria i 6) = g i 1 ∧ y (polynomial_elimination_of_local_criteria i 7) = g i 2 ∧
      y (polynomial_elimination_of_local_criteria i 8) = g i 3 := fun i => by simp [h_arg_2900, field_point_coordinates, polynomial_elimination_of_local_criteria]
  have period_form_pairing : ∀ o, y (Sum.inr o) = w o := fun o => rfl
  have h_ne_30 : ∀ i, η (polynomial_elimination_of_local_criteria i 2) ^ 3 ≠ η (polynomial_elimination_of_local_criteria i 3) ^ 2 := by
    intro i h0
    have h1 := bwd (six_row_relation_term (polynomial_elimination_of_local_criteria i 2) ^ 3 - six_row_relation_term (polynomial_elimination_of_local_criteria i 3) ^ 2) (by
      simp only [map_sub, map_pow, h_loc_12185]
      rw [h0, sub_self])
    simp only [map_sub, map_pow, h_loc_8470, (integer_constraint_entry i).2.2.1, (integer_constraint_entry i).2.2.2.1] at h1
    exact (hper i).1.1 (sub_eq_zero.mp h1)
  have h_loc_21463 : ∀ i, i ∉ J → D' (η (polynomial_elimination_of_local_criteria i 0)) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (dX (polynomial_elimination_of_local_criteria i 0)) (by rw [h_le_7812]; exact h0)
    rw [h_loc_13288, (integer_constraint_entry i).1] at h1
    exact hi (((hper i).2.1).mp h1)
  have h_loc_15074 : ∀ i, i ∉ J → η (polynomial_elimination_of_local_criteria i 7) * η (Sum.inr (a i)) + η (polynomial_elimination_of_local_criteria i 8) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (six_row_relation_term (polynomial_elimination_of_local_criteria i 7) * six_row_relation_term (Sum.inr (a i)) + six_row_relation_term (polynomial_elimination_of_local_criteria i 8)) (by
      simp only [map_add, map_mul, h_loc_12185]
      exact h0)
    simp only [map_add, map_mul, h_loc_8470, (integer_constraint_entry i).2.2.2.2.2.2.2.1, (integer_constraint_entry i).2.2.2.2.2.2.2.2, period_form_pairing] at h1
    exact ((hper i).2.2.2 hi).2.1 h1
  have hx' : ∀ i, η (polynomial_elimination_of_local_criteria i 4) * (η (polynomial_elimination_of_local_criteria i 2) ^ 3 - η (polynomial_elimination_of_local_criteria i 3) ^ 2) - 1728 * η (polynomial_elimination_of_local_criteria i 2) ^ 3 = 0 := by
    intro i
    have exists_weighted_homogeneous_monic_relation : (six_row_relation_term (polynomial_elimination_of_local_criteria i 4) * (six_row_relation_term (polynomial_elimination_of_local_criteria i 2) ^ 3 - six_row_relation_term (polynomial_elimination_of_local_criteria i 3) ^ 2) -
        MvPolynomial.C 1728 * six_row_relation_term (polynomial_elimination_of_local_criteria i 2) ^ 3).totalDegree ≤ 4 := by
      apply total_degree_sub_le_3
      · refine total_degree_mul_le_of_add_le 1 3 (total_degree_x_le _ le_rfl) ?_ le_rfl
        exact total_degree_sub_le_3 (total_degree_pow_le_of_mul_le 1 3 (total_degree_x_le _ le_rfl) le_rfl) (total_degree_pow_le_of_mul_le 1 2 (total_degree_x_le _ le_rfl) (by norm_num))
      · exact total_degree_mul_le_of_add_le 0 3 (ideal_tuple_constant_of_degree_le _) (total_degree_pow_le_of_mul_le 1 3 (total_degree_x_le _ le_rfl) le_rfl) (by norm_num)
    have hz : aeval adjoint_orbit_functions (six_row_relation_term (polynomial_elimination_of_local_criteria i 4) * (six_row_relation_term (polynomial_elimination_of_local_criteria i 2) ^ 3 - six_row_relation_term (polynomial_elimination_of_local_criteria i 3) ^ 2) -
        MvPolynomial.C 1728 * six_row_relation_term (polynomial_elimination_of_local_criteria i 2) ^ 3) = 0 := by
      simp only [map_sub, map_mul, map_pow, h_loc_8470, aeval_C, (integer_constraint_entry i).2.2.1, (integer_constraint_entry i).2.2.2.1, (integer_constraint_entry i).2.2.2.2.1]
      have eva_108 : Q i ^ 3 - R i ^ 2 ≠ 0 := sub_ne_zero.mpr (hper i).1.1
      rw [coordinate_combination, div_mul_cancel₀ _ eva_108]
      have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
      simp only [IntermediateField.algebraMap_apply, e]
      ring
    have h1 := fwd _ exists_weighted_homogeneous_monic_relation hz
    simp only [map_sub, map_mul, map_pow, h_loc_12185, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
    rw [e] at h1
    exact h1
  have finite_prime_condition_of_max_valuation_diff : ((4 : K) : ℂ) = 4 := map_ofNat (algebraMap K ℂ) 4
  have eval_zero_combination_eq_sq : ((6 : K) : ℂ) = 6 := map_ofNat (algebraMap K ℂ) 6
  have r1 : ∀ i, D' (η (polynomial_elimination_of_local_criteria i 1)) = D' (η (polynomial_elimination_of_local_criteria i 0)) * (η (polynomial_elimination_of_local_criteria i 1) ^ 2 - η (polynomial_elimination_of_local_criteria i 2)) := by
    intro i
    have h1 := fwd (dX (polynomial_elimination_of_local_criteria i 1) - dX (polynomial_elimination_of_local_criteria i 0) * (six_row_relation_term (polynomial_elimination_of_local_criteria i 1) ^ 2 - six_row_relation_term (polynomial_elimination_of_local_criteria i 2)))
      (total_degree_sub_le_3 (total_degree_x_le _ (by norm_num)) (total_degree_mul_le_of_add_le 1 2 (total_degree_x_le _ le_rfl)
        (total_degree_sub_le_3 (total_degree_pow_le_of_mul_le 1 2 (total_degree_x_le _ le_rfl) le_rfl) (total_degree_x_le _ (by norm_num))) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_loc_8470, h_loc_13288, (integer_constraint_entry i).1, (integer_constraint_entry i).2.1, (integer_constraint_entry i).2.2.1]
        rw [(hper i).1.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, h_loc_12185, h_le_7812] at h1
    exact sub_eq_zero.mp h1
  have r2 : ∀ i, D' (η (polynomial_elimination_of_local_criteria i 2)) = D' (η (polynomial_elimination_of_local_criteria i 0)) * (4 * (η (polynomial_elimination_of_local_criteria i 1) * η (polynomial_elimination_of_local_criteria i 2) - η (polynomial_elimination_of_local_criteria i 3))) := by
    intro i
    have h1 := fwd (dX (polynomial_elimination_of_local_criteria i 2) - dX (polynomial_elimination_of_local_criteria i 0) * (MvPolynomial.C 4 * (six_row_relation_term (polynomial_elimination_of_local_criteria i 1) * six_row_relation_term (polynomial_elimination_of_local_criteria i 2) - six_row_relation_term (polynomial_elimination_of_local_criteria i 3))))
      (total_degree_sub_le_3 (total_degree_x_le _ (by norm_num)) (total_degree_mul_le_of_add_le 1 2 (total_degree_x_le _ le_rfl)
        (total_degree_mul_le_of_add_le 0 2 (ideal_tuple_constant_of_degree_le _) (total_degree_sub_le_3 (total_degree_mul_le_of_add_le 1 1 (total_degree_x_le _ le_rfl) (total_degree_x_le _ le_rfl) le_rfl) (total_degree_x_le _ (by norm_num)))
          le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_loc_8470, h_loc_13288, aeval_C, IntermediateField.algebraMap_apply, finite_prime_condition_of_max_valuation_diff,
          (integer_constraint_entry i).1, (integer_constraint_entry i).2.1, (integer_constraint_entry i).2.2.1, (integer_constraint_entry i).2.2.2.1]
        rw [(hper i).1.2.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, h_loc_12185, h_le_7812, aeval_C, IntermediateField.algebraMap_apply, finite_prime_condition_of_max_valuation_diff] at h1
    exact sub_eq_zero.mp h1
  have add_le_mul_add_div : ∀ i, D' (η (polynomial_elimination_of_local_criteria i 3)) = D' (η (polynomial_elimination_of_local_criteria i 0)) * (6 * (η (polynomial_elimination_of_local_criteria i 1) * η (polynomial_elimination_of_local_criteria i 3) - η (polynomial_elimination_of_local_criteria i 2) ^ 2)) := by
    intro i
    have h1 := fwd (dX (polynomial_elimination_of_local_criteria i 3) - dX (polynomial_elimination_of_local_criteria i 0) * (MvPolynomial.C 6 * (six_row_relation_term (polynomial_elimination_of_local_criteria i 1) * six_row_relation_term (polynomial_elimination_of_local_criteria i 3) - six_row_relation_term (polynomial_elimination_of_local_criteria i 2) ^ 2)))
      (total_degree_sub_le_3 (total_degree_x_le _ (by norm_num)) (total_degree_mul_le_of_add_le 1 2 (total_degree_x_le _ le_rfl)
        (total_degree_mul_le_of_add_le 0 2 (ideal_tuple_constant_of_degree_le _) (total_degree_sub_le_3 (total_degree_mul_le_of_add_le 1 1 (total_degree_x_le _ le_rfl) (total_degree_x_le _ le_rfl) le_rfl)
          (total_degree_pow_le_of_mul_le 1 2 (total_degree_x_le _ le_rfl) le_rfl)) le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_loc_8470, h_loc_13288, aeval_C, IntermediateField.algebraMap_apply, eval_zero_combination_eq_sq,
          (integer_constraint_entry i).1, (integer_constraint_entry i).2.1, (integer_constraint_entry i).2.2.1, (integer_constraint_entry i).2.2.2.1]
        rw [(hper i).1.2.2.2]
        ring)
    simp only [map_sub, map_mul, map_pow, h_loc_12185, h_le_7812, aeval_C, IntermediateField.algebraMap_apply, eval_zero_combination_eq_sq] at h1
    exact sub_eq_zero.mp h1
  have hg' : ∀ i (e : Fin 4), D' (η (polynomial_elimination_of_local_criteria i (e.natAdd 5))) = 0 := by
    intro i e
    have h1 := fwd (dX (polynomial_elimination_of_local_criteria i (e.natAdd 5))) (total_degree_x_le _ (by norm_num)) (by
      rw [h_loc_13288]
      fin_cases e
      · show D (y (polynomial_elimination_of_local_criteria i 5)) = 0
        rw [(integer_constraint_entry i).2.2.2.2.2.1]; exact (hper i).2.2.1 0
      · show D (y (polynomial_elimination_of_local_criteria i 6)) = 0
        rw [(integer_constraint_entry i).2.2.2.2.2.2.1]; exact (hper i).2.2.1 1
      · show D (y (polynomial_elimination_of_local_criteria i 7)) = 0
        rw [(integer_constraint_entry i).2.2.2.2.2.2.2.1]; exact (hper i).2.2.1 2
      · show D (y (polynomial_elimination_of_local_criteria i 8)) = 0
        rw [(integer_constraint_entry i).2.2.2.2.2.2.2.2]; exact (hper i).2.2.1 3)
    rwa [h_le_7812] at h1
  have h_loc_2849 : ∀ i, i ∉ J → η (polynomial_elimination_of_local_criteria i 0) * (η (polynomial_elimination_of_local_criteria i 7) * η (Sum.inr (a i)) + η (polynomial_elimination_of_local_criteria i 8)) =
      η (polynomial_elimination_of_local_criteria i 5) * η (Sum.inr (a i)) + η (polynomial_elimination_of_local_criteria i 6) := by
    intro i hi
    have h1 := fwd (six_row_relation_term (polynomial_elimination_of_local_criteria i 0) * (six_row_relation_term (polynomial_elimination_of_local_criteria i 7) * six_row_relation_term (Sum.inr (a i)) + six_row_relation_term (polynomial_elimination_of_local_criteria i 8)) -
        (six_row_relation_term (polynomial_elimination_of_local_criteria i 5) * six_row_relation_term (Sum.inr (a i)) + six_row_relation_term (polynomial_elimination_of_local_criteria i 6)))
      (total_degree_sub_le_3 (total_degree_mul_le_of_add_le 1 2 (total_degree_x_le _ le_rfl) (total_degree_add_le_of_le (total_degree_mul_le_of_add_le 1 1 (total_degree_x_le _ le_rfl) (total_degree_x_le _ le_rfl) le_rfl)
        (total_degree_x_le _ (by norm_num))) (by norm_num))
        (total_degree_add_le_of_le (total_degree_mul_le_of_add_le 1 1 (total_degree_x_le _ le_rfl) (total_degree_x_le _ le_rfl) (by norm_num)) (total_degree_x_le _ (by norm_num))))
      (by
        simp only [map_sub, map_mul, map_add, h_loc_8470, period_form_pairing, (integer_constraint_entry i).1, (integer_constraint_entry i).2.2.2.2.2.1, (integer_constraint_entry i).2.2.2.2.2.2.1,
          (integer_constraint_entry i).2.2.2.2.2.2.2.1, (integer_constraint_entry i).2.2.2.2.2.2.2.2]
        rw [((hper i).2.2.2 hi).2.2]
        ring)
    simp only [map_sub, map_mul, map_add, h_loc_12185] at h1
    exact sub_eq_zero.mp h1
  have hx0 : ∀ i, i ∈ J → D' (η (polynomial_elimination_of_local_criteria i 4)) = 0 := by
    intro i hi
    obtain ⟨C0, -, analytic_geometry, -⟩ := AnalyticFieldExtensions_2.R.exists_alg_closed_constants D
    have h_loc_7755 : D (t i) = 0 := ((hper i).2.1).mpr hi
    have h_ne_zero_368 : Q i ∈ C0 := (analytic_geometry _).mpr (by rw [(hper i).1.2.2.1, h_loc_7755, zero_mul])
    have hlo_118 : R i ∈ C0 := (analytic_geometry _).mpr (by rw [(hper i).1.2.2.2, h_loc_7755, zero_mul])
    have hxm : coordinate_combination Q R i ∈ C0 := by
      rw [coordinate_combination]
      exact div_mem (mul_mem (ofNat_mem C0 1728) (pow_mem h_ne_zero_368 3)) (sub_mem (pow_mem h_ne_zero_368 3) (pow_mem hlo_118 2))
    have h1 := fwd (dX (polynomial_elimination_of_local_criteria i 4)) (total_degree_x_le _ (by norm_num)) (by
      rw [h_loc_13288, (integer_constraint_entry i).2.2.2.2.1]
      exact (analytic_geometry _).mp hxm)
    rwa [h_le_7812] at h1
  have hc := AnalyticFieldExtensions_2.R.polynomial_condition_comp (f := fun i : Fin n => (Sum.inl (polynomial_elimination_of_local_criteria i 4) : field_point_data n ⊕ field_point_data n))
    (fun i j h => by simpa [polynomial_elimination_of_local_criteria] using h) h_arg_7034
  have e1 : (real_coordinate_lift ∘ fun i : Fin n => (Sum.inl (polynomial_elimination_of_local_criteria i 4) : field_point_data n ⊕ field_point_data n)) = fun i => η (polynomial_elimination_of_local_criteria i 4) := rfl
  have e2 : (adjoint_orbit_functions ∘ fun i : Fin n => (Sum.inl (polynomial_elimination_of_local_criteria i 4) : field_point_data n ⊕ field_point_data n)) = coordinate_combination Q R :=
    funext fun i => (integer_constraint_entry i).2.2.2.2.1
  rw [e1, e2] at hc
  refine ⟨h_le_8259, fin_succ_index, D'', fun i => η (polynomial_elimination_of_local_criteria i 0), fun i => η (polynomial_elimination_of_local_criteria i 1), fun i => η (polynomial_elimination_of_local_criteria i 2), fun i => η (polynomial_elimination_of_local_criteria i 3),
    fun o => η (Sum.inr o), a, fun i => η (polynomial_elimination_of_local_criteria i 4), hδ1.trans (power_le_exponent_bound n δ hδ), ?_, h_arg_10547, ?_, ?_, ?_, ?_,
    h_ne_30, ?_, ?_, ?_⟩
  · intro z
    rw [hC z, h_loc_10948]
  · intro c
    exact (hC _).mpr (D'.map_algebraMap c)
  · refine ⟨fun G hG => ?_, fun G hd hG => ?_, hc.2.2⟩
    · have h1 := hc.1 G hG
      have h2 := (hxr (MvPolynomial.map (IntermediateField.inclusion h_le_2489 : K →+* k) G)).mp
        (by rw [AnalyticFieldExtensions_1.Z.AnalyticExtensions.aeval_map_inclusion]; exact h1)
      rwa [AnalyticFieldExtensions_1.Z.AnalyticExtensions.aeval_map_inclusion] at h2
    · have h1 := (hxr (MvPolynomial.map (IntermediateField.inclusion h_le_2489 : K →+* k) G)).mpr
        (by rw [AnalyticFieldExtensions_1.Z.AnalyticExtensions.aeval_map_inclusion]; exact hG)
      rw [AnalyticFieldExtensions_1.Z.AnalyticExtensions.aeval_map_inclusion] at h1
      exact hc.2.1 G (hd.trans (by omega)) h1
  · funext i
    show η (polynomial_elimination_of_local_criteria i 4) = 1728 * η (polynomial_elimination_of_local_criteria i 2) ^ 3 / (η (polynomial_elimination_of_local_criteria i 2) ^ 3 - η (polynomial_elimination_of_local_criteria i 3) ^ 2)
    rw [eq_div_iff (sub_ne_zero.mpr (h_ne_30 i))]
    linear_combination hx' i
  · intro i hi
    rw [h_loc_10948]
    exact h_loc_21463 i hi
  · intro i
    rw [h_loc_10948]
    exact ⟨r1 i, r2 i, add_le_mul_add_div i⟩
  · intro i hi
    exact (hC _).mpr (hx0 i hi)
  · intro i hi
    refine ⟨((hper i).2.2.2 hi).1, ?_⟩
    have evr_100 : ∀ e : Fin 4, η (polynomial_elimination_of_local_criteria i (e.natAdd 5)) ∈ IntermediateField.adjoin fin_succ_index {η (Sum.inr (a i))} := fun e =>
      IntermediateField.algebraMap_mem _ (⟨_, (hC _).mpr (hg' i e)⟩ : fin_succ_index)
    have blm_100 := IntermediateField.mem_adjoin_simple_self fin_succ_index (η (Sum.inr (a i)))
    have ht : η (polynomial_elimination_of_local_criteria i 0) = (η (polynomial_elimination_of_local_criteria i 5) * η (Sum.inr (a i)) + η (polynomial_elimination_of_local_criteria i 6)) /
        (η (polynomial_elimination_of_local_criteria i 7) * η (Sum.inr (a i)) + η (polynomial_elimination_of_local_criteria i 8)) := eq_div_of_mul_eq (h_loc_15074 i hi) (h_loc_2849 i hi)
    show η (polynomial_elimination_of_local_criteria i 0) ∈ _
    rw [ht]
    exact div_mem (add_mem (mul_mem (evr_100 0) blm_100) (evr_100 1)) (add_mem (mul_mem (evr_100 2) blm_100) (evr_100 3))

theorem analytic_subfield_of_theta_compatibility : bounded_derivation_specialization → theta_valuation_condition → polynomial_relation_condition_18 → even_theta_relations_compatibility → tripotent_analytic_subfield_condition := analytic_subfield_of_even_theta finite_field_relation_of_polynomial

end

end AnalyticFieldExtensions_2.C
