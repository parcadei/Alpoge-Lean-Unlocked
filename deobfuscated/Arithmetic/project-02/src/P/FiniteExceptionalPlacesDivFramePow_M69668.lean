import P.GradedCoefficientSystem_M40050

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical

namespace IntegerSupport

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

def laurent_coefficient_linear_map (hC : local_expansion_and_residue_laws) (X : Frame k F) (m : ℤ) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (i : ℤ) :
    F →ₗ[k] k where
  toFun := eval_two_relation_of_algebraic_coefficients X m z P i
  map_add' f g := by
    obtain ⟨h1, -⟩ := hC k F X P z hz
    simp only [eval_two_relation_of_algebraic_coefficients, add_div]
    exact h1 i _ _
  map_smul' c f := by
    obtain ⟨-, h2, -⟩ := hC k F X P z hz
    simp only [eval_two_relation_of_algebraic_coefficients, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact h2 i c _

theorem local_coefficient_eq (hC : local_expansion_and_residue_laws) (X : Frame k F) (m : ℤ) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (i : ℤ) (q : F) : laurent_coefficient_linear_map hC X m hz i q = eval_two_relation_of_algebraic_coefficients X m z P i q := rfl

theorem deriv_ne_zero_of_order_one (hC : local_expansion_and_residue_laws) (X : Frame k F) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : X.D z ≠ 0 := by
  intro h
  obtain ⟨h1, -, h_loc_20222, hcst, -, hd, -⟩ := hC k F X P z hz
  have e0 : P.exists_nonzero_coeff_expansion z 0 (0 : F) = 0 := by
    have := h1 0 0 0
    rw [add_zero] at this
    linear_combination -this
  have e2 : P.exists_nonzero_coeff_expansion z 1 z = 1 := by
    have h3 := h_loc_20222 1 1 1
    have h4 := hcst 0 1
    simp only [zpow_one, mul_one, sub_self, map_one] at h3 h4
    rw [h3, h4]
    simp
  have e1 := hd 0 z
  rw [h, div_zero, e0] at e1
  norm_num [e2] at e1

theorem coefficient_uniformizer_monomial (hC : local_expansion_and_residue_laws) (X : Frame k F) (m : ℤ) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (i j : ℤ) : eval_two_relation_of_algebraic_coefficients X m z P i (z ^ j * X.D z ^ m) = if i = j then 1 else 0 := by
  obtain ⟨-, -, h_loc_20222, hcst, -⟩ := hC k F X P z hz
  rw [eval_two_relation_of_algebraic_coefficients, mul_div_assoc, div_self (zpow_ne_zero m (deriv_ne_zero_of_order_one hC X hz)), ← map_one (algebraMap k F), h_loc_20222, hcst]
  simp only [sub_eq_zero]

theorem coeff_eq_zero_of_lt_order_2 (hC : local_expansion_and_residue_laws) (X : Frame k F) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (g : F)
    {l : ℤ} (hl : l < P.valuation_pow_degree_le_of_total_degree_le g) : P.exists_nonzero_coeff_expansion z l g = 0 :=
  ((hC k F X P z hz).2.2.2.2.1 _ g).1 (Or.inr le_rfl) l hl

theorem coeff_vanish_iff_local_order (hC : local_expansion_and_residue_laws) (X : Frame k F) (m : ℤ) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (i : ℤ)
    (q : F) : (∀ l < i, eval_two_relation_of_algebraic_coefficients X m z P l q = 0) ↔ P.finrank_le_sum_local_contributions (i - m * X.K P) q := by
  obtain ⟨-, -, -, -, has_independent_restrictions, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hK m i q]
  exact (has_independent_restrictions i _).symm

theorem finite_exceptional_places_div_frame_pow (hL : Bou_101) (hC : local_expansion_and_residue_laws) (X : Frame k F) (z : Place_1 k F → F)
    (hz : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) (m : ℤ) (q : F) :
    {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 (q / X.D (z P) ^ m)}.Finite := by
  by_cases hq : q = 0
  · convert Set.finite_empty
    ext P
    simp [hq, Place_1.finrank_le_sum_local_contributions]
  refine ((hL.algebraic_relation k F q hq).union X.K.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  rw [← (hC k F X P (z P) (hz P)).2.2.2.2.2.2.2.2.1 m 0 q] at hP
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at hc
  exact hP (Or.inr (by rw [hc.1, hc.2]; simp))

theorem finite_special_dimension_locus (hL : Bou_101) (hC : local_expansion_and_residue_laws) (X : Frame k F) (z : Place_1 k F → F)
    (hz : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) (m : ℤ) (q : F) :
    (Function.support fun x : Place_1 k F × ℕ => eval_two_relation_of_algebraic_coefficients X m (z x.1) x.1 (polynomial_family_relation_of_det_bound x.2) q).Finite := by
  have hB := finite_exceptional_places_div_frame_pow hL hC X z hz m q
  refine (hB.prod (Set.finite_Iio
    (∑ P ∈ hB.toFinset, (-(P.valuation_pow_degree_le_of_total_degree_le (q / X.D (z P) ^ m))).toNat))).subset fun x hx => ?_
  obtain ⟨P, j⟩ := x
  simp only [Function.mem_support, eval_two_relation_of_algebraic_coefficients] at hx
  have h_loc_9509 : ¬ P.finrank_le_sum_local_contributions 0 (q / X.D (z P) ^ m) := fun h =>
    hx ((((hC k F X P (z P) (hz P)).2.2.2.2.1 0 _).1 h) _ (by simp only [polynomial_family_relation_of_det_bound]; omega))
  refine Set.mem_prod.2 ⟨h_loc_9509, ?_⟩
  have h1 : (-(P.valuation_pow_degree_le_of_total_degree_le (q / X.D (z P) ^ m))).toNat ≤
      ∑ P ∈ hB.toFinset, (-(P.valuation_pow_degree_le_of_total_degree_le (q / X.D (z P) ^ m))).toNat :=
    Finset.single_le_sum (f := fun P => (-(P.valuation_pow_degree_le_of_total_degree_le (q / X.D (z P) ^ m))).toNat) (fun _ _ => Nat.zero_le _)
      (hB.mem_toFinset.2 h_loc_9509)
  have h2 := Int.self_le_toNat (-(P.valuation_pow_degree_le_of_total_degree_le (q / X.D (z P) ^ m)))
  rw [Set.mem_Iio]
  by_contra hj
  exact hx (coeff_eq_zero_of_lt_order_2 hC X (hz P) _ (by simp only [polynomial_family_relation_of_det_bound]; omega))

theorem local_coeff_sum_uniformizer (hC : local_expansion_and_residue_laws) (X : Frame k F) (m : ℤ) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (J : Finset ℕ) (w : ℕ → k) (j : ℕ) (hw : j ∉ J → w j = 0) :
    eval_two_relation_of_algebraic_coefficients X m z P (polynomial_family_relation_of_det_bound j) (∑ j' ∈ J, w j' • (z ^ polynomial_family_relation_of_det_bound j' * X.D z ^ m)) = w j := by
  rw [← local_coefficient_eq hC X m hz, map_sum]
  simp only [map_smul, local_coefficient_eq, coefficient_uniformizer_monomial hC X m hz, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinj : ∀ j' : ℕ, polynomial_family_relation_of_det_bound j = polynomial_family_relation_of_det_bound j' ↔ j' = j := by
    intro j'
    simp only [polynomial_family_relation_of_det_bound]
    constructor <;> intro h <;> omega
  simp only [hinj, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (hw hj).symm

theorem approx (hL : Bou_101) (hC : local_expansion_and_residue_laws) (X : Frame k F) (n : ℤ) (z : Place_1 k F → F)
    (hz : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) (Q : Place_1 k F) (v : Place_1 k F × ℕ →₀ k) :
    ∃ q, ∀ y : Place_1 k F × ℕ, y.1 ≠ Q → eval_two_relation_of_algebraic_coefficients X n (z y.1) y.1 (polynomial_family_relation_of_det_bound y.2) q = v y := by
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := hL.finite_field_condition_14 k F ((v.support.image Prod.fst ∪ X.K.support).erase Q) Q
    (fun P => ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ polynomial_family_relation_of_det_bound j * X.D (z P) ^ n))
    (fun P => -(n * X.K P)) (Finset.notMem_erase Q _)
  refine ⟨q, fun y hPQ => ?_⟩
  obtain ⟨P, j⟩ := y
  have hw : ∀ j', j' ∉ v.support.image Prod.snd → v (P, j') = 0 := fun j' hj => by
    by_contra wed_100
    exact hj (Finset.mem_image.2 ⟨(P, j'), Finsupp.mem_support_iff.2 wed_100, rfl⟩)
  by_cases hS : P ∈ (v.support.image Prod.fst ∪ X.K.support).erase Q
  · have h1 := (coeff_vanish_iff_local_order hC X n (hz P) 0
      (q - ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ polynomial_family_relation_of_det_bound j * X.D (z P) ^ n))).2
      (by simpa using tangent_size_one_of_height_axioms P hS) (polynomial_family_relation_of_det_bound j) (by simp only [polynomial_family_relation_of_det_bound]; omega)
    rw [← local_coefficient_eq hC X n (hz P), map_sub] at h1
    simp only [local_coefficient_eq] at h1
    rw [local_coeff_sum_uniformizer hC X n (hz P) _ _ j (hw j), sub_eq_zero] at h1
    exact h1
  · have hS' := by simpa only [Finset.mem_erase, Finset.mem_union, not_and, not_or] using hS
    obtain ⟨hA, hKs⟩ := hS' hPQ
    have hK : X.K P = 0 := by simpa using hKs
    have wed_100 : v (P, j) = 0 := by
      by_contra wed_100
      exact hA (Finset.mem_image.2 ⟨(P, j), Finsupp.mem_support_iff.2 wed_100, rfl⟩)
    have h2 := (coeff_vanish_iff_local_order hC X n (hz P) 0 q).2 (by rw [hK]; simpa using rat_norm_inv_two_le_one P hS hPQ) (polynomial_family_relation_of_det_bound j)
      (by simp only [polynomial_family_relation_of_det_bound]; omega)
    rw [h2, wed_100]
