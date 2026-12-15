import Mathlib
import P.DifferentialGeneratingSystem_M24674
import P.PolynomialNormMulLe_M72770
import P.ValuationAevalNonneg_M81890

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.E

namespace ValuedPolynomial_3

open MvPolynomial residue_matrix_condition_6.G

section complex_embedding_condition

variable {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

theorem char_zero_coordinate_field (z : ℕ) (η : Fin 10 → CyclotomicBaseField) : CharZero (cyclotomic_coordinate_field_2 z η) := inferInstance

noncomputable def cyclotomic_coordinate_polynomials (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) :
    Fin 10 → Polynomial (cyclotomic_coordinate_field_2 z η) := fun i =>
  if i = w then Polynomial.X else
    if h : i.val + 1 < z then
      Polynomial.C ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem coordinate_poly_nat_degree_le_one (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (i : Fin 10) :
    (cyclotomic_coordinate_polynomials z η w i).natDegree ≤ 1 := by
  unfold cyclotomic_coordinate_polynomials
  split_ifs <;> simp

theorem aeval_cyclotomic_substitution (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (hw : w.val + 1 = z)
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ digit_indices z) :
    Polynomial.aeval (η w) (aeval (cyclotomic_coordinate_polynomials z η w) b) = aeval η b := by
  have := hom_congr_vars (f₁ := (Polynomial.aeval (η w)).toRingHom.comp
      (aeval (cyclotomic_coordinate_polynomials z η w)).toRingHom) (f₂ := (aeval η).toRingHom) (p₁ := b) (p₂ := b)
    (RingHom.ext_int _ _) ?_ rfl
  · simpa using this
  · intro i hi _
    have hi' : i.val < z := by
      have := hb hi
      simpa [digit_indices] using this
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X]
    unfold cyclotomic_coordinate_polynomials
    by_cases h_integrable_8 : i = w
    · subst h_integrable_8; simp
    · rw [if_neg h_integrable_8, dif_pos (by
        have : i.val ≠ w.val := fun h => h_integrable_8 (Fin.ext h)
        omega)]
      simp

theorem nat_degree_cyclotomic_substitution_le (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10)
    (b : MvPolynomial (Fin 10) ℤ) :
    (aeval (cyclotomic_coordinate_polynomials z η w) b).natDegree ≤ b.totalDegree := by
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [show (algebraMap ℤ (Polynomial (cyclotomic_coordinate_field_2 z η))) (b.coeff d) =
      Polynomial.C (algebraMap ℤ (cyclotomic_coordinate_field_2 z η) (b.coeff d)) from rfl, Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (d i) (coordinate_poly_nat_degree_le_one z η w i)) ?_
  simp only [mul_one]
  exact le_totalDegree hd

theorem aeval_ne_zero_of_independent_vars (z : ℕ) (η : Fin 10 → CyclotomicBaseField)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1))
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ digit_indices z) (analytic_polynomial_condition_of_special_linear : b ≠ 0) : aeval η b ≠ 0 := by
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b
    (Subtype.val : {i : Fin 10 // i.val < z} → Fin 10) Subtype.val_injective (by
      intro i hi
      have := hb hi
      simp only [digit_indices, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨i, this⟩, rfl⟩)
  rw [aeval_rename, ← aeval_map_algebraMap ℚ]
  intro h0
  have h1 : MvPolynomial.map (algebraMap ℤ ℚ) b' = 0 := by
    apply hind
    rw [map_zero]
    exact h0
  have h2 : b' = 0 := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [h1, map_zero]
  exact analytic_polynomial_condition_of_special_linear (by rw [h2, map_zero])

theorem transcendental_over_cyclotomic_coordinates (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (hw : w.val + 1 = z)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1)) :
    Transcendental (cyclotomic_coordinate_field_2 z η) (η w) := by
  have h := hind.transcendental_adjoin (s := {i | i.1.val + 1 < z}) (i := ⟨w, by omega⟩)
    (by simp [hw])
  have h_loc_2541 : ((fun i : {i : Fin 10 // i.val < z} => η i.1) '' {i | i.1.val + 1 < z}) =
      η '' {i : Fin 10 | i.val + 1 < z} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp at hi; omega⟩, hi, rfl⟩
  rw [h_loc_2541] at h
  exact (IntermediateField.transcendental_adjoin_iff).mpr h

theorem adjoin_last_coordinate (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}).restrictScalars ℚ = cyclotomic_coordinate_field z η := by
  unfold cyclotomic_coordinate_field_2
  refine (IntermediateField.adjoin_adjoin_left (F := ℚ) (S := η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  unfold cyclotomic_coordinate_field
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, exceptional_indices]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val + 1 < z
    · exact Or.inl ⟨i, h, rfl⟩
    · right
      have : i = w := Fin.ext (by omega)
      rw [this]

theorem cyclotomic_coordinate_finrank_eq (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (hw : w.val + 1 = z) :
    Module.finrank (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) CyclotomicBaseField =
      Module.finrank (cyclotomic_coordinate_field z η) CyclotomicBaseField := by
  rw [← adjoin_last_coordinate z η w hw]
  rfl

end complex_embedding_condition

end ValuedPolynomial_3


open MvPolynomial residue_matrix_condition_6.G ValuedPolynomial_3 in
theorem intermediate_field_polynomial_reduction_2 (h5 : indicator_homogeneous_relation) : bounded_relation_at_evaluation := by
  classical
  intro F _ _ CyclotomicBaseField _ _ z δ γ β ξ m η v hz hδ hγ hβ h_loc_16003 hgen h_loc_17015 h_loc_21909 height_cons_one_le_sum
  obtain ⟨b, ⟨ist_101, hi1⟩, hb, A, -, hrel⟩ := h5 z δ γ β m 1 v hz hδ hγ hβ h_loc_16003 (by simp) h_loc_17015
    (le_trans WeierstrassCoordinates_2.coefficient_complexity_one_le (Nat.one_le_two_pow)) h_loc_21909
  have hex : ∃ n, ∃ h : n < scaled_adjoint_representation_bound δ + 1, b ⟨n, h⟩ ≠ 0 := ⟨ist_101, ist_101.2, hi1⟩
  obtain ⟨h_arg_1128, h_ne_zero_582⟩ := Nat.find_spec hex
  have hei_109 : ∀ n (h : n < scaled_adjoint_representation_bound δ + 1), n < Nat.find hex → b ⟨n, h⟩ = 0 := fun n h hn => by
    by_contra hc
    exact Nat.find_min hex hn ⟨h, hc⟩
  let bN : ℕ → MvPolynomial (Fin 10) ℤ := fun n => if h : n < scaled_adjoint_representation_bound δ + 1 then b ⟨n, h⟩ else 0
  let x := aeval η v
  let c : ℕ → CyclotomicBaseField := fun n => aeval η (bN n)
  refine ⟨fun i => bN (i.val + Nat.find hex), ?_, ?_, ?_⟩
  · simp only [bN, Fin.val_zero, zero_add, dif_pos h_arg_1128]
    exact h_ne_zero_582
  · intro i
    by_cases h : i.val + Nat.find hex < scaled_adjoint_representation_bound δ + 1
    · simp only [bN, dif_pos h]; exact hb _
    · simp only [bN, dif_neg h]
      refine ⟨by simp, by simp, fun mon => by simp⟩
  · have hS : ∑ n ∈ Finset.range (scaled_adjoint_representation_bound δ + 1), c n * x ^ n = 0 := by
      have h1 := congrArg (aeval η) hrel
      rw [map_sum, map_sum] at h1
      simp only [map_mul, map_pow, one_pow, mul_one] at h1
      have hR : ∑ j ∈ selected_indices_1 z, aeval η (A j) * aeval η (m j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [hgen.2.2.2.1 j (Finset.mem_filter.mp hj).2, mul_zero])
      rw [hR] at h1
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun n => c n * x ^ n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, bN, x, dif_pos i.2, Fin.eta]
    have h_loc_3292 : ∑ n ∈ Finset.range (Nat.find hex), c n * x ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn' := Finset.mem_range.mp hn
        simp only [c, bN, dif_pos (show n < scaled_adjoint_representation_bound δ + 1 by omega), hei_109 n (by omega) hn', map_zero,
          zero_mul]
    have h_loc_13721 : ∑ n ∈ Finset.range (Nat.find hex),
        c (scaled_adjoint_representation_bound δ + 1 + n) * x ^ (scaled_adjoint_representation_bound δ + 1 + n) = 0 :=
      Finset.sum_eq_zero fun n _ => by
        simp only [c, bN, dif_neg (show ¬ (scaled_adjoint_representation_bound δ + 1 + n < scaled_adjoint_representation_bound δ + 1) by omega), map_zero,
          zero_mul]
    have s1 := Finset.sum_range_add (fun n => c n * x ^ n) (Nat.find hex) (scaled_adjoint_representation_bound δ + 1)
    have s2 := Finset.sum_range_add (fun n => c n * x ^ n) (scaled_adjoint_representation_bound δ + 1) (Nat.find hex)
    rw [add_comm (Nat.find hex) (scaled_adjoint_representation_bound δ + 1)] at s1
    have hT : ∑ n ∈ Finset.range (scaled_adjoint_representation_bound δ + 1),
        c (Nat.find hex + n) * x ^ (Nat.find hex + n) = 0 := by
      linear_combination s2 - s1 - h_loc_3292 + hS + h_loc_13721
    have spe_100 : x ^ Nat.find hex *
        ∑ n ∈ Finset.range (scaled_adjoint_representation_bound δ + 1), c (n + Nat.find hex) * x ^ n = 0 := by
      rw [Finset.mul_sum, ← hT]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_comm (Nat.find hex) n, pow_add]
      ring
    have finite_prime_condition_of_max_valuation_diff := (mul_eq_zero.mp spe_100).resolve_left (pow_ne_zero _ height_cons_one_le_sum)
    rw [← finite_prime_condition_of_max_valuation_diff, ← Fin.sum_univ_eq_sum_range (fun n => c (n + Nat.find hex) * x ^ n)]

open MvPolynomial residue_matrix_condition_6.G ValuedPolynomial_3 in
theorem valuation_criterion_of_polynomial_condition (h5 : bounded_relation_at_evaluation) : valuation_aeval_upper_bound := by
  classical
  intro F _ _ CyclotomicBaseField _ _ z δ γ ξ m η v w hw hδ hγ h_loc_16003 hgen h_loc_17015 height_cons_one_le_sum nu π h_loc_17970
  have hz : z ≤ 10 := by have := w.2; omega
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, hb, hsum⟩ := h5 F CyclotomicBaseField z δ γ (coefficient_complexity v + 1) ξ m η v hz hδ hγ (by omega) h_loc_16003 hgen
    h_loc_17015 (le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))) height_cons_one_le_sum
  set x := aeval η v with hx
  by_cases hneg : nu x ≤ 0
  · exact le_trans hneg (by exact_mod_cast (Nat.zero_le _))
  have hpos : 0 ≤ nu x := le_of_lt (not_le.mp hneg)
  have : CharZero (cyclotomic_coordinate_field_2 z η) := char_zero_coordinate_field z η
  have trace_bound_of_entry_bounds := transcendental_over_cyclotomic_coordinates z η w hw hgen.2.1
  have hfr := cyclotomic_coordinate_finrank_eq z η w hw
  have : FiniteDimensional (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) CyclotomicBaseField := by
    have := hgen.2.2.2.2.1
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hrep : ∀ i, Polynomial.aeval (η w) (aeval (cyclotomic_coordinate_polynomials z η w) (b i)) = aeval η (b i) :=
    fun i => aeval_cyclotomic_substitution z η w hw (b i) (hb i).1
  have hA : nu x ≤ nu (aeval η (b 0)) := by
    rw [Fin.sum_univ_succ] at hsum
    have h0 : aeval η (b 0) = -∑ i : Fin (scaled_adjoint_representation_bound δ), aeval η (b i.succ) * x ^ (i.succ : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← hsum]
      simp
    rw [h0, nu.map_neg]
    refine nu.map_le_sum fun i _ => ?_
    rw [nu.map_mul, nu.map_pow, ← hrep]
    refine le_trans ?_ (le_add_of_nonneg_left (valuation_aeval_nonneg h_loc_17970 _))
    rw [Fin.val_succ, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos _)
  have eva_108 : aeval η (b 0) ≠ 0 := aeval_ne_zero_of_independent_vars z η hgen.2.1 (b 0) (hb 0).1 analytic_polynomial_condition_of_special_linear
  have eq_zero_of_rat_mul_integral : aeval (cyclotomic_coordinate_polynomials z η w) (b 0) ≠ 0 := by
    intro h; apply eva_108; rw [← hrep, h, map_zero]
  have hB := uniformizer_order_bound trace_bound_of_entry_bounds h_loc_17970 _ eq_zero_of_rat_mul_integral
  rw [hrep] at hB
  refine le_trans hA (le_trans hB ?_)
  rw [WithTop.coe_le_coe, Nat.cast_le, hfr]
  have hd : (aeval (cyclotomic_coordinate_polynomials z η w) (b 0)).natDegree ≤ δ ^ 14 * γ :=
    le_trans (nat_degree_cyclotomic_substitution_le z η w _) (hb 0).2.1
  have hr : Module.finrank (cyclotomic_coordinate_field z η) CyclotomicBaseField ≤ δ ^ 10 := hgen.2.2.2.2.2.1
  calc (aeval (cyclotomic_coordinate_polynomials z η w) (b 0)).natDegree * Module.finrank (cyclotomic_coordinate_field z η) CyclotomicBaseField
      ≤ δ ^ 14 * γ * δ ^ 10 := Nat.mul_le_mul hd hr
    _ = δ ^ 24 * γ := by ring

end residue_matrix_condition_6.E
