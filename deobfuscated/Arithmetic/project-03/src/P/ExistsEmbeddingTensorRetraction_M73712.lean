module
public import P.PeriodMatrixFactor_M88359
import P.ContDiffClmApplyOfContDiff_M25927
import P.HeightMulLe_M99787
import P.DerivationNeZeroOfTranscendental_M31752

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel
open Corollaries_1.Curves_1.NumberFieldSubextension_1

section Instances
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private theorem Med_100.basis_coeff_eq_zero (𝓑 : Med_100 F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t (p a) * 𝓑.ω a = 0) (a : Fin (𝓑.m + 1)) : p a = 0 := by
  have hgen : ∀ r : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) r) =
      aeval 𝓑.t r := by
    intro r
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent
    (fun a => aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (p a)) (by
      simp only [Algebra.smul_def, hgen]
      exact hp) a
  have h0 : aeval 𝓑.t (p a) = 0 := by rw [← hgen, hli, map_zero]
  by_contra eva_108
  exact 𝓑.transcendental ⟨p a, eva_108, h0⟩

omit [NumberField F] in
private theorem Med_100.infinity_basis_coeff_eq_zero (𝓑 : Med_100 F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t⁻¹ (p a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) = 0) (a : Fin (𝓑.m + 1)) :
    p a = 0 := by
  have exc_101 : 𝓑.t ≠ 0 := w_arith.tower_pairing_criterion.intermediate_valuation_extension_condition_2.derivation_ne_zero_of_transcendental_1 𝓑.transcendental
  let r : Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun a =>
    aeval (w_arith.tower_pairing_criterion.intermediate_valuation_extension_condition_2.adjoined_generator_1 (k := F) 𝓑.t) (p a) /
      IntermediateField.AdjoinSimple.gen F 𝓑.t ^ 𝓑.d a
  have hr : ∀ a, algebraMap F⟮𝓑.t⟯ K (r a) = aeval 𝓑.t⁻¹ (p a) / 𝓑.t ^ 𝓑.d a := by
    intro a
    simp only [r, map_div₀, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← w_arith.tower_pairing_criterion.intermediate_valuation_extension_condition_2.coe_aeval_adjoin]
    rfl
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent r (by
    simp only [Algebra.smul_def, hr]
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]) a
  have h0 : aeval 𝓑.t⁻¹ (p a) = 0 := by
    have := hr a
    rw [hli, map_zero] at this
    exact (div_eq_zero_iff.mp this.symm).resolve_right (pow_ne_zero _ exc_101)
  by_contra eva_108
  exact w_arith.tower_pairing_criterion.intermediate_valuation_extension_condition_2.transcendental_inv 𝓑.transcendental ⟨p a, eva_108, h0⟩

private def Med_100.period_structure_polynomial (𝓑 : Med_100 F K) (l l' a : Fin (𝓑.m + 1)) : F[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

omit [NumberField F] in
private theorem Med_100.infinity_basis_mul (𝓑 : Med_100 F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') =
      ∑ a, aeval 𝓑.t⁻¹ (𝓑.period_structure_polynomial l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have exc_101 : 𝓑.t ≠ 0 := w_arith.tower_pairing_criterion.intermediate_valuation_extension_condition_2.derivation_ne_zero_of_transcendental_1 𝓑.transcendental
  have h_loc_5629 : ∀ a, aeval 𝓑.t⁻¹ (𝓑.period_structure_polynomial l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') := by
    intro a
    by_cases hT : 𝓑.table l l' a = 0
    · simp [Med_100.period_structure_polynomial, hT]
    have hle := 𝓑.transition_compatibility l l' a hT
    have key := w_arith.tower_pairing_criterion.intermediate_valuation_extension_condition_2.aeval_inv_reflect exc_101
      (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (p := 𝓑.table l l' a) (by omega)
    have ten_101 : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
      rw [← pow_add]
      congr 1
      omega
    have commutator_of_weight_vector : aeval 𝓑.t⁻¹ (𝓑.period_structure_polynomial l l' a) =
        aeval 𝓑.t (𝓑.table l l' a) / 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) :=
      eq_div_of_mul_eq (pow_ne_zero _ exc_101) key
    rw [commutator_of_weight_vector, ten_101]
    field_simp
  rw [Finset.sum_congr rfl fun a _ => h_loc_5629 a, ← Finset.sum_div, ← 𝓑.mul_eq, pow_add]
  field_simp

private theorem Med_100.infinity_table_bounds (𝓑 : Med_100 F K) {n : ℕ} {h : ℝ} (l l' a : Fin (𝓑.m + 1))
    (hp : has_degree_height_bounds n h (𝓑.table l l' a)) (hd : 𝓑.d l + 𝓑.d l' ≤ n) :
    has_degree_height_bounds n h (𝓑.period_structure_polynomial l l' a) := by
  refine ⟨natDegree_reflect_le.trans (max_le (by omega) hp.1), fun j => ?_⟩
  rw [Med_100.period_structure_polynomial, coeff_reflect]
  exact hp.2 _

omit [NumberField F] in
private theorem Med_100.scaled_derivation_inv_parameter_1 (𝓑 : Med_100 F K) :
    ((𝓑.t ^ 2) • 𝓑.D) 𝓑.t⁻¹ = algebraMap F K (-1) := by
  have exc_101 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have h := 𝓑.D.leibniz_inv 𝓑.t
  rw [Derivation.smul_apply, h, 𝓑.derivation_eq, smul_eq_mul]
  simp only [map_neg, map_one, smul_eq_mul, mul_one]
  field_simp

omit [NumberField F] in
private theorem Med_100.matrix_factor_eq_scaled_wronskian (𝓑 : Med_100 F K) (a b : 𝓑.sta_100) :
    𝓑.t ^ 6 * 𝓑.period_matrix_factor a b = 𝓑.t ^ 2 * 𝓑.s a * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s b) -
      𝓑.t ^ 2 * 𝓑.s b * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s a) := by
  simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow,
    𝓑.derivation_eq, Med_100.period_matrix_factor]
  ring

private def Med_100.finite_period_expansion (𝓑 : Med_100 F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : has_degree_height_bounds n (c * A) q) (h_loc_11017 : ∀ l l' a, has_degree_height_bounds n (c * A) (𝓑.table l l' a))
    (has_deriv_at_radial_eval : ∀ i, 𝓑.bounded_period_expansion n (c * A) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.optional_period_coordinate i)) :
    PolynomialMultiplicationTable F K (𝓑.m + 1) n c A where
  x := 𝓑.t
  b l := 𝓑.ω l
  T := 𝓑.table
  δ := 𝓑.D
  ε := 1
  Q := q
  e i a := (has_deriv_at_radial_eval i).choose a ()
  indep := 𝓑.basis_coeff_eq_zero
  mul_eq := 𝓑.mul_eq
  delta_eq_neg_twice := by rw [𝓑.derivation_eq, map_one]
  ε_eq := Or.inl rfl
  q_ne_zero_1 := hq
  eval_fderiv_eq_sum i := by
    have h := (has_deriv_at_radial_eval i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    exact h
  transition_bound := h_loc_11017
  scaled_extension_bound := hqs
  basis_bound i a := (has_deriv_at_radial_eval i).choose_spec.1 a ()

private def Med_100.infinity_period_expansion (𝓑 : Med_100 F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : has_degree_height_bounds n (c * A) q) (h_loc_11017 : ∀ l l' a, has_degree_height_bounds n (c * A) (𝓑.period_structure_polynomial l l' a))
    (has_deriv_at_radial_eval : ∀ i, 𝓑.period_vector_height_condition n (c * A) (fun _ : Unit => (1 : K))
      (aeval 𝓑.t⁻¹ q * 𝓑.period_coordinate i)) :
    PolynomialMultiplicationTable F K (𝓑.m + 1) n c A where
  x := 𝓑.t⁻¹
  b l := 𝓑.ω l / 𝓑.t ^ 𝓑.d l
  T := 𝓑.period_structure_polynomial
  δ := (𝓑.t ^ 2) • 𝓑.D
  ε := -1
  Q := q
  e i a := (has_deriv_at_radial_eval i).choose a ()
  indep := 𝓑.infinity_basis_coeff_eq_zero
  mul_eq := 𝓑.infinity_basis_mul
  delta_eq_neg_twice := 𝓑.scaled_derivation_inv_parameter_1
  ε_eq := Or.inr rfl
  q_ne_zero_1 := hq
  eval_fderiv_eq_sum i := by
    have h := (has_deriv_at_radial_eval i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    rw [← h]
    cases i <;> simp [Med_100.period_coordinate, Derivation.smul_apply, smul_eq_mul]
  transition_bound := h_loc_11017
  scaled_extension_bound := hqs
  basis_bound i a := (has_deriv_at_radial_eval i).choose_spec.1 a ()

end Instances

private theorem dedekind_bound_lt_iterate (G : ℕ → ℕ) (hG : Num_100 G) {g M : ℕ} (hg : 1 ≤ g) (hM : M ≤ g) :
    dedekind_ideal_condition_holds_4 M (G g) (G g) + 1 ≤ G^[2] g := by
  have h2 : G^[2] g = G (G g) := rfl
  rw [h2, dedekind_ideal_condition_holds_4]
  set B := G g with hB
  have hgB : (g + 2) ^ (g + 2) ≤ B := hG.2 g
  have h_loc_8971 : 27 ≤ B := by
    have h1 : 3 ^ 3 ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have : (3 : ℕ) ^ 3 = 27 := by norm_num
    omega
  have h_le_472 : g ≤ B := by
    have : g < (g + 2) ^ (g + 2) := by
      calc g < g + 2 := by omega
        _ = (g + 2) ^ 1 := (pow_one _).symm
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt : (M + B + B + 2) ^ 20 < (3 * (B + 2)) ^ 20 :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : (3 : ℕ) ^ 20 ≤ (B + 2) ^ 9 := by
    calc (3 : ℕ) ^ 20 ≤ 29 ^ 9 := by norm_num
      _ ≤ (B + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
  have h4 : (B + 2) ^ 29 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (M + B + B + 2) ^ 20 + 1 ≤ (3 * (B + 2)) ^ 20 := hlt
    _ = 3 ^ 20 * (B + 2) ^ 20 := by rw [mul_pow]
    _ ≤ (B + 2) ^ 9 * (B + 2) ^ 20 := Nat.mul_le_mul_right _ h3
    _ = (B + 2) ^ 29 := by rw [← pow_add]
    _ ≤ (B + 2) ^ (B + 2) := h4
    _ ≤ G B := hG.2 B

private theorem size_cramer_le (G : ℕ → ℕ) (hG : Num_100 G) {g Z : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (int_109 : Z + 1 ≤ G^[2] g) :
    (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A) ≤ (G^[3] g : ℝ) * A := by
  have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
  set G2 := G^[2] g
  have log_height_nat_cast_le_finrank_mul : (Z + 2) ^ (Z + 2) * (Z + 1) ≤ G^[3] g := by
    rw [h3]
    calc (Z + 2) ^ (Z + 2) * (Z + 1) ≤ (Z + 2) ^ (Z + 2) * (Z + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Z + 2) ^ (Z + 3) := by rw [← pow_succ]
      _ ≤ (G2 + 2) ^ (Z + 3) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G2 + 2) ^ (G2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G G2 := hG.2 G2
  have h_loc_14127 : (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1) ≤ (G^[3] g : ℝ) := by
    exact_mod_cast log_height_nat_cast_le_finrank_mul
  have hpos : (0 : ℝ) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) := by positivity
  have h_mem_405 : 1 + (Z : ℝ) * A ≤ ((Z : ℝ) + 1) * A := by nlinarith
  calc (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A)
      ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (((Z : ℝ) + 1) * A) := mul_le_mul_of_nonneg_left h_mem_405 hpos
    _ = ((((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1)) * A := by ring
    _ ≤ (G^[3] g : ℝ) * A := mul_le_mul_of_nonneg_right h_loc_14127 (by linarith)

private theorem bounded_linear_representation.exists_embedding_tensor_retraction {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {x : K} {M : ℕ} {b : Fin M → K} {n : ℕ} {h : ℝ} {f : K}
    (hf : bounded_linear_representation F x b n h (fun _ : Unit => (1 : K)) f) :
    ∃ p : Fin M → F[X], (∀ a, has_degree_height_bounds n h (p a)) ∧ f = ∑ a, aeval x (p a) * b a := by
  obtain ⟨c, hc, rfl⟩ := hf
  exact ⟨fun a => c a (), fun a => hc a (), by simp⟩

public theorem absolute_value_tower_bound : triple_iterate_bound_of_growth := by
  intro h_loc_12207 h_loc_15807 hS G hG hCD F K _ _ _ _ 𝓑 P y g H hs a b
  have hH : 0 ≤ H := by
    refine le_trans ?_ hs.height_le
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field _
  have hA : (1 : ℝ) ≤ 1 + H := by linarith
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hs.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]; exact hs.degree.1
  have hg : 1 ≤ g := le_trans (Nat.le_add_left 1 _) hm
  have h_le_422 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ h_le_422
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have continuous_matrix_eq : (1 : ℝ) ≤ (G g : ℝ) := by exact_mod_cast (by omega : 1 ≤ G g)
  obtain ⟨q, q', hq, hq', h_loc_3709, h_lt_760, hqc, has_deriv_at_radial_eval, complex_function_pairing⟩ := hCD F K 𝓑 P y g H hs
  have hsq : has_degree_height_bounds (G g) (G g * (1 + H)) q := ⟨h_loc_3709, fun j => (hqc j).1⟩
  have h_le_1978 : has_degree_height_bounds (G g) (G g * (1 + H)) q' := ⟨h_lt_760, fun j => (hqc j).2⟩
  have h_le_121 : H ≤ (G g : ℝ) * (1 + H) := by nlinarith
  have h_loc_11017 : ∀ l l' a, has_degree_height_bounds (G g) (G g * (1 + H)) (𝓑.table l l' a) := by
    intro l l' a
    refine ⟨?_, fun j => (hs.table l l' a j).trans h_le_121⟩
    by_cases h0 : 𝓑.table l l' a = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := 𝓑.transition_compatibility l l' a h0
      have := hs.degree_le_card_standard_monomials l; have := hs.degree_le_card_standard_monomials l'
      omega
  have h_loc_17679 : ∀ l l' a, has_degree_height_bounds (G g) (G g * (1 + H)) (𝓑.period_structure_polynomial l l' a) := by
    intro l l' a
    refine 𝓑.infinity_table_bounds l l' a (h_loc_11017 l l' a) ?_
    have := hs.degree_le_card_standard_monomials l; have := hs.degree_le_card_standard_monomials l'
    omega
  set 𝓒 := 𝓑.finite_period_expansion (G g) (G g) (1 + H) q hq hsq h_loc_11017 (fun i => (has_deriv_at_radial_eval i).1) with h_arg_1004
  set h_loc_12431 := 𝓑.infinity_period_expansion (G g) (G g) (1 + H) q' hq' h_le_1978 h_loc_17679 (fun i => (has_deriv_at_radial_eval i).2)
    with h_arg_1807
  set Z := dedekind_ideal_condition_holds_4 (𝓑.m + 1) (G g) (G g) with int_109
  have h_le_6929 : Z + 1 ≤ G^[2] g := dedekind_bound_lt_iterate G hG hg hm
  have h_loc_23581 : Z ≤ G^[3] g := by
    have := (h_loc_12207 G hG).2.2.2.1 2 3 g g (by norm_num) le_rfl
    omega
  have hC := size_cramer_le G hG hA h_le_6929
  have hM : 0 < 𝓑.m + 1 := Nat.succ_pos _
  obtain ⟨fa, period_pairing_add_left_1, hfa'⟩ := bounded_linear_representation.exists_embedding_tensor_retraction (complex_function_pairing a).1
  obtain ⟨fb, hfb, h_ne_zero_104⟩ := bounded_linear_representation.exists_embedding_tensor_retraction (complex_function_pairing b).1
  obtain ⟨ga, hga, h_loc_21574⟩ := bounded_linear_representation.exists_embedding_tensor_retraction (complex_function_pairing a).2
  obtain ⟨gb, hgb, h_loc_208⟩ := bounded_linear_representation.exists_embedding_tensor_retraction (complex_function_pairing b).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (𝓒.bounded_basis_expansion hS hA hM (𝓑.s a) fa hfa' period_pairing_add_left_1 (h_loc_15807 F K 𝓑 P y g H hs a b).1).mono h_loc_23581 hC
  · exact (h_loc_12431.bounded_basis_expansion hS hA hM (𝓑.t ^ 2 * 𝓑.s a) ga h_loc_21574 hga
      (h_loc_15807 F K 𝓑 P y g H hs a b).2.1).mono h_loc_23581 hC
  · exact (𝓒.denominator_mul_basis_expansion hS hA hM (𝓑.s a) (𝓑.s b) fa fb hfa' h_ne_zero_104 period_pairing_add_left_1 hfb
      (h_loc_15807 F K 𝓑 P y g H hs a b).2.2.1).mono h_loc_23581 hC
  · rw [𝓑.matrix_factor_eq_scaled_wronskian a b]
    have h4 := (h_loc_15807 F K 𝓑 P y g H hs a b).2.2.2
    rw [𝓑.matrix_factor_eq_scaled_wronskian a b] at h4
    exact (h_loc_12431.denominator_mul_basis_expansion hS hA hM (𝓑.t ^ 2 * 𝓑.s a) (𝓑.t ^ 2 * 𝓑.s b) ga gb h_loc_21574 h_loc_208 hga hgb
      h4).mono h_loc_23581 hC

end Corollaries_1.Curves_1
