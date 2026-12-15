module
public import P.Value_M15303
public import P.HeightBoundOfLocalConditions_M75296
public import P.FinitePlaceOrderZero_M42706
public import P.FinitePlacePosLogEqOrderFormula_M77049
public import P.HeightOnePrimeSpec_M53020
public import P.FinitePlaceOrderEstimate_M00611

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open NumberField Height Real Module Polynomial IsDedekindDomain w_arith.V.EffectiveForm_1 w_arith.quadratic_field_conjugate_height_bound w_arith.IntegralWeierstrassModels_2
  Corollaries_1.Curves_1

namespace NumberFieldIdealClass

section h_arg_10255
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valuation_le_one_of_order_nonneg_3 {c : F} (h : finite_place_order v c = 0) : v.valuation F c ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [finite_place_order] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem valuation_eq_one_of_order_zero_1 {c : F} (hc : c ≠ 0) (h : finite_place_order v c = 0) : v.valuation F c = 1 := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [finite_place_order] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem finite_place_order_eq_zero_of_unit {c : F} (h : v.valuation F c = 1) : finite_place_order v c = 0 := by
  simp [finite_place_order, h]

theorem order_pos_of_valuation_lt_one_1 {c : F} (hc : c ≠ 0) (h : v.valuation F c < 1) : 0 < finite_place_order v c := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  simp only [finite_place_order]; omega

theorem valuation_int_le_one_2 (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (m : 𝓞 F)

theorem valuation_eval_le_pow {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s : F}
    (hs : v.valuation F s ≤ 1) : v.valuation F (q.eval s) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hq i) (pow_le_one' hs i)

theorem valuation_eval_sub_le_1 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a : F}
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (q.eval s - q.eval a) ≤ v.valuation F (s - a) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : v.valuation F (∑ j ∈ Finset.range i, s ^ j * a ^ (i - 1 - j)) ≤ 1 :=
    Valuation.map_sum_le _ fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' hs j) (pow_le_one' ha _)
  simpa using mul_le_mul' (hq i) (mul_le_mul' hg (le_refl (v.valuation F (s - a))))

theorem multiple_mem_subgroup {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a w : F} (m : ℤ)
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) (hw : v.valuation F w ≤ 1)
    (hqa : v.valuation F (q.eval a) = 1) (heq : m * (s - a) * w = q.eval s) :
    v.valuation F (s - a) = 1 := by
  have hsa : v.valuation F (s - a) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs ha)
  refine le_antisymm hsa (not_lt.1 fun hlt => ?_)
  have h1 : v.valuation F (q.eval s - q.eval a) < 1 := (valuation_eval_sub_le_1 v hq hs ha).trans_lt hlt
  have h2 : v.valuation F (q.eval s) = 1 := by
    have := Valuation.map_add_eq_of_lt_left (v.valuation F) (x := q.eval a) (y := q.eval s - q.eval a)
      (by rw [hqa]; exact h1)
    rwa [add_sub_cancel, hqa] at this
  have h3 : v.valuation F (m * (s - a) * w) < 1 := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * v.valuation F (s - a) * 1 :=
          mul_le_mul' (mul_le_mul' (valuation_int_le_one_2 v m) le_rfl) hw
      _ < 1 := by simpa using hlt
  rw [heq, h2] at h3
  exact lt_irrefl _ h3

theorem valuation_separated_roots {p r : F[X]} {α β s : F} (m : ℤ)
    (hp : ∀ i, v.valuation F (p.coeff i) ≤ 1) (hr : ∀ i, v.valuation F (r.coeff i) ≤ 1)
    (hα : v.valuation F α ≤ 1) (hβ : v.valuation F β ≤ 1) (hαβ : v.valuation F (α - β) = 1)
    (hpα : v.valuation F (p.eval α) = 1) (h_loc_7549 : v.valuation F (p.eval β) = 1)
    (hsα : s ≠ α) (h_loc_4270 : s ≠ β) (heq : m * (s - α) * (s - β) * r.eval s = p.eval s)
    (h_loc_14297 : finite_place_order v ((s - α) / (s - β)) ≠ 0 ∨ finite_place_order v ((s - α) / (s - β) - 1) ≠ 0) :
    0 < finite_place_order v (((s - α) / (s - β) - 1) / ((s - α) / (s - β))) := by
  have hsa : s - α ≠ 0 := sub_ne_zero.2 hsα
  have qua_113 : s - β ≠ 0 := sub_ne_zero.2 h_loc_4270
  have e1 : (s - α) / (s - β) - 1 = (β - α) / (s - β) := by field_simp; ring
  have e2 : ((s - α) / (s - β) - 1) / ((s - α) / (s - β)) = (β - α) / (s - α) := by
    rw [e1]; field_simp
  have hba : v.valuation F (β - α) = 1 := by rw [← neg_sub, Valuation.map_neg, hαβ]
  have h_ne_zero_932 : β - α ≠ 0 := fun h => by rw [h, map_zero] at hba; exact zero_ne_one hba
  rcases le_or_gt (v.valuation F s) 1 with hs | hs
  · have hrs := valuation_eval_le_pow v hr hs
    have h_le_7991 : v.valuation F (s - β) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hβ)
    have h_le_5219 : v.valuation F (s - α) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hα)
    have harnack_imaginary_part := multiple_mem_subgroup v hp (w := (s - β) * r.eval s) m hs hα
      (by rw [map_mul]; exact mul_le_one' h_le_7991 hrs) hpα (by rw [← heq]; ring)
    have hb1 := multiple_mem_subgroup v hp (w := (s - α) * r.eval s) m hs hβ
      (by rw [map_mul]; exact mul_le_one' h_le_5219 hrs) h_loc_7549 (by rw [← heq]; ring)
    exfalso
    rcases h_loc_14297 with h | h
    · exact h (finite_place_order_eq_zero_of_unit v (by rw [map_div₀, harnack_imaginary_part, hb1, div_one]))
    · exact h (finite_place_order_eq_zero_of_unit v (by rw [e1, map_div₀, hba, hb1, div_one]))
  · rw [e2]
    refine order_pos_of_valuation_lt_one_1 v (div_ne_zero h_ne_zero_932 hsa) ?_
    have : v.valuation F (s - α) = v.valuation F s := Valuation.map_sub_eq_of_lt_left _ (hα.trans_lt hs)
    rw [map_div₀, hba, this, one_div]
    exact inv_lt_one_of_one_lt₀ hs

end h_arg_10255

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]

theorem log_height_int_le_of_abs_le {m : ℤ} {J : ℝ} (blo_104 : 0 ≤ J) (hm : |(m : ℝ)| ≤ exp J) :
    logHeight₁ (m : F) ≤ finrank ℚ F * J := by
  have h1 : logHeight₁ (m : F) ≤ finrank ℚ F * log m.natAbs := by
    have h := logHeight₁_sum_le (K := F) (Finset.range m.natAbs) (fun _ => (1 : F))
    rcases Int.natAbs_eq m with h' | h' <;> rw [h'] <;> simpa [totalWeight_eq_finrank] using h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]; exact blo_104
  · calc log m.natAbs ≤ log (exp J) :=
          log_le_log (by exact_mod_cast h0) (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hm)
      _ = J := log_exp J

theorem log_height_eval_le_3 {q : F[X]} {n : ℕ} (hq : q.natDegree ≤ n) {a b : ℝ}
    (hc : ∀ i, logHeight₁ (q.coeff i) ≤ a) {x : F} (hx : logHeight₁ x ≤ b) :
    logHeight₁ (q.eval x) ≤ finrank ℚ F * log (n + 1) + (n + 1) * (a + n * b) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr
  calc ∑ i ∈ Finset.range (n + 1), logHeight₁ (q.coeff i * x ^ i)
      ≤ ∑ _i ∈ Finset.range (n + 1), (a + n * b) := Finset.sum_le_sum fun i hi => by
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow]
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h0 := zero_le_logHeight₁ x
        have hb : 0 ≤ b := h0.trans hx
        nlinarith [hc i]
    _ = (n + 1) * (a + n * b) := by simp; ring

theorem log_height_arithmetic_bound {N J d Q a u : ℝ} (hN : 0 ≤ N) (blo_104 : 1 ≤ J) (hl : d * log (N + 1) ≤ N * N)
    (exc_100 : d * log 2 ≤ N) (hQ : Q ≤ d * log (N + 1) + (N + 1) * (J + N * (N * J)))
    (hA : a ≤ d * log (N + 1) + (N + 1) * (Q + N * (N * J))) (hu : u ≤ 2 * (d * log 2 + (a + Q) + J)) :
    u ≤ 32 * (N + 1) ^ 4 * J := by
  set M := N + 1 with h_arg_5284
  have hM : 1 ≤ M := by linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have m1 : M ≤ M ^ 2 := by nlinarith
  have dot_product_singleton_words : M ^ 2 ≤ M ^ 3 := by nlinarith
  have ad_cube_apply_eq_ad_apply : M ^ 3 ≤ M ^ 4 := by nlinarith
  have derivation_coordinate_eq_sum : M * J ≤ M ^ 2 * J := mul_le_mul_of_nonneg_right m1 h_loc_16021
  have deriv_eq_sub_base_value : M ^ 2 * J ≤ M ^ 3 * J := mul_le_mul_of_nonneg_right dot_product_singleton_words h_loc_16021
  have tensor_valuation_bound : M ^ 3 * J ≤ M ^ 4 * J := mul_le_mul_of_nonneg_right ad_cube_apply_eq_ad_apply h_loc_16021
  have eventually_eq_of_equal_invariants : J ≤ M * J := by nlinarith
  have n1 : N ≤ M * J := by nlinarith
  have power_growth_estimate_of_le_pow : N * N ≤ M ^ 2 * J := by nlinarith
  have polynomial_bound_by_sixth_power : N * (N * J) ≤ M ^ 2 * J := by nlinarith
  have bracket_quadratic_form_le : Q ≤ 3 * (M ^ 3 * J) := by
    have : M * (J + N * (N * J)) ≤ M * (M * J + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have a1 : a ≤ 5 * (M ^ 4 * J) := by
    have : M * (Q + N * (N * J)) ≤ M * (3 * (M ^ 3 * J) + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  nlinarith

theorem log_height_det_ratio_le {n d : ℕ} {J : ℝ} (blo_104 : 1 ≤ J) (hF : finrank ℚ F ≤ n) (hdn : d ≤ n)
    {A : F[X][X]} {B : F[X]} (hAB : represents_fraction (fun c => logHeight₁ c ≤ J) d n A B) {α β x y : F}
    (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) (hx : logHeight₁ x ≤ n * J) (hy : logHeight₁ y ≤ n * J) :
    logHeight₁ ((A.evalEval x y / B.eval x - α) / (A.evalEval x y / B.eval x - β)) ≤
      32 * (n + 1) ^ 4 * J := by
  obtain ⟨valuation_test_element, h_loc_13737, -, h_le_2249, hS, hSB⟩ := hAB
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have exh_100 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have hle_124 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd exh_100 hle_124 hN
  have exc_100 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  set Q := (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (J + n * (n * J)) with hQ
  have hc : ∀ i, logHeight₁ ((A.coeff i).eval x) ≤ Q := fun i => log_height_eval_le_3 (h_loc_13737 i) (hS i) hx
  have hB : logHeight₁ (B.eval x) ≤ Q := log_height_eval_le_3 h_le_2249 hSB hx
  have hA : logHeight₁ (A.evalEval x y) ≤ (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (Q + n * (n * J)) := by
    rw [← map_evalRingHom_eval]
    refine log_height_eval_le_3 (natDegree_map_le.trans (by omega)) (fun i => ?_) hy
    rw [coeff_map, coe_evalRingHom]
    exact hc i
  set s := A.evalEval x y / B.eval x
  have hs : logHeight₁ s ≤ logHeight₁ (A.evalEval x y) + Q := by
    have h := logHeight₁_mul_le (A.evalEval x y) (B.eval x)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith
  have hsub : ∀ c : F, logHeight₁ c ≤ J →
      logHeight₁ (s - c) ≤ finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J := fun c hc' => by
    have := logHeight₁_sub_le s c
    rw [totalWeight_eq_finrank] at this
    linarith
  have hu : logHeight₁ ((s - α) / (s - β)) ≤
      2 * (finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J) := by
    have h := logHeight₁_mul_le (s - α) (s - β)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith [hsub α hα, hsub β hβ]
  exact log_height_arithmetic_bound hN blo_104 hl exc_100 le_rfl hA hu
end number_field_zeta_condition

section Line
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem integral_family_zero : w_arith.quadratic_field_conjugate_height_bound.integral_family_over_fraction_field (fun _ : Fin 1 => (1 : F)) 0 = 0 := rfl

omit [NumberField F] in
theorem integral_family_one : w_arith.quadratic_field_conjugate_height_bound.integral_family_over_fraction_field (fun _ : Fin 1 => (1 : F)) 1 = 1 := rfl

theorem singleton_one_tuple_condition : field_tuple_condition (fun _ : Fin 1 => (1 : F)) := by
  refine ⟨rfl, fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [w_arith.quadratic_field_conjugate_height_bound.integral_family_over_fraction_field]

omit [NumberField F] in
theorem singleton_one_map_eq_mul_sub (x : F) : specialized_monomial_linear_map (fun _ : Fin 1 => (1 : F)) x = x * (x - 1) := by
  simp [specialized_monomial_linear_map, Fin.prod_univ_two, integral_family_zero, integral_family_one]

theorem singleton_one_prime_support (x : F) :
    exceptional_prime_set_1 (fun _ : Fin 1 => (1 : F)) x = {v | finite_place_order v x ≠ 0 ∨ finite_place_order v (x - 1) ≠ 0} := by
  ext v
  simp [exceptional_prime_set_1, Fin.exists_fin_two, integral_family_zero, integral_family_one]

theorem singleton_one_local_size {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    tuple_local_size (fun _ : Fin 1 => (1 : F)) x = logHeight₁ ((x - 1) / x) := by
  rw [logHeight₁_div_eq_logHeight, tuple_local_size]
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have : ![x - 1, x] = (x * (x - 1)) • (fun a : Fin 2 => (x - w_arith.quadratic_field_conjugate_height_bound.integral_family_over_fraction_field (fun _ : Fin 1 => (1 : F)) a)⁻¹) := by
    ext a
    fin_cases a <;> simp [integral_family_zero, integral_family_one] <;> field_simp
  rw [this, logHeight_smul_eq_logHeight _ (mul_ne_zero h0 hx1)]

theorem prime_weight_le_log_height {y : F} (hy : y ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, 0 < finite_place_order v y) : prime_power_weight_bound S ≤ logHeight₁ y := by
  have hfin : {v : HeightOneSpectrum (𝓞 F) | finite_place_order v y ≠ 0}.Finite := finite_place_order_estimate F y hy
  have h_finite_53 : S.Finite := hfin.subset fun v wed_100 => (hS v wed_100).ne'
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log_residue_norm v := fun v => Real.log_natCast_nonneg _
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) => max 0 (finite_place_order v y : ℝ) * log_residue_norm v) ⊆
      hfin.toFinset := by
    intro v wed_100
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    apply wed_100
    simp [h]
  have int_109 := height_bound_of_local_conditions (finite_place_condition_implication finite_place_pos_log_eq_order_formula) height_one_prime_spec F y
  rw [finsum_eq_sum_of_support_subset _ hsupp] at int_109
  rw [prime_power_weight_bound, finsum_mem_eq_finite_toFinset_sum _ h_finite_53]
  refine le_trans ?_ int_109
  calc ∑ v ∈ h_finite_53.toFinset, log_residue_norm v ≤ ∑ v ∈ h_finite_53.toFinset, max 0 (finite_place_order v y : ℝ) * log_residue_norm v :=
        Finset.sum_le_sum fun v wed_100 => by
          have h1 : (1 : ℝ) ≤ finite_place_order v y := by exact_mod_cast hS v (by simpa using wed_100)
          nlinarith [le_max_right (0 : ℝ) (finite_place_order v y), hnn v]
    _ ≤ ∑ v ∈ hfin.toFinset, max 0 (finite_place_order v y : ℝ) * log_residue_norm v :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => by
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at wed_100 ⊢
            exact (hS v wed_100).ne')
          (fun v _ _ => mul_nonneg (le_max_left _ _) (hnn v))

end Line

section Data
variable {F : Type} [Field F]

def polynomial_pair_values (p r : F[X]) (α β : F) (n : ℕ) : List F :=
  [α, β, α - β, p.eval α, p.eval β] ++ (List.range (n + 1)).map p.coeff ++ (List.range (n + 1)).map r.coeff

theorem coefficient_list_length (p r : F[X]) (α β : F) (n : ℕ) : (polynomial_pair_values p r α β n).length = 2 * n + 7 := by
  simp [polynomial_pair_values]
  ring

def polynomial_coordinate_vector (p r : F[X]) (α β : F) (n m : ℕ) : Fin m → F := fun j => (polynomial_pair_values p r α β n).getD j 0

theorem exists_index_of_mem_coefficient_list {p r : F[X]} {α β c : F} {n m : ℕ} (hm : 2 * n + 7 ≤ m)
    (hc : c ∈ polynomial_pair_values p r α β n) : ∃ j, polynomial_coordinate_vector p r α β n m j = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < m := by rw [coefficient_list_length] at hi; omega
  exact ⟨⟨i, hi'⟩, List.getD_eq_getElem _ _ hi⟩

theorem indexed_coefficient_mem_or_zero {p r : F[X]} {α β : F} {n m : ℕ} (j : Fin m) :
    polynomial_coordinate_vector p r α β n m j ∈ polynomial_pair_values p r α β n ∨ polynomial_coordinate_vector p r α β n m j = 0 := by
  simp only [polynomial_coordinate_vector]
  by_cases h : (j : ℕ) < (polynomial_pair_values p r α β n).length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.1 h))

theorem left_coeff_mem_list {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : p.coeff i ∈ polynomial_pair_values p r α β n := by
  simp only [polynomial_pair_values, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

theorem right_coeff_mem_list {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : r.coeff i ∈ polynomial_pair_values p r α β n := by
  simp only [polynomial_pair_values, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨i, by omega, rfl⟩

theorem fractional_linear_injective {α β s t : F} (hαβ : α ≠ β) (hs : s ≠ β) (ht : t ≠ β)
    (h : (s - α) / (s - β) = (t - α) / (t - β)) : s = t := by
  rw [div_eq_div_iff (sub_ne_zero.2 hs) (sub_ne_zero.2 ht)] at h
  have h' : (α - β) * (s - t) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hαβ
  · exact sub_eq_zero.1 h1

end Data

theorem combine_iterate_bounds {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) :
    n * n + 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G' n := by
  have h := hG.1
  have a2 : n + 2 ≤ G^[2] n := h.add_le_iterate_succ_of_le_iterate_2 2 n
  have mul_106 : 1000 ≤ G^[2] n := h.thousand_le_majorant n
  have projection_eq_of_bracket_eq_zero : (n + 1) ^ 4 ≤ G^[3] n := h.pow_le_span_bounded_monomials (by omega : n + 1 ≤ G^[2] n) (by omega : 4 ≤ G^[2] n)
  have number_field_polynomial_data_2 : 32 * (n + 1) ^ 4 ≤ G^[4] n :=
    h.mat_101 (h.up (by omega : 32 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) projection_eq_of_bracket_eq_zero
  have core_condition_22 : 32 * (n + 1) ^ 4 * (n + 1) ≤ G^[5] n :=
    h.mat_101 number_field_polynomial_data_2 (h.up (by omega : n + 1 ≤ G^[2] n) (by norm_num : 2 ≤ 4))
  have determinant_bounds_of_local_subgroups : G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[6] n := h.apply_le_iterate_succ core_condition_22
  have curve_point_vanishing_of_fiber_hypotheses : n ^ 3 ≤ G^[3] n := h.pow_le_span_bounded_monomials (by omega : n ≤ G^[2] n) (by omega : 3 ≤ G^[2] n)
  have integer_ring_criterion_of_saturation : 16 * n ^ 3 ≤ G^[4] n := h.mat_101 (h.up (by omega : 16 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) curve_point_vanishing_of_fiber_hypotheses
  have polynomial_reduction_of_finite_count : 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[7] n :=
    h.mat_101 (h.up integer_ring_criterion_of_saturation (by norm_num : 4 ≤ 6)) determinant_bounds_of_local_subgroups
  have mul_vec_eq_zero_of_det_ne_zero : n * n ≤ G^[3] n := h.mat_101 (by omega : n ≤ G^[2] n) (by omega : n ≤ G^[2] n)
  exact hG.le (h.lev_100 (h.up mul_vec_eq_zero_of_det_ne_zero (by norm_num : 3 ≤ 7)) polynomial_reduction_of_finite_count) (by norm_num)

theorem coefficient_height_estimate {F : Type} [Field F] [NumberField F] {n : ℕ} {J : ℝ} (blo_104 : 1 ≤ J)
    (hF : finrank ℚ F ≤ n) {p r : F[X]} {α β : F} (hpd : p.natDegree ≤ n) (hp : ∀ i, logHeight₁ (p.coeff i) ≤ J)
    (hr : ∀ i, logHeight₁ (r.coeff i) ≤ J) (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) :
    ∀ c ∈ polynomial_pair_values p r α β n, logHeight₁ c ≤ 32 * (n + 1) ^ 4 * J := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have exh_100 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have hle_124 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd exh_100 hle_124 hN
  have exc_100 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  have hM2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : ∀ x : ℝ, x ≤ 3 * ((n : ℝ) + 1) ^ 2 * J → x ≤ 32 * (n + 1) ^ 4 * J := fun x hx => by
    nlinarith
  have hJ1 : J ≤ 3 * ((n : ℝ) + 1) ^ 2 * J := by nlinarith
  have exi_115 : ∀ a : F, logHeight₁ a ≤ J → logHeight₁ (p.eval a) ≤ 32 * (n + 1) ^ 4 * J := fun a ha => by
    refine key _ ((log_height_eval_le_3 hpd hp ha).trans ?_)
    nlinarith
  intro c hc
  simp only [polynomial_pair_values, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with ((h | h | h | h | h | h) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · exact h ▸ key _ (hα.trans hJ1)
  · exact h ▸ key _ (hβ.trans hJ1)
  · rw [h]
    refine key _ ((logHeight₁_sub_le α β).trans ?_)
    rw [totalWeight_eq_finrank]
    nlinarith
  · exact h ▸ exi_115 α hα
  · exact h ▸ exi_115 β hβ
  · simp at h
  · exact key _ ((hp i).trans hJ1)
  · exact key _ ((hr i).trans hJ1)

theorem card_exceptional_fibers_le_square {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (E : Finset ℤ) (h_monic_17 : P.Monic)
    (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P n) (int_109 : integral_pair_condition P J T) (hE : E.card ≤ n) :
    (T.filter fun z => z 0 ∈ E).card ≤ n * n := by
  classical
  refine (Finset.card_le_mul_card_image (f := fun z : Fin 2 → ℤ => z 0) _ n fun e _ => ?_).trans
    (Nat.mul_le_mul_left n ?_)
  · set q := P.map (evalRingHom (e : ℚ)) with h_arg_1052
    have hq : q.Monic := h_monic_17.map _
    have tan_101 : q ≠ 0 := hq.ne_zero
    refine (Finset.card_le_card_of_injOn (fun z => (z 1 : ℚ)) (t := q.roots.toFinset) ?_ ?_).trans ?_
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots tan_101, IsRoot.def, h_arg_1052, map_evalRingHom_eval, ← hz.2]
      exact (int_109 z hz.1.1).2
    · intro z hz z' hz' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz hz'
      funext i
      fin_cases i
      · show z 0 = z' 0
        rw [hz.2, hz'.2]
      · show z 1 = z' 1
        have h' : ((z 1 : ℤ) : ℚ) = z' 1 := h
        exact_mod_cast h'
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [h_arg_1052, h_monic_17.natDegree_map]; exact exists_weighted_homogeneous_monic_relation.1))
  · refine (Finset.card_le_card fun e he => ?_).trans hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact (Finset.mem_filter.1 hz).2

end NumberFieldIdealClass

open NumberFieldIdealClass in
theorem exponent_pair_of_line_bound (common : dedekind_uniform_bound_2) (G G' : ℕ → ℕ) (hG : w_arith.V.EffectiveForm_1.Lift G G')
    (line : tuple_card_bound_of_prime_support G) : exponent_pair_criterion G' admissible_lattice_points := by
  classical
  intro n J P T F _ _ blo_104 h_monic_17 hirr exists_weighted_homogeneous_monic_relation int_109 hF hD
  obtain ⟨A, B, p, r, α, β, E, hAB, h_loc_13737, hαβ, hpα, h_loc_7549, hpd, hrd, hSα, h_loc_2517, h_arg_6714, hE, hT⟩ := hD
  have h_loc_16021 : 0 ≤ J := by linarith
  set n' := 32 * (n + 1) ^ 4 * (n + 1) with hn'
  set J' : ℝ := 32 * (n + 1) ^ 4 * J with hJ'
  have hK : (1 : ℝ) ≤ 32 * (n + 1) ^ 4 := by
    have : (1 : ℝ) ≤ (n + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have h_loc_24985 : J ≤ J' := by nlinarith
  have h_le_1875 : 2 * n + 7 ≤ n' := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hnn' : n ≤ n' := by omega
  set adjoint_translation_formula := T.filter fun z => z 0 ∉ E
  set s : (Fin 2 → ℤ) → F := fun z => value_1 A B z with hs
  set u : (Fin 2 → ℤ) → F := fun z => (s z - α) / (s z - β) with hu
  have h_loc_6865 : ∀ z ∈ adjoint_translation_formula, B.eval (z 0 : F) ≠ 0 ∧
      (z 0 : F) * (s z - α) * (s z - β) * r.eval (s z) = p.eval (s z) := fun z hz =>
    hT z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  have hsα : ∀ z ∈ adjoint_translation_formula, s z ≠ α := fun z hz h => hpα (by
    have := (h_loc_6865 z hz).2
    rw [h] at this
    simpa using this.symm)
  have h_loc_4270 : ∀ z ∈ adjoint_translation_formula, s z ≠ β := fun z hz h => h_loc_7549 (by
    have := (h_loc_6865 z hz).2
    rw [h] at this
    simpa using this.symm)
  have hlo_133 : ∀ x ∈ adjoint_translation_formula.image u, (adjoint_translation_formula.filter fun z => u z = x).card ≤ 16 * n ^ 3 := by
    intro x hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hx
    set c := s z₀
    set H : F[X][X] := A - C (C c * B)
    have h_ne_zero_173 : H ≠ 0 := sub_ne_zero.2 (h_loc_13737 c)
    have has_matrix_derivative_at_ratio : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hAB.1
    have h_loc_20960 : H.natDegree < P.natDegree :=
      (natDegree_sub_le _ _).trans_lt (by rw [natDegree_C]; exact max_lt hAB.1 has_matrix_derivative_at_ratio)
    have h_loc_1738 : ∀ i, (H.coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_sub, coeff_C]
      refine (natDegree_sub_le _ _).trans (max_le (hAB.2.1 i) ?_)
      split_ifs
      · exact (natDegree_C_mul_le _ _).trans hAB.2.2.2.1
      · simp
    have hc := common F n P H h_monic_17 hirr exists_weighted_homogeneous_monic_relation h_ne_zero_173 h_loc_20960 h_loc_1738
    have hsub : (↑(adjoint_translation_formula.filter fun z => u z = u z₀) : Set (Fin 2 → ℤ)) ⊆
        {z | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : F) (z 1 : F) = 0} := by
      intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
      obtain ⟨h_loc_16434, hzu⟩ := hz
      refine ⟨(int_109 z (Finset.mem_filter.1 h_loc_16434).1).2, ?_⟩
      have log_height_le_of_size_bound : s z = c := fractional_linear_injective hαβ (h_loc_4270 z h_loc_16434) (h_loc_4270 z₀ hz₀) hzu
      have hB0 := (h_loc_6865 z h_loc_16434).1
      have wed_100 : value_1 A B z = c := log_height_le_of_size_bound
      unfold value_1 at wed_100
      rw [div_eq_iff hB0] at wed_100
      rw [evalEval_sub, evalEval_C, eval_mul, eval_C, wed_100]
      ring
    have := (Set.encard_le_encard hsub).trans hc
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

  set X := adjoint_translation_formula.image u
  set ρ : Fin 1 → F := fun _ => 1
  set w := polynomial_coordinate_vector p r α β n n'
  have h_loc_17228 := coefficient_height_estimate blo_104 hF.1 hpd (fun i => (h_arg_6714 i).1) (fun i => (h_arg_6714 i).2) hSα h_loc_2517
  have hwH : ∀ j, logHeight₁ (w j) ≤ J' := fun j => by
    change logHeight₁ (polynomial_coordinate_vector p r α β n n' j) ≤ J'
    rcases indexed_coefficient_mem_or_zero (p := p) (r := r) (α := α) (β := β) (n := n) j with h | h
    · exact h_loc_17228 _ h
    · rw [h, logHeight₁_zero]; linarith
  have hX : ∀ x ∈ X, specialized_monomial_linear_map ρ x ≠ 0 ∧ logHeight₁ x ≤ J' ∧ ∀ x₀ ∈ X,
      prime_power_weight_bound (exceptional_prime_set_1 ρ x \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀ ∪ tuple_prime_support w)) ≤ tuple_local_size ρ x + n' := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hsa : s z - α ≠ 0 := sub_ne_zero.2 (hsα z hz)
    have qua_113 : s z - β ≠ 0 := sub_ne_zero.2 (h_loc_4270 z hz)
    have hu0 : u z ≠ 0 := div_ne_zero hsa qua_113
    have hu1 : u z ≠ 1 := fun h => hαβ (by
      have := (div_eq_one_iff_eq qua_113).1 h
      linear_combination -this)
    refine ⟨by rw [singleton_one_map_eq_mul_sub]; exact mul_ne_zero hu0 (sub_ne_zero.2 hu1), ?_, fun x₀ _ => ?_⟩
    · have hzb := (int_109 z (Finset.mem_filter.1 hz).1).1
      have hd : (finrank ℚ F : ℝ) * J ≤ n * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hF.1) h_loc_16021
      exact log_height_det_ratio_le blo_104 hF.1 exists_weighted_homogeneous_monic_relation.1 hAB hSα h_loc_2517 ((log_height_int_le_of_abs_le h_loc_16021 (hzb 0)).trans hd)
        ((log_height_int_le_of_abs_le h_loc_16021 (hzb 1)).trans hd)
    · rw [singleton_one_local_size hu0 hu1]
      refine (prime_weight_le_log_height (div_ne_zero (sub_ne_zero.2 hu1) hu0) fun v wed_100 => ?_).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      obtain ⟨hvm, h_loc_21870⟩ := wed_100
      rw [singleton_one_prime_support] at hvm
      have hvw : v ∉ tuple_prime_support w := fun h => h_loc_21870 (Or.inr h)
      have h_loc_11950 : ∀ c ∈ polynomial_pair_values p r α β n, finite_place_order v c = 0 := fun c hc => by
        obtain ⟨j, hj⟩ := exists_index_of_mem_coefficient_list h_le_1875 hc
        by_contra h
        exact hvw ⟨j, by show finite_place_order v (polynomial_coordinate_vector p r α β n n' j) ≠ 0; rw [hj]; exact h⟩
      have hp : ∀ i, v.valuation F (p.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact valuation_le_one_of_order_nonneg_3 v (h_loc_11950 _ (left_coeff_mem_list hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have hr : ∀ i, v.valuation F (r.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact valuation_le_one_of_order_nonneg_3 v (h_loc_11950 _ (right_coeff_mem_list hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      exact valuation_separated_roots v (z 0) hp hr (valuation_le_one_of_order_nonneg_3 v (h_loc_11950 α (by simp [polynomial_pair_values])))
        (valuation_le_one_of_order_nonneg_3 v (h_loc_11950 β (by simp [polynomial_pair_values])))
        (valuation_eq_one_of_order_zero_1 v (sub_ne_zero.2 hαβ) (h_loc_11950 _ (by simp [polynomial_pair_values])))
        (valuation_eq_one_of_order_zero_1 v hpα (h_loc_11950 _ (by simp [polynomial_pair_values])))
        (valuation_eq_one_of_order_zero_1 v h_loc_7549 (h_loc_11950 _ (by simp [polynomial_pair_values]))) (hsα z hz) (h_loc_4270 z hz) (h_loc_6865 z hz).2 hvm
  have h_loc_17868 := line 0 n' J' F ρ w X (Nat.zero_le _) ⟨hF.1.trans hnn', hF.2.trans h_loc_24985⟩ (blo_104.trans h_loc_24985)
    singleton_one_tuple_condition (fun _ => by show logHeight₁ (1 : F) ≤ J'; rw [logHeight₁_one]; linarith) hwH hX
  have h1 := card_exceptional_fibers_le_square E h_monic_17 exists_weighted_homogeneous_monic_relation int_109 hE
  have h2 : adjoint_translation_formula.card ≤ 16 * n ^ 3 * X.card := Finset.card_le_mul_card_image _ _ hlo_133
  have hsplit : (T.filter fun z => z 0 ∈ E).card + adjoint_translation_formula.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    refine exp_le_exp.2 ?_
    have h_loc_18507 : ((n' : ℕ) : ℝ) = 32 * ((n : ℝ) + 1) ^ 4 * (n + 1) := by rw [hn']; push_cast; ring
    rw [h_loc_18507, hJ', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have number_field_polynomial_4 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have h_le_7775 := combine_iterate_bounds hG n
  have hcast : (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * X.card := by
    have : T.card ≤ n * n + 16 * n ^ 3 * X.card := by omega
    exact_mod_cast this
  have h_loc_6493 : ((n * n + 16 * n ^ 3 * G n' : ℕ) : ℝ) ≤ G' n := by exact_mod_cast h_le_7775
  push_cast at h_loc_6493
  have h_loc_24386 : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  calc (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * (G n' * exp (J / (n + 1))) := by
        refine hcast.trans ?_
        gcongr
        exact h_loc_17868.trans (mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad (Nat.cast_nonneg _))
    _ ≤ (n * n + 16 * n ^ 3 * G n') * exp (J / (n + 1)) := by
        have : (0 : ℝ) ≤ n * n := by positivity
        nlinarith
    _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right h_loc_6493 (exp_pos _).le

end Corollaries_1.PolynomialAdjoin
