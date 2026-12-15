import P.HomCongruenceOfTraceNondegenerate_M05927
import P.TowerMonoRight_M64282

noncomputable section
namespace w_arith.NumberFieldNorms
open AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.LogarithmicHeights_1.NaturalArithmetic

namespace size_inequalities_of_iteration_hypothesis

variable {P a b u v k g x : ℕ}

theorem add_le_pow_add_of_le_pow (hP : 2 ≤ P) (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) (hu : 1 ≤ u) (wed_100 : 1 ≤ v) :
    a + b ≤ P ^ (u + v) := by
  have h1 : 2 ≤ P ^ u := hP.trans (Nat.le_self_pow (by omega) P)
  have h2 : 2 ≤ P ^ v := hP.trans (Nat.le_self_pow (by omega) P)
  rw [pow_add]
  nlinarith

theorem mul_le_pow_add_1 (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) : a * b ≤ P ^ (u + v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem pow_le_pow_mul (ha : a ≤ P ^ u) (k : ℕ) : a ^ k ≤ P ^ (u * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

theorem le_pow_tower (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ tower_1 h y) : a ≤ P ^ tower_1 h y :=
  ha.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hP _))

theorem two_pow_le_tower_pow (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ tower_1 h y) : 2 ^ a ≤ P ^ tower_1 h y :=
  (Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left hP _)

theorem one_le_tower (h y : ℕ) : 1 ≤ tower_1 (h + 1) y := by
  change 1 ≤ 2 ^ tower_1 h y
  exact Nat.one_le_two_pow

theorem add_le_succ_tower (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower_1 (h + 1) y)
    (hb : b ≤ P ^ tower_1 (h + 1) y') (hyz : y + 1 ≤ z) (h_le_3334 : y' + 1 ≤ z) : a + b ≤ P ^ tower_1 (h + 1) z :=
  (add_le_pow_add_of_le_pow hP ha hb (one_le_tower h y) (one_le_tower h y')).trans
    (Nat.pow_le_pow_right (by omega) (add_le_tower_succ le_rfl le_rfl hyz h_le_3334))

theorem mul_le_tower_of_bounds (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower_1 (h + 1) y)
    (hb : b ≤ P ^ tower_1 (h + 1) y') (hyz : y + 1 ≤ z) (h_le_3334 : y' + 1 ≤ z) : a * b ≤ P ^ tower_1 (h + 1) z :=
  (mul_le_pow_add_1 ha hb).trans (Nat.pow_le_pow_right (by omega) (add_le_tower_succ le_rfl le_rfl hyz h_le_3334))

theorem power_le_tower (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower_1 (h + 2) y) (hk : k ≤ tower_1 (h + 2) y')
    (hyz : y + 1 ≤ z) (h_le_3334 : y' + 1 ≤ z) : a ^ k ≤ P ^ tower_1 (h + 2) z :=
  (pow_le_pow_mul ha k).trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_left _ hk).trans (mul_le_tower_of_succ_le le_rfl le_rfl hyz h_le_3334)))

theorem tower_add_le (h a b : ℕ) : tower_1 (h + 1) a + tower_1 (h + 1) b ≤ tower_1 (h + 1) (a + b + 1) :=
  add_le_tower_succ le_rfl le_rfl (by omega) (by omega)

theorem log_two_le_of_le_pow {p e : ℕ} (h : p ≤ 2 ^ e) : Nat.log 2 p ≤ e :=
  (Nat.log_mono_right h).trans_eq (Nat.log_pow (by norm_num) e)

theorem coe_local_log_height (N : ℕ+) (S : ℕ) : ((local_log_height N S : ℕ+) : ℕ) = ((N : ℕ) * (2 ^ S).factorial) ^ S := by
  simp only [local_log_height, PNat.pow_coe, PNat.mul_coe]
  try rfl

theorem local_log_height_sum_bound {N : ℕ+} {e : ℕ} (hN : (N : ℕ) ≤ 2 ^ e) (S : ℕ) :
    ((local_log_height N S : ℕ+) : ℕ) ≤ 2 ^ ((e + S * 2 ^ S) * S) := by
  rw [coe_local_log_height, pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hN (Nat.factorial_le_pow _)) S

theorem product_pow_le_two_pow {A B C D : ℕ+} {a b c d : ℕ} (n : ℕ) (hA : (A : ℕ) ≤ 2 ^ a) (hB : (B : ℕ) ≤ 2 ^ b)
    (hC : (C : ℕ) ≤ 2 ^ c) (hD : (D : ℕ) ≤ 2 ^ d) : ((A * (B ^ n * C) * D : ℕ+) : ℕ) ≤ 2 ^ (a + (b * n + c) + d) := by
  simp only [PNat.mul_coe, PNat.pow_coe]
  rw [pow_add, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hB n) hC)) hD

theorem genus_sum_eq_quadratic (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) : x = (10 ^ 10 + 10 ^ 6) * (g + 2) ^ 2 := by
  rw [← hX, hom_congruence_of_trace_nondegenerate, submodule_dimension_bound_of_span]
  ring

theorem ultrascale_error_bounds (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) :
    10 ^ 6 ≤ x ∧ g + 1 ≤ x ∧ ∀ a, g ≤ a → x + 3 * a + 100 ≤ 10 ^ 11 * (a + 1) ^ 2 := by
  have e := genus_sum_eq_quadratic hX
  have hp : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, fun a ha => ?_⟩
  have h1 : (g + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
  have h2 : 3 * a + 100 ≤ 100 * (a + 1) ^ 2 := by nlinarith
  rw [e]
  generalize (g + 2) ^ 2 = p at h1 ⊢
  generalize (a + 1) ^ 2 = s at h1 h2 ⊢
  linarith

theorem parameter_power_bounds (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) :
    10 ^ 15 ≤ tower_1 2 x ∧ (0 + 11) ^ (2 * 9) ≤ tower_1 2 x := by
  have h := (ultrascale_error_bounds hX).1
  have h_le_83 : 2 ^ 64 ≤ tower_1 1 x := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 64 ≤ x by omega)
  exact ⟨le_tower_mono (h := 1) ((by norm_num : 10 ^ 15 ≤ 2 ^ 64).trans h_le_83) (by norm_num) le_rfl,
    le_tower_mono (h := 1) ((by norm_num : (0 + 11) ^ (2 * 9) ≤ 2 ^ 64).trans h_le_83) (by norm_num) le_rfl⟩

theorem genus_sum_le_tower (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) : g + 1 + submodule_dimension_bound_of_span (g + 1) 5 ≤ tower_1 1 x := by
  have e := genus_sum_eq_quadratic hX
  have hm : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h1 : 1000 * (g + 2) ≤ 2 ^ (10 + (g + 2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) hm.le
  have h5 : (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 5
  have hg : g + 1 ≤ (1000 * (g + 2)) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hsum : g + 1 + (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5 + 1) := by
    have e2 : 2 ^ ((10 + (g + 2)) * 5 + 1) = 2 ^ ((10 + (g + 2)) * 5) * 2 := pow_succ _ _
    omega
  have hx : (10 + (g + 2)) * 5 + 1 ≤ x := by rw [e]; nlinarith
  change g + 1 + (1000 * (g + 1 + 1)) ^ 5 ≤ 2 ^ x
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) hx)

theorem reconstruction_weight_le (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) : size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5) ≤ tower_1 3 x :=
  (tower_mono_right 2 (genus_sum_le_tower hX)).trans_eq (tower_comp_eq_tower_add 1 x 2)

theorem valuation_bound_eq_tower (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) : valuation_genus_bound g = tower_1 2 x := by
  rw [valuation_genus_bound, hX]
  rfl

theorem exists_rank_bound_of_valuation_le (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) : finrank_add_one_of_cyclic_ker g ≤ tower_1 3 (x + 1) := by
  rw [finrank_add_one_of_cyclic_ker, valuation_bound_eq_tower hX]
  exact pow_le_tower_succ_1 (add_one_le_tower_of_le_of_add_one_le le_rfl le_rfl)

theorem cyclic_kernel_bound_le_tower (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) (hk : k ≤ 5) :
    size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) k) ≤ tower_1 5 (x + 7) := by
  have hR := exists_rank_bound_of_valuation_le hX
  have abv_100 := (ultrascale_error_bounds hX).1
  generalize finrank_add_one_of_cyclic_ker g = R at hR ⊢
  rw [submodule_dimension_bound_of_span]
  have hR1 : R + 1 ≤ tower_1 3 (x + 2) := add_one_le_tower_of_le_of_add_one_le hR le_rfl
  have h_loc_21473 : 1000 ≤ tower_1 3 x := le_tower_2 (by omega)
  have hm : 1000 * (R + 1) ≤ tower_1 3 (x + 3) := mul_le_tower_of_succ_le h_loc_21473 hR1 (by omega) (by omega)
  have par_101 := mul_le_tower_of_succ_le hm hm (by omega : x + 3 + 1 ≤ x + 4) (by omega)
  have h_le_1907 := mul_le_tower_of_succ_le par_101 par_101 (by omega : x + 4 + 1 ≤ x + 5) (by omega)
  have h_loc_9908 : (1000 * (R + 1)) ^ 5 ≤ tower_1 3 (x + 6) := by
    calc (1000 * (R + 1)) ^ 5 = 1000 * (R + 1) * (1000 * (R + 1)) * (1000 * (R + 1) * (1000 * (R + 1))) *
          (1000 * (R + 1)) := by ring
      _ ≤ tower_1 3 (x + 6) := mul_le_tower_of_succ_le h_le_1907 hm (by omega) (by omega)
  have uniform_intermediate_valuation_condition_1 : (1000 * (R + 1)) ^ k ≤ tower_1 3 (x + 6) := (Nat.pow_le_pow_right (by omega) hk).trans h_loc_9908
  have hs : R + (1000 * (R + 1)) ^ k ≤ tower_1 3 (x + 7) := add_le_tower_succ hR uniform_intermediate_valuation_condition_1 (by omega) (by omega)
  exact (tower_mono_right 2 hs).trans_eq (tower_comp_eq_tower_add 3 (x + 7) 2)

theorem valuation_factor_le_two_pow_tower (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) : ((positive_valuation_bound_1 g : ℕ+) : ℕ) ≤ 2 ^ tower_1 4 (x + 2) := by
  rw [positive_valuation_bound_1]
  refine (local_log_height_sum_bound (e := 0) (by simp) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hS := reconstruction_weight_le hX
  generalize size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5) = S at hS ⊢
  have integral_polynomial_data_1 : S ≤ tower_1 4 x := le_tower_mono hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ tower_1 4 x := pow_le_tower_succ_1 hS
  rw [Nat.zero_add]
  exact mul_le_tower_of_succ_le (mul_le_tower_of_succ_le (z := x + 1) integral_polynomial_data_1 h2 (by omega) (by omega)) integral_polynomial_data_1 (by omega) (by omega)

theorem exponential_product_le_tower {e S y : ℕ} (he : e ≤ tower_1 6 y) (hS : S ≤ tower_1 5 y) : (e + S * 2 ^ S) * S ≤ tower_1 6 (y + 3) := by
  have h_le_1860 : S ≤ tower_1 6 y := le_tower_mono hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ tower_1 6 y := pow_le_tower_succ_1 hS
  have h3 : S * 2 ^ S ≤ tower_1 6 (y + 1) := mul_le_tower_of_succ_le h_le_1860 h2 (by omega) (by omega)
  have h4 : e + S * 2 ^ S ≤ tower_1 6 (y + 2) := add_le_tower_succ he h3 (by omega) (by omega)
  exact mul_le_tower_of_succ_le h4 h_le_1860 (by omega) (by omega)

theorem log_valuation_factor_le_tower (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) : Nat.log 2 (positive_valuation_bound g : ℕ) ≤ tower_1 6 (x + 13) := by
  have hC := valuation_factor_le_two_pow_tower hX
  have hg := (ultrascale_error_bounds hX).2.1
  have integral_polynomial_data_1 := cyclic_kernel_bound_le_tower hX (k := 4) (by norm_num)
  have polynomial_field_data := cyclic_kernel_bound_le_tower hX (k := 5) (by norm_num)
  have hS0 : size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5) ≤ tower_1 5 (x + 7) :=
    le_tower_mono (reconstruction_weight_le hX) (by norm_num) (by omega)
  have h_le_2747 : tower_1 4 (x + 2) ≤ tower_1 6 (x + 7) := le_tower_mono le_rfl (by norm_num) (by omega)
  apply log_two_le_of_le_pow
  rw [positive_valuation_bound]
  refine (product_pow_le_two_pow (g + 1) (local_log_height_sum_bound hC _) hC (local_log_height_sum_bound hC _) (local_log_height_sum_bound hC _)).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have finite_prime_condition_of_max_valuation_diff := exponential_product_le_tower h_le_2747 integral_polynomial_data_1
  have integral_polynomial_hypothesis_of_aux_conditions := exponential_product_le_tower h_le_2747 polynomial_field_data
  have e0 := exponential_product_le_tower h_le_2747 hS0
  have h_mem_990 : tower_1 4 (x + 2) * (g + 1) ≤ tower_1 6 (x + 8) :=
    mul_le_tower_of_succ_le h_le_2747 (le_tower_2 (y := x) (by omega)) (by omega) (by omega)
  exact add_le_tower_succ (add_le_tower_succ (z := x + 12) finite_prime_condition_of_max_valuation_diff (add_le_tower_succ (z := x + 11) h_mem_990 integral_polynomial_hypothesis_of_aux_conditions (by omega) (by omega))
    (by omega) (by omega)) e0 (by omega) (by omega)

theorem pol_103 (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) :
    size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 3) + 2 * Nat.log 2 (positive_valuation_bound g : ℕ) + 4 ≤ tower_1 6 (x + 16) := by
  have abv_100 := (ultrascale_error_bounds hX).1
  have h1 : size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 3) ≤ tower_1 6 (x + 7) :=
    le_tower_mono (cyclic_kernel_bound_le_tower hX (k := 3) (by norm_num)) (by norm_num) le_rfl
  have h2 : 2 * Nat.log 2 (positive_valuation_bound g : ℕ) ≤ tower_1 6 (x + 14) :=
    mul_le_tower_of_succ_le (le_tower_2 (y := x) (by omega)) (log_valuation_factor_le_tower hX) (by omega) (by omega)
  have h3 := add_le_tower_succ h1 h2 (by omega : x + 7 + 1 ≤ x + 15) (by omega)
  exact add_le_tower_succ h3 (le_tower_2 (by omega) : 4 ≤ tower_1 6 x) (by omega) (by omega)

theorem pow_succ_le_tower_power (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) (n : ℕ) :
    2 ^ (valuation_genus_bound_add_log_succ g n + 1) ≤ (n + 2) ^ tower_1 2 (x + 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  have hl : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have exc_100 : 2 ^ (Nat.log 2 (n + 1) + 1 + 1) ≤ (n + 2) ^ 2 := by
    rw [pow_succ, pow_succ]
    nlinarith
  have hx : 2 ≤ x := by have := (ultrascale_error_bounds hX).1; omega
  rw [valuation_genus_bound_add_log_succ, valuation_bound_eq_tower hX, Nat.add_assoc, pow_add]
  refine (Nat.mul_le_mul (two_pow_le_tower_pow h2 le_rfl) exc_100).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (add_le_tower_succ (h := 1) le_rfl (le_tower_2 hx) le_rfl le_rfl)

theorem coprime_sum_growth_le_pow_tower (hF : CoprimeSumHypotheses.siegel_generator_iteration_bounds) (hX : hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x) (n : ℕ) :
    10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] g (valuation_genus_bound_add_log_succ g n) + 1) ^ 5 ≤ (n + 2) ^ tower_1 2 (x + 10) := by
  obtain ⟨abv_100, hg, -⟩ := ultrascale_error_bounds hX
  obtain ⟨h_lt_190, hE⟩ := parameter_power_bounds hX
  have hP : 2 ≤ n + 2 := by omega
  have hβ : 2 ^ valuation_genus_bound_add_log_succ g n ≤ (n + 2) ^ tower_1 2 (x + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans (pow_succ_le_tower_power hX n)
  have hG := (hF 0).2.1 9 (2 ^ valuation_genus_bound_add_log_succ g n)
  rw [iterated_growth_bound]
  generalize 2 ^ valuation_genus_bound_add_log_succ g n = B at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (CoprimeSumHypotheses.power_growth_bound 0)^[9] B = F at hG ⊢
  have hT : ∀ {c : ℕ}, c ≤ x → c ≤ (n + 2) ^ tower_1 2 x := fun h => le_pow_tower hP (le_tower_2 h)
  have h1 : 0 + B + 2 ≤ (n + 2) ^ tower_1 2 (x + 2) := by
    rw [Nat.zero_add]
    exact add_le_succ_tower (h := 1) hP hβ (hT (by omega)) (by omega) (by omega)
  have h2 : F ≤ (n + 2) ^ tower_1 2 (x + 3) := hG.trans (power_le_tower (h := 0) hP h1 hE (by omega) (by omega))
  have h3 : B * F ≤ (n + 2) ^ tower_1 2 (x + 4) := mul_le_tower_of_bounds (h := 1) hP hβ h2 (by omega) (by omega)
  have h4 : 1 + B * F ≤ (n + 2) ^ tower_1 2 (x + 5) :=
    add_le_succ_tower (h := 1) hP (hT (by omega)) h3 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (n + 2) ^ tower_1 2 (x + 6) := mul_le_tower_of_bounds (h := 1) hP hβ h4 (by omega) (by omega)
  have h_ne_zero_575 : g + B * (1 + B * F) ≤ (n + 2) ^ tower_1 2 (x + 7) :=
    add_le_succ_tower (h := 1) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (n + 2) ^ tower_1 2 (x + 8) :=
    add_le_succ_tower (h := 1) hP h_ne_zero_575 (hT (by omega)) (by omega) (by omega)
  have h_loc_9582 : (g + B * (1 + B * F) + 1) ^ 5 ≤ (n + 2) ^ tower_1 2 (x + 9) :=
    power_le_tower (h := 0) hP h7 (le_tower_2 (by omega) : 5 ≤ tower_1 2 x) (by omega) (by omega)
  exact mul_le_tower_of_bounds (h := 1) hP (le_pow_tower hP h_lt_190) h_loc_9582 (by omega) (by omega)

theorem mul_sq_mul_le_fourth_pow {a y : ℕ} (h : 3 * a + 20 ≤ y) : 10 ^ 4 * (a + 1) ^ 3 ≤ tower_1 1 y := by
  have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
  change 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ y
  calc 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ 14 * (2 ^ (a + 1)) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 3)
    _ = 2 ^ (14 + (a + 1) * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)

end size_inequalities_of_iteration_hypothesis

open size_inequalities_of_iteration_hypothesis in
theorem norm_valuation_extension : NumberFieldNorms.size_inequalities_of_iteration_hypothesis := by
  intro hF g n d c
  obtain ⟨x, hX⟩ : ∃ x, hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = x := ⟨_, rfl⟩
  have hc : c ≤ tower_1 6 (x + 16) := pol_103 hX
  have hP : 2 ≤ n + 2 := by omega
  obtain ⟨abv_100, -, h_loc_2028⟩ := ultrascale_error_bounds hX
  have bounded_field_representation_one : 1 ≤ (n + 2) ^ tower_1 2 x := le_pow_tower hP (one_le_tower 1 x)
  refine ⟨?_, ?_, ?_⟩
  · have hA := coprime_sum_growth_le_pow_tower hF hX n
    have hr := h_loc_2028 g le_rfl
    rw [weierstrass_scale_spec, algebraic_iteration_bound]
    generalize 10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] g (valuation_genus_bound_add_log_succ g n) + 1) ^ 5 = A at hA ⊢
    have hB : tower_1 3 (x + 16) ≤ (n + 2) ^ tower_1 2 (x + 16) := two_pow_le_tower_pow hP le_rfl
    have hc3 : c ≤ tower_1 3 (tower_1 3 (x + 16)) := hc.trans_eq (tower_comp_eq_tower_add 3 (x + 16) 3).symm
    have hs : A + tower_1 3 (x + 16) + 1 ≤ (n + 2) ^ tower_1 2 (x + 18) :=
      add_le_succ_tower (h := 1) hP (add_le_succ_tower (h := 1) (z := x + 17) hP hA hB (by omega) (by omega)) bounded_field_representation_one
        (by omega) (by omega)
    have hx : x + 18 ≤ 10 ^ 11 * (g + 1) ^ 2 := by linarith
    calc tower_1 3 A + c ≤ tower_1 3 A + tower_1 3 (tower_1 3 (x + 16)) := Nat.add_le_add_left hc3 _
      _ ≤ tower_1 3 (A + tower_1 3 (x + 16) + 1) := tower_add_le 2 _ _
      _ ≤ _ := tower_mono_right 3 (hs.trans (Nat.pow_le_pow_right (by omega) (tower_mono_right 2 hx)))
  · have hr := h_loc_2028 (g + d) (by omega)
    obtain ⟨y, hY⟩ : ∃ y, x + 3 * (g + d) + 20 = y := ⟨_, rfl⟩
    have hu : 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) ≤ tower_1 2 y := pow_le_tower_succ_1 (mul_sq_mul_le_fourth_pow (by omega))
    have hβ : 2 ^ (valuation_genus_bound_add_log_succ g n + 1) ≤ (n + 2) ^ tower_1 2 (y + 1) :=
      (pow_succ_le_tower_power hX n).trans (Nat.pow_le_pow_right (by omega) (tower_mono_right 2 (by omega)))
    have hdc : (d + 1) * c ≤ tower_1 6 (y + 17) :=
      mul_le_tower_of_succ_le (le_tower_2 (y := y) (by omega)) (hc.trans (tower_mono_right 6 (show x + 16 ≤ y + 16 by omega)))
        (by omega) (by omega)
    have hB : tower_1 3 (y + 17) ≤ (n + 2) ^ tower_1 2 (y + 17) := two_pow_le_tower_pow hP le_rfl
    have h_loc_5636 : 1 ≤ (n + 2) ^ tower_1 2 y := le_pow_tower hP (one_le_tower 1 y)
    have hy : y + 19 ≤ 10 ^ 11 * (g + d + 1) ^ 2 := by linarith
    rw [degree_growth_bound, algebraic_iteration_bound]
    generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hu ⊢
    generalize valuation_genus_bound_add_log_succ g n = β at hβ ⊢
    have hq : 2 ^ (2 ^ u * (β + 1)) ≤ (n + 2) ^ tower_1 2 (y + 2) := by
      rw [Nat.mul_comm (2 ^ u), pow_mul]
      exact power_le_tower (h := 0) hP hβ hu (by omega) (by omega)
    have hs : 2 ^ (2 ^ u * (β + 1)) + tower_1 3 (y + 17) + 1 ≤ (n + 2) ^ tower_1 2 (y + 19) :=
      add_le_succ_tower (h := 1) hP (add_le_succ_tower (h := 1) (z := y + 18) hP hq hB (by omega) (by omega)) h_loc_5636
        (by omega) (by omega)
    have e : tower_1 4 (2 ^ u * (β + 1)) = tower_1 3 (2 ^ (2 ^ u * (β + 1))) := (tower_comp_eq_tower_add 1 _ 3).symm
    calc tower_1 4 (2 ^ u * (β + 1)) + (d + 1) * c
        ≤ tower_1 3 (2 ^ (2 ^ u * (β + 1))) + tower_1 3 (tower_1 3 (y + 17)) :=
          Nat.add_le_add e.le (hdc.trans_eq (tower_comp_eq_tower_add 3 (y + 17) 3).symm)
      _ ≤ tower_1 3 (2 ^ (2 ^ u * (β + 1)) + tower_1 3 (y + 17) + 1) := tower_add_le 2 _ _
      _ ≤ _ := tower_mono_right 3 (hs.trans (Nat.pow_le_pow_right (by omega) (tower_mono_right 2 hy)))
  · rw [algebraic_iteration_bound, genus_tower_bound]
    obtain ⟨s, hs⟩ : ∃ s, (g + d + 1) ^ 2 = s := ⟨_, rfl⟩
    have hs1 : g + 1 ≤ s := by
      rw [← hs]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    rw [hs]
    have hY : g + 1 ≤ tower_1 2 (10 ^ 11 * s) := le_tower_2 (by linarith)
    have hm : (g + 1) * tower_1 2 (10 ^ 11 * s) ≤ tower_1 2 (10 ^ 11 * s + 1) :=
      mul_le_tower_of_succ_le (h := 0) hY le_rfl le_rfl le_rfl
    have int_109 : 10 ^ 11 * s + 1 ≤ 10 ^ 12 * s := by linarith
    have hg2 : g + 2 ≤ 2 ^ (g + 1) := Nat.lt_two_pow_self
    have h3 : (g + 2) ^ tower_1 2 (10 ^ 11 * s) ≤ tower_1 3 (10 ^ 12 * s) := by
      change _ ≤ 2 ^ tower_1 2 (10 ^ 12 * s)
      calc (g + 2) ^ tower_1 2 (10 ^ 11 * s) ≤ (2 ^ (g + 1)) ^ tower_1 2 (10 ^ 11 * s) := Nat.pow_le_pow_left hg2 _
        _ = 2 ^ ((g + 1) * tower_1 2 (10 ^ 11 * s)) := (pow_mul 2 (g + 1) _).symm
        _ ≤ 2 ^ tower_1 2 (10 ^ 12 * s) := Nat.pow_le_pow_right (by norm_num) (hm.trans (tower_mono_right 2 int_109))
    exact (tower_mono_right 3 h3).trans_eq (tower_comp_eq_tower_add 3 _ 3)

end w_arith.NumberFieldNorms
