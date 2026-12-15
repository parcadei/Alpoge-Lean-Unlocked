module

public import P.EvalAppendRenameRight_M62159
import P.PowLePrimeWindowCard_M23878

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.Pri_100
open Ari_102 Ari_102.PrimeLocalAnalysis

class Ari_100 where
  m : ℕ
  al : ℕ
  be : ℕ
  t : ℝ
  add_four_le : m + 4 ≤ al
  exponent_lower_bound : 530 ≤ be
def Ari_100.T [K : Ari_100] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def hom_200 [K : Ari_100] (_s : Sc) : ℝ := K.t
def weight_pairing_of_twisted_conjugacy [Ari_100] (s : Sc) : ℝ := (w_arith.Pri_100.hom_200 s)⁻¹ ^ 2
def eval_append_rename_right [Ari_100] (s : Sc) (a : ℕ) : ℝ := (w_arith.Pri_100.hom_200 s)⁻¹ ^ a
def lie_representation_of_adjoint_generation [Ari_100] (s : Sc) (r : ℕ) : ℝ≥0 := ((w_arith.Pri_100.hom_200 s) ^ r).toNNReal
def transfer_of_algebraic_independent_images [Ari_100] (s : Sc) (κ : ℕ) : ℕ := ⌈(w_arith.Pri_100.hom_200 s) ^ κ⌉₊
def Ari_100.AffineRelationSystem [K : Ari_100] (s : Sc) : Prop := Ari_100.T ≤ (w_arith.Pri_100.hom_200 s) ∧ (w_arith.Pri_100.hom_200 s) ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J ∧ Real.log s.J ≤ (w_arith.Pri_100.hom_200 s)
def valuation_bound_of_canonical_data [Ari_100] : Filter Sc := 𝓟 {s | Ari_100.AffineRelationSystem s}
class has_normalized_inverse_data [K : Ari_100] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : Ari_100]

theorem eventually_iff_affine_relations {p : Sc → Prop} : (∀ᶠ s in valuation_bound_of_canonical_data, p s) ↔ ∀ s : Sc, Ari_100.AffineRelationSystem s → p s := eventually_principal
theorem one_le_cast_add_one : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem tre_100 {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ Ari_100.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ one_le_cast_add_one (by norm_num)) (by norm_num))
theorem le_threshold_of_le_million {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ Ari_100.T := tre_100 (by linarith [one_le_cast_add_one (K := K)])

theorem arithmetic_function_family_of_intertwining {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.add_four_le K.exponent_lower_bound

section Sites
variable (x : ℝ) [hx : has_normalized_inverse_data x]
theorem le_family_threshold : x ≤ Ari_100.T := tre_100 (by linarith [hx.le, one_le_cast_add_one (K := K)])
theorem twice_le_arithmetic_threshold : 2 * x ≤ Ari_100.T := tre_100 (by linarith [hx.le, one_le_cast_add_one (K := K)])
theorem four_mul_le_threshold_1 : 4 * x ≤ Ari_100.T := tre_100 (by linarith [hx.le, one_le_cast_add_one (K := K)])
theorem eight_mul_le_scale : 8 * x ≤ Ari_100.T := tre_100 (by linarith [hx.le, one_le_cast_add_one (K := K)])
theorem six_add_six_mul_le_threshold : 6 + 6 * x ≤ Ari_100.T := tre_100 (by linarith [hx.le, one_le_cast_add_one (K := K)])
theorem three_mul_add_one_le_threshold : 3 * x + 1 ≤ Ari_100.T := tre_100 (by linarith [hx.le, one_le_cast_add_one (K := K)])
theorem twice_add_two_le_threshold : 2 * x + 2 ≤ Ari_100.T := tre_100 (by linarith [hx.le, one_le_cast_add_one (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : has_normalized_inverse_data (n : ℝ)]
theorem succ_le_family_parameter : (n : ℝ) + 1 ≤ Ari_100.T := tre_100 (by linarith [hn.le, one_le_cast_add_one (K := K)])
theorem linear_bound_le_family_parameter : 1600 * ((n : ℝ) + 1) ≤ Ari_100.T := tre_100 (by linarith [hn.le, one_le_cast_add_one (K := K)])
theorem scaled_sqrt_sq_le_threshold : (928 * √(n : ℝ)) ^ 2 ≤ Ari_100.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact tre_100 (by linarith [hn.le, one_le_cast_add_one (K := K)])
theorem two_mul_sqrt_le_threshold : 2 * √((n : ℝ) + 1) ≤ Ari_100.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact tre_100 (by linarith [hn.le, one_le_cast_add_one (K := K)])
theorem sqrt_bound_le_family_parameter : 768 * √(n : ℝ) ≤ Ari_100.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact tre_100 (by linarith [hn.le, one_le_cast_add_one (K := K)])
theorem four_mul_le_threshold (x : ℝ) [hx : has_normalized_inverse_data x] : 4 * n * x ≤ Ari_100.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold Ari_100.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : has_normalized_inverse_data (C₀ : ℝ)]
theorem mul_le_family_bound {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ Ari_100.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ Ari_100.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem arithmetic_family_scale_lower_bound {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ Ari_100.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact mul_le_family_bound n C₀ (by linarith) (by positivity) (by linarith)
theorem linear_estimate_le_threshold {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ Ari_100.T := by
  refine le_trans ?_ (arithmetic_family_scale_lower_bound n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
theorem linear_bound_le_threshold : (n : ℝ) * (C₀ + 1) ≤ Ari_100.T :=
  mul_le_family_bound n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem linear_bound_le_threshold_1 : ((n : ℝ) + 4) * C₀ + 21 ≤ Ari_100.T :=
  (one_mul _).symm.trans_le (mul_le_family_bound n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem product_bound_le_threshold : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ Ari_100.T :=
  mul_le_family_bound n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem dimension_cost_le_threshold : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ Ari_100.T :=
  mul_le_family_bound n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem Ari_100.AffineRelationSystem.pow_le_lambda {s : Sc} (h : Ari_100.AffineRelationSystem s) {a : ℕ} (ha : a ≤ K.al) : (w_arith.Pri_100.hom_200 s) ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((le_threshold_of_le_million (by norm_num)).trans h.1) ha).trans h.2.1
theorem Ari_100.AffineRelationSystem.lambda_pow_le_scale {s : Sc} (h : Ari_100.AffineRelationSystem s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.pow_le_lambda (Nat.zero_le _)) ha).trans h.2.2.1
theorem eventually_affine_relation_system : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, Ari_100.AffineRelationSystem s := eventually_iff_affine_relations.2 fun _ h => h
theorem log_index_upper_bound : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, Real.log s.J ≤ (w_arith.Pri_100.hom_200 s) := eventually_affine_relation_system.mono fun _ h => h.2.2.2
theorem eval_threshold_atom (c : ℝ) (hc : c ≤ Ari_100.T) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ (w_arith.Pri_100.hom_200 s) := eventually_affine_relation_system.mono fun _ h => hc.trans h.1
theorem aeval_bind_of_aeval_eq (c : ℝ) (a : ℕ) (hT : c ≤ Ari_100.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * (w_arith.Pri_100.hom_200 s) ^ a ≤ s.lam := by
  filter_upwards [eval_threshold_atom c hT, eval_threshold_atom 0 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)), eventually_affine_relation_system] with s hc h0 h
  calc c * (w_arith.Pri_100.hom_200 s) ^ a ≤ (w_arith.Pri_100.hom_200 s) * (w_arith.Pri_100.hom_200 s) ^ a := by gcongr
    _ = (w_arith.Pri_100.hom_200 s) ^ (a + 1) := by ring
    _ ≤ s.lam := h.pow_le_lambda ha
theorem eventually_le_scale_parameter (c : ℝ) (hT : c ≤ Ari_100.T) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ s.lam := by simpa using aeval_bind_of_aeval_eq c 0 hT (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
theorem eventually_mul_pow_le_scale (c : ℝ) (a : ℕ) (hT : c ≤ Ari_100.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_le_scale_parameter c hT, eventually_le_scale_parameter 0 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)), eventually_affine_relation_system] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.lambda_pow_le_scale ha
theorem eventually_le_scale (c : ℝ) (hT : c ≤ Ari_100.T) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ s.J := by simpa using eventually_mul_pow_le_scale c 0 hT (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
theorem eventually_scale_bounds : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 2 ≤ (w_arith.Pri_100.hom_200 s) ∧ (w_arith.Pri_100.hom_200 s) ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [eval_threshold_atom 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)), eventually_affine_relation_system] with s h2 h
  exact ⟨h2, by simpa using h.pow_le_lambda (a := 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)), by simpa using h.lambda_pow_le_scale (a := 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))⟩
theorem eventually_pow_le_scale_index (n : ℕ) [hn : has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [eventually_scale_bounds, eventually_affine_relation_system] with s ⟨h2, _, blo_104⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.pow_le_lambda (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))).trans blo_104)
omit K in
private theorem mul_pow_inv_pow_le {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem eventually_weighted_shift_le (c : ℝ) (b a : ℕ) (hT : c ≤ Ari_100.T) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * (w_arith.Pri_100.hom_200 s) ^ b * (w_arith.Pri_100.eval_append_rename_right s) (a + b + 1) ≤ (w_arith.Pri_100.eval_append_rename_right s) a := by
  filter_upwards [eval_threshold_atom c hT, eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hc h1
  exact mul_pow_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_scaled_shift_le (c : ℝ) (b a : ℕ) (hT : c ≤ Ari_100.T) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.lam ^ b * s.inu_100 (a + b + 1) ≤ s.inu_100 a := by
  filter_upwards [eventually_le_scale_parameter c hT, eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hc h1
  exact mul_pow_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_scale_multiple_le (c : ℝ) (a : ℕ) (hT : c ≤ Ari_100.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.inu_100 1 ≤ (w_arith.Pri_100.eval_append_rename_right s) a := by
  filter_upwards [aeval_bind_of_aeval_eq c a hT ha, eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)), eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hc ht hl
  have global_bound_of_local_estimates : 0 < (w_arith.Pri_100.hom_200 s) ^ a := by positivity
  rw [Sc.inu_100, w_arith.Pri_100.eval_append_rename_right, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) global_bound_of_local_estimates, one_mul]
  exact hc
theorem eventually_one_le_scaled_weight (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 1 ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam := by
  filter_upwards [aeval_bind_of_aeval_eq 1 a (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) ha, eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hc ht
  rw [w_arith.Pri_100.eval_append_rename_right, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem eventually_pos_and_antitone : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, (∀ a, 0 < (w_arith.Pri_100.eval_append_rename_right s) a) ∧ Antitone (w_arith.Pri_100.eval_append_rename_right s) ∧ (∀ a, 0 < s.inu_100 a) ∧ Antitone s.inu_100 := by
  filter_upwards [eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)), eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold w_arith.Pri_100.eval_append_rename_right; positivity, fun a b hab => ?_, fun a => by unfold Sc.inu_100; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem eventually_pairing_and_power_bounds (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 20 ≤ s.FinitePlacePairing n C₀ ∧
    s.FinitePlacePairing n C₀ ≤ ((n + 4) * C₀ + 21) * (w_arith.Pri_100.hom_200 s) ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [eventually_le_scale 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)), eventually_pow_le_scale_index n, log_index_upper_bound, eventually_le_scale 3 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s h2 hn h_le_8402 h3
  set N := (n + 4) * C₀ + 20 with hN
  have blo_104 : 0 < s.J := by linarith
  have h_le_3282 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hei_109 : s.J ^ N ≤ s.exists_valuation_adapted_coordinates n C₀ := Nat.le_ceil _
  have height_linear_forms_le : (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hei_109⟩
  · have one : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le blo_104).2 (by linarith [Real.exp_one_lt_d9])
    have h_loc_4837 : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log s.J := h_loc_4837.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.FinitePlacePairing n C₀ := Real.log_le_log (by positivity) hei_109
  · calc s.FinitePlacePairing n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) height_linear_forms_le
      _ = ((n + 4) * C₀ + 21) * Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * C₀ + 21) * (w_arith.Pri_100.hom_200 s) := mul_le_mul_of_nonneg_left h_le_8402 (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem eventually_ninth_pow_le_bound {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.J ^ 9 ≤ prime_measure_cutoff C₀ s.J := by
  filter_upwards [eventually_le_scale (361 ^ 2) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s blo_104
  have h1 : 1 ≤ s.J := le_trans (by norm_num) blo_104
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : RationalUltrascale.prime_window m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast tangent_size_one_of_height_axioms)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast rat_norm_inv_two_le_one
    linarith
  have h_le_902 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (RationalUltrascale.pow_le_prime_window_card blo_104 h_le_902).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_prime_weight_pos {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 0 < prime_measure_cutoff C₀ s.J := by
  filter_upwards [eventually_ninth_pow_le_bound h, eventually_le_scale 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end w_arith.Pri_100
