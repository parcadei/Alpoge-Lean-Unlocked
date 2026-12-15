module
public import P.VanishingOfOppositeLinearForms_M23309

@[expose] public section

noncomputable section
namespace w_arith.translated_modular_norm

theorem weighted_degree_budget {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hlo_119 : s ≤ s * w := le_mul_of_one_le_right hs hw
  have h_loc_19327 : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) h_loc_19327)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have abv_100 : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have h_loc_24193 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) h_loc_24193
  have h_loc_9582 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith

theorem weighted_parameter_bound {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have h_le_1971 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have h_le_7366 : 0 ≤ d * κ := by positivity
  have polynomial_matrix_identity : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have abv_100 := mul_le_mul_of_nonneg_left h5 h_le_7366
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have h_loc_9582 := mul_le_mul_of_nonneg_left h7 h0
  have h_loc_102 := mul_le_mul_of_nonneg_left polynomial_matrix_identity h0
  have hlo_156 := mul_nonneg h0 hS0
  nlinarith

theorem configuration_permutation_subgroup_mono {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, configuration_permutation_subgroup d κ (i + 1) ≤ configuration_permutation_subgroup d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : configuration_permutation_subgroup d κ (j + 1 + 1) = 8 * d * configuration_permutation_subgroup d κ (j + 1) := by unfold configuration_permutation_subgroup; ring
    have := Nat.le_mul_of_pos_left (configuration_permutation_subgroup d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem configuration_subgroup_mono {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : configuration_permutation_subgroup d κ i ≤ configuration_permutation_subgroup d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem configuration_subgroup_lower_bound {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ configuration_permutation_subgroup d κ (j + 1) := by
  have := configuration_subgroup_mono hd κ (show 1 ≤ j + 1 by omega)
  rwa [configuration_permutation_subgroup, pow_one] at this

theorem bilinear_weight_le {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ pow_mul_unit_identity d r s l m κ ∧ 50 * d ≤ pow_mul_unit_identity d r s l m κ ∧ ∀ j < d + 1, bilinear_mem_span_of_mem_span d s l m κ j ≤ pow_mul_unit_identity d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1) := by unfold cross_ratios_in_subfield; positivity
  have h2 : 100 * d * r ^ 4 ≤ pow_mul_unit_identity d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1) ≤ pow_mul_unit_identity d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (configuration_subgroup_mono hd κ hj.le)

theorem recursive_weight_div_const (d r s l m κ : ℕ) (ω : IntegralLieBracketBasis r → ℝ) {J : ℝ} (blo_104 : 0 < J) (j : ℕ) :
    recursive_weight_bound d r s l m κ (fun x => ω x / J) j = recursive_weight_bound d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [recursive_weight_bound]; ring
  | succ j => simp only [recursive_weight_bound, max_div_div_right blo_104.le]; ring

theorem recursive_weight_nonneg {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : IntegralLieBracketBasis r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ recursive_weight_bound d r s l m κ ω j := by
  have h1 := h IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
  have h2 := h IntegralLieBracketBasis.exi_122
  have h3 := h IntegralLieBracketBasis.exists_bounded_projective_scaling
  have h4 := h IntegralLieBracketBasis.loc_100
  have h5 := h IntegralLieBracketBasis.c
  have abv_100 := h IntegralLieBracketBasis.m
  have h7 : 0 ≤ max (ω IntegralLieBracketBasis.a) (max (ω IntegralLieBracketBasis.b) (ω IntegralLieBracketBasis.c)) := (h IntegralLieBracketBasis.a).trans (le_max_left _ _)
  have h_loc_9582 : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [recursive_weight_bound]; positivity
  | succ j => simp only [recursive_weight_bound]; positivity

theorem eight_mul_le_height_degree_bound (d t : ℕ) : 8 * d ≤ height_degree_bound_3 d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold height_degree_bound_3
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem twice_add_one_le_place_weight (s d t : ℕ) : 2 * s + 1 ≤ height_one_prime_weight s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold height_one_prime_weight
  rw [mul_assoc]
  omega

end w_arith.translated_modular_norm
