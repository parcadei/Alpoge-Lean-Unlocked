import P.IntegerWeightMulLe_M93981
import P.FgAdjoinAndIsTranscendenceBasis_M92309
import P.VanishingOfOppositeLinearForms_M23309

open scoped BigOperators

noncomputable section

namespace ExplicitBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

private theorem scaled_degree_sum_bound {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hw : 1 ≤ w) (hy : 0 ≤ y) (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y)
    (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) +
      22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hL : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have hwy : y ≤ w * y := le_mul_of_one_le_left hy hw
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) +
      22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity :
        0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w)),
      mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 3 * s + 1),
      mul_le_mul_of_nonneg_left hwy hs, mul_nonneg hs hy, le_mul_of_one_le_right hs hw]
  have h_loc_24193 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hL),
    le_mul_of_one_le_left (by positivity : 0 ≤ 22 * w * y) h_loc_24193,
    mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)]

private theorem height_offset_estimate {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ)
    (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G) (hS0 : 0 ≤ S) (ho : 0 ≤ o)
    (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o) (hN : d * (h - o) ≤ N) :
    d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have h_le_1971 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have polynomial_matrix_identity : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)]
  have hN' : d * h - h / 8 ≤ N := by nlinarith
  have hμ' : μ ≤ 9 / 8 * h := by nlinarith
  have h_le_7366 : 8 * (d * κ) ≤ G := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G),
    mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ G),
    mul_le_mul_of_nonneg_left hμ' (by positivity : 0 ≤ d * κ),
    mul_le_mul_of_nonneg_left h_le_7366 h0, mul_le_mul_of_nonneg_left polynomial_matrix_identity h0, mul_nonneg h0 hS0]

theorem normalized_weight_eq_div (d r s l m κ : ℕ) (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) {J : ℝ} (blo_104 : 0 < J)
    (j : ℕ) : w_arith.translated_modular_norm.recursive_weight_bound d r s l m κ (fun x => τ x / J) j = w_arith.translated_modular_norm.recursive_weight_bound d r s l m κ τ j / J := by
  cases j with
  | zero => simp only [w_arith.translated_modular_norm.recursive_weight_bound]; ring
  | succ j => simp only [w_arith.translated_modular_norm.recursive_weight_bound, max_div_div_right blo_104.le]; ring

theorem recursive_weight_bound_nonneg {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) : 0 ≤ w_arith.translated_modular_norm.recursive_weight_bound d r s l m κ τ j := by
  have := hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
  have := hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122
  have := hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling
  have := hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100
  have := hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.c
  have := hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.m
  have : 0 ≤ max (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.a) (max (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.b) (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.c)) :=
    (hτ _).trans (le_max_left _ _)
  have : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j <;> simp only [w_arith.translated_modular_norm.recursive_weight_bound] <;> positivity

theorem eight_mul_degree_le_height_bound (d t : ℕ) : 8 * d ≤ w_arith.translated_modular_norm.height_degree_bound_3 d t := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  rw [w_arith.translated_modular_norm.height_degree_bound_3, pow_add]
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem finite_place_weight_lower_bound (s d t : ℕ) :
    2 * s + 1 ≤ w_arith.translated_modular_norm.height_one_prime_weight s d t := by
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) (by positivity : 0 < (t + 2) * 2 ^ (d + 2))
  rw [w_arith.translated_modular_norm.height_one_prime_weight, mul_assoc]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem translated_height_degree_estimate {s m κ d t : ℕ} {h o : ℝ}
    {z : w_arith.translated_modular_norm.IntegralLieBracketBasis (w_arith.translated_modular_norm.height_degree_bound_3 d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : w_arith.translated_modular_norm.BoundedIntegralSolution d (w_arith.translated_modular_norm.height_degree_bound_3 d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o)
    (hr : w_arith.translated_modular_norm.height_degree_bound_3 d t * o ≤ h) (j : ℕ) :
    w_arith.translated_modular_norm.recursive_weight_bound d (w_arith.translated_modular_norm.height_degree_bound_3 d t) s (w_arith.translated_modular_norm.height_one_prime_weight s d t) m κ (fun x => w_arith.translated_modular_norm.lie_hom_of_commutator (z x)) j +
        h ≤
      w_arith.translated_modular_norm.bilinear_mem_span_of_mem_span d s (w_arith.translated_modular_norm.height_one_prime_weight s d t) m κ j *
        w_arith.derivation_finset_prod (Algebra.norm ℤ (z (w_arith.translated_modular_norm.height_data_reindex (w_arith.translated_modular_norm.height_degree_bound_3 d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le
      (by linarith [t.cast_nonneg (α := ℝ)]) (one_le_pow₀ one_le_two)
    have eval_append_rename_right : (w_arith.translated_modular_norm.height_degree_bound_3 d t : ℝ) = 22 * w := by rw [hw, w_arith.translated_modular_norm.height_degree_bound_3]; push_cast; ring
    have el : (w_arith.translated_modular_norm.height_one_prime_weight s d t : ℝ) = 40 * (s + 1) * w := by
      rw [hw, w_arith.translated_modular_norm.height_one_prime_weight]; push_cast; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have h_le_4711 : o ≤ y := by rwa [hy, le_div_iff₀ (by positivity), mul_comm, ← eval_append_rename_right]
    have hy0 : 0 ≤ y := ho.trans h_le_4711
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have common_divisor_coordinates : h = 22 * w * y := by rw [hy]; field_simp
    have h1 := fd.exi_138 w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients (by simp)
    have h2 := fd.exi_138 w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [eval_append_rename_right, ← hy] at h3 h4
    have eval_zero_combination_eq_sq : h * (1 / (t + 2) / 2 ^ (d + 2) - 6 / (22 * w)) = 16 * y := by
      rw [hy, hw]; field_simp; ring
    rw [eval_append_rename_right, eval_zero_combination_eq_sq] at h5
    have hT : (1 : ℝ) ≤ w_arith.translated_modular_norm.cross_ratios_in_subfield m :=
      Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold w_arith.translated_modular_norm.cross_ratios_in_subfield; positivity))
    have := scaled_degree_sum_bound (S := w_arith.translated_modular_norm.lie_hom_of_commutator (z .exists_polynomial_circuit_coefficients) + w_arith.translated_modular_norm.lie_hom_of_commutator (z .exi_122))
      (a := w_arith.translated_modular_norm.lie_hom_of_commutator (z .exists_bounded_projective_scaling) + w_arith.translated_modular_norm.lie_hom_of_commutator (z .loc_100))
      (N := w_arith.derivation_finset_prod (Algebra.norm ℤ (z .exists_bounded_degree_map))) hd' hT (Nat.cast_nonneg s) hw1 hy0
      (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans h5)
    have aeval_tower_eq_eval_map : ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (w_arith.translated_modular_norm.height_one_prime_weight s d t - (2 * s + 1)) : ℕ) : ℝ) =
        w_arith.translated_modular_norm.cross_ratios_in_subfield m * (40 * (s + 1) * w - (2 * s + 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (finite_place_weight_lower_bound s d t), el]
      push_cast
      ring
    dsimp only [w_arith.translated_modular_norm.recursive_weight_bound, w_arith.translated_modular_norm.bilinear_mem_span_of_mem_span, w_arith.translated_modular_norm.height_data_reindex]
    rw [aeval_tower_eq_eval_map, eval_append_rename_right, el]
    linarith
  | succ j =>
    have h1 := fd.exi_138 w_arith.translated_modular_norm.IntegralLieBracketBasis.a (by simp)
    have h2 := fd.exi_138 w_arith.translated_modular_norm.IntegralLieBracketBasis.b (by simp)
    have h3 := fd.exi_138 w_arith.translated_modular_norm.IntegralLieBracketBasis.c (by simp)
    have h4 : (8 * d : ℝ) ≤ w_arith.translated_modular_norm.height_degree_bound_3 d t := by exact_mod_cast eight_mul_degree_le_height_bound d t
    dsimp only [w_arith.translated_modular_norm.recursive_weight_bound, w_arith.translated_modular_norm.bilinear_mem_span_of_mem_span, w_arith.translated_modular_norm.height_data_reindex]
    rw [Finset.sum_range_succ]
    exact height_offset_estimate hd' κ.cast_nonneg (by exact_mod_cast scaled_parameter_le_configuration_bound_succ hd κ j)
      (by exact_mod_cast scaled_sum_le_configuration_bound_succ hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3
      fd.small fd.not_countable_image_ball

end ExplicitBounds_1
