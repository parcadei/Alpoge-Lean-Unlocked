import Mathlib
import P.NumberFieldCoordinateConditions_M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteFamily_2

open Polynomial Metric

noncomputable section

theorem norm_multiset_prod_sub (s : Multiset ℂ) (z : ℂ) :
    ‖(s.map (fun x => z - x)).prod‖ = (s.map (fun a => ‖z - a‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem norm_eval_eq_leading_norm_mul_root_product (P : ℂ[X]) (z : ℂ) :
    ‖P.eval z‖ = ‖P.leadingCoeff‖ * (P.roots.map (fun a => ‖z - a‖)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree]
  simp [eval_multiset_prod, Multiset.map_map, norm_multiset_prod_sub]

theorem norm_eval_le_of_root_dist (P : ℂ[X]) (z u0 : ℂ) (c : ℝ) (h : ∀ a ∈ P.roots, ‖z - a‖ ≤ c * ‖u0 - a‖) :
    ‖P.eval z‖ ≤ c ^ P.natDegree * ‖P.eval u0‖ := by
  rw [norm_eval_eq_leading_norm_mul_root_product, norm_eval_eq_leading_norm_mul_root_product]
  have h1 : (P.roots.map (fun a => ‖z - a‖)).prod ≤ (P.roots.map (fun a => c * ‖u0 - a‖)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) h
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    IsAlgClosed.card_roots_eq_natDegree] at h1
  calc ‖P.leadingCoeff‖ * (P.roots.map (fun a => ‖z - a‖)).prod
      ≤ ‖P.leadingCoeff‖ * (c ^ P.natDegree * (P.roots.map (fun a => ‖u0 - a‖)).prod) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

theorem norm_coeff_le_of_root_separation (P : ℂ[X]) (u0 : ℂ) (h : ∀ a ∈ P.roots, 1 ≤ ‖u0 - a‖) (n : ℕ) :
    ‖P.coeff n‖ ≤ 2 ^ P.natDegree * (1 + ‖u0‖) ^ P.natDegree * ‖P.eval u0‖ := by
  have hM : P.mahlerMeasure ≤ (1 + ‖u0‖) ^ P.natDegree * ‖P.eval u0‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, norm_eval_eq_leading_norm_mul_root_product]
    have h1 : (P.roots.map (fun a => max 1 ‖a‖)).prod ≤
        (P.roots.map (fun a => (1 + ‖u0‖) * ‖u0 - a‖)).prod := by
      refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) (fun a ha => ?_)
      have hd := h a ha
      have hn : ‖a‖ ≤ ‖u0‖ + ‖u0 - a‖ := by
        have := norm_sub_le u0 (u0 - a)
        simpa using this
      have hu : 0 ≤ ‖u0‖ := norm_nonneg _
      refine max_le (by nlinarith) (by nlinarith)
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      IsAlgClosed.card_roots_eq_natDegree] at h1
    calc ‖P.leadingCoeff‖ * (P.roots.map (fun a => max 1 ‖a‖)).prod
        ≤ ‖P.leadingCoeff‖ * ((1 + ‖u0‖) ^ P.natDegree * (P.roots.map (fun a => ‖u0 - a‖)).prod) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  have hc : ((P.natDegree.choose n : ℕ) : ℝ) ≤ 2 ^ P.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  calc ‖P.coeff n‖ ≤ (P.natDegree.choose n : ℝ) * P.mahlerMeasure :=
        norm_coeff_le_choose_mul_mahlerMeasure n P
    _ ≤ 2 ^ P.natDegree * ((1 + ‖u0‖) ^ P.natDegree * ‖P.eval u0‖) :=
        mul_le_mul hc hM (mahlerMeasure_nonneg _) (by positivity)
    _ = _ := by ring

def complex_polynomial_of_coefficients {δ : ℕ} (e : Fin (δ + 1) → ℂ) : ℂ[X] := ∑ i : Fin (δ + 1), C (e i) * X ^ (i : ℕ)

theorem eval_eq_sum_coeff_mul_pow {δ : ℕ} (e : Fin (δ + 1) → ℂ) (z : ℂ) :
    (complex_polynomial_of_coefficients e).eval z = ∑ i : Fin (δ + 1), e i * z ^ (i : ℕ) := by
  simp [complex_polynomial_of_coefficients, eval_finsetSum]

theorem nat_degree_coeff_polynomial_le {δ : ℕ} (e : Fin (δ + 1) → ℂ) : (complex_polynomial_of_coefficients e).natDegree ≤ δ :=
  natDegree_sum_le_of_forall_le _ _
    (fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2))

theorem coeff_of_fin_family {δ : ℕ} (e : Fin (δ + 1) → ℂ) (i : Fin (δ + 1)) : (complex_polynomial_of_coefficients e).coeff i = e i := by
  simp only [complex_polynomial_of_coefficients, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h).symm
    simp [this]
  · simp

theorem one_add_inv_pow_le_two (δ : ℕ) : (1 + 1 / (2 * (δ : ℝ) + 2)) ^ δ ≤ 2 := by
  have hx : (0 : ℝ) ≤ 1 / (2 * (δ : ℝ) + 2) := by positivity
  have h1 : (1 + 1 / (2 * (δ : ℝ) + 2)) ^ δ ≤ Real.exp (1 / (2 * (δ : ℝ) + 2)) ^ δ :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (1 / (2 * (δ : ℝ) + 2))]) δ
  rw [← Real.exp_nat_mul] at h1
  have h2 : (δ : ℝ) * (1 / (2 * (δ : ℝ) + 2)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h3 : Real.exp (1 / 2) ≤ 2 := by
    have he : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  exact h1.trans ((Real.exp_le_exp.2 h2).trans h3)

theorem norm_eval_le_of_root_separation {δ : ℕ} (P : ℂ[X]) (hP : P.natDegree ≤ δ) (u0 z : ℂ) (h : ℝ)
    (hr : ∀ a ∈ P.roots, h ≤ ‖u0 - a‖) (hz : z ∈ ball u0 (1 / (2 * (δ : ℝ) + 2) * h)) :
    ‖P.eval z‖ ≤ 2 * ‖P.eval u0‖ := by
  have hσ : (0 : ℝ) ≤ 1 / (2 * (δ : ℝ) + 2) := by positivity
  have h1 := norm_eval_le_of_root_dist P z u0 (1 + 1 / (2 * (δ : ℝ) + 2)) (fun a ha => by
    have := hr a ha
    have h2 := norm_sub_le_norm_sub_add_norm_sub z u0 a
    rw [mem_ball, dist_eq_norm] at hz
    nlinarith)
  have h3 : (1 + 1 / (2 * (δ : ℝ) + 2)) ^ P.natDegree ≤ 2 :=
    (pow_le_pow_right₀ (by linarith) hP).trans (one_add_inv_pow_le_two δ)
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))

theorem pairing_bound_of_geometric_decay {K δ : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (b : Fin (K + 1) → ℝ) (k : Fin (K + 1))
    (L differential_continuity_condition_35 : ℝ) (q u x : ℂ) (hb : ∀ l, ∑ i, ‖e l i‖ ≤ b l) (hL : 1 ≤ L) (h_le_3236 : 0 ≤ differential_continuity_condition_35)
    (tan_101 : q ≠ 0) (tangent_size_one_of_height_axioms : ‖q‖ ≤ 1) (h_loc_433 : L * ‖q‖ ≤ 1)
    (hlo_168 : ∀ l, l ≠ k → L * b l * ‖q‖ ^ (l : ℕ) ≤ b k * ‖q‖ ^ (k : ℕ))
    (hx : ‖x - ∑ l : Fin (K + 1), q ^ (l : ℕ) * ∑ i, e l i * u ^ (i : ℕ)‖ ≤
      differential_continuity_condition_35 * ‖e‖ * ‖q‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) :
    ‖(q ^ (k : ℕ))⁻¹ * x - ∑ i, e k i * u ^ (i : ℕ)‖ ≤ (1 + ‖u‖) ^ δ * b k * (differential_continuity_condition_35 + K) / L := by
  set T := (1 + ‖u‖) ^ δ with hT
  have adj_101 : 0 ≤ T := by positivity
  have analytic_polynomial_condition_of_special_linear : ∀ l, 0 ≤ b l := fun l => le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hb l)
  have module_condition_of_extension : 0 < ‖q‖ := norm_pos_iff.2 tan_101
  have h_lt_325 : 0 < L := by linarith
  have hP : ∀ l, ‖∑ i, e l i * u ^ (i : ℕ)‖ ≤ b l * T := by
    intro l
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_of_eq (Finset.sum_mul _ _ _).symm) |>.trans
      (mul_le_mul_of_nonneg_right (hb l) adj_101)
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
      _ ≤ T := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (Nat.lt_succ_iff.1 i.2)
  have hdom : ∀ l, l ≠ k → b l * ‖q‖ ^ (l : ℕ) ≤ b k * ‖q‖ ^ (k : ℕ) / L := by
    intro l hl
    rw [le_div_iff₀ h_lt_325]
    linarith [hlo_168 l hl]
  have h_loc_17313 : ∀ l, b l * ‖q‖ ^ (l : ℕ) ≤ b k * ‖q‖ ^ (k : ℕ) := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have := hlo_168 l hl
      have : 0 ≤ b l * ‖q‖ ^ (l : ℕ) := mul_nonneg (analytic_polynomial_condition_of_special_linear l) (by positivity)
      nlinarith
  have he : ‖e‖ * ‖q‖ ^ (K + 1) ≤ b k * (‖q‖ ^ (k : ℕ) * ‖q‖) := by
    rw [← le_div_iff₀ (by positivity)]
    have hB : 0 ≤ b k * (‖q‖ ^ (k : ℕ) * ‖q‖) / ‖q‖ ^ (K + 1) := by
      have := analytic_polynomial_condition_of_special_linear k
      positivity
    refine (pi_norm_le_iff_of_nonneg hB).2 fun l => ?_
    refine (pi_norm_le_iff_of_nonneg hB).2 fun i => ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 : ‖e l i‖ ≤ b l := le_trans (Finset.single_le_sum (f := fun i => ‖e l i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (hb l)
    have h2 : ‖q‖ ^ (K + 1) ≤ ‖q‖ ^ (l : ℕ) * ‖q‖ := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one (norm_nonneg _) tangent_size_one_of_height_axioms (by omega)
    calc ‖e l i‖ * ‖q‖ ^ (K + 1) ≤ b l * (‖q‖ ^ (l : ℕ) * ‖q‖) :=
          mul_le_mul h1 h2 (by positivity) (analytic_polynomial_condition_of_special_linear l)
      _ = (b l * ‖q‖ ^ (l : ℕ)) * ‖q‖ := by ring
      _ ≤ (b k * ‖q‖ ^ (k : ℕ)) * ‖q‖ := mul_le_mul_of_nonneg_right (h_loc_17313 l) (norm_nonneg _)
      _ = _ := by ring
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun l : Fin (K + 1) => q ^ (l : ℕ) * ∑ i, e l i * u ^ (i : ℕ)) (Finset.mem_univ k)
  have h_mem_588 : ‖∑ l ∈ Finset.univ.erase k, q ^ (l : ℕ) * ∑ i, e l i * u ^ (i : ℕ)‖ ≤
      K * (b k * ‖q‖ ^ (k : ℕ) / L * T) := by
    refine (norm_sum_le _ _).trans ?_
    have hc : ((Finset.univ.erase k).card : ℝ) = K := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k)]
      simp
    rw [← hc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun l hl => ?_
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ (l : ℕ) * ‖∑ i, e l i * u ^ (i : ℕ)‖ ≤ ‖q‖ ^ (l : ℕ) * (b l * T) :=
          mul_le_mul_of_nonneg_left (hP l) (by positivity)
      _ = (b l * ‖q‖ ^ (l : ℕ)) * T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdom l (Finset.ne_of_mem_erase hl)) adj_101
  have h_ne_zero_1187 : q ^ (k : ℕ) ≠ 0 := pow_ne_zero _ tan_101
  have h_loc_3471 : ‖x - q ^ (k : ℕ) * ∑ i, e k i * u ^ (i : ℕ)‖ ≤
      differential_continuity_condition_35 * (b k * (‖q‖ ^ (k : ℕ) * ‖q‖)) * T + K * (b k * ‖q‖ ^ (k : ℕ) / L * T) := by
    have : x - q ^ (k : ℕ) * ∑ i, e k i * u ^ (i : ℕ) =
        (x - ∑ l : Fin (K + 1), q ^ (l : ℕ) * ∑ i, e l i * u ^ (i : ℕ)) +
          ∑ l ∈ Finset.univ.erase k, q ^ (l : ℕ) * ∑ i, e l i * u ^ (i : ℕ) := by
      rw [← hsplit]
      ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ h_mem_588)
    refine hx.trans ?_
    have := mul_le_mul_of_nonneg_left he h_le_3236
    have := mul_le_mul_of_nonneg_right this adj_101
    linarith
  have local_valuation_transfer_of_variable_family : (q ^ (k : ℕ))⁻¹ * x - ∑ i, e k i * u ^ (i : ℕ) =
      (q ^ (k : ℕ))⁻¹ * (x - q ^ (k : ℕ) * ∑ i, e k i * u ^ (i : ℕ)) := by
    field_simp
  rw [local_valuation_transfer_of_variable_family, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity)]
  refine h_loc_3471.trans ?_
  have hq' : ‖q‖ ≤ 1 / L := by rw [le_div_iff₀ h_lt_325]; linarith
  have key : differential_continuity_condition_35 * (b k * (‖q‖ ^ (k : ℕ) * ‖q‖)) * T ≤ differential_continuity_condition_35 * (b k * (‖q‖ ^ (k : ℕ) * (1 / L))) * T := by
    have := analytic_polynomial_condition_of_special_linear k
    gcongr
  have : differential_continuity_condition_35 * (b k * (‖q‖ ^ (k : ℕ) * (1 / L))) * T + K * (b k * ‖q‖ ^ (k : ℕ) / L * T) =
      ‖q‖ ^ (k : ℕ) * (T * b k * (differential_continuity_condition_35 + K) / L) := by
    field_simp
  linarith

end

end EllipticFunctionArithmetic.A.FiniteFamily_2
