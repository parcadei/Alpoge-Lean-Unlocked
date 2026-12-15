import P.PowerTowerLeAckFour_M98170

noncomputable section

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

private lemma exp_neg_sq_le_pow {b : ℝ} (hb : 0 ≤ b) (n : ℤ) :
    Real.exp (-(b * (n : ℝ) ^ 2)) ≤ Real.exp (-b) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2 := (Int.cast_le (R := ℝ)).mpr (Int.natAbs_le_self_sq n)
    simpa using h2
  nlinarith [mul_le_mul_of_nonneg_left h hb]

private lemma summable_and_tsum_geometric_nat_abs {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℤ => x ^ n.natAbs) ((1 + x) / (1 - x)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have hg' : HasSum (fun n : ℕ => x ^ (n + 1)) (x * (1 - x)⁻¹) := by
    simpa [pow_succ'] using hg.mul_left x
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => x ^ n.natAbs)
    (by simpa using hg) (by convert hg' using 2 with n; congr 1)
  convert h using 1
  have : 1 - x ≠ 0 := by linarith
  field_simp

private lemma exists_gaussian_sum_le {b : ℝ} (hb : 0 < b) :
    ∃ S, HasSum (fun n : ℤ => Real.exp (-(b * (n : ℝ) ^ 2))) S ∧ S ≤ 1 + 2 / b := by
  set x := Real.exp (-b) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := by
    rw [hx, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h_loc_24468 := summable_and_tsum_geometric_nat_abs hx0 hx1
  have hle : ∀ n : ℤ, Real.exp (-(b * (n : ℝ) ^ 2)) ≤ x ^ n.natAbs :=
    exp_neg_sq_le_pow hb.le
  have hsum : Summable fun n : ℤ => Real.exp (-(b * (n : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle h_loc_24468.summable
  refine ⟨_, hsum.hasSum, (hasSum_le hle hsum.hasSum h_loc_24468).trans ?_⟩
  have hxb : x * (1 + b) ≤ 1 := by
    calc x * (1 + b) ≤ x * Real.exp b := by
          gcongr
          linarith [Real.add_one_le_exp b]
      _ = 1 := by rw [hx, ← Real.exp_add]; simp
  rw [div_le_iff₀ (by linarith)]
  have local_valuation_transfer_of_variable_family : (1 + 2 / b) * (1 - x) - (1 + x) = 2 / b * (1 - x * (1 + b)) := by
    field_simp
    ring
  have hlo_102 : 0 ≤ 2 / b * (1 - x * (1 + b)) := mul_nonneg (by positivity) (by linarith)
  linarith

private lemma has_sum_finite_product {f : ℤ → ℝ} (eq_zero_of_rat_mul_integral : ∀ n, 0 ≤ f n) {s : ℝ} (hf : HasSum f s) (g : ℕ) :
    HasSum (fun m : Fin g → ℤ => ∏ i, f (m i)) (s ^ g) := by
  induction g with
  | zero =>
      rw [pow_zero]
      convert hasSum_single (f := fun m : Fin 0 → ℤ => ∏ i, f (m i)) (Fin.elim0 : Fin 0 → ℤ)
        (fun b' h => absurd (funext fun i => i.elim0) h) using 1
      simp
  | succ n ih =>
      have hg0 : (0 : (Fin n → ℤ) → ℝ) ≤ fun m => ∏ i, f (m i) := fun m =>
        Finset.prod_nonneg fun i _ => eq_zero_of_rat_mul_integral (m i)
      have height_bound_prod : HasSum (fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ i, f (p.2 i)) (s * s ^ n) :=
        HasSum.mul (g := fun m : Fin n → ℤ => ∏ i, f (m i)) hf ih
          (Summable.mul_of_nonneg (g := fun m : Fin n → ℤ => ∏ i, f (m i)) hf.summable
            ih.summable (Pi.le_def.mpr eq_zero_of_rat_mul_integral) hg0)
      rw [pow_succ', ← (Fin.consEquiv fun _ => ℤ).hasSum_iff]
      convert height_bound_prod using 1
      ext p
      simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma gaussian_eq_prod {g : ℕ} (b : ℝ) (m : Fin g → ℤ) :
    Real.exp (-(b * ∑ i, (m i : ℝ) ^ 2)) = ∏ i, Real.exp (-(b * (m i : ℝ) ^ 2)) := by
  rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

private lemma mul_exp_neg_le {b t : ℝ} (hb : 0 < b) :
    t * Real.exp (-(2 * b * t)) ≤ b⁻¹ * Real.exp (-(b * t)) := by
  have h1 : b * t ≤ Real.exp (b * t) := by linarith [Real.add_one_le_exp (b * t)]
  have h2 : Real.exp (-(2 * b * t)) = Real.exp (-(b * t)) * Real.exp (-(b * t)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc t * Real.exp (-(2 * b * t))
        = b⁻¹ * (b * t) * (Real.exp (-(b * t)) * Real.exp (-(b * t))) := by
          rw [h2, ← mul_assoc b⁻¹ b t, inv_mul_cancel₀ hb.ne', one_mul]
    _ ≤ b⁻¹ * Real.exp (b * t) * (Real.exp (-(b * t)) * Real.exp (-(b * t))) := by gcongr
    _ = b⁻¹ * (Real.exp (b * t) * Real.exp (-(b * t))) * Real.exp (-(b * t)) := by ring
    _ = b⁻¹ * Real.exp (-(b * t)) := by rw [h3, mul_one]

theorem gaussian_sum_estimate : polynomial_growth_constant_upper_bound_1 := by
  intro g c hc nor_101
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [polynomial_growth_constant]
  set b : ℝ := Real.pi * c ^ 2 / 4 with h_arg_11181
  have hb : 0 < b := by positivity
  obtain ⟨S, hS, h_le_7875⟩ := exists_gaussian_sum_le hb
  have height_bound_prod := has_sum_finite_product (fun n => (Real.exp_pos _).le) hS g
  have hab : Real.pi * c ^ 2 / 2 = 2 * b := by rw [h_arg_11181]; ring
  have h_loc_5629 : ∀ m : Fin g → ℤ,
      (∑ i, (m i : ℝ) ^ 2) * Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2)) ≤
        b⁻¹ * ∏ i, Real.exp (-(b * (m i : ℝ) ^ 2)) := by
    intro m
    rw [hab, ← gaussian_eq_prod]
    exact mul_exp_neg_le hb
  have house_nonneg_1 : ∀ m : Fin g → ℤ,
      0 ≤ (∑ i, (m i : ℝ) ^ 2) * Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2)) :=
    fun m => mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Real.exp_pos _).le
  have hsum := Summable.of_nonneg_of_le house_nonneg_1 h_loc_5629 (height_bound_prod.summable.mul_left b⁻¹)
  have h1 : polynomial_growth_constant g c ≤ b⁻¹ * S ^ g :=
    hasSum_le h_loc_5629 hsum.hasSum (height_bound_prod.mul_left b⁻¹)
  have hS0 : 0 ≤ S := hS.nonneg fun n => (Real.exp_pos _).le
  have h_lt_1136 : 0 < c ^ 2 := by positivity
  have hpi := mul_pos (sub_pos.mpr Real.pi_gt_three) h_lt_1136
  have h_le_6075 : c ^ 2 ≤ 1 / 4 := by nlinarith
  have h_loc_21023 : c ^ 6 ≤ c ^ 2 / 16 := by
    have : c ^ 6 = c ^ 2 * (c ^ 2) ^ 2 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_lt_1136.le h_le_6075 2) h_lt_1136.le]
  have h_le_2235 : S ≤ 1 + 4 / c ^ 2 := by
    refine h_le_7875.trans ?_
    have : 2 / b ≤ 4 / c ^ 2 := by
      rw [h_arg_11181, div_le_div_iff₀ (by positivity) h_lt_1136]
      nlinarith
    linarith
  have h_le_7192 : b⁻¹ ≤ g * (16 / c ^ 6) := by
    have h_lt_382 : b⁻¹ ≤ 16 / c ^ 6 := by
      rw [h_arg_11181, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 16) (pow_pos hc 6).le]
  calc polynomial_growth_constant g c ≤ b⁻¹ * S ^ g := h1
    _ ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g := by gcongr

end w_arith.AbelianHeights_1

