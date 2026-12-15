module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.height_bound_of_extension
open AbcStatement_1 NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.weighted_order_bound

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem infinite_place_not_nonarchimedean (v : InfinitePlace F) : ¬ IsNonarchimedean v.1 := by
  intro h
  have h2 := h 1 1
  have e2 : v.1 ((1 : F) + 1) = 2 := by
    have h2' := v.map_natCast 2
    rw [Nat.cast_ofNat] at h2'
    rw [one_add_one_eq_two]
    exact h2'
  have e1 : v.1 (1 : F) = 1 := map_one v.1
  rw [e2, e1, max_self] at h2
  norm_num at h2

private theorem finite_place_is_nonarchimedean (v : FinitePlace F) : IsNonarchimedean v.1 :=
  fun a b => FinitePlace.add_le v a b

private theorem finite_place_nat_cast_le_one_4 (v : FinitePlace F) (n : ℕ) : v.1 (n : F) ≤ 1 :=
  (finite_place_is_nonarchimedean v).apply_natCast_le_one (by simp) (map_one v.1)

private theorem finite_place_nat_cast_pos (v : FinitePlace F) {n : ℕ} (hn : n ≠ 0) : 0 < v.1 (n : F) :=
  v.1.pos (Nat.cast_ne_zero.mpr hn)
def place_absolute_value_2 : Place_1 F → AbsoluteValue F ℝ
  | .inl v => v.1
  | .inr v => v.1

def eval_weighted_homogeneous_scale (g : ℕ) : Place_1 F → ℚ
  | .inl _ => (g.factorial : ℚ)⁻¹
  | .inr _ => g.factorial

theorem compose_nat_smul_eq_real_smul (g : ℕ) (w : Place_1 F) : eval_weighted_homogeneous_scale g w = g.factorial ∨ eval_weighted_homogeneous_scale g w = (g.factorial : ℚ)⁻¹ := by
  cases w with
  | inl _ => exact Or.inr rfl
  | inr _ => exact Or.inl rfl

theorem scaled_absolute_value_le_one (w : Place_1 F) (g : ℕ) (x : F) (hx : w.norm x ≤ w.bound (counting_profile_condition_factorial g)) :
    place_absolute_value_2 w (x * (eval_weighted_homogeneous_scale g w : F)) ≤ 1 := by
  have hpos : (0 : ℝ) < g.factorial := by exact_mod_cast g.factorial_pos
  cases w with
  | inl v =>
    have hn : v.1 (g.factorial : F) = g.factorial := v.map_natCast _
    simp only [Place_1.norm, Place_1.bound, w_arith.MonotoneChainCompleteness.counting_profile_condition_factorial, PNat.mk_coe] at hx
    change v.1 x ^ v.mult ≤ max (v.1 (g.factorial : F) ^ v.mult) (v.1 (g.factorial : F) ^ v.mult)⁻¹ at hx
    rw [hn] at hx
    have h1 : (1 : ℝ) ≤ (g.factorial : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast g.factorial_pos)
    have hmax : max ((g.factorial : ℝ) ^ v.mult) ((g.factorial : ℝ) ^ v.mult)⁻¹ = (g.factorial : ℝ) ^ v.mult :=
      max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)
    rw [hmax, pow_le_pow_iff_left₀ (v.1.nonneg x) hpos.le InfinitePlace.mult_ne_zero] at hx
    change v.1 (x * (((g.factorial : ℚ)⁻¹ : ℚ) : F)) ≤ 1
    rw [map_mul, Rat.cast_inv, Rat.cast_natCast, map_inv₀, hn, mul_inv_le_iff₀ hpos, one_mul]
    exact hx
  | inr v =>
    simp only [Place_1.norm, Place_1.bound, w_arith.MonotoneChainCompleteness.counting_profile_condition_factorial, PNat.mk_coe] at hx
    change v.1 x ≤ max (v.1 (g.factorial : F)) (v.1 (g.factorial : F))⁻¹ at hx
    have hle := finite_place_nat_cast_le_one_4 v g.factorial
    have hp := finite_place_nat_cast_pos v g.factorial_ne_zero
    rw [max_eq_right (hle.trans (one_le_inv₀ hp |>.mpr hle))] at hx
    change v.1 (x * (((g.factorial : ℚ)) : F)) ≤ 1
    rw [map_mul, Rat.cast_natCast]
    calc v.1 x * v.1 (g.factorial : F) ≤ (v.1 (g.factorial : F))⁻¹ * v.1 (g.factorial : F) :=
          mul_le_mul_of_nonneg_right hx hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'

theorem one_le_factorial_bound_mul_norm (w : Place_1 F) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) (x : F)
    (h : place_absolute_value_2 w (N : F) ≤ etale_solution_of_coarsening (place_absolute_value_2 w) M * place_absolute_value_2 w x) :
    1 ≤ w.bound (counting_profile_condition_factorial M) * w.norm x := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_25235 : (N : ℝ) ≤ M := by exact_mod_cast hNM
  cases w with
  | inl v =>
    change v.1 (N : F) ≤ etale_solution_of_coarsening v.1 M * v.1 x at h
    have h_loc_15339 : v.1 (N : F) = N := v.map_natCast N
    simp only [etale_solution_of_coarsening, infinite_place_not_nonarchimedean v, ↓reduceIte, h_loc_15339] at h
    simp only [Place_1.norm, Place_1.bound, w_arith.MonotoneChainCompleteness.counting_profile_condition_factorial, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F) ^ v.mult) (v.1 (M.factorial : F) ^ v.mult)⁻¹ * v.1 x ^ v.mult
    have h_loc_24619 : v.1 (M.factorial : F) = M.factorial := v.map_natCast _
    rw [h_loc_24619]
    have hM : (M : ℝ) ≤ M.factorial := by exact_mod_cast Nat.self_le_factorial M
    have first_period_eq : (0 : ℝ) ≤ M := by positivity
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) ≤ ((M : ℝ) * v.1 x) ^ v.mult := one_le_pow₀ (hN1.trans h)
      _ = (M : ℝ) ^ v.mult * v.1 x ^ v.mult := mul_pow _ _ _
      _ ≤ (M.factorial : ℝ) ^ v.mult * v.1 x ^ v.mult :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ first_period_eq hM _) (pow_nonneg hx0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx0 _)
  | inr v =>
    change v.1 (N : F) ≤ etale_solution_of_coarsening v.1 M * v.1 x at h
    simp only [etale_solution_of_coarsening, finite_place_is_nonarchimedean v, ↓reduceIte, one_mul] at h
    simp only [Place_1.norm, Place_1.bound, w_arith.MonotoneChainCompleteness.counting_profile_condition_factorial, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F)) (v.1 (M.factorial : F))⁻¹ * v.1 x
    have hp := finite_place_nat_cast_pos v M.factorial_ne_zero
    have height_ratio_le : v.1 (M.factorial : F) ≤ v.1 (N : F) := by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
      rw [hk, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.1.nonneg _) (finite_place_nat_cast_le_one_4 v k)
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) = (v.1 (M.factorial : F))⁻¹ * v.1 (M.factorial : F) := (inv_mul_cancel₀ hp.ne').symm
      _ ≤ (v.1 (M.factorial : F))⁻¹ * v.1 x :=
          mul_le_mul_of_nonneg_left (height_ratio_le.trans h) (inv_nonneg.mpr hp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0

end w_arith.MonotoneChainCompleteness.height_bound_of_extension
