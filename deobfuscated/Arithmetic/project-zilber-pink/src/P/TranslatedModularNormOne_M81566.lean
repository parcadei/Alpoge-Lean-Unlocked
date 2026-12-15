import P.IntegerLogSizeInfinitePlaceLaws_M20832

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (packing_parameter_bound_1 inv_forty_mul_sixth_power diagonal_homeomorph exists_integral_lift_of_integer level_operator_weight polynomial_size_bound_of_real_parameter)

private theorem packing_parameter_pos {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < packing_parameter_bound_1 n k := by
  unfold packing_parameter_bound_1
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem level_weight_mul_scale {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    level_operator_weight n k * (diagonal_homeomorph k * J) = (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * J := by
  have hs : (diagonal_homeomorph k : ℝ) ≠ 0 := by
    unfold diagonal_homeomorph
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold level_operator_weight
  field_simp

private theorem div_packing_le_size_mul_log {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (packing_parameter_bound_1 n k : ℝ) ≤ polynomial_size_bound_of_real_parameter n k q J * Real.log q := by
  have hr := packing_parameter_pos (n := n) hk
  have h := Nat.le_ceil (J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q))
  unfold polynomial_size_bound_of_real_parameter
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem polynomial_size_log_bound {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (blo_104 : 0 < J)
    (hq : Real.log q ≤ inv_forty_mul_sixth_power k * J) : polynomial_size_bound_of_real_parameter n k q J * Real.log q ≤ (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * J := by
  have hr := packing_parameter_pos (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg blo_104.le (mul_pos hr hL).le)
  unfold polynomial_size_bound_of_real_parameter
  have e : J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q) * Real.log q = 1 / (packing_parameter_bound_1 n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem translated_modular_norm_one {F : Type} [Field F] [NumberField F] : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [lie_hom_of_commutator, h]

theorem augmented_coordinate_log_bounds : augmented_coordinate_log_bound := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c blo_104 hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := packing_parameter_pos (n := n) hk
  have height_linear_forms_le := polynomial_size_log_bound (n := n) hk hL blo_104 hq
  have hei_109 := div_packing_le_size_mul_log (n := n) hk hL J
  have aev_102 : (0 : ℝ) ≤ diagonal_homeomorph k * J := by positivity
  have hT := level_weight_mul_scale (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l : ℕ) * Real.log q ≤ (exists_integral_lift_of_integer n k τ l * level_operator_weight n k) * (diagonal_homeomorph k * J)
    push_cast
    rw [mul_assoc (exists_integral_lift_of_integer n k τ l : ℝ) (level_operator_weight n k), hT]
    have : (0 : ℝ) ≤ exists_integral_lift_of_integer n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (lie_hom_of_commutator (z l) - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l : ℕ) : ℝ) * Real.log q) ≤ diagonal_homeomorph k * J
    have h_le_4696 : (packing_parameter_bound_1 n k : ℝ) * τ l ≤ exists_integral_lift_of_integer n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ exists_integral_lift_of_integer n k τ l * (J / (packing_parameter_bound_1 n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (exists_integral_lift_of_integer n k τ l : ℝ) * (J / (packing_parameter_bound_1 n k : ℝ)) ≤ exists_integral_lift_of_integer n k τ l * (polynomial_size_bound_of_real_parameter n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left hei_109 (Nat.cast_nonneg _)
    have hneg : lie_hom_of_commutator (z l) - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (lie_hom_of_commutator (z l) - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q ≤ level_operator_weight n k * (diagonal_homeomorph k * J)
    rw [hT]
    exact height_linear_forms_le
  · show (Q' : ℝ) * (lie_hom_of_commutator (1 : 𝓞 F) - (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q) ≤ diagonal_homeomorph k * J
    rw [translated_modular_norm_one]
    have : 0 ≤ (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
