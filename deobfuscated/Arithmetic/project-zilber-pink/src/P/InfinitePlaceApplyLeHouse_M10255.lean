import P.NumberFieldPolynomialCondition_M01500

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 NumberField translated_modular_norm

namespace local_coordinates_polynomial_valuation_bound

variable {F : Type} [Field F] [NumberField F]

theorem two_le_number_field_constant : 2 ≤ twice_degree_sq_mul_exp_log_discriminant F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ log_discriminant F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp hr
  unfold twice_degree_sq_mul_exp_log_discriminant
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem log_residue_norm_nonneg (x : 𝓞 F) : 0 ≤ log_residue_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem integer_norm_ne_zero {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem norm_factor_sum_over_places {x : 𝓞 F} (hx : x ≠ 0) :
    derivation_finset_prod (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold derivation_finset_prod
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (integer_norm_ne_zero hx)

theorem log_residue_norm_mul {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_residue_norm (a * b) = log_residue_norm a + log_residue_norm b := by
  unfold log_residue_norm
  rw [norm_factor_sum_over_places (mul_ne_zero ha hb), norm_factor_sum_over_places ha, norm_factor_sum_over_places hb, ← add_div, map_mul, Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast integer_norm_ne_zero ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast integer_norm_ne_zero hb)

theorem abs_norm_le_house_pow (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem log_residue_norm_le (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm derivation_finset_prod lie_hom_of_commutator
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_norm_le_house_pow x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_le_of_forall_norm_le {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem generator_bound_of_house_le {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : lie_hom_of_commutator x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_mul_exp {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end local_coordinates_polynomial_valuation_bound

open local_coordinates_polynomial_valuation_bound in
theorem logarithmic_bound_of_exp_and_log (h₁ : number_field_polynomial_condition_20) (h₂ : arithmetic_polynomial_condition_9) : homogeneous_base_change_condition := by
  intro F _ _ u hu
  obtain ⟨v, wed_100, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v wed_100
  have hμ : 2 ≤ twice_degree_sq_mul_exp_log_discriminant F := two_le_number_field_constant
  have hcu : 1 ≤ Real.exp (log_residue_norm u) := Real.one_le_exp (log_residue_norm_nonneg u)
  have h_le_1258 : 1 ≤ Real.exp (log_residue_norm v) := Real.one_le_exp (log_residue_norm_nonneg v)
  obtain ⟨h_mem_1589, h_le_3004, h_le_1262, h_loc_10400⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, h_loc_13404, -, h_le_4603⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < twice_degree_sq_mul_exp_log_discriminant F := by linarith
  have h_le_6051 : log_residue_norm v ≤ Real.log (3 * twice_degree_sq_mul_exp_log_discriminant F) := by
    have := h_loc_10400
    rw [log_residue_norm_mul hu wed_100, log_mul_exp (by positivity)] at this
    linarith
  have h_le_7497 : Real.exp (log_residue_norm v) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * twice_degree_sq_mul_exp_log_discriminant F)]
    exact Real.exp_le_exp.mpr h_le_6051
  have h_le_6932 : 3 * twice_degree_sq_mul_exp_log_discriminant F * Real.exp (log_residue_norm v) ≤ 9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2 := by nlinarith
  have exh_100 : Real.log (3 * twice_degree_sq_mul_exp_log_discriminant F) ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero wed_100 hV, h_mem_1589, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_mul_exp hμ0] at h_le_1262
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ twice_degree_sq_mul_exp_log_discriminant F)
    linarith
  ·
    have h := generator_bound_of_house_le (by nlinarith) h_le_3004
    rw [log_mul_exp (by positivity)] at h
    linarith [log_residue_norm_le u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have h_loc_5380 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * twice_degree_sq_mul_exp_log_discriminant F * m := by
      intro w
      have h_loc_20672 := (hU w).1
      have h_loc_21970 := (hM w).2
      have hwu : w (u : F) ≤ m := (infinite_place_apply_le_house_1 w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at h_loc_20672 h_loc_21970
      rw [map_mul] at h_loc_20672 h_loc_21970
      have h1 : twice_degree_sq_mul_exp_log_discriminant F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : twice_degree_sq_mul_exp_log_discriminant F * w (V : F) ≤ twice_degree_sq_mul_exp_log_discriminant F * (9 * twice_degree_sq_mul_exp_log_discriminant F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := generator_bound_of_house_le (by nlinarith) (house_le_of_forall_norm_le h_loc_5380)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact generator_bound_of_house_le (by nlinarith) (h_loc_13404.trans h_le_6932)
  · exact h_le_4603.trans (Real.log_le_log (by positivity) h_le_6932)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
