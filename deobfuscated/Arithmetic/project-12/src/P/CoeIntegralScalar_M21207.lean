import P.ExistsPeriodGrowthBounds_M16281

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

namespace GradedFractionGenerators
variable {κ : Type} [Field κ] {G : GradedFractionGenerators κ}

theorem graded_quadratic_relations {t S S' J q e e' : κ} (ht : t ∉ G.C) (blo_104 : J ∈ G.C) (hS : G.H t 1 S) (hS' : G.H t 1 S')
    (hq : G.H t 2 q) (he : G.H t 2 e) (lie_bracket_eq_zero_of_ne : G.H t 2 e') (r1 : e' = S * q) (r2 : t * e = S' * q)
    (c1 : S ^ 2 + J * S = (1 + t) ^ 2) (c2 : S' ^ 2 + J * S' * t = (1 + t) ^ 2) :
    ∃ c ∈ G.C, q = c * t ∧ e = c * S' := by
  have t0 : t ≠ 0 := frame_coeff_ne_zero_of_not_translated ht
  have h1 : G.H t 1 q := presentation_support_restriction (top_one_add_pow 2) hq (j := 1) (y := e' * (S + J))
    ((lie_bracket_eq_zero_of_ne.mul (hS.add (H.block_mem_lie_algebra_iff blo_104))).mono (by norm_num)) (by linear_combination (S + J) * r1 + q * c1)
  obtain ⟨r, rfl⟩ : ∃ r, q = r * t := ⟨q / t, (div_mul_cancel₀ q t0).symm⟩
  have key : r * (1 + t) ^ 2 = e * (S' + J * t) := by
    refine mul_left_cancel₀ t0 ?_
    linear_combination (-(S' + J * t)) * r2 - r * t * c2
  have hr : G.H t 0 r := fun d => by
    rw [pow_zero]
    rcases lt_or_ge 1 (G.v d t) with b | b
    · have a := h1 d
      rw [max_eq_right b.le, pow_one] at a
      have h_loc_14697 : G.v d t ≠ 0 := (zero_lt_one.trans b).ne'
      calc G.v d r = G.v d (r * t) * (G.v d t)⁻¹ := by rw [map_mul, mul_assoc, mul_inv_cancel₀ h_loc_14697, mul_one]
        _ ≤ G.v d t * (G.v d t)⁻¹ := mul_le_mul' a le_rfl
        _ = 1 := mul_inv_cancel₀ h_loc_14697
    · rcases lt_or_ge (G.v d (1 + t)) 1 with c | c
      · have valuation_bound_weighted_family : G.v d t = 1 := by
          refine le_antisymm b ?_
          have := (G.v d).map_sub (1 + t) t
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 c)
        have a := h1 d
        rw [valuation_bound_weighted_family, max_self, pow_one, map_mul, valuation_bound_weighted_family, mul_one] at a
        exact a
      · have a := congrArg (G.v d) key
        rw [map_mul, map_mul, map_pow] at a
        have e1 : G.v d e ≤ 1 := by simpa [max_eq_left b] using he d
        have s1 : G.v d (S' + J * t) ≤ 1 := by
          refine (G.v d).map_add_le ?_ ?_
          · simpa [max_eq_left b] using hS' d
          · rw [map_mul]; exact mul_le_one' (G.const d J blo_104) b
        calc G.v d r = G.v d r * 1 := (mul_one _).symm
          _ ≤ G.v d r * G.v d (1 + t) ^ 2 := mul_le_mul' le_rfl (by rw [pow_two]; simpa using mul_le_mul' c c)
          _ = G.v d e * G.v d (S' + J * t) := a
          _ ≤ 1 := mul_le_one' e1 s1
  refine ⟨r, H.toC hr, rfl, mul_left_cancel₀ t0 ?_⟩
  linear_combination r2
end GradedFractionGenerators

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "A" => complex_function_subalgebra K t
local notation "T" => hom_200 K t

theorem coe_integral_scalar {c : K} {h : ‖c‖ ≤ 1} : ((dot_product_ad_eq c h : A) : F) = algebraMap K F c := rfl
theorem coe_parameter_eq : ((T : A) : F) = t := rfl

theorem norm_le_of_quadratic_error {f c w : A} {r : ℝ} (hc : o153732 c ≤ r) (hw : o153732 w ≤ r ^ 2) (h : o153732 (f ^ 2 + c * f - w) < r ^ 2)
    (hr : 0 ≤ r) : o153732 f ≤ r := by
  by_contra b
  push_neg at b
  have exists_extension_matrix_data : o153732 (f ^ 2) = o153732 f ^ 2 := sum_compl_coordinates_pow_nonneg_1 f 2
  have blm_100 : r ^ 2 < o153732 (f ^ 2) := by rw [exists_extension_matrix_data]; nlinarith
  have e2 : o153732 (f ^ 2 + c * f - w) = o153732 (f ^ 2) := value_eq_of_sub_lt (by
    have spe_100 : f ^ 2 + c * f - w - f ^ 2 = c * f - w := by ring
    rw [spe_100]
    refine sub_lt_of_lt (lt_of_le_of_lt (sum_compl_coordinates_mul_nonneg_1 c f) ?_) (lt_of_le_of_lt hw blm_100)
    rw [exists_extension_matrix_data]; nlinarith [exists_finite_order_perturbation f, exists_finite_order_perturbation c])
  linarith

end w_arith.ValueGroupArithmetic
