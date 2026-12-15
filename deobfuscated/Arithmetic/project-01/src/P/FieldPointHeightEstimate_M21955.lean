import P.ExceptionalMono_M65056
import P.UniformArithmeticBounds_M71333

noncomputable section
namespace w_arith.FieldPointFunctor
open MvPolynomial NumberField Module Height w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses.has_integral_coefficients w_arith.AllDegreesForm_1
open w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht tower_1)
open Fintype (card)

private theorem double_exponential_growth_bound {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (int_109 : 4 ≤ Z) :
    2 * c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have h₁ : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  rw [show Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z from pow_succ Z _]
  generalize Z ^ (2 * (g + 1) + 2) = A at h₁
  have h₂ : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * c * (1 + 2 ^ A) ≤ 2 * 2 ^ Z * (2 * 2 ^ A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hc.trans Nat.lt_two_pow_self.le)) (by omega)
    _ = 2 ^ (Z + A + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans (by omega) (Nat.mul_le_mul_left A int_109))

theorem field_point_height_estimate : number_field_valuation_comparison_2 := by
  intro local_log_height h_loc_2020 h_loc_2605 har_101 h_loc_17045 h_loc_24042 h_arg_185 h_loc_20711 h_arg_3496 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx
  beta_reduce
  have hE : 2 ^ (((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      tower_1 3 (10 ^ 15 * (g + 1) ^ 5) := h_loc_20711 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h_loc_5869, h_loc_478⟩ := iterated_power_growth_lower_bounds h_loc_2020 _ g hga
  have hcs : card σ + card ν ≤ g := Fintype.card_sum.ge.trans hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  have exists_square_parameter_configuration : SiegelGeneratorStep (2 ^ (20000 * (g + 1) ^ 4 + 1)) _ (power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] :=
    ⟨(h_loc_2020 _).1, fun _ => le_rfl⟩
  have h_loc_2086 := fun β => har_101 _ _ _ exists_square_parameter_configuration _ F (σ ⊕ ν) x _
    ((h_loc_17045 _ _ _ exists_square_parameter_configuration (2 ^ 2 ^ g) σ ν F ρ x v (hcard.trans hg0) hρ hx).2.2 β)
  have h_loc_13443 := fun ρ' x' v' h_loc_17569 => h_arg_3496 (2 ^ (20000 * (g + 1) ^ 4 + 1)) F σ (card ν + 1) (g + 1) (g + 1) (2 ^ g)
    (20000 * (g + 1) ^ 4) (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (Nat.succ_pos _) (Nat.succ_pos _) (by omega) h_loc_17569
    (polynomial_factor_le_exponential g) (degree_estimate_le_quartic g) le_rfl
  have h_le_943 : (g + 1) ^ 5 ≤ tower_1 3 (10 ^ 15 * (g + 1) ^ 5) := (Nat.le_mul_of_pos_left _ (by positivity)).trans (self_le_tower _ _)
  clear exists_square_parameter_configuration h_arg_3496 h_loc_20711
  generalize ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE h_loc_5869 h_loc_478 h_loc_13443
  generalize (power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) = C
    at h_loc_5869 h_loc_2086
  generalize tower_1 3 (10 ^ 15 * (g + 1) ^ 5) = E at hE h_le_943 ⊢
  have h_loc_11651 : 2 ^ Z ≤ E := (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE
  by_cases h0 : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := h0
    exact .inl (exceptional_mono_1 (exceptional_of_coordinate_zero (t := x ∘ .inl) (s := s) hs) (Nat.one_le_two_pow.trans h_loc_11651))
  push Not at h0
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have sum : ∀ {ι : Type} [Fintype ι] (y : ι → F), ∑ l, logHeight₁ (y l) = finrank ℚ F * ∑ l, ht (y l) := fun y => by
    simp only [ht, ← Finset.sum_div, mul_div_cancel₀ _ d0.ne']
  have h_ne_zero_173 : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => div_nonneg (zero_le_logHeight₁ _) d0.le
  obtain ⟨h_le_2666, intertwining_operator_comparison, -⟩ := (local_log_height F).2 E
  have h_loc_3959 := ((local_log_height F).2 Z).2.2 E (Nat.lt_two_pow_self.le.trans h_loc_11651)
  rw [intertwining_operator_comparison, sum]
  refine or_iff_not_imp_right.2 fun szp_100 => ?_
  push Not at szp_100
  obtain ⟨a, b, ha, hb, hlt⟩ := szp_100
  obtain ⟨ρ', x', v', f, h_loc_17569, h_loc_21899, h_le_2045, hxl, hH, hf⟩ := h_arg_185 F (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
  rw [sum, sum, mul_right_inj' d0.ne'] at hH
  obtain ⟨S, o, o', h₁, h₂, h₃⟩ := h_loc_24042 F σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
  refine hxl ▸ exceptional_mono_1 (h_loc_13443 ρ' x' v' h_loc_17569 h_le_2045 h_loc_21899 ?_ ⟨S, o, o', h₁, le_trans ?_ h₂, h₃⟩) h_loc_11651
  · rw [hH]
    refine le_of_not_gt fun small => hlt.not_ge ((h_loc_2605 F (σ → σ ⊕ ν) σ _ _ a b).trans ?_)
    have hB : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have lie_representation_subquotient : ((2 * (card (σ → σ ⊕ ν) * C) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤ E :=
      Nat.cast_le.2 ((double_exponential_growth_bound g ((Nat.mul_le_mul_right C hB).trans h_loc_5869) h_loc_478).trans hE)
    generalize 2 ^ Z ^ (2 * (g + 1) + 2) = B at small lie_representation_subquotient
    push_cast at lie_representation_subquotient
    have one : 1 + ∑ l, ht (x l) ≤ 2 * (1 + B) * number_field_bound E F := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add h_le_2666 h_loc_3959) (B.cast_nonneg (α := ℝ))]
    rw [sum]
    refine le_add_of_nonneg_of_le (mul_nonneg (one_div_nonneg.2 (add_nonneg g.cast_nonneg zero_le_one))
      (mul_nonneg d0.le h_ne_zero_173)) (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun β _ =>
      (h_loc_2086 β).trans (mul_le_mul_of_nonneg_left one C.cast_nonneg)).trans ?_) d0.le)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right lie_representation_subquotient (zero_le_one.trans h_le_2666)]
  · have sq : (card σ : ℝ) ^ 2 ≤ E := by
      exact_mod_cast ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))).trans h_le_943
    have := mul_le_mul_of_nonneg_left (sq.trans (le_mul_of_one_le_right E.cast_nonneg h_le_2666)) d0.le
    rw [hH, mul_sub, mul_div_cancel₀ _ d0.ne', div_eq_mul_one_div]
    push_cast
    linarith

end w_arith.FieldPointFunctor
