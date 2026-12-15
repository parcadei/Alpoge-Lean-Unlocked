import P.UniformArithmeticBounds_M71333
import P.IteratedGrowthBound_M71186
import P.PolynomialParameterBoundOfPowLe_M20316

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Height w_arith.V.EffectiveForm_1 has_rational_zero
open AbcStatement_1 (ht)
open Fintype (card)

private theorem hypersurface_estimate_of_bombieri_lang (h_loc_12207 : bombieri_lang_height_conjecture_1) {G : ℕ → ℕ} (hG : Lang_1.specialized_root_height_bound G) {F σ ν : Type} [Field F]
    [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {R : ν → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (htan : Tangent_1 (collapse_dual_numbers R) x v) {b : ℕ} (l : ν) (hR : Bounded_1 b (R l)) :
    logHeight₁ (x (.inr l)) ≤ G b * (finrank ℚ F + ∑ i, logHeight₁ (x (.inl i))) := by
  have hc : x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
    funext o
    rcases o with _ | s <;> rfl
  have h := hG b F σ (x ∘ .inl) (x (.inr l)) _ (height_bound_option_equiv_left_2 h_loc_12207 hR) (by
    by_contra szp_100
    push Not at szp_100
    refine htan.2.1 (Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_)
    rw [Matrix.of_apply]
    by_cases hj : l = j
    · subst hj
      rw [show pderiv (Sum.inr l) (collapse_dual_numbers R l) =
          rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
          pderiv_rename (option_to_sum_injective_1 l) none (R l), aeval_rename, hc]
      exact eval_pderiv_none szp_100
    · rw [pderiv_collapse_of_ne R hj, map_zero]) (by
    rw [eval_two_option_equiv_left_eq_aeval_1, ← hc, ← aeval_rename]
    exact htan.1 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  simp only [AbcStatement_1.ht, Function.comp, ← Finset.sum_div] at h
  rw [div_le_iff₀ hd] at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem logarithmic_complexity_estimate (h_loc_12207 : bombieri_lang_height_conjecture_1) {G E : ℕ → ℕ} (hG : Lang_1.specialized_root_height_bound G)
    (hE : FieldPointFunctor.uniform_arithmetic_bounds_1 E) : uniform_error_bound (fun n β _ => E (iterated_growth_bound G n β)) fun n β d L =>
      E (iterated_growth_bound G n β) * (d * (1 + Real.log d) ^ E (iterated_growth_bound G n β) + L) + d := by
  intro n β σ ν _ _ _ _ R hσ hν hR F _ _ x v htan
  have h_linIndep_45 := fun l => hypersurface_estimate_of_bombieri_lang h_loc_12207 hG htan l (hR l)
  have hg : iterated_growth_bound G n β = n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β)) := rfl
  have hB : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hcast : (2 : ℝ) ^ β = ((2 ^ β : ℕ) : ℝ) := by push_cast; rfl
  beta_reduce
  rw [hcast]
  generalize iterated_growth_bound G n β = g at hg ⊢
  generalize G (2 ^ β) = K at hg h_linIndep_45
  generalize 2 ^ β = B at hν hR hg hB ⊢
  have hBg : n + B ≤ g := by nlinarith [Nat.zero_le (B * (B * K))]
  refine (hE g σ ν (collapse_dual_numbers R) (by rw [Fintype.card_sum]; omega) (fun l => ?_) F x v htan).imp_right
    fun h a b ha hb => (h a b ha hb).trans ?_
  · have h1 : B ≤ 2 ^ 2 ^ g := le_trans (by omega) (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self (n := 2 ^ g)).le)
    exact (h_loc_12207 (Option σ) (σ ⊕ ν) _ 0 (R l) 0).2.2.2.2.2.2.2.2.2.1 ((h_loc_12207 (Option σ) σ _ _ (R l) 0).1 h1 (hR l)) _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have blo_104 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => h_linIndep_45 l
  have hlo_101 : finrank ℚ F * AllDegreesForm_1.recursive_complexity_bound (E g) F =
      E g * (finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ E g + Real.log |(discr F : ℝ)|) := by
    rw [AllDegreesForm_1.recursive_complexity_bound, AllDegreesForm_1.log_discriminant]
    field_simp
  rw [Fintype.sum_sum_type, hlo_101]
  rw [nsmul_eq_mul, Finset.card_univ] at hsum
  generalize ∑ l, logHeight₁ (x (.inr l)) = J' at hsum ⊢
  generalize ∑ i, logHeight₁ (x (.inl i)) = J at hsum blo_104 ⊢
  generalize (finrank ℚ F : ℝ) = d at hsum hd ⊢
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hν' : (card ν : ℝ) ≤ B := by exact_mod_cast hν
  have hg' : (B : ℝ) * (1 + B * K) ≤ g + 1 := by
    have : B * (1 + B * K) ≤ g + 1 := by omega
    exact_mod_cast this
  have h1 : J + J' ≤ (1 + B * K) * (J + d) := by
    have : (card ν : ℝ) * (K * (d + J)) ≤ B * (K * (d + J)) := by gcongr
    nlinarith
  have h2 : 1 / ((g : ℝ) + 1) * (J + J') ≤ 1 / B * (J + d) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (J + J') * B ≤ (1 + B * K) * (J + d) * B := by gcongr
      _ = (J + d) * (B * (1 + B * K)) := by ring
      _ ≤ _ := by gcongr
  have h3 : 1 / (B : ℝ) * d ≤ d := mul_le_of_le_one_left hd.le ((div_le_one (by positivity)).2 hB')
  linarith [mul_add (1 / (B : ℝ)) J d]

end w_arith.V.number_field_polynomial_2
