import P.ShiftedPolynomialRelations_M75211

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

variable {F : Type} [Field F] [NumberField F]

private theorem eval_smul_of_homogeneous_ternary {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra eva_108
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero eva_108)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem eval_ne_zero_of_proportional {R : Type} [CommRing R] [IsDomain R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a) (wed_100 : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have weierstrass_root_parameters : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [weierstrass_root_parameters]
  rw [eval_smul_of_homogeneous_ternary hG, eval_smul_of_homogeneous_ternary hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) wed_100 h1.symm

private theorem log_height_le_log_add_log {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    lie_hom_of_commutator x ≤ Real.log B := by
  unfold lie_hom_of_commutator
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem log_height_le_of_house_bound {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) : lie_hom_of_commutator x ≤ H := by
  unfold lie_hom_of_commutator
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem ridout_reduction_of_small_coordinates (hB : exists_small_integral_coordinates) (hC : shifted_polynomial_field_degree_condition) (hSC : w_arith.ridout_form_condition.has_common_zero_2)
    (hSA : w_arith.ridout_form_condition.binary_form_shear_laws) (hSK : w_arith.ridout_form_condition.specialized_integral_coeff_bound) (hV : w_arith.ridout_form_condition.polynomial_height_condition_2)
    (hR : w_arith.ridout_form_condition.has_smooth_point) (hTS : w_arith.ridout_form_condition.homogeneous_ratio_invariance)
    (h_loc_14443 : w_arith.ridout_form_condition.binary_eval_shear_invariance) : arithmetic_degree_condition_1 := by
  intro F _ _ q G H a b hG hH hcoeff hb wed_100 hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, h_loc_5752, hnorm⟩ := hB F a b hb
  set h := AbcStatement_1.ht ((a : F) / b)
  set μ := degree_exponential_bound F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have hne_106 : G ≠ 0 := by rintro rfl; simp at wed_100
  have h_lt_965 : 0 < μ := by linarith
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_5018 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have h_lt_325 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have log_height_linear_family : 0 ≤ h := by linarith
  have h_le_7457 : Real.log (3 * μ * Real.exp h) = number_field_height_constant_1 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp log_height_linear_family]
  have h_loc_24215 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul h_lt_965.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (h_loc_5752 w).1
  obtain ⟨j, hj, h_le_4151, hwx⟩ := hSC F q G hne_106 hG a₁ b₁ _ h_loc_24215
  obtain ⟨-, h_arg_9907, h_arg_7594, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have com_102 : eval ![a₁ + j * b₁, b₁] (binary_polynomial_component j G) = eval ![a₁, b₁] G := h_arg_9907 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := eval_ne_zero_of_proportional hG hb₁ hab wed_100
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have hlo_136 : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have h_lt_840 : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_loc_9470 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_576 : ∀ i, lie_hom_of_commutator (G.coeff i) ≤ H := fun i => log_height_le_of_house_bound hH (hcoeff i)
  have h_loc_18716 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → lie_hom_of_commutator c ≤ h + number_field_height_constant_1 F :=
    fun c hc => (log_height_le_log_add_log hB1 hc).trans h_le_7457.le |>.trans (by linarith)
  have ha₁ : lie_hom_of_commutator a₁ ≤ h + number_field_height_constant_1 F := h_loc_18716 a₁ fun w => (le_max_left _ _).trans (h_loc_5752 w).2
  have h_le_6015 : lie_hom_of_commutator b₁ ≤ h + number_field_height_constant_1 F := h_loc_18716 b₁ fun w => (le_max_right _ _).trans (h_loc_5752 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, h_le_6015, ?_, ?_, ?_, ?_⟩
  · show w_arith.ridout_form_condition.eval_bivariate (w_arith.ridout_form_condition.finite_polynomial_system_estimate (j : 𝓞 F) G) 0 1 ≠ 0
    rw [h_arg_7594]
    exact h_le_4151
  · rw [com_102]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤ ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (h_loc_5752 w).2
      have h_loc_7283 := (le_max_right _ _).trans (h_loc_5752 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (log_height_le_log_add_log (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), h_le_7457]
    linarith [Real.log_le_log (by positivity) h_lt_840]
  · rw [hlo_136]; exact hnorm
  · rw [com_102]
    refine (hV F q G H a₁ b₁ hG hH h_le_576).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ h_le_6015]
  · have h_loc_1568 := hR F q (w_arith.ridout_form_condition.finite_polynomial_system_estimate (j : 𝓞 F) G) _ _ hb₁
      (show w_arith.ridout_form_condition.eval_bivariate _ _ _ ≠ 0 by rw [h_arg_9907]; exact hv₁)
    rw [h_loc_14443, hTS F q G a b a₁ b₁ hG hb hb₁ hab, hlo_136] at h_loc_1568
    rw [div_le_iff₀ h_loc_9470]
    have : local_polynomial_height_1 q G a b = w_arith.ridout_form_condition.binary_eval_weight q G a b := rfl
    rw [this]
    exact h_loc_1568.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH h_le_576 i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h_lt_840 (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
