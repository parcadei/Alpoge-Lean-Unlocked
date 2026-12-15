module

public import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace MeasureDifferentiation
open MetricCone Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem filtration_degree_eq_integral_2 {f : L → ℝ} {x : Mri_100 L}
    (h : Integrable fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0) :
    filtration_degree f x = ∫ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) := by
  rw [filtration_degree, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) h.integrableOn h.integrableOn,
    add_comm]
  congr 1 <;> refine setIntegral_congr_fun (by measurability) fun a ha => ?_
    <;> simp_all [not_le_of_gt]

theorem integrable_step_sub_indicator_1 {f : L → ℝ} (h0 : f ⊥ = 0) {x : Mri_100 L} (hx : (range x.step).Finite) :
    Integrable fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0 := by
  set c := f ⊤ / paired_integrals_eq_diagonal L
  have hc : c * val (⊤ : L) = f ⊤ := by
    by_cases denominator_mul_height_le_prod : (⊤ : L) = ⊥
    · rw [denominator_mul_height_le_prod]; simp [h0, CompleteValuedLattice.val_bot]
    · exact div_mul_cancel₀ _ (by simpa [CompleteValuedLattice.val_bot] using
        (Con_101.strict (bot_lt_iff_ne_bot.2 denominator_mul_height_le_prod)).ne' : val (⊤ : L) ≠ 0)
  have hχ := integrable_comp_step_1 hx (fun S => f S - c * val S)
    (by simp [h0, CompleteValuedLattice.val_bot]) (by simp [hc])
  refine (hχ.add ((integrable_meet_step_sub ⊤ x).const_mul c)).congr (ae_of_all _ fun a => ?_)
  simp only [Pi.add_apply, top_inf_eq]
  split_ifs <;> [linear_combination -hc; ring]

theorem filtration_degree_mono_1 {f g : L → ℝ} (pair_eq_code_of_equality : f ⊥ = 0) (symmetric_shear_conjugation : g ⊥ = 0) {x : Mri_100 L}
    (hx : (range x.step).Finite)
    (pos : ∀ a > 0, f (x.step a) ≤ g (x.step a))
    (neg : ∀ a ≤ 0, f (x.step a) - f ⊤ ≤ g (x.step a) - g ⊤) :
    filtration_degree f x ≤ filtration_degree g x := by
  rw [filtration_degree_eq_integral_2 (integrable_step_sub_indicator_1 pair_eq_code_of_equality hx),
    filtration_degree_eq_integral_2 (integrable_step_sub_indicator_1 symmetric_shear_conjugation hx)]
  refine integral_mono (integrable_step_sub_indicator_1 pair_eq_code_of_equality hx) (integrable_step_sub_indicator_1 symmetric_shear_conjugation hx) fun a => ?_
  by_cases ha : a ≤ 0
  · simpa [ha] using neg a ha
  · simpa [ha] using pos a (not_le.1 ha)

theorem finite_range_residual_steps (S : L) : (range (algebraic_independent_of_adjoin_eq_top S).step).Finite :=
  (((finite_singleton (⊥ : L)).insert S).insert ⊤).subset <| by
    rintro _ ⟨a, rfl⟩
    rw [single_step_apply]
    split_ifs <;> simp

theorem filtration_degree_residual {f : L → ℝ} (h0 : f ⊥ = 0) (S : L) : filtration_degree f (algebraic_independent_of_adjoin_eq_top S) = f S := by
  have e : (fun a => f ((algebraic_independent_of_adjoin_eq_top S).step a) - if a ≤ 0 then f ⊤ else 0) =
      (Ioc 0 1).indicator fun _ => f S := by
    funext a
    rw [single_step_apply]
    by_cases h1 : a ≤ 0 <;> by_cases h2 : a ≤ 1 <;> simp [h1, h2, indicator, h0]
  rw [filtration_degree_eq_integral_2 (integrable_step_sub_indicator_1 h0 (finite_range_residual_steps S)), e,
    integral_indicator_const _ measurableSet_Ioc]
  simp

private theorem step_sub_eq_indicator_sub (u v a : ℝ) :
    ((if a ≤ u then (1 : ℝ) else 0) - if a ≤ v then 1 else 0) =
      (Ioc v u).indicator 1 a - (Ioc u v).indicator 1 a := by
  simp only [indicator, mem_Ioc]; split_ifs <;> simp_all <;> linarith

private theorem integral_indicator_sub_indicator (u v : ℝ) :
    Integrable (fun a : ℝ => (if a ≤ u then (1 : ℝ) else 0) - if a ≤ v then 1 else 0) ∧
      ∫ a : ℝ, ((if a ≤ u then (1 : ℝ) else 0) - if a ≤ v then 1 else 0) = u - v := by
  have hi (v u : ℝ) : Integrable ((Ioc v u).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  simp_rw [step_sub_eq_indicator_sub]
  refine ⟨(hi v u).sub (hi u v), ?_⟩
  rw [integral_sub (hi v u) (hi u v), integral_indicator_one measurableSet_Ioc,
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, Real.volume_real_Ioc,
    ← neg_sub u v, max_zero_sub_max_neg_zero_eq_self]

private theorem sum_fin_successive_sub {n : ℕ} (c : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (c i.succ - c i.castSucc) = c (Fin.last n) - c 0 := by
  rw [Finset.sum_sub_distrib]; linarith [Fin.sum_univ_succ c, Fin.sum_univ_castSucc c]

theorem filtration_degree_finite_range {x : Mri_100 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β)
    (top : x.step (β 0) = ⊤)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) (fin : (range x.step).Finite)
    {f : L → ℝ} (h0 : f ⊥ = 0) :
    filtration_degree f x = β 0 * f ⊤ + ∑ i : Fin n, (β i.succ - β i.castSucc) * f (x.step (β i.succ)) := by
  have key : (fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0) = fun a =>
      ((if a ≤ β 0 then (1 : ℝ) else 0) - if a ≤ 0 then 1 else 0) * f ⊤ +
        ∑ i : Fin n, ((if a ≤ β i.succ then (1 : ℝ) else 0) -
          if a ≤ β i.castSucc then 1 else 0) * f (x.step (β i.succ)) := by
    funext a
    have e1 (h : ¬a ≤ β (Fin.last n)) : f (x.step a) = 0 := by
      rw [(hx a).trans <| le_antisymm (iSup₂_le fun i hi =>
        absurd (hi.trans (hβ.monotone (Fin.le_last i))) h) bot_le, h0]
    have e2 (h : a ≤ β 0) : x.step a = ⊤ := by rw [eq_top_iff, ← top]; exact x.anti h
    have hs : ((if a ≤ β (Fin.last n) then (1 : ℝ) else 0) - if a ≤ β 0 then 1 else 0) *
        f (x.step a) = ∑ i : Fin n, ((if a ≤ β i.succ then (1 : ℝ) else 0) -
          if a ≤ β i.castSucc then 1 else 0) * f (x.step (β i.succ)) := by
      rw [← sum_fin_successive_sub fun i => if a ≤ β i then (1 : ℝ) else 0, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : a ≤ β i.castSucc
      · simp [h1, h1.trans (hβ.monotone (Fin.castSucc_le_succ i))]
      by_cases h2 : a ≤ β i.succ
      · congr 2
        refine le_antisymm ((hx a).trans_le (iSup₂_le fun j hj => x.anti (hβ.monotone ?_)))
          (x.anti h2)
        by_contra hj'
        exact h1 (hj.trans (hβ.monotone (Fin.le_castSucc_iff.2 (not_le.1 hj'))))
      · simp [h1, h2]
    rw [← hs]
    have := hβ.monotone (Fin.zero_le (Fin.last n))
    clear hs hx
    split_ifs <;> simp [*] <;> linarith
  rw [filtration_degree_eq_integral_2 (integrable_step_sub_indicator_1 h0 fin), key,
    integral_add ((integral_indicator_sub_indicator _ _).1.mul_const _)
      (integrable_finsetSum _ fun i _ => (integral_indicator_sub_indicator _ _).1.mul_const _),
    integral_finsetSum _ fun i _ => (integral_indicator_sub_indicator _ _).1.mul_const _]
  simp only [integral_mul_const, (integral_indicator_sub_indicator _ _).2, sub_zero]

private theorem lintegral_weighted_measure_le (x : Mri_100 L) {g : ℝ → ℝ} (hm : Measurable g) (symmetric_shear_conjugation : ∀ a, 0 ≤ g a)
    (hg : ∀ a, g a ^ (2 : ℝ) ≤ a ^ 2) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * x.exists_computable_theta_level.real {a | t ≤ g a}) ≤ ENNReal.ofReal (isi_100 x ^ 2) := by
  calc _ ≤ ENNReal.ofReal 2 * ∫⁻ t in Ioi 0,
        x.exists_computable_theta_level {a | t ≤ g a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) := by
        rw [setLIntegral_congr_fun measurableSet_Ioi
          (g := fun t => x.exists_computable_theta_level {a | t ≤ g a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1))) fun t ht => by
            dsimp only
            rw [ENNReal.ofReal_mul ht.le, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
              show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]]
        exact le_mul_of_one_le_left (by positivity) (ENNReal.one_le_ofReal.2 (by norm_num))
    _ = ∫⁻ a, ENNReal.ofReal (g a ^ (2 : ℝ)) ∂x.exists_computable_theta_level :=
        (lintegral_rpow_eq_lintegral_meas_le_mul x.exists_computable_theta_level (ae_of_all _ symmetric_shear_conjugation) hm.aemeasurable
          two_pos).symm
    _ ≤ _ := by
        rw [norm_sq_eq_integral_sq, ofReal_integral_eq_lintegral_ofReal (mem_lp_two_id x).integrable_sq
          (ae_of_all _ fun a => sq_nonneg a)]
        exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hg a)

theorem step_value_le_second_moment (x : Mri_100 L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * val (x.step t)) ≤ ENNReal.ofReal (isi_100 x ^ 2) := by
  refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    (lintegral_weighted_measure_le x (by fun_prop) (fun a => le_max_right a 0) fun a => ?_)
  · rw [← measure_ici_eq_step, show {a : ℝ | t ≤ max a 0} = Ici t by ext a; simp [le_max_iff, not_le.2 ht]]
  · rw [Real.rpow_two]; rcases le_total a 0 with h | h <;> simp [h, sq_nonneg]

theorem negative_step_value_le_second_moment (x : Mri_100 L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * (paired_integrals_eq_diagonal L - val (x.step (-t)))) ≤
      ENNReal.ofReal (isi_100 x ^ 2) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ ht.le)) (lintegral_weighted_measure_le x (by fun_prop) (fun a =>
      le_max_right (-a) 0) fun a => ?_)
  · rw [← measure_below_eq_total_sub_step]
    exact measureReal_mono fun a (ha : a < -t) => le_max_of_le_left (by linarith : t ≤ -a)
  · rw [Real.rpow_two]; rcases le_total a 0 with h | h <;> simp [h]

end MeasureDifferentiation
end Ari_102
