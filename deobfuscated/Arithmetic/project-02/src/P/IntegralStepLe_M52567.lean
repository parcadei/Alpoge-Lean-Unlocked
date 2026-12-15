import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace log_lower_bound

open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

theorem radical_certificate_head_tail {n : ℕ} (z : Space_1 (n + 1)) :
    exists_bounded_radical_certificate z = ‖z 0‖ ^ 2 + exists_bounded_radical_certificate (Fin.tail z : Space_1 n) := by
  simp [exists_bounded_radical_certificate, Fin.sum_univ_succ, Fin.tail]

theorem continuous_separable_annihilator {n : ℕ} (a : Space_1 (n + 1)) : Continuous (exists_monic_annihilator_of_commute a) := by
  unfold exists_monic_annihilator_of_commute; fun_prop

theorem analytic_at_separable_annihilator {n : ℕ} (a z : Space_1 (n + 1)) : AnalyticAt ℂ (exists_monic_annihilator_of_commute a) z := by
  have hp : ∀ i : Fin (n + 1), AnalyticAt ℂ (fun w : Space_1 (n + 1) => w i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hs : AnalyticAt ℂ (fun w : Space_1 (n + 1) => ∑ i : Fin n, a i.succ * w i.succ) z := by
    have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) (Finset.univ : Finset (Fin n))
      (f := fun i (w : Space_1 (n + 1)) => a i.succ * w i.succ)
      (fun i _ => analyticAt_const.mul (hp i.succ))
    convert this using 1
    ext w; simp
  exact (hp 0).sub (analyticAt_const.add hs)

theorem norm_sq_le_product_bound {n : ℕ} (a z : Space_1 (n + 1)) :
    ‖exists_monic_annihilator_of_commute a z‖ ^ 2 ≤ (1 + exists_bounded_radical_certificate a) * (1 + exists_bounded_radical_certificate z) := by
  rw [radical_certificate_head_tail a, radical_certificate_head_tail z]
  set p := ‖a 0‖
  set q := ‖z 0‖
  set S := ∑ i : Fin n, ‖a i.succ‖ * ‖z i.succ‖
  set A := exists_bounded_radical_certificate (Fin.tail a : Space_1 n)
  set Z := exists_bounded_radical_certificate (Fin.tail z : Space_1 n)
  have hA : A = ∑ i : Fin n, ‖a i.succ‖ ^ 2 := rfl
  have int_109 : Z = ∑ i : Fin n, ‖z i.succ‖ ^ 2 := rfl
  have hT : ‖exists_monic_annihilator_of_commute a z‖ ≤ q + p + S := by
    unfold exists_monic_annihilator_of_commute
    calc ‖z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)‖
        ≤ ‖z 0‖ + ‖a 0 + ∑ i : Fin n, a i.succ * z i.succ‖ := norm_sub_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ‖∑ i : Fin n, a i.succ * z i.succ‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ * z i.succ‖) := by
          gcongr; exact norm_sum_le _ _
      _ = q + p + S := by simp [S]; ring
  have hCS : S ^ 2 ≤ A * Z := by
    rw [hA, int_109]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h_ne_zero_861 : 0 ≤ A := by rw [hA]; positivity
  have h_diff : 0 ≤ Z := by rw [int_109]; positivity
  have hS0 : 0 ≤ S := by positivity
  have hp0 : 0 ≤ p := norm_nonneg _
  have tan_101 : 0 ≤ q := norm_nonneg _
  set coordinate_row_pairing := Real.sqrt A
  set sZ := Real.sqrt Z
  have hsA : coordinate_row_pairing ^ 2 = A := Real.sq_sqrt h_ne_zero_861
  have h_ne_zero_1119 : sZ ^ 2 = Z := Real.sq_sqrt h_diff
  have h_le_1034 : 0 ≤ coordinate_row_pairing := Real.sqrt_nonneg _
  have h_le_4955 : 0 ≤ sZ := Real.sqrt_nonneg _
  have hS : S ≤ coordinate_row_pairing * sZ := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, hsA, h_ne_zero_1119]; exact hCS
  have h1 : ‖exists_monic_annihilator_of_commute a z‖ ^ 2 ≤ (q + p + coordinate_row_pairing * sZ) ^ 2 := by
    have := norm_nonneg (exists_monic_annihilator_of_commute a z)
    gcongr
    linarith
  rw [← hsA, ← h_ne_zero_1119]
  nlinarith [sq_nonneg (1 - p * q), sq_nonneg (sZ - coordinate_row_pairing * q), sq_nonneg (p * sZ - coordinate_row_pairing)]

theorem filtration_defect_zero_of_shift_le {n : ℕ} (a z : Space_1 (n + 1)) : exists_monic_annihilator_of_commute a z = 0 ↔ exists_map_of_aeval_eq_zero_iff a (Fin.tail z) = z := by
  unfold exists_monic_annihilator_of_commute exists_map_of_aeval_eq_zero_iff
  constructor
  · intro h
    rw [sub_eq_zero] at h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h, Fin.tail]
    · simp [Fin.tail]
  · intro h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero] at h0
    rw [← h0]
    simp [Fin.tail]

theorem differentiable_initial_term {n : ℕ} (a : Space_1 (n + 1)) : Differentiable ℂ (exists_map_of_aeval_eq_zero_iff a) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [exists_map_of_aeval_eq_zero_iff, Fin.cons_zero]; fun_prop
  · simp only [exists_map_of_aeval_eq_zero_iff, Fin.cons_succ]; fun_prop

theorem volume_complex_ball_le (c : ℂ) (ε : ℝ) :
    volume (ball c ε) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) := by
  rcases le_or_gt ε 0 with h | h
  · rw [ball_eq_empty.2 h, measure_empty]; exact zero_le
  · apply le_of_eq
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow h.le,
      mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem integral_step_le {n : ℕ} (a : Space_1 (n + 1)) (G : Space_1 n → ℝ≥0∞) (ε : ℝ) :
    ∫⁻ z in {z | ‖exists_monic_annihilator_of_commute a z‖ < ε}, G (Fin.tail z) ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η := by
  set c : Space_1 n → ℂ := fun η => a 0 + ∑ i : Fin n, a i.succ * η i with hc
  have hmeas : MeasurableSet {z : Space_1 (n + 1) | ‖exists_monic_annihilator_of_commute a z‖ < ε} :=
    (isOpen_lt (continuous_separable_annihilator a).norm continuous_const).measurableSet
  rw [← lintegral_indicator hmeas]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
  let f : ℂ × Space_1 n → ℝ≥0∞ := fun p => (ball (c p.2) ε).indicator (fun _ => G p.2) p.1
  have hf : (fun z => {z | ‖exists_monic_annihilator_of_commute a z‖ < ε}.indicator (fun z => G (Fin.tail z)) z) =
      fun z => f (e z) := by
    funext z
    have he : e z = (z 0, Fin.tail z) := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [he]
    simp only [f, Set.indicator, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, exists_monic_annihilator_of_commute, hc, Fin.tail]
    split_ifs <;> rfl
  rw [hf, hmp.lintegral_comp_emb e.measurableEmbedding f, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  have combine_arithmetic_bounds : ∀ η : Space_1 n,
      ∫⁻ w : ℂ, f (η, w).swap ≤ G η * ENNReal.ofReal (Real.pi * ε ^ 2) := by
    intro η
    simp only [f, Prod.swap]
    rw [lintegral_indicator_const measurableSet_ball]
    gcongr
    exact volume_complex_ball_le _ _
  refine (lintegral_mono combine_arithmetic_bounds).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end log_lower_bound

theorem log_lower_bound : admissible_prime_weights := by
  intro n a
  exact ⟨fun z => ⟨log_lower_bound.analytic_at_separable_annihilator a z, log_lower_bound.norm_sq_le_product_bound a z,
    log_lower_bound.filtration_defect_zero_of_shift_le a z, log_lower_bound.radical_certificate_head_tail z⟩, log_lower_bound.differentiable_initial_term a,
    fun G ε => log_lower_bound.integral_step_le a G ε⟩

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
