import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.uniform_comparison_condition_1.AnalyticDifferential_2

variable {N : ℕ}

theorem analytic_at_real_coordinate {X : ℂ → Space_1 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (i : Fin N) :
    AnalyticAt ℝ (fun t => X t i) z :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt (X z)).comp hX).restrictScalars

theorem real_analytic_star {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => star (f t)) z :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf

theorem analytic_at_re {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).re) z :=
  (Complex.reCLM.analyticAt (f z)).comp hf

theorem analytic_at_im {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).im) z :=
  (Complex.imCLM.analyticAt (f z)).comp hf

theorem norm_sq_eq_sum_re_im_sq (v : Space_1 N) : exists_bounded_radical_certificate v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold exists_bounded_radical_certificate; congr 1; ext i; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem norm_sq_eq_sum_mul_star (v : Space_1 N) : (exists_bounded_radical_certificate v : ℂ) = star v ⬝ᵥ v := by
  unfold exists_bounded_radical_certificate; simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  congr 1; ext i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

theorem analytic_at_real_of_complex_analytic {X : ℂ → Space_1 N} {z : ℂ} (hX : AnalyticAt ℂ X z) : AnalyticAt ℝ (fun t => exists_bounded_radical_certificate (X t)) z := by
  simp only [norm_sq_eq_sum_re_im_sq]
  have : (fun t => ∑ i, ((X t i).re ^ 2 + (X t i).im ^ 2)) = ∑ i, fun t => ((X t i).re ^ 2 + (X t i).im ^ 2) := by
    ext t; simp
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => ((analytic_at_re (analytic_at_real_coordinate hX i)).pow 2).add ((analytic_at_im (analytic_at_real_coordinate hX i)).pow 2)

theorem analytic_at_star_dot {X V : ℂ → Space_1 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hV : AnalyticAt ℂ V z) :
    AnalyticAt ℝ (fun t => star (X t) ⬝ᵥ V t) z := by
  have : (fun t => star (X t) ⬝ᵥ V t) = ∑ i, fun t => star (X t i) * V t i := by
    ext t; simp [dotProduct]
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => (real_analytic_star (analytic_at_real_coordinate hX i)).mul (analytic_at_real_coordinate hV i)

theorem radical_bound_pos_of_unit {v : Space_1 N} (wed_100 : v ≠ 0) : 0 < exists_bounded_radical_certificate v := by
  unfold exists_bounded_radical_certificate
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact wed_100 (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

def analytic_bound_at (f : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop := ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' z ∧ ‖f'‖ ≤ M

theorem analytic_bound_at.mul {f g : ℂ → ℂ} {z : ℂ} {Mf preserves_invariant_tensors : ℝ} (hf : analytic_bound_at f z Mf) (hg : analytic_bound_at g z preserves_invariant_tensors) :
    analytic_bound_at (fun t => f t * g t) z (‖f z‖ * preserves_invariant_tensors + ‖g z‖ * Mf) := by
  obtain ⟨f', hf', exists_extension_matrix_data⟩ := hf
  obtain ⟨g', hg', polynomial_family_relation_of_det_bound⟩ := hg
  refine ⟨f z • g' + g z • f', hf'.mul hg', ?_⟩
  calc ‖f z • g' + g z • f'‖ ≤ ‖f z • g'‖ + ‖g z • f'‖ := norm_add_le _ _
    _ ≤ ‖f z‖ * ‖g'‖ + ‖g z‖ * ‖f'‖ := add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖f z‖ * preserves_invariant_tensors + ‖g z‖ * Mf := by gcongr

theorem analytic_bound_at.conj {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : analytic_bound_at f z M) : analytic_bound_at (fun t => star (f t)) z M := by
  obtain ⟨f', hf', exists_extension_matrix_data⟩ := hf
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp f', ?_, ?_⟩
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf'
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) exists_extension_matrix_data) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.norm_conj]
    exact (f'.le_opNorm h).trans (by gcongr)

theorem analytic_bound_at.pol_100 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} {M : ι → ℝ} (hf : ∀ i ∈ s, analytic_bound_at (f i) z (M i)) :
    analytic_bound_at (fun t => ∑ i ∈ s, f i t) z (∑ i ∈ s, M i) := by
  choose f' hf' exists_extension_matrix_data using hf
  refine ⟨∑ i ∈ s.attach, f' i.1 i.2, ?_, ?_⟩
  · have := HasFDerivAt.sum (u := s.attach) (A := fun i => f i.1) (A' := fun i => f' i.1 i.2)
      (x := z) (fun i _ => hf' i.1 i.2)
    convert this using 1
    ext t; simp only [Finset.sum_apply]; exact (Finset.sum_attach s (fun i => f i t)).symm
  · calc ‖∑ i ∈ s.attach, f' i.1 i.2‖ ≤ ∑ i ∈ s.attach, ‖f' i.1 i.2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s.attach, M i.1 := Finset.sum_le_sum fun i _ => exists_extension_matrix_data i.1 i.2
      _ = ∑ i ∈ s, M i := Finset.sum_attach s M


theorem analytic_bound_at.exi_104 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : analytic_bound_at f z M) (h0 : f z ≠ 0) :
    analytic_bound_at (fun t => (f t)⁻¹) z (M / ‖f z‖ ^ 2) := by
  obtain ⟨f', hf', exists_extension_matrix_data⟩ := hf
  have hd := ((hasFDerivAt_inv h0).restrictScalars ℝ).comp z hf'
  refine ⟨_, hd, ?_⟩
  have hp : 0 < ‖f z‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) exists_extension_matrix_data) hp.le) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_neg, norm_inv, norm_pow]
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((f'.le_opNorm h).trans (by gcongr)) hp.le

theorem analytic_bound_at.apply {X : ℂ → Space_1 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (i : Fin N) :
    analytic_bound_at (fun t => X t i) z ‖deriv X z‖ := by
  have h2 : HasDerivAt (fun t => X t i) (deriv X z i) z := hasDerivAt_pi.mp hX.hasDerivAt i
  refine ⟨_, h2.hasFDerivAt.restrictScalars ℝ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
  rw [mul_comm]; gcongr; exact norm_le_pi_norm (deriv X z) i

theorem analytic_bound_at.derivative_bounds_of_analytic_bound {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : analytic_bound_at f z M) : ‖exists_real_invertible_intertwiner f z 1‖ ≤ M ∧ ‖directional_derivative f z 1‖ ≤ M := by
  obtain ⟨f', hf', exists_extension_matrix_data⟩ := hf
  have h1 : ‖f' 1‖ ≤ M := (f'.le_opNorm 1).trans (by simpa using exists_extension_matrix_data)
  have h2 : ‖f' (I • (1 : ℂ))‖ ≤ M := (f'.le_opNorm _).trans (by simpa using exists_extension_matrix_data)
  unfold exists_real_invertible_intertwiner directional_derivative; rw [hf'.fderiv]
  constructor
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 - I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 + I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith

theorem analytic_bound_at.mono {f : ℂ → ℂ} {z : ℂ} {M M' : ℝ} (hf : analytic_bound_at f z M) (h : M ≤ M') : analytic_bound_at f z M' := by
  obtain ⟨f', hf', exists_extension_matrix_data⟩ := hf; exact ⟨f', hf', exists_extension_matrix_data.trans h⟩

theorem norm_coord_sq_le_energy (v : Space_1 N) : ‖v‖ ^ 2 ≤ exists_bounded_radical_certificate v := by
  have h0 : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (exists_bounded_radical_certificate v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate v) ^ 2 := by gcongr
    _ = exists_bounded_radical_certificate v := Real.sq_sqrt h0

theorem analytic_bound_at.analytic_bound_star_dot {X V : ℂ → Space_1 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (h_loc_732 : ‖X z‖ ≤ T) (h_mem_1980 : ‖V z‖ ≤ T) :
    analytic_bound_at (fun t => ∑ i, star (X t i) * V t i) z (N * T * (‖deriv X z‖ + ‖deriv V z‖)) := by
  refine (analytic_bound_at.pol_100 Finset.univ fun i _ => (analytic_bound_at.apply hX i).conj.mul (analytic_bound_at.apply hV i)).mono ?_
  have : ∀ i ∈ Finset.univ, ‖star (X z i)‖ * ‖deriv V z‖ + ‖V z i‖ * ‖deriv X z‖ ≤
      T * (‖deriv X z‖ + ‖deriv V z‖) := by
    intro i _
    have a1 : ‖star (X z i)‖ ≤ T := by rw [norm_star]; exact (norm_le_pi_norm (X z) i).trans h_loc_732
    have a2 : ‖V z i‖ ≤ T := (norm_le_pi_norm (V z) i).trans h_mem_1980
    nlinarith [norm_nonneg (deriv X z), norm_nonneg (deriv V z)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]; ring

theorem normalized_dot_eq_sum_mul_inv (X V : ℂ → Space_1 N) :
    (fun t => star (X t) ⬝ᵥ V t / (exists_bounded_radical_certificate (X t) : ℂ)) =
      fun t => (∑ i, star (X t i) * V t i) * (∑ i, star (X t i) * X t i)⁻¹ := by
  funext t; rw [norm_sq_eq_sum_mul_star, div_eq_mul_inv]; rfl

theorem analytic_bound_at.analytic_bound_normalized_dot {X V : ℂ → Space_1 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (h_loc_732 : ‖X z‖ ≤ T) (h_mem_1980 : ‖V z‖ ≤ T) (h1 : 1 ≤ T * ‖X z‖) :
    analytic_bound_at (fun t => star (X t) ⬝ᵥ V t / (exists_bounded_radical_certificate (X t) : ℂ)) z
      ((2 * N ^ 2 * T ^ 7 + N * T ^ 3) * (‖deriv X z‖ + ‖deriv V z‖)) := by
  rw [normalized_dot_eq_sum_mul_inv]
  have hT : 0 < T := by
    by_contra h; push Not at h; nlinarith [norm_nonneg (X z)]
  have hρ : (∑ i, star (X z i) * X z i) = (exists_bounded_radical_certificate (X z) : ℂ) := by rw [norm_sq_eq_sum_mul_star]; rfl
  have hn : 1 / T ^ 2 ≤ exists_bounded_radical_certificate (X z) := by
    refine le_trans ?_ (norm_coord_sq_le_energy _)
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (X z)]
  have hnp : 0 < exists_bounded_radical_certificate (X z) := lt_of_lt_of_le (by positivity) hn
  have h_loc_24594 : ‖∑ i, star (X z i) * X z i‖ = exists_bounded_radical_certificate (X z) := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg hnp.le]
  have h_lt_505 : (∑ i, star (X z i) * X z i) ≠ 0 := by
    intro h; rw [h, norm_zero] at h_loc_24594; linarith
  have hu := analytic_bound_at.analytic_bound_star_dot hX hV h_loc_732 h_mem_1980
  have hr := (analytic_bound_at.analytic_bound_star_dot hX hX h_loc_732 h_loc_732).exi_104 h_lt_505
  refine (hu.mul hr).mono ?_
  rw [h_loc_24594, norm_inv, h_loc_24594]
  have h_loc_23147 : ‖∑ i, star (X z i) * V z i‖ ≤ N * T ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖star (X z i) * V z i‖ ≤ T ^ 2 := by
      intro i _
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul ((norm_le_pi_norm (X z) i).trans h_loc_732) ((norm_le_pi_norm (V z) i).trans h_mem_1980)
        (norm_nonneg _) hT.le
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ]
  set a := ‖deriv X z‖
  set b := ‖deriv V z‖
  set ρ := exists_bounded_radical_certificate (X z)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hinv : ρ⁻¹ ≤ T ^ 2 := by
    rw [inv_le_comm₀ hnp (by positivity)]; simpa using hn
  have h_le_5143 : (ρ ^ 2)⁻¹ ≤ T ^ 4 := by
    rw [← inv_pow]; calc (ρ⁻¹) ^ 2 ≤ (T ^ 2) ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : ‖∑ i, star (X z i) * V z i‖ * (N * T * (a + a) / ρ ^ 2) ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) := by
    rw [div_eq_mul_inv]
    have : N * T * (a + a) * (ρ ^ 2)⁻¹ ≤ N * T * (2 * a) * T ^ 4 := by
      rw [two_mul]; exact mul_le_mul_of_nonneg_left h_le_5143 (by positivity)
    exact mul_le_mul h_loc_23147 this (by positivity) (by positivity)
  have e2 : ρ⁻¹ * (N * T * (a + b)) ≤ T ^ 2 * (N * T * (a + b)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  calc _ ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) + T ^ 2 * (N * T * (a + b)) := add_le_add e1 e2
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hN hN) (pow_nonneg hT.le 7), mul_nonneg hN (pow_nonneg hT.le 3)]


theorem integrable_on_norm_deriv_sq_1 {X : ℂ → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
  (((hX.deriv.continuousOn).norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

theorem normalized_pairing_energy_bound (N : ℕ) (T : ℝ) : ∃ C, ∀ (X V : ℂ → Space_1 N), analytic_growth_bound T X → analytic_growth_bound T V →
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) →
    ∫ z in ball (0 : ℂ) 1, ‖exists_real_invertible_intertwiner (fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t)) z 1‖ ^ 2 ≤ C ∧
    ∫ z in ball (0 : ℂ) 1, ‖directional_derivative (fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t)) z 1‖ ^ 2 ≤ C := by
  set K : ℝ := 2 * N ^ 2 * T ^ 7 + N * T ^ 3
  refine ⟨2 * K ^ 2 * (T + T), fun X V hX hV h1 => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ ball (0 : ℂ) 1,
      ‖exists_real_invertible_intertwiner (fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ∧
      ‖directional_derivative (fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hb := (analytic_bound_at.analytic_bound_normalized_dot ((hX.1 z hz').differentiableAt) ((hV.1 z hz').differentiableAt) (hX.2.1 z hz')
      (hV.2.1 z hz') (h1 z hz')).derivative_bounds_of_analytic_bound
    have key : ∀ w : ℝ, 0 ≤ w → w ≤ K * (‖deriv X z‖ + ‖deriv V z‖) →
        w ^ 2 ≤ 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
      intro w hw hwK
      have hK : w ^ 2 ≤ (K * (‖deriv X z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ hw hwK 2
      nlinarith [sq_nonneg (K * (‖deriv X z‖ - ‖deriv V z‖))]
    exact ⟨key _ (norm_nonneg _) hb.1, key _ (norm_nonneg _) hb.2⟩
  have hint : Integrable (fun z => 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((integrable_on_norm_deriv_sq_1 hX.1).add (integrable_on_norm_deriv_sq_1 hV.1)).const_mul _
  have com_102 : ∫ z in ball (0 : ℂ) 1, 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ≤ 2 * K ^ 2 * (T + T) := by
    rw [integral_const_mul, integral_add (integrable_on_norm_deriv_sq_1 hX.1) (integrable_on_norm_deriv_sq_1 hV.1)]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.2.2 hV.2.2) (by positivity)
  constructor
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) com_102
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (exists_ad_nilpotent_eigenvector_of_row_pairings z hz).1)
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) com_102
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (exists_ad_nilpotent_eigenvector_of_row_pairings z hz).2)


theorem normalized_pairing_real_analytic {X V : ℂ → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (h_loc_24386 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) :
    AnalyticOnNhd ℝ (fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => measurable_fiber_integral_sum (X t) (V t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => Real.log (exists_bounded_radical_certificate (X t))) (closedBall 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hn := radical_bound_pos_of_unit (h_loc_24386 z hz)
    exact (analytic_at_star_dot (hX z hz) (hV z hz)).div ((Complex.ofRealCLM.analyticAt _).comp (analytic_at_real_of_complex_analytic (hX z hz)))
      (by exact_mod_cast hn.ne')
  · have hn := radical_bound_pos_of_unit (h_loc_24386 z hz)
    have he : (fun t => measurable_fiber_integral_sum (X t) (V t)) = fun t => (exists_bounded_radical_certificate (X t) * exists_bounded_radical_certificate (V t) -
        ((star (X t) ⬝ᵥ V t).re ^ 2 + (star (X t) ⬝ᵥ V t).im ^ 2)) / exists_bounded_radical_certificate (X t) ^ 2 := by
      funext t; unfold measurable_fiber_integral_sum; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [he]
    have hd := analytic_at_star_dot (hX z hz) (hV z hz)
    exact (((analytic_at_real_of_complex_analytic (hX z hz)).mul (analytic_at_real_of_complex_analytic (hV z hz))).sub (((analytic_at_re hd).pow 2).add ((analytic_at_im hd).pow 2))).div
      ((analytic_at_real_of_complex_analytic (hX z hz)).pow 2) (by positivity)
  · exact AnalyticAt.comp (g := Real.log) (f := fun t => exists_bounded_radical_certificate (X t)) (analyticAt_log (radical_bound_pos_of_unit (h_loc_24386 z hz)))
      (analytic_at_real_of_complex_analytic (hX z hz))

end w_arith.Hyperbolic_1.uniform_comparison_condition_1.AnalyticDifferential_2
