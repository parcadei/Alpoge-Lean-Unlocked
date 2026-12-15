module
public import P.ThetaPolynomialEval_M11391
import P.RealMatrixCondition_M11308
import P.FiniteFourierIdentity_M25033
import P.PolynomialRelationConditionHolds_M70666
import P.ThetaSeriesTermNormBound_M82752
import P.BoundedPolynomialConditionHolds_M81992

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Complex Matrix

variable {g : ℕ}

private def theta_frequency_term (M : ℕ) (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * ∑ j, (k j : ℂ) / M * z j)

private def theta_term_at_scaled_frequency (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private theorem theta_frequency_add (M : ℕ) (k : Fin g → ℤ) (z w : Fin g → ℂ) :
    theta_frequency_term M k (z + w) = theta_frequency_term M k z * theta_frequency_term M k w := by
  unfold theta_frequency_term
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem theta_frequency_term_zero (M : ℕ) (k : Fin g → ℤ) : theta_frequency_term M k 0 = 1 := by
  simp [theta_frequency_term]

private theorem theta_frequency_scaled_real {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Fin g → ℝ) :
    theta_frequency_term M k (fun j => ((M * t j : ℝ) : ℂ)) =
      exp (2 * Real.pi * I * ((∑ j, (k j : ℝ) * t j : ℝ) : ℂ)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold theta_frequency_term
  congr 1
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem theta_frequency_translation {M : ℕ} (hM : 0 < M) (l : ℕ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p k : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_term_at_scaled_frequency M τ p z ^ l * theta_frequency_term M k z =
      exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) *
        theta_frequency_term M (k - ((l * M ^ 2 : ℕ) : ℤ) • p) z := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold theta_term_at_scaled_frequency theta_frequency_term
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  have h : ∀ j, ((k j : ℂ) - (l * M ^ 2) * p j) / M * z j =
      (k j : ℂ) / M * z j - l * (M * p j * z j) := by
    intro j
    field_simp
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem eval_scale_second_bidegree {M j l : ℕ}
    {G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (derivation_bidegree g M) (j, l))
    (x : Der_100 g M ⊕ Der_100 g M → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (derivation_bidegree g M i).2 * x i) G = μ ^ l * eval x G := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (mem_support_iff.mp hd)
  have hl : ∑ i ∈ d.support, (derivation_bidegree g M i).2 * d i = l := by
    have h2 := congrArg Prod.snd hw
    rw [Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum] at h2
    simpa [smul_eq_mul, mul_comm] using h2
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hl]

private theorem theta_polynomial_quasiperiodicity {M j l : ℕ}
    {G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (derivation_bidegree g M) (j, l))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_polynomial_eval M τ G (z + weierstrass_uniformization_point τ (fun j => (M : ℤ) * p j) 0) =
      theta_term_at_scaled_frequency M τ p z ^ l * theta_polynomial_eval M τ G z := by
  unfold theta_polynomial_eval
  change eval (theta_parameter_family M τ _) G = theta_term_at_scaled_frequency M τ p z ^ l * eval (theta_parameter_family M τ z) G
  rw [← eval_scale_second_bidegree hG]
  congr 2
  funext i
  rcases i with c | c
  · simp [theta_parameter_family, derivation_bidegree]
  · simp only [theta_parameter_family, derivation_bidegree, Sum.elim_inr, pow_one]
    rw [real_matrix_condition_1 g M τ z _ 0 c hτ]
    congr 1
    unfold theta_term_at_scaled_frequency
    set n : ℤ := ∑ j, p j * ((c.2 j : ℕ) : ℤ) with hn
    have key : -(Real.pi * I * ((fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ)) ⬝ᵥ
          fun j => z j + ((c.2 j : ℕ) : ℂ) / M) +
        2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) =
        (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) +
          ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        have : IsEmpty (Fin g) := ⟨fun j => (c.2 j).elim0⟩
        simp [dotProduct, hn]
      · have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        simp only [dotProduct, hn]
        push_cast
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero,
          mul_add, Finset.sum_add_distrib]
        field_simp
        ring
    rw [key, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem theta_polynomial_eq_eval (M : ℕ)
    (G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    theta_polynomial_eval M τ G z = eval (level_coordinate_values M τ z) G := by
  simp only [theta_polynomial_eval]
  rfl

private theorem theta_exponent_denominator {M : ℕ} (hM : 0 < M)
    {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ} (n : paired_monomial_index m → Fin g → ℤ) :
    theta_frequency n = fun j => ((∑ s : paired_monomial_index m, if s.1.isRight then
      (M : ℤ) * n s j + ((underlying_derivation_index s).1 j : ℕ) else 0 : ℤ) : ℚ) / M := by
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [theta_frequency, Finset.sum_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · simp only [rational_lattice_coordinate]
    field_simp
  · simp

private theorem coeff_zero_off_frequency_lattice {M : ℕ} (hM : 0 < M)
    (G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) {v : Fin g → ℚ}
    (wed_100 : v ∉ Set.range fun k : Fin g → ℤ => fun j => (k j : ℚ) / M) :
    period_matrix_value_1 G A v = 0 := by
  unfold period_matrix_value_1
  refine Finset.sum_eq_zero fun m _ => ?_
  have : IsEmpty {n : paired_monomial_index m → Fin g → ℤ //
      rational_matrix_of_vectors n = A ∧ theta_frequency n = v} := by
    refine ⟨fun n => wed_100 ⟨fun j => ∑ s : paired_monomial_index m, if s.1.isRight then
      (M : ℤ) * n.1 s j + ((underlying_derivation_index s).1 j : ℕ) else 0, ?_⟩⟩
    exact (theta_exponent_denominator hM n.1).symm.trans n.2.2
  rw [paired_monomial_value, tsum_empty, mul_zero]

private theorem theta_series_absolutely_summable {M : ℕ} (hM : 0 < M)
    (G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    ∃ D : (Fin g → ℤ) → ℂ, ∀ z, Summable (fun k => ‖D k * theta_frequency_term M k z‖) ∧
      HasSum (fun k => D k * theta_frequency_term M k z) (theta_polynomial_eval M τ G z) := by
  classical
  have hE := fun z => polynomial_relation_condition_holds_7 g M bounded_polynomial_condition_holds
    (level_polynomial_condition_holds g M) hM G τ z hτ
  let T : Matrix (Fin g) (Fin g) ℚ → ℂ := fun A =>
    exp (Real.pi * I * ∑ j, ∑ k, (A j k : ℂ) * τ j k)
  let d : (Fin g → ℚ) → ℂ := fun v => ∑' A, period_matrix_value_1 G A v * T A
  let φ : (Fin g → ℤ) → (Fin g → ℚ) := fun k j => (k j : ℚ) / M
  have hsplit : ∀ A v (w : Fin g → ℂ), period_quadratic_phase A v τ w =
      T A * exp (2 * Real.pi * I * ∑ j, (v j : ℂ) * w j) := by
    intro A v w
    simp only [period_quadratic_phase, T, ← Complex.exp_add]
  have h_loc_5339 : ∀ v, Summable fun A => period_matrix_value_1 G A v * T A := by
    intro v
    have h0 := ((Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)).summable_iff.mpr
      (hE 0).1).prod_factor v
    refine Summable.of_norm (h0.congr fun A => ?_)
    simp [hsplit]
  have hinj : Function.Injective φ := by
    intro k k' h
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    funext j
    have := congrFun h j
    simp only [φ, div_left_inj' hM', Int.cast_inj] at this
    exact this
  have house_zero_2 : ∀ v ∉ Set.range φ, d v = 0 := by
    intro v wed_100
    simp [d, coeff_zero_off_frequency_lattice hM G _ wed_100]
  refine ⟨fun k => d (φ k), fun z => ?_⟩
  let F : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ := fun TorsionActionCompatibility =>
    period_matrix_value_1 G TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z
  let ev : (Fin g → ℚ) → ℂ := fun v => exp (2 * Real.pi * I * ∑ j, (v j : ℂ) * z j)
  have h_mem_195 : HasSum (F ∘ Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ))
      (eval (level_coordinate_values M τ z) G) := (Equiv.prodComm _ _).hasSum_iff.mpr (hE z).2
  have h_loc_23042 : Summable ((fun TorsionActionCompatibility => ‖F TorsionActionCompatibility‖) ∘
      Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)) :=
    (Equiv.prodComm _ _).summable_iff.mpr (hE z).1
  have hlo_133 : ∀ v, HasSum (fun A => (F ∘ Equiv.prodComm (Fin g → ℚ)
      (Matrix (Fin g) (Fin g) ℚ)) (v, A)) (d v * ev v) := by
    intro v
    have := (h_loc_5339 v).hasSum.mul_right (ev v)
    convert this using 1
    funext A
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, F, hsplit, ev]
    ring
  have hsum : HasSum (fun v => d v * ev v) (eval (level_coordinate_values M τ z) G) :=
    h_mem_195.prod_fiberwise hlo_133
  have hbound : ∀ v, ‖d v * ev v‖ ≤ ∑' A, ((fun TorsionActionCompatibility => ‖F TorsionActionCompatibility‖) ∘
      Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)) (v, A) := by
    intro v
    rw [← (hlo_133 v).tsum_eq]
    exact norm_tsum_le_tsum_norm (h_loc_23042.prod_factor v)
  have h_loc_10212 : Summable fun v => ‖d v * ev v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound h_loc_23042.prod
  have hcomp : ∀ k, d (φ k) * ev (φ k) = d (φ k) * theta_frequency_term M k z := by
    intro k
    simp only [ev, φ, theta_frequency_term]
    push_cast
    rfl
  constructor
  · have := (hinj.summable_iff (f := fun v => ‖d v * ev v‖)
      (fun v wed_100 => by simp [house_zero_2 v wed_100])).mpr h_loc_10212
    refine this.congr fun k => ?_
    simp only [Function.comp, hcomp]
  · rw [theta_polynomial_eq_eval]
    have := (hinj.hasSum_iff (f := fun v => d v * ev v)
      (fun v wed_100 => by simp [house_zero_2 v wed_100])).mpr hsum
    refine this.congr_fun fun k => ?_
    simp only [Function.comp, hcomp]

private theorem integral_character_unit_interval (n : ℤ) :
    ∫ x in Set.Icc (0 : ℝ) 1, exp (2 * Real.pi * I * n * x) = if n = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hn
  · subst hn; simp
  · have hc : (2 * Real.pi * I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, hn]
    rw [integral_exp_mul_complex hc]
    have h1 : exp (2 * Real.pi * I * n) = 1 := by
      convert exp_int_mul_two_pi_mul_I n using 2
      ring
    simp [h1]

private theorem integral_character_unit_cube_1 (n : Fin g → ℤ) :
    ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
      exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * x j) = if n = 0 then 1 else 0 := by
  have height_bound_prod : ∀ x : Fin g → ℝ, exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * x j) =
      ∏ j, exp (2 * Real.pi * I * n j * x j) := by
    intro x
    rw [← Complex.exp_sum, Finset.mul_sum]
    exact congrArg exp (Finset.sum_congr rfl fun j _ => by ring)
  simp_rw [height_bound_prod]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun j (x : ℝ) => exp (2 * Real.pi * I * n j * x))]
  simp_rw [integral_character_unit_interval]
  split_ifs with hn
  · subst hn; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj)

private theorem fourier_coeff_eq_series_coeff {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ℂ}
    {D : (Fin g → ℤ) → ℂ}
    (hD : ∀ z, Summable (fun k => ‖D k * theta_frequency_term M k z‖) ∧
      HasSum (fun k => D k * theta_frequency_term M k z) (f z))
    (m : Fin g → ℤ) : fourier_coefficient_at_scale M f m = D m := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hDs : Summable fun k => ‖D k‖ := by
    simpa [theta_frequency_term_zero] using (hD 0).1
  have key : ∀ x : Fin g → ℝ, f (fun i => (M : ℂ) * x i) *
      exp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * x i) =
      ∑' k, D k * exp (2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j) := by
    intro x
    rw [← ((hD fun i => (M : ℂ) * x i).2.mul_right
      (exp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * x i))).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [theta_frequency_term, mul_assoc, ← exp_add]
    congr 2
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    have : ∀ j, (k j : ℂ) / M * (M * x j) = k j * x j := fun j => by field_simp
    simp only [this]
    ring
  unfold fourier_coefficient_at_scale
  simp_rw [key]
  have h_loc_14487 : IsCompact (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hnorm : ∀ k (x : Fin g → ℝ),
      ‖D k * exp (2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j)‖ = ‖D k‖ := by
    intro k x
    have : 2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j =
        ((2 * Real.pi * ∑ j, ((k - m) j : ℝ) * x j : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [norm_mul, this, norm_exp_ofReal_mul_I, mul_one]
  rw [← integral_tsum_of_summable_integral_norm]
  · simp_rw [integral_const_mul, integral_character_unit_cube_1, sub_eq_zero]
    simp
  · intro k
    exact ContinuousOn.integrableOn_compact h_loc_14487 (by fun_prop)
  · simp_rw [hnorm, integral_const, smul_eq_mul]
    exact hDs.mul_left _

private theorem theta_fourier_translation_relation {M l : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} {D : (Fin g → ℤ) → ℂ}
    (hD : ∀ z, Summable (fun k => ‖D k * theta_frequency_term M k z‖) ∧
      HasSum (fun k => D k * theta_frequency_term M k z) (f z))
    (p : Fin g → ℤ)
    (hf : ∀ z, f (z + weierstrass_uniformization_point τ (fun j => (M : ℤ) * p j) 0) =
      theta_term_at_scaled_frequency M τ p z ^ l * f z)
    (k : Fin g → ℤ) :
    D k * theta_frequency_term M k (weierstrass_uniformization_point τ (fun j => (M : ℤ) * p j) 0) =
      exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) *
        D (k + ((l * M ^ 2 : ℕ) : ℤ) • p) := by
  classical
  set w := weierstrass_uniformization_point τ (fun j => (M : ℤ) * p j) 0 with hw
  set κ := exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) with hκ
  set N : ℤ := ((l * M ^ 2 : ℕ) : ℤ) with hN
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight (N • p)
  have h_loc_22266 : Summable (fun k => ‖D k‖) := by
    simpa [theta_frequency_term_zero] using (hD 0).1
  have h_loc_16943 : Summable (fun k => ‖D (k + N • p)‖) :=
    (e.summable_iff.mpr h_loc_22266 : _)
  set c : (Fin g → ℤ) → ℂ := fun k => D k * theta_frequency_term M k w - κ * D (k + N • p) with hc
  have hcs : Summable (fun k => ‖c k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hD w).1.add (h_loc_16943.mul_left ‖κ‖))
    calc ‖c k‖ ≤ ‖D k * theta_frequency_term M k w‖ + ‖κ * D (k + N • p)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_mul κ]
  have h_loc_20671 : ∀ x : Fin g → ℂ, HasSum (fun k => c k * theta_frequency_term M k x) 0 := by
    intro x
    have h1 : HasSum (fun k => D k * theta_frequency_term M k w * theta_frequency_term M k x) (f (x + w)) := by
      convert (hD (x + w)).2 using 1
      funext k
      rw [theta_frequency_add]
      ring
    have h2 : HasSum (fun k => κ * D (k + N • p) * theta_frequency_term M k x) (f (x + w)) := by
      have h := (hD x).2.mul_left (theta_term_at_scaled_frequency M τ p x ^ l)
      rw [← hf x] at h
      have h' := (e.hasSum_iff).mpr h
      convert h' using 1
      funext k
      simp only [Function.comp_apply, e, Equiv.coe_addRight]
      rw [mul_left_comm, theta_frequency_translation hM, add_sub_cancel_right]
      ring
    convert h1.sub h2 using 1
    · funext k
      simp only [hc]
      ring
    · simp
  have house_zero_2 := finite_fourier_identity (Fin g) c hcs (fun t => by
    convert h_loc_20671 (fun j => ((M * t j : ℝ) : ℂ)) using 1
    funext n
    rw [theta_frequency_scaled_real hM])
  have hk := congrFun house_zero_2 k
  simp only [hc, Pi.zero_apply] at hk
  exact sub_eq_zero.mp hk

public theorem polynomial_measure_condition_holds_3 : polynomial_measure_condition_5 := by
  intro g M j l G τ hM hl hG hτ hc
  obtain ⟨D, hD⟩ := theta_series_absolutely_summable hM G hτ
  have h_loc_16179 : ∀ m, fourier_coefficient_at_scale M (theta_polynomial_eval M τ G) m = D m :=
    fourier_coeff_eq_series_coeff hM hD
  have hN : (0 : ℤ) < ((l * M ^ 2 : ℕ) : ℤ) := by
    have : 0 < l * M ^ 2 := Nat.mul_pos (by omega) (pow_pos hM 2)
    exact_mod_cast this
  have height_bound_scaled_monomial : ∀ k : Fin g → ℤ, (∀ i, 0 ≤ k i ∧ k i < ((l * M ^ 2 : ℕ) : ℤ)) → D k = 0 := by
    intro k hk
    have h := congrFun hc (fun i => ⟨(k i).toNat, by have := hk i; omega⟩)
    simp only [derivation_polynomial_values, Pi.zero_apply] at h
    rw [← h_loc_16179 k, ← h]
    congr 1
    funext i
    simp [Int.toNat_of_nonneg (hk i).1]
  have szp_100 : ∀ k, D k = 0 := by
    intro k
    set N : ℤ := ((l * M ^ 2 : ℕ) : ℤ) with h_loc_22791
    have h := theta_fourier_translation_relation (l := l) hM hD (fun i => -(k i / N))
      (theta_polynomial_quasiperiodicity hG hτ.1 _) k
    rw [height_bound_scaled_monomial (k + N • fun i => -(k i / N)) (fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · have := Int.emod_nonneg (k i) hN.ne'
        rw [Int.emod_def] at this
        linarith
      · have := Int.emod_lt_of_pos (k i) hN
        rw [Int.emod_def] at this
        linarith)] at h
    rw [mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by unfold theta_frequency_term; exact exp_ne_zero _)
  funext z
  have h0 : HasSum (fun k => D k * theta_frequency_term M k z) 0 := by
    simp only [szp_100, zero_mul]
    exact hasSum_zero
  exact (hD z).2.unique h0

end w_arith.AbelianHeights_1
