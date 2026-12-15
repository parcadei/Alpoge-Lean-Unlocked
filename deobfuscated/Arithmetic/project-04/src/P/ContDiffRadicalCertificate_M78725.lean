import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.ExistsEmbeddingTensorRetraction_M73876
import P.ExistsEmbeddingTensorRetraction_M89577
import P.IntegrableOnUnitBall_M43547
import P.ContDiffRadicalCertificate_M19624
import P.ContinuousComplexCoordinateFunction_M71822

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.AnalyticDerivativeSeries

open w_arith.Hyperbolic_1.MultivariatePolynomialMeasure w_arith.Hyperbolic_1.Log_1.HyperbolicPolynomials

variable {N n R P : ℕ}

private theorem eval_homogeneous_zero_left {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous (d + 1)) :
    MvPolynomial.eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  exact hp.coeff_eq_zero (by simp)

private theorem cont_diff_polynomial_eval_2 {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ) :
    ContDiff ℝ ∞ fun w : ι → ℂ => MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℂ i)

private theorem cont_diff_radical_certificate : ContDiff ℝ ∞ (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  have : (exists_bounded_radical_certificate : Space_1 N → ℝ) = fun v => ∑ i, ‖v i‖ ^ 2 := rfl
  rw [this]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem eq_zero_of_energy_eq_zero {y : Space_1 N} (h : exists_bounded_radical_certificate y = 0) : y = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖y i‖).1 h
  funext i
  simpa using this i (Finset.mem_univ i)

private theorem cont_diff_at_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (fun x => star (f x)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

private theorem two_le_infinity : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private theorem smooth_polynomial_matrix_entry (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space_1 N} (hy : y ≠ 0)
    (i k : Fin R) : ContDiffAt ℝ ∞ (fun y : Space_1 N => eval_polynomial_matrix c y i k) y := by
  have hn : exists_bounded_radical_certificate y ≠ 0 := fun h => hy (eq_zero_of_energy_eq_zero h)
  have combine_arithmetic_bounds : ContDiffAt ℝ ∞ (fun y : Space_1 N => fun q : Fin N × Fin N => y q.1 * star (y q.2) / (exists_bounded_radical_certificate y : ℂ)) y := by
    rw [contDiffAt_pi]
    intro q
    have h1 : ContDiffAt ℝ ∞ (fun y : Space_1 N => y q.1 * star (y q.2)) y :=
      (contDiff_apply ℝ ℂ q.1).contDiffAt.mul (cont_diff_at_star (contDiff_apply ℝ ℂ q.2).contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun y : Space_1 N => (((exists_bounded_radical_certificate y)⁻¹ : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (cont_diff_radical_certificate.contDiffAt.inv hn)
    have h3 : (fun y : Space_1 N => y q.1 * star (y q.2) / (exists_bounded_radical_certificate y : ℂ)) =
        fun y : Space_1 N => y q.1 * star (y q.2) * (((exists_bounded_radical_certificate y)⁻¹ : ℝ) : ℂ) := by
      funext y
      simp [div_eq_mul_inv]
    rw [h3]
    exact h1.mul h2
  exact (cont_diff_polynomial_eval_2 (c i k)).contDiffAt.comp y combine_arithmetic_bounds

private def polynomial_frame_matrix_1 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) (ℓ : Fin (n + 1) → Space_1 P) :
    Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => ℓ a.succ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)

private def polynomial_tuple_bound (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (p : Space_1 N × (Fin (n + 1) → Space_1 P)) : ℝ :=
  exists_bounded_radical_certificate p.1 ^ β * ((polynomial_frame_matrix_1 σ p.1 p.2).conjTranspose * eval_polynomial_matrix c p.1 * polynomial_frame_matrix_1 σ p.1 p.2).trace.re

private theorem twice_differentiable_polynomial (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {p : Space_1 N × (Fin (n + 1) → Space_1 P)}
    (hp : p.1 ≠ 0) : ContDiffAt ℝ 2 (polynomial_tuple_bound σ c β) p := by
  have hS : ∀ i a, ContDiffAt ℝ 2 (fun p : Space_1 N × (Fin (n + 1) → Space_1 P) => polynomial_frame_matrix_1 σ p.1 p.2 i a) p := by
    intro i a
    simp only [polynomial_frame_matrix_1, Matrix.of_apply, dotProduct]
    exact ContDiffAt.sum fun l _ =>
      (((contDiff_apply ℝ ℂ l).comp ((contDiff_apply ℝ (Space_1 P) a.succ).comp contDiff_snd)).mul
        ((cont_diff_polynomial_eval_2 (σ i l)).comp contDiff_fst)).contDiffAt.of_le two_le_infinity
  have hC : ∀ i k, ContDiffAt ℝ 2 (fun p : Space_1 N × (Fin (n + 1) → Space_1 P) => eval_polynomial_matrix c p.1 i k) p :=
    fun i k => ((smooth_polynomial_matrix_entry c hp i k).comp p contDiffAt_fst).of_le two_le_infinity
  have trace_bound_of_entry_bounds : ContDiffAt ℝ 2 (fun p : Space_1 N × (Fin (n + 1) → Space_1 P) =>
      ((polynomial_frame_matrix_1 σ p.1 p.2).conjTranspose * eval_polynomial_matrix c p.1 * polynomial_frame_matrix_1 σ p.1 p.2).trace) p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (cont_diff_at_star (hS i a)).mul (hC i k)).mul (hS k a)
  exact ((cont_diff_radical_certificate.comp contDiff_fst).contDiffAt.of_le two_le_infinity).pow β |>.mul
    (Complex.reCLM.contDiff.contDiffAt.comp p trace_bound_of_entry_bounds)

private theorem integrable_norm_deriv_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    fun z hz => ((hf z hz).deriv.continuousAt.norm.pow 2).continuousWithinAt).mono_set ball_subset_closedBall

private theorem double_sum_sq_le_card_mul_sum_sq (y : Fin n → Fin n → ℝ) :
    (∑ a, ∑ j, y a j) ^ 2 ≤ (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by
  calc (∑ a, ∑ j, y a j) ^ 2 ≤ n * ∑ a, (∑ j, y a j) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ∑ j, y a j)
    _ ≤ n * ∑ a, (n * ∑ j, y a j ^ 2) := by
        gcongr with a
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => y a j)
    _ = (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by rw [← Finset.mul_sum]; ring

theorem exists_uniform_analytic_threshold (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) (C : Pair N n)
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (T : ℝ) :
    ∃ T', ∀ (X : ℂ → Space_1 N) (c : ℂ → Fin n → Space_1 C.R) (L : ℂ → Fin (n + 1) → Space_1 C.P)
      (U : ℂ → Fin n → Fin n → ℂ), C.complex_coordinate_family_condition_1 T X c L → (∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1) →
      AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ sphere (0 : ℂ) 1,
        (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (polynomial_pairing_matrix C.value h L X z)) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
        exists_bounded_radical_certificate (X z) ^ β * exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix C.value h L X z)) w ≤ exists_bounded_radical_certificate ((Matrix.of (U z)).mulVec w)) →
      analytic_growth_bound T' (transform_section_component U c) := by
  classical
  set K : Set (Space_1 N × (Fin (n + 1) → Space_1 C.P)) :=
    {p | ‖p.1‖ ≤ T ∧ ‖p.2‖ ≤ T ∧ ∑ a, p.2 0 a * MvPolynomial.eval p.1 (C.euler a) = 1}
  have hK0 : ∀ p ∈ K, p.1 ≠ 0 := by
    rintro p ⟨-, -, hp⟩ h0
    rw [h0] at hp
    simp only [eval_homogeneous_zero_left (C.degrees.2.2 _), mul_zero, Finset.sum_const_zero] at hp
    exact zero_ne_one hp
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : Continuous fun p : Space_1 N × (Fin (n + 1) → Space_1 C.P) => ‖p.1‖ := continuous_norm.comp continuous_fst
      have h2 : Continuous fun p : Space_1 N × (Fin (n + 1) → Space_1 C.P) => ‖p.2‖ := continuous_norm.comp continuous_snd
      have h3 : Continuous fun p : Space_1 N × (Fin (n + 1) → Space_1 C.P) =>
          ∑ a, p.2 0 a * MvPolynomial.eval p.1 (C.euler a) :=
        continuous_finsetSum _ fun a _ => by
          have he := (cont_diff_polynomial_eval_2 (C.euler a)).continuous
          fun_prop
      exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        (isClosed_eq h3 continuous_const))
    · refine isBounded_iff_forall_norm_le.2 ⟨T, fun p hp => ?_⟩
      rw [Prod.norm_def]
      exact max_le hp.1 hp.2.1
  have eval2_smul_of_is_homogeneous : ∀ p ∈ K, ContDiffAt ℝ 2 (polynomial_tuple_bound C.value h β) p := fun p hp =>
    twice_differentiable_polynomial C.value h β (hK0 p hp)
  obtain ⟨M₀, h_loc_3537⟩ := hKc.exists_bound_of_continuousOn (f := polynomial_tuple_bound C.value h β)
    fun p hp => (eval2_smul_of_is_homogeneous p hp).continuousAt.continuousWithinAt
  obtain ⟨c₀, hc₀, h_loc_17017⟩ := AnalyticContinuation_2.exists_uniform_analytic_disc_bound hL hKc eval2_smul_of_is_homogeneous
  set M := Real.sqrt (max M₀ 0)
  refine ⟨max (n * M * T) (2 * T ^ 2 * (n * n) * (c₀ * (2 * T)) + 2 * n ^ 2 * M ^ 2 * T), ?_⟩
  intro X c L U hX hX1 hU h_subset_144 hle
  have hT : 0 ≤ T := (norm_nonneg _).trans (hX.2.1.2.1 0 (by simp))
  have valuation_product_bound : ∀ z ∈ closedBall (0 : ℂ) 1, (X z, L z) ∈ K := by
    intro z hz
    refine ⟨hX.2.1.2.1 z hz, hX.2.2.2.2.1 z hz, ?_⟩
    have hd := (hX.1 z hz).2 0 0
    simpa [Pair.specialization_at_marked_point, dotProduct] using hd
  have h_mem_2052 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, AnalyticAt ℂ (fun t => U t j a) z := fun z hz j a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU z hz) j) a
  have h_le_6021 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, AnalyticAt ℂ (fun t => c t a) z := fun z hz a =>
    analyticAt_pi_iff.1 (hX.2.2.1.1 z hz) a
  have h_loc_23103 : ∀ z, ((Matrix.of (U z)).conjTranspose * Matrix.of (U z)).trace.re = ∑ a, ∑ j, ‖U z j a‖ ^ 2 := by
    intro z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have hlo_166 : ∀ z, polynomial_tuple_bound C.value h β (X z, L z) =
      exists_bounded_radical_certificate (X z) ^ β * (Matrix.of (polynomial_pairing_matrix C.value h L X z)).trace.re := fun z => rfl
  have h_loc_16330 : ∀ z ∈ sphere (0 : ℂ) 1, ∑ a, ∑ j, ‖U z j a‖ ^ 2 = polynomial_tuple_bound C.value h β (X z, L z) := by
    intro z hz
    rw [hlo_166, hX1 z hz, one_pow, one_mul, ← h_subset_144 z hz, h_loc_23103]
  have h_mem_1589 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, ‖U z j a‖ ≤ M := by
    intro z hz j a
    have hd : DiffContOnCl ℂ (fun t => U t j a) (ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact fun t ht => (h_mem_2052 t ht j a).differentiableAt.differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun t ht => ?_)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 : ‖U t j a‖ ^ 2 ≤ ∑ a, ∑ j, ‖U t j a‖ ^ 2 :=
      calc ‖U t j a‖ ^ 2 ≤ ∑ j, ‖U t j a‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ‖U t j a‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ j, ‖U t j a‖ ^ 2) (fun a _ => by positivity)
            (Finset.mem_univ a)
    have h2 : ∑ a, ∑ j, ‖U t j a‖ ^ 2 ≤ max M₀ 0 := by
      have := h_loc_3537 _ (valuation_product_bound t (sphere_subset_closedBall ht))
      rw [Real.norm_eq_abs] at this
      rw [h_loc_16330 t ht]
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans h2))
  have first_period_eq : 0 ≤ M := Real.sqrt_nonneg _
  have hb : AnalyticOnNhd ℂ (transform_section_component U c) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun j => ?_
    show AnalyticAt ℂ (fun t => ∑ a, U t j a • c t a) z
    exact Finset.analyticAt_fun_sum _ fun a _ => (h_mem_2052 z hz j a).smul (h_le_6021 z hz a)
  have admissible_forms_criterion : ∀ z ∈ closedBall (0 : ℂ) 1, ‖transform_section_component U c z‖ ≤ n * M * T := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    calc ‖transform_section_component U c z j‖ ≤ ∑ a, ‖U z j a • c z a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin n, M * T := Finset.sum_le_sum fun a _ => by
          rw [norm_smul]
          exact mul_le_mul (h_mem_1589 z hz j a) ((norm_le_pi_norm (c z) a).trans (hX.2.2.1.2.1 z hz)) (norm_nonneg _) first_period_eq
      _ = n * M * T := by simp [Finset.sum_const, mul_assoc]
  set e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  set F : ℂ → Space_1 (n * n) := fun t m => U t (e m).1 (e m).2 with h_loc_13165
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F z := fun z hz =>
    analyticAt_pi_iff.2 fun m => h_mem_2052 z hz _ _
  have exists_chain_preimage : ∀ f : Fin n → Fin n → ℝ, ∑ m, f (e m).1 (e m).2 = ∑ a, ∑ j, f j a := by
    intro f
    rw [e.sum_comp (fun p => f p.1 p.2), Fintype.sum_prod_type, Finset.sum_comm]
  have h_loc_22214 : ∀ t, exists_bounded_radical_certificate (F t) = ∑ a, ∑ j, ‖U t j a‖ ^ 2 := fun t => exists_chain_preimage fun j a => ‖U t j a‖ ^ 2
  have h_loc_10630 : ∀ z ∈ closedBall (0 : ℂ) 1,
      exists_bounded_radical_certificate (deriv F z) = ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖ ^ 2 := by
    intro z hz
    rw [deriv_pi fun m => (h_mem_2052 z hz _ _).differentiableAt]
    exact exists_chain_preimage fun j a => ‖deriv (fun t => U t j a) z‖ ^ 2
  set g : ℂ → Space_1 N × (Fin (n + 1) → Space_1 C.P) := fun t => (X t, L t) with h_arg_11927
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := fun z hz => (hX.2.1.1 z hz).prod (hX.2.2.2.1 z hz)
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => exists_bounded_radical_certificate (F t)) z := fun z hz =>
    (cont_diff_radical_certificate.contDiffAt.of_le two_le_infinity).comp z ((hF z hz).contDiffAt.restrict_scalars ℝ)
  have hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => polynomial_tuple_bound C.value h β (g t)) z := fun z hz =>
    (eval2_smul_of_is_homogeneous _ (valuation_product_bound z hz)).comp z ((hg z hz).contDiffAt.restrict_scalars ℝ)
  have h_loc_13741 : ∀ z a, exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix C.value h L X z)) (Pi.single a 1) =
      (Matrix.of (polynomial_pairing_matrix C.value h L X z) a a).re := by
    intro z a
    simp [exists_hermitian_quadratic_potential, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h_cont_63 : ∀ z a, exists_bounded_radical_certificate ((Matrix.of (U z)).mulVec (Pi.single a 1)) = ∑ j, ‖U z j a‖ ^ 2 := by
    intro z a
    simp [exists_bounded_radical_certificate, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hwu : ∀ z ∈ ball (0 : ℂ) 1, polynomial_tuple_bound C.value h β (g z) ≤ exists_bounded_radical_certificate (F z) := by
    intro z hz
    rw [h_arg_11927, hlo_166, h_loc_22214, Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Matrix.diag_apply, ← h_loc_13741, ← h_cont_63]
    exact hle z (ball_subset_closedBall hz) _
  have hI := ContinuousDerivative_6.ball_boundary_comparison hG hu hw hwu fun z hz => by rw [h_loc_22214]; exact h_loc_16330 z hz
  have h_loc_21518 := h_loc_17017 g hg valuation_product_bound
  have hgd : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ 2 * T := by
    have h_loc_15161 := integrable_norm_deriv_sq hX.2.1.1
    have h_loc_11844 := integrable_norm_deriv_sq hX.2.2.2.1
    have hp : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 := by
      intro z hz
      have hz' := ball_subset_closedBall hz
      have hd : deriv g z = (deriv X z, deriv L z) :=
        ((hX.2.1.1 z hz').differentiableAt.hasDerivAt.prodMk (hX.2.2.2.1 z hz').differentiableAt.hasDerivAt).deriv
      rw [hd, Prod.norm_def]
      rcases le_total ‖deriv X z‖ ‖deriv L z‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖deriv X z‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖deriv L z‖]
    have h_le_3843 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := h_loc_15161.add h_loc_11844
    calc ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) :=
          setIntegral_mono_on (integrable_norm_deriv_sq hg) h_le_3843 measurableSet_ball hp
      _ = (∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2 :=
          integral_add h_loc_15161 h_loc_11844
      _ ≤ T + T := add_le_add hX.2.1.2.2 hX.2.2.2.2.2
      _ = 2 * T := by ring
  have dimension_eq_1 : ∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv F z) ≤ c₀ * (2 * T) := by
    rw [setIntegral_congr_fun measurableSet_ball fun z hz =>
      (AnalyticContinuation_2.derivative_comp_certificate hL (hF z (ball_subset_closedBall hz))).symm]
    exact hI.trans (h_loc_21518.trans (mul_le_mul_of_nonneg_left hgd hc₀))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (transform_section_component U c) z‖ ^ 2 ≤
      2 * T ^ 2 * (n * n) * exists_bounded_radical_certificate (deriv F z) + 2 * n ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h_le_2249 : HasDerivAt c (deriv c z) z := (hX.2.2.1.1 z hz').differentiableAt.hasDerivAt
    have hd : HasDerivAt (transform_section_component U c)
        (fun j => ∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a)) z := by
      refine hasDerivAt_pi.2 fun j => ?_
      exact HasDerivAt.fun_sum fun a _ =>
        ((h_mem_2052 z hz' j a).differentiableAt.hasDerivAt).smul (hasDerivAt_pi.1 h_le_2249 a)
    rw [hd.deriv]
    set D := ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖
    have hD0 : 0 ≤ D := by positivity
    have hj : ∀ j, ‖∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a)‖ ≤
        n * M * ‖deriv c z‖ + T * D := by
      intro j
      calc _ ≤ ∑ a, ‖U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a‖ := norm_sum_le _ _
        _ ≤ ∑ a, (M * ‖deriv c z‖ + T * ‖deriv (fun t => U t j a) z‖) := Finset.sum_le_sum fun a _ => by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]
              exact mul_le_mul (h_mem_1589 z hz' j a) (norm_le_pi_norm _ a) (norm_nonneg _) first_period_eq
            · rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (c z) a).trans (hX.2.2.1.2.1 z hz'))
                (norm_nonneg _)
        _ = n * M * ‖deriv c z‖ + T * ∑ a, ‖deriv (fun t => U t j a) z‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ ≤ n * M * ‖deriv c z‖ + T * D := by
            have hs : ∑ a, ‖deriv (fun t => U t j a) z‖ ≤ D := Finset.sum_le_sum fun a _ =>
              Finset.single_le_sum (f := fun j => ‖deriv (fun t => U t j a) z‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_univ j)
            nlinarith [mul_le_mul_of_nonneg_left hs hT]
    have hnorm : ‖(fun j => ∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a) :
        Fin n → Space_1 C.R)‖ ≤ n * M * ‖deriv c z‖ + T * D :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hj
    have h_le_1414 : D ^ 2 ≤ (n * n : ℝ) * exists_bounded_radical_certificate (deriv F z) := by
      rw [h_loc_10630 z hz']
      exact double_sum_sq_le_card_mul_sum_sq fun a j => ‖deriv (fun t => U t j a) z‖
    have h2 := mul_le_mul_of_nonneg_left h_le_1414 (by positivity : (0 : ℝ) ≤ 2 * T ^ 2)
    calc _ ≤ (n * M * ‖deriv c z‖ + T * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * (T ^ 2 * D ^ 2) + 2 * (n ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) := by
          nlinarith [sq_nonneg (n * M * ‖deriv c z‖ - T * D)]
      _ ≤ _ := by nlinarith
  have hA := (AnalyticDerivative_10.integrable_deriv_sq_unit_ball (fun z hz => hF z hz)).const_mul (2 * T ^ 2 * (n * n : ℝ))
  have hB := (integrable_norm_deriv_sq hX.2.2.1.1).const_mul (2 * (n : ℝ) ^ 2 * M ^ 2)
  have hI2 : ∫ z in ball (0 : ℂ) 1, (2 * T ^ 2 * (n * n : ℝ) * exists_bounded_radical_certificate (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) = 2 * T ^ 2 * (n * n : ℝ) * (∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv F z)) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 := by
    rw [integral_add hA hB]
    rw [integral_const_mul, integral_const_mul]
  refine ⟨hb, fun z hz => (admissible_forms_criterion z hz).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have hAB : IntegrableOn (fun z => 2 * T ^ 2 * (n * n : ℝ) * exists_bounded_radical_certificate (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) (ball 0 1) := hA.add hB
  refine (setIntegral_mono_on (integrable_norm_deriv_sq hb) hAB measurableSet_ball exists_ad_nilpotent_eigenvector_of_row_pairings).trans ?_
  rw [hI2]
  have h1 : 0 ≤ 2 * T ^ 2 * (n * n : ℝ) := by positivity
  have h2 : 0 ≤ 2 * (n : ℝ) ^ 2 * M ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left dimension_eq_1 h1) (mul_le_mul_of_nonneg_left hX.2.2.1.2.2 h2)

end w_arith.Hyperbolic_1.Log_1.AnalyticDerivativeSeries
