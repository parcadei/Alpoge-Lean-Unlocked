module
public import P.ComplexLatticeVector_M94780

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def matrix_contraction (u : Fin g → ℂ) : (Fin g → Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, (Real.pi * I * u i * u j) •
    ((ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj i))

private lemma theta_form_eq_sum (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    matrix_contraction u τ = ∑ i, ∑ j, Real.pi * I * u i * u j * τ i j := by
  simp [matrix_contraction]

private lemma quadratic_phase_eq_dot_product (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    Real.pi * I * (u ⬝ᵥ Matrix.of τ *ᵥ u) = matrix_contraction u τ := by
  rw [theta_form_eq_sum]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma eval_matrix_quadratic_poly (u : Fin g → ℂ) (D : Matrix (Fin g) (Fin g) ℂ) :
    eval u (matrix_quadratic_poly D) = matrix_contraction u (Matrix.of.symm D) := by
  rw [theta_form_eq_sum]
  simp only [matrix_quadratic_poly, map_mul, map_sum, eval_C, eval_X, Finset.mul_sum,
    Matrix.of_symm_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def theta_linear_term {M : ℕ} (c : Der_100 g M) (u : Fin g → ℂ) : ℂ :=
  2 * Real.pi * I * (u ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)

private lemma theta_summand_eq_exp_phase (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Fin g → Fin g → ℂ)
    (c : Der_100 g M) (n : Fin g → ℤ) :
    polynomial_theta_summand M P (Matrix.of τ) c n = eval (complex_lattice_vector_2 c n) P *
      exp (matrix_contraction (complex_lattice_vector_2 c n) τ + theta_linear_term c (complex_lattice_vector_2 c n)) := by
  rw [polynomial_theta_summand, quadratic_phase_eq_dot_product, theta_linear_term]

private lemma theta_summand_mul (M : ℕ) (P Q : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Der_100 g M) (n : Fin g → ℤ) :
    polynomial_theta_summand M (P * Q) τ c n =
      eval (complex_lattice_vector_2 c n) Q * polynomial_theta_summand M P τ c n := by
  simp only [polynomial_theta_summand, eval_mul]
  ring

private lemma has_fderiv_at_theta_summand_1 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : Der_100 g M)
    (n : Fin g → ℤ) (τ : Fin g → Fin g → ℂ) :
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => polynomial_theta_summand M P (Matrix.of τ) c n)
      (polynomial_theta_summand M P (Matrix.of τ) c n • matrix_contraction (complex_lattice_vector_2 c n)) τ := by
  simp_rw [theta_summand_eq_exp_phase]
  have := (((matrix_contraction (complex_lattice_vector_2 c n)).hasFDerivAt (x := τ)).add_const
    (theta_linear_term c (complex_lattice_vector_2 c n))).cexp.const_mul (eval (complex_lattice_vector_2 c n) P)
  convert this using 1
  rw [smul_smul]

private lemma norm_quadratic_phase_le (u : Fin g → ℂ) :
    ‖matrix_contraction u‖ ≤ ∑ i, ∑ j, Real.pi * ‖u i * u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun τ => ?_
  rw [theta_form_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hτ : ‖τ i j‖ ≤ ‖τ‖ := (norm_le_pi_norm (τ i) j).trans (norm_le_pi_norm τ i)
  calc ‖(Real.pi : ℂ) * I * u i * u j * τ i j‖ = Real.pi * ‖u i * u j‖ * ‖τ i j‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        ring
    _ ≤ Real.pi * ‖u i * u j‖ * ‖τ‖ := by gcongr

private lemma norm_theta_derivative_le_sum (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) (n : Fin g → ℤ) :
    ‖polynomial_theta_summand M P τ c n • matrix_contraction (complex_lattice_vector_2 c n)‖ ≤
      ∑ i, ∑ j, Real.pi * ‖polynomial_theta_summand M (P * (X i * X j)) τ c n‖ := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_quadratic_phase_le _) (norm_nonneg _)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum, theta_summand_mul, norm_mul, eval_mul, eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma theta_summand_derivative (hS : differential_chart_condition) (M : ℕ)
    (P : MvPolynomial (Fin g) ℂ) (c : Der_100 g M) (τ₀ : Fin g → Fin g → ℂ)
    (h_loc_6163 : Matrix.of τ₀ ∈ period_matrix_set g) :
    Summable (fun n =>
      polynomial_theta_summand M P (Matrix.of τ₀) c n • matrix_contraction (complex_lattice_vector_2 c n)) ∧
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => period_polynomial_value M P (Matrix.of τ) c)
      (∑' n, polynomial_theta_summand M P (Matrix.of τ₀) c n • matrix_contraction (complex_lattice_vector_2 c n))
      τ₀ := by
  obtain ⟨U, hU, b, hb, h_subset_15⟩ := hS g M P (Matrix.of τ₀) h_loc_6163
  choose V hV w hw hwV using fun i j : Fin g => hS g M (P * (X i * X j)) (Matrix.of τ₀) h_loc_6163
  have h_loc_9962 : Continuous (Matrix.of : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ) :=
    continuous_id
  have exi_115 : ∀ᶠ τ in 𝓝 τ₀, Matrix.of τ ∈ U ∧ ∀ i j, Matrix.of τ ∈ V i j :=
    (h_loc_9962.tendsto τ₀).eventually (Filter.Eventually.and hU
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hV i j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 exi_115
  have hu : Summable fun n => ∑ i, ∑ j, Real.pi * w i j n :=
    summable_sum fun i _ => summable_sum fun j _ => (hw i j).mul_left _
  have hf' : ∀ n τ, τ ∈ Metric.ball τ₀ ε →
      ‖polynomial_theta_summand M P (Matrix.of τ) c n • matrix_contraction (complex_lattice_vector_2 c n)‖ ≤
        ∑ i, ∑ j, Real.pi * w i j n :=
    fun n τ hτ => (norm_theta_derivative_le_sum M P (Matrix.of τ) c n).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwV i j _ ((hball τ hτ).2 i j) c n) Real.pi_pos.le)
  have h₀ : τ₀ ∈ Metric.ball τ₀ ε := Metric.mem_ball_self hε
  refine ⟨hu.of_norm_bounded fun n => hf' n τ₀ h₀, ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball τ₀ ε).isPreconnected (fun n τ _ => has_fderiv_at_theta_summand_1 M P c n τ) hf' h₀
    (hb.of_norm_bounded fun n => h_subset_15 _ (hball τ₀ h₀).1 c n) h₀

public theorem theta_differentiability : continuous_derivative_condition_13 := by
  intro hS g M P c
  have hD : ∀ τ ∈ period_matrix_set g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => period_polynomial_value M P (τ + t • D) c)
        (period_polynomial_value M (P * matrix_quadratic_poly D) τ c) 0 := by
    intro τ hτ D
    have hτ' : Matrix.of (Matrix.of.symm τ) ∈ period_matrix_set g := by simpa using hτ
    obtain ⟨hsum, hF⟩ := theta_summand_derivative hS M P c _ hτ'
    have h_loc_17868 : HasDerivAt (fun t : ℂ => Matrix.of.symm τ + t • Matrix.of.symm D)
        (Matrix.of.symm D) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm D)).const_add
        (Matrix.of.symm τ)
    have hcomp := hF.comp_hasDerivAt_of_eq (x := (0 : ℂ)) h_loc_17868 (by simp)
    have com_102 := ((ContinuousLinearMap.apply ℂ ℂ (Matrix.of.symm D)).hasSum
      hsum.hasSum).tsum_eq
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul]
      at com_102
    rw [← com_102] at hcomp
    convert hcomp using 1
    · funext t
      simp only [Function.comp_apply]
      congr 1
    · unfold period_polynomial_value
      refine tsum_congr fun n => ?_
      rw [theta_summand_mul, eval_matrix_quadratic_poly, mul_comm]
      simp
  refine ⟨fun τ hτ D => (hD τ hτ D).differentiableAt, fun τ hτ => ?_, fun τ hτ => ?_, hD⟩
  · have hτ' : Matrix.of (Matrix.of.symm τ) ∈ period_matrix_set g := by simpa using hτ
    have hsymm : Continuous
        (Matrix.of.symm : Matrix (Fin g) (Fin g) ℂ → (Fin g → Fin g → ℂ)) := continuous_id
    have := ((theta_summand_derivative hS M P c _ hτ').2.continuousAt.comp_of_eq
      hsymm.continuousAt rfl).continuousWithinAt (s := period_matrix_set g)
    simpa [Function.comp_def] using this
  · exact (theta_summand_derivative hS M P c τ hτ).2.differentiableAt.differentiableWithinAt

end w_arith.AbelianHeights_1
