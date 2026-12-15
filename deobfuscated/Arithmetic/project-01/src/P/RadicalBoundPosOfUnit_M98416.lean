import P.ExistsEmbeddingTensorRetraction_M73876
import P.RadicalBoundPosOfUnit_M47531

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.AnalyticMap_1

open w_arith.Hyperbolic_1.MultivariatePolynomialMeasure (eval_polynomial_matrix)
open w_arith.Hyperbolic_1.PolynomialMeasure_6 w_arith.Hyperbolic_1.Log_1.HyperbolicPolynomials

variable {N n : ℕ}

private theorem analytic_at_star {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => star (f t)) z := by
  have h := (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf
  convert h using 1
  funext t
  simp

private theorem finite_sum_analytic_at {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  have h := Finset.analyticAt_sum s hf
  simpa [Finset.sum_fn] using h

private theorem analytic_at_mv_polynomial_eval_1 {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem norm_sq_eq_sum_mul_star (y : Space_1 N) : ((exists_bounded_radical_certificate y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [exists_bounded_radical_certificate, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem quadratic_value_smul_eq_sq_mul (a : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (a • y) = ‖a‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem exists_positive_normalizing_scalar {y : Space_1 N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ exists_bounded_radical_certificate (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := radical_bound_pos_of_unit hy
  refine ⟨Real.sqrt (exists_bounded_radical_certificate y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [quadratic_value_smul_eq_sq_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem injective_on_closed_disk {C : Pair N n} {T : ℝ} {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R}
    {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Function.Injective (exists_embedding_tensor_retraction C.value L X z).mulVec := by
  have house_zero_2 : ∀ w : Fin n → ℂ, (exists_embedding_tensor_retraction C.value L X z).mulVec w = 0 → w = 0 := by
    intro w hw
    set ℓ : Space_1 C.P := ∑ a, w a • L z a.succ with h_arg_12439
    have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (C.value i l)) = 0 := by
      intro i
      have hi := congrFun hw i
      simp only [Matrix.mulVec, exists_embedding_tensor_retraction, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      rw [h_arg_12439, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
      rw [← hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dotProduct]
      ring
    funext b
    have h_loc_22623 : ℓ ⬝ᵥ coordinate_representation_binop C.value (X z) (c z b) = 0 := by
      simp only [coordinate_representation_binop, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hℓ i
      simp only [dotProduct] at this
      calc ∑ l, ℓ l * (c z b i * MvPolynomial.eval (X z) (C.value i l))
          = c z b i * ∑ l, ℓ l * MvPolynomial.eval (X z) (C.value i l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have h_loc_16134 : ∀ a, L z a.succ ⬝ᵥ coordinate_representation_binop C.value (X z) (c z b) = if a = b then 1 else 0 := by
      intro a
      have h := (hX.1 z hz).2 a.succ b.succ
      simpa [Pair.specialization_at_marked_point, Fin.succ_inj] using h
    rw [h_arg_12439, sum_dotProduct] at h_loc_22623
    simp only [smul_dotProduct, h_loc_16134, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h_loc_22623
    simpa using h_loc_22623
  intro w w' h
  have := house_zero_2 (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem analytic_family_bound_of_differentiability (h_loc_18719 : analytic_section_differentiability_condition) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.polynomial_cocycle_condition δ φ h) {T : ℝ}
    {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R} {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L) :
    AnalyticOnNhd ℝ (polynomial_pairing_matrix C.value h L X) (sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (polynomial_pairing_matrix C.value h L X z)).PosDef := by
  have h_loc_2332 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have h_le_3234 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have bounded_integral_weighted_coeff : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h_loc_8274 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : Space_1 N →L[ℂ] ℂ).analyticAt _).comp (h_loc_2332 z bounded_integral_weighted_coeff)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : Space_1 C.P →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → Space_1 C.P) →L[ℂ] Space_1 C.P).analyticAt _).comp
          (h_le_3234 z bounded_integral_weighted_coeff))).restrictScalars
    have h_loc_4054 : ∀ i a, AnalyticAt ℝ (fun t => exists_embedding_tensor_retraction C.value L X t i a) z := fun i a => by
      simp only [exists_embedding_tensor_retraction, Matrix.of_apply, dotProduct]
      exact finite_sum_analytic_at _ fun l _ =>
        (hLc _ l).fun_mul (analytic_at_mv_polynomial_eval_1 (g := fun m t => X t m) h_loc_8274 (C.value i l))
    have h_loc_16538 : AnalyticAt ℝ (fun t => ((exists_bounded_radical_certificate (X t) : ℝ) : ℂ)) z := by
      simp only [norm_sq_eq_sum_mul_star]
      exact finite_sum_analytic_at _ fun l _ => (h_loc_8274 l).fun_mul (analytic_at_star (h_loc_8274 l))
    have eva_108 : ((exists_bounded_radical_certificate (X z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (radical_bound_pos_of_unit (hX.1 z bounded_integral_weighted_coeff).1.1).ne'
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((exists_bounded_radical_certificate (X t) : ℝ) : ℂ)) z := fun p =>
      ((h_loc_8274 p.1).fun_mul (analytic_at_star (h_loc_8274 p.2))).fun_div h_loc_16538 eva_108
    have h_loc_16015 : ∀ i k, AnalyticAt ℝ (fun t => eval_polynomial_matrix h (X t) i k) z := by
      intro i k
      have h := analytic_at_mv_polynomial_eval_1 (g := fun p t => X t p.1 * star (X t p.2) / ((exists_bounded_radical_certificate (X t) : ℝ) : ℂ)) exists_ad_nilpotent_eigenvector_of_row_pairings (h i k)
      beta_reduce at h
      unfold eval_polynomial_matrix
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [polynomial_pairing_matrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact finite_sum_analytic_at _ fun k _ =>
      (finite_sum_analytic_at _ fun i _ => (analytic_at_star (h_loc_4054 i a)).fun_mul (h_loc_16015 i k)).fun_mul (h_loc_4054 k b)
  · intro z hz
    have hy : X z ∈ C.homogeneous_system_of_integral_extension := (hX.1 z hz).1
    obtain ⟨r, hr, h_loc_6260⟩ := exists_positive_normalizing_scalar hy.1
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
    have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.homogeneous_system_of_integral_extension := (((h_loc_18719 N n C.toCone).2.2 _ hy).1 _ hr0).1
    have hpos := (hc _ hu h_loc_6260).1
    have h_loc_24499 : eval_polynomial_matrix h (X z) = Matrix.of fun i j =>
        MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (h i j) := by
      rw [← eval_polynomial_matrix_smul h hr0 (X z), matrix_eval_star_eq h h_loc_6260]
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_loc_24499 ▸ hpos) (injective_on_closed_disk hX hz)
    convert hP using 1
    ext a b
    rfl

end w_arith.Hyperbolic_1.Log_1.AnalyticMap_1
