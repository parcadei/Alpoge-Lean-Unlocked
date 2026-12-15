import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsEmbeddingTensorRetraction_M89577

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.AnalyticLocalContinuity

open MultivariatePolynomialMeasure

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

theorem analytic_frame_estimate {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.polynomial_cocycle_condition δ φ e σ c) {T : ℝ} {X : ℂ → Space_1 N}
    {B : ℂ → Fin n → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N} (hX : C.analytic_frame_condition T X B L)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1) :
    AnalyticOnNhd ℝ (polynomial_pairing_matrix σ c L X) (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (polynomial_pairing_matrix σ c L X z)).PosDef := by
  have h_loc_2332 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have h_le_3234 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have bounded_integral_weighted_coeff : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h_loc_8274 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : Space_1 N →L[ℂ] ℂ).analyticAt _).comp (h_loc_2332 z bounded_integral_weighted_coeff)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : Space_1 N →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → Space_1 N) →L[ℂ] Space_1 N).analyticAt _).comp
          (h_le_3234 z bounded_integral_weighted_coeff))).restrictScalars
    have h_loc_4054 : ∀ i a, AnalyticAt ℝ (fun t => exists_embedding_tensor_retraction σ L X t i a) z := fun i a => by
      simp only [exists_embedding_tensor_retraction, Matrix.of_apply, dotProduct]
      exact finite_sum_analytic_at _ fun l _ => (hLc _ l).fun_mul (analytic_at_mv_polynomial_eval_1 (g := fun m t => X t m) h_loc_8274 (σ i l))
    have h_loc_16538 : AnalyticAt ℝ (fun t => ((exists_bounded_radical_certificate (X t) : ℝ) : ℂ)) z := by
      simp only [norm_sq_eq_sum_mul_star]
      exact finite_sum_analytic_at _ fun l _ => (h_loc_8274 l).fun_mul (analytic_at_star (h_loc_8274 l))
    have eva_108 : ((exists_bounded_radical_certificate (X z) : ℝ) : ℂ) ≠ 0 := by simp [h1 z hz]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((exists_bounded_radical_certificate (X t) : ℝ) : ℂ)) z := fun p =>
      ((h_loc_8274 p.1).fun_mul (analytic_at_star (h_loc_8274 p.2))).fun_div h_loc_16538 eva_108
    have h_loc_16015 : ∀ i k, AnalyticAt ℝ (fun t => eval_polynomial_matrix c (X t) i k) z := by
      intro i k
      have h := analytic_at_mv_polynomial_eval_1 (g := fun p t => X t p.1 * star (X t p.2) / ((exists_bounded_radical_certificate (X t) : ℝ) : ℂ)) exists_ad_nilpotent_eigenvector_of_row_pairings (c i k)
      beta_reduce at h
      unfold eval_polynomial_matrix
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [polynomial_pairing_matrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact finite_sum_analytic_at _ fun k _ =>
      (finite_sum_analytic_at _ fun i _ => (analytic_at_star (h_loc_4054 i a)).fun_mul (h_loc_16015 i k)).fun_mul (h_loc_4054 k b)
  · intro z hz
    have bounded_integral_weighted_coeff : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hfr := hX.1 z bounded_integral_weighted_coeff
    obtain ⟨_, hlo_136, hpos, _⟩ := hc.2 (X z) hfr.1.1 (h1 z hz)
    have h_loc_24499 : eval_polynomial_matrix c (X z) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j) := by
      ext i j
      simp [eval_polynomial_matrix, h1 z hz]
    have house_zero_2 : ∀ w : Fin n → ℂ, (exists_embedding_tensor_retraction σ L X z).mulVec w = 0 → w = 0 := by
      intro w hw
      set ℓ : Space_1 N := ∑ a, w a • L z a.succ with h_arg_12439
      have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (σ i l)) = 0 := by
        intro i
        have hi := congrFun hw i
        simp only [Matrix.mulVec, exists_embedding_tensor_retraction, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [h_arg_12439, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul]
        rw [← hi]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [dotProduct]
        ring
      have h_mem_1512 : ∀ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (σ i l)),
          ℓ ⬝ᵥ V = 0 := by
        intro V hV
        induction hV using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hℓ i
        | zero => simp
        | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
        | smul a x _ hx => simp [dotProduct_smul, hx]
      funext b
      have htan : C.HomogeneousOppositeMap (X z) (B z b) := by
        simpa using hfr.1.2.1 b.succ
      have h0 := h_mem_1512 _ (hlo_136 _ htan)
      rw [h_arg_12439, sum_dotProduct] at h0
      have h_loc_16134 : ∀ a, L z a.succ ⬝ᵥ B z b = if a = b then 1 else 0 := by
        intro a
        simpa [Fin.succ_inj] using hfr.2 a.succ b.succ
      simp only [smul_dotProduct, h_loc_16134, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      simpa using h0
    have hinj : Function.Injective (exists_embedding_tensor_retraction σ L X z).mulVec := by
      intro w w' h
      have := house_zero_2 (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
      exact sub_eq_zero.mp this
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_loc_24499 ▸ hpos) hinj
    convert hP using 1
    ext a b
    rfl


end w_arith.Hyperbolic_1.AnalyticLocalContinuity
