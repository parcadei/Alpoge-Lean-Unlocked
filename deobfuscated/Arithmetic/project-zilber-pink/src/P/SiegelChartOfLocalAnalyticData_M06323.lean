module
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem twist_eq_eval {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε P z =
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * the_102 M τ z (σ c)) P z := by
  have h := MvPolynomial.comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * the_102 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
  exact (congrArg (fun φ : MvPolynomial (Der_100 g M) L →+* ℂ => φ P) h).symm

private theorem analytic_on_twisted_theta_evaluation (hAn : matrix_function_bound_1) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (P : MvPolynomial (Der_100 g M) L) :
    AnalyticOnNhd ℂ (twisted_theta_evaluation s τ σ ε P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : twisted_theta_evaluation s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [twisted_theta_evaluation]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : twisted_theta_evaluation s τ σ ε (p + q) =
        fun z => twisted_theta_evaluation s τ σ ε p z + twisted_theta_evaluation s τ σ ε q z := by
      funext z; simp [twisted_theta_evaluation]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : twisted_theta_evaluation s τ σ ε (p * X c) =
        fun z => twisted_theta_evaluation s τ σ ε p z * (ε c * the_102 M τ z (σ c)) := by
      funext z; simp [twisted_theta_evaluation]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

private theorem theta_evaluation_kernel_relation {L : Type} [Field L] {F : Type} [Field F]
    [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : Der_100 g M ≃ Der_100 g M}
    {ε : Der_100 g M → ℂ} (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P Q : MvPolynomial (Der_100 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε P z = twisted_theta_evaluation s τ σ ε Q z := by
  have hmem : P - Q ∈ twisted_theta_relation_ideal L s τ M σ ε := by
    rw [← exists_det_difference_representation, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  have h0 := congrFun (show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * the_102 M τ z (σ c)) (P - Q) = 0 from hmem) z
  rw [twist_eq_eval, twist_eq_eval, ← sub_eq_zero]
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply] using h0

private theorem siegel_chart_of_local_analytic_data (hAn : matrix_function_bound_1) (h_loc_622 : analytic_number_field_condition_2)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {σ : Der_100 g M ≃ Der_100 g M}
    {ε : Der_100 g M → ℂ} (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {Q : MvPolynomial (Der_100 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, twisted_theta_evaluation s τ σ ε Q z ≠ 0 := by
  have hz : ∃ z, twisted_theta_evaluation s τ σ ε Q z ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ
    have hmem : Q ∈ twisted_theta_relation_ideal L s τ M σ ε := by
      show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * the_102 M τ z (σ c)) Q = 0
      funext z
      rw [← twist_eq_eval]
      exact hcon z
    rw [← exists_det_difference_representation, RingHom.mem_ker] at hmem
    exact hmem
  have h_loc_13536 := h_loc_622 g _ (analytic_on_twisted_theta_evaluation hAn s hτ σ ε Q) hz
  exact ae_iff.2 (by simpa only [ne_eq, not_not] using h_loc_13536)

private theorem twisted_theta_analytic_comparison (hAn : matrix_function_bound_1) (h_loc_622 : analytic_number_field_condition_2)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε) :
    ∀ᵐ z, twisted_period_evaluation s τ σ ε ρ (1 : F) z = 1 := by
  have hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ (1 : F) = ρ PQ.1 / ρ PQ.2 := ⟨(1, 1), by simp⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hPQ' : ρ hex.choose.1 = ρ hex.choose.2 := by
    rw [eq_div_iff hQ, one_mul] at hPQ
    exact hPQ.symm
  filter_upwards [siegel_chart_of_local_analytic_data hAn h_loc_622 hτ exists_det_difference_representation hQ] with z hz
  rw [twisted_period_evaluation, dite_eq_left_of_eq_true (eq_true hex),
    theta_evaluation_kernel_relation exists_det_difference_representation hPQ' z, div_self hz]

theorem number_field_measure_bound_3 : arithmetic_measure_condition_1 := by
  intro hAn h_loc_622 g M hM hRI hAlg τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hcone s τ' σ ε hτ' hε exists_det_difference_representation k hk
  obtain ⟨c, hc⟩ := hk
  have h1 := twisted_theta_analytic_comparison hAn h_loc_622 ρ s hτ' σ ε exists_det_difference_representation
  obtain ⟨e, he, eva_108, hsum⟩ := hRI τ hτ L i y hy h_loc_20176 F ρ hcone s τ' σ ε hτ' hε exists_det_difference_representation 2 ![k, 1]
    ![1, -c] (by intro h; simpa using congrFun h 0)
    (by filter_upwards [hc, h1] with z hz h_loc_5124; simp [Fin.sum_univ_two, hz, h_loc_5124])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  have he0 : e 0 ≠ 0 := by
    intro h0
    have h_loc_21736 : e 1 = 0 := by simpa [h0] using hsum
    exact eva_108 (funext (Fin.forall_fin_two.2 ⟨h0, h_loc_21736⟩))
  have h_le_5788 : k = -(e 1) / e 0 := by
    rw [eq_div_iff he0]
    linear_combination hsum
  have halg : IsAlgebraic L k := by
    rw [h_le_5788, div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 (he 1)).neg.mul
      (isAlgebraic_iff_isIntegral.1 (he 0).inv))
  exact hAlg τ hτ L i y hy h_loc_20176 hζ F ρ hcone k halg

end w_arith.AbelianHeights_1
