module
public import P.ThetaCoordinatePair_M33885

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma eval_hom_derivation_rank_polynomial {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (R : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c w => ε c * the_102 M τ w (σ c)) R z = twisted_theta_evaluation s τ σ ε R z := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; simp [twisted_theta_evaluation]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq]; simp [twisted_theta_evaluation, eval₂_add]
  | mul_X p c hp =>
    rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X']
    simp [twisted_theta_evaluation, eval₂_mul]

private lemma mem_twisted_theta_ideal_iff {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (R : MvPolynomial (Der_100 g M) L) :
    R ∈ twisted_theta_relation_ideal L s τ M σ ε ↔ ∀ z, twisted_theta_evaluation s τ σ ε R z = 0 := by
  rw [twisted_theta_relation_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval_hom_derivation_rank_polynomial, Pi.zero_apply]

private lemma analytic_twisted_theta_evaluation (hAn : matrix_function_bound_1) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (R : MvPolynomial (Der_100 g M) L) :
    AnalyticOnNhd ℂ (twisted_theta_evaluation s τ σ ε R) Set.univ := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : twisted_theta_evaluation s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [twisted_theta_evaluation]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : twisted_theta_evaluation s τ σ ε (p + q) =
        fun z => twisted_theta_evaluation s τ σ ε p z + twisted_theta_evaluation s τ σ ε q z := by
      funext z; simp [twisted_theta_evaluation, eval₂_add]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : twisted_theta_evaluation s τ σ ε (p * X c) =
        fun z => twisted_theta_evaluation s τ σ ε p z * (ε c * the_102 M τ z (σ c)) := by
      funext z; simp [twisted_theta_evaluation, eval₂_mul]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

theorem analytic_subfield_result : number_field_extension_hypothesis := by
  intro hAn h_loc_622 g M L _ F _ _ ρ s τ' σ ε hτ' _ exists_det_difference_representation P Q hQ
  set v := twisted_theta_evaluation s τ' σ ε with wed_100
  have hae : ∀ R, ρ R ≠ 0 → ∀ᵐ z, v R z ≠ 0 := by
    intro R hR
    have eva_108 : ∃ z, v R z ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hR
      rw [← RingHom.mem_ker, exists_det_difference_representation, mem_twisted_theta_ideal_iff]
      exact h
    have h_loc_13536 := h_loc_622 g (v R) (analytic_twisted_theta_evaluation hAn s hτ' σ ε R) eva_108
    rw [ae_iff]
    simpa only [not_not] using h_loc_13536
  have hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨h_monic_37, hPQ⟩ := hex.choose_spec
  set P₀ := hex.choose.1
  set Q₀ := hex.choose.2
  have h_loc_17422 : twisted_period_evaluation s τ' σ ε ρ (ρ P / ρ Q) = fun z => v P₀ z / v Q₀ z := by
    funext z
    simp only [twisted_period_evaluation, hex, ↓reduceDIte]
    rfl
  have h_loc_4251 : ∀ z, v P z * v Q₀ z = v P₀ z * v Q z := by
    have hmem : P * Q₀ - P₀ * Q ∈ twisted_theta_relation_ideal L s τ' M σ ε := by
      rw [← exists_det_difference_representation, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hQ h_monic_37).mp hPQ
    intro z
    have h := (mem_twisted_theta_ideal_iff s τ' σ ε _).mp hmem z
    simp only [wed_100, twisted_theta_evaluation, eval₂_sub, eval₂_mul] at h ⊢
    exact sub_eq_zero.mp h
  have hcont : ∀ R, Continuous (v R) := fun R =>
    continuousOn_univ.mp (analytic_twisted_theta_evaluation hAn s hτ' σ ε R).continuousOn
  set U : Set (Fin g → ℂ) := {z | v Q z ≠ 0 ∧ v Q₀ z ≠ 0} with h_arg_1752
  have hUopen : IsOpen U :=
    (isOpen_ne_fun (hcont Q) continuous_const).inter (isOpen_ne_fun (hcont Q₀) continuous_const)
  have h_mem_2141 : ∀ᵐ z, z ∈ U := (hae Q hQ).and (hae Q₀ h_monic_37)
  have hon : ∀ z ∈ U, twisted_period_evaluation s τ' σ ε ρ (ρ P / ρ Q) z = v P z / v Q z := by
    intro z hz
    rw [h_loc_17422]
    exact (div_eq_div_iff hz.2 hz.1).mpr (h_loc_4251 z).symm
  refine ⟨hae Q hQ, ?_, ?_⟩
  · filter_upwards [h_mem_2141] with z hz
    exact hon z hz
  · filter_upwards [h_mem_2141] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hon w hw

end w_arith.AbelianHeights_1
