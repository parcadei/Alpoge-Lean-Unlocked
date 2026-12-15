module
public import P.AnalyticMatrixBoundTransfer_M01925

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma eval_theta_polynomial_apply {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => the_102 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, eval₂_add] at *; rw [hp, hq]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, eval₂_mul, eval₂_X] at *; rw [hp]; simp

private lemma period_eval_zero_iff {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} (hρ : period_evaluation_compatible L i τ M F ρ)
    (P : MvPolynomial (Der_100 g M) L) :
    ρ P = 0 ↔ ∀ z, MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P = 0 := by
  rw [← RingHom.mem_ker, hρ, period_relation_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval_theta_polynomial_apply, Pi.zero_apply]

private lemma continuous_theta_eval (hAn : matrix_function_bound_1) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) {L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial (Der_100 g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P := by
  have h : (fun z => MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P) =
      fun z => MvPolynomial.eval (fun c => the_102 M τ z c) (MvPolynomial.map i P) := by
    funext z
    rw [MvPolynomial.eval_map]
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun c => continuousOn_univ.mp (hAn g M τ hτ c).continuousOn)

private lemma theta_evaluation_compatibility (hAn : matrix_function_bound_1) (h_loc_2886 : analytic_number_field_transfer_condition)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {L : Type} [Field L] (i : L →+* ℂ)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (hρ : period_evaluation_compatible L i τ M F ρ) (P₀ Q₀ : MvPolynomial (Der_100 g M) L) :
    ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P₀ / ρ Q₀) =ᶠ[𝓝 z]
      fun w => MvPolynomial.eval₂ i (fun c => the_102 M τ w c) P₀ /
        MvPolynomial.eval₂ i (fun c => the_102 M τ w c) Q₀ := by
  have com_102 : ∀ P w, twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => (1 : ℂ)) P w =
      MvPolynomial.eval₂ i (fun c => the_102 M τ w c) P := by
    intro P w
    simp [twisted_theta_evaluation]
  by_cases h_monic_37 : ρ Q₀ = 0
  · have h0 := (period_eval_zero_iff hρ Q₀).1 h_monic_37
    refine Eventually.of_forall fun z => Eventually.of_forall fun w => ?_
    beta_reduce
    rw [h_monic_37, div_zero, h0 w, div_zero]
    unfold twisted_period_evaluation
    split_ifs with h
    · obtain ⟨hQ, hk⟩ := h.choose_spec
      have hP : ρ h.choose.1 = 0 := (div_eq_zero_iff.mp hk.symm).resolve_right hQ
      rw [com_102, com_102, (period_eval_zero_iff hρ _).1 hP w, zero_div]
    · rfl
  · have hrep : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
        ρ PQ.2 ≠ 0 ∧ ρ P₀ / ρ Q₀ = ρ PQ.1 / ρ PQ.2 := ⟨(P₀, Q₀), h_monic_37, rfl⟩
    obtain ⟨hQ, hk⟩ := hrep.choose_spec
    have h_loc_4251 : ρ (P₀ * hrep.choose.2 - hrep.choose.1 * Q₀) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff h_monic_37 hQ).mp hk
    have hcz := (period_eval_zero_iff hρ _).1 h_loc_4251
    have hnot : ∀ Q, ρ Q ≠ 0 → Q ∉ period_relation_ideal L i τ M := by
      intro Q hQ' hmem
      rw [← hρ, RingHom.mem_ker] at hmem
      exact hQ' hmem
    filter_upwards [h_loc_2886 g M τ hτ L i _ (hnot _ hQ), h_loc_2886 g M τ hτ L i _ (hnot _ h_monic_37)]
      with z hz hz₀
    filter_upwards [(continuous_theta_eval hAn hτ i _).continuousAt.eventually_ne hz,
      (continuous_theta_eval hAn hτ i _).continuousAt.eventually_ne hz₀] with w hw hw₀
    have e := hcz w
    simp only [eval₂_sub, eval₂_mul] at e
    unfold twisted_period_evaluation
    simp only [hrep, ↓reduceDIte, com_102]
    rw [div_eq_div_iff hw hw₀]
    linear_combination -e

private lemma standard_coordinate_ne_zero {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (hg : 0 < g) :
    ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
  intro h0
  have hbot : evaluation_field hM ρ = ⊥ := by
    rw [evaluation_field, IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    have h_loc_23187 : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M)) = 0 := h0
    simp only [h_loc_23187, div_zero]
    exact zero_mem _
  have hmem : ((m.coord ⟨0, hg⟩ : evaluation_field hM ρ) : F) ∈ (⊥ : IntermediateField L F) :=
    hbot ▸ (m.coord ⟨0, hg⟩ : evaluation_field hM ρ).2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  have hxa : (m.coord ⟨0, hg⟩ : evaluation_field hM ρ) =
      algebraMap L (evaluation_field hM ρ) a := Subtype.ext ha.symm
  apply m.isTranscendenceBasis.1.transcendental ⟨0, hg⟩
  show IsAlgebraic L ((m.coord ⟨0, hg⟩ : evaluation_field hM ρ))
  rw [hxa]
  exact isAlgebraic_algebraMap a

private lemma coe_evaluation_coordinate_div {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (hd : ρ (X (standard_derivation_conditions hM)) ≠ 0) (c b : Der_100 g M) :
    ((evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b : evaluation_field hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  rw [IntermediateField.coe_div]
  simp only [evaluation_coordinate, evaluation_coordinate]
  exact div_div_div_cancel_right₀ hd _ _

private lemma analytic_theta_ratio_jacobian (hAn : matrix_function_bound_1) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (b : Der_100 g M) (I : Fin g → Der_100 g M) :
    AnalyticOnNhd ℂ (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
        (Pi.single k 1)).det) {z | the_102 M τ z b ≠ 0} := by
  intro z hz
  have h_loc_576 : ∀ j k : Fin g, AnalyticAt ℂ (fun z =>
      fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
        (Pi.single k 1)) z := by
    intro j k
    have hf : AnalyticOnNhd ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b)
        {z | the_102 M τ z b ≠ 0} :=
      ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
        ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun _ h => h
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).analyticAt _).comp
      (hf.fderiv z hz)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => h_loc_576 (σ j) j)

public theorem analytic_field_extension_estimate : arithmetic_analytic_hypothesis_of_criterion := by
  intro hAn h_loc_2886 h_loc_13004 h_loc_14094 h_loc_1609 g
  obtain ⟨M₁, hM₁, hD⟩ := h_loc_14094 g
  obtain ⟨M₂, hM₂, hR⟩ := h_loc_1609 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm
  obtain ⟨c, hc, h_arg_633⟩ :=
    hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ L i y hy F ρ hρ m hm
  refine ⟨c, hc, fun b I => ?_⟩
  obtain ⟨J, h_arg_2171, h_arg_9452⟩ := h_loc_13004 g M hM τ hτ L i F ρ hρ m
    (fun j => evaluation_coordinate hM ρ (I j) / evaluation_coordinate hM ρ b)
  have dif_105 : ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
        (((evaluation_coordinate hM ρ (I j) / evaluation_coordinate hM ρ b : evaluation_field hM ρ)) : F))
        z (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
          (Pi.single k 1)).det := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      exact Eventually.of_forall fun z => by simp [Matrix.det_isEmpty]
    have hd := standard_coordinate_ne_zero hM ρ m hg
    have szp_100 : ∀ᵐ z, ∀ j, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
        (((evaluation_coordinate hM ρ (I j) / evaluation_coordinate hM ρ b : evaluation_field hM ρ)) : F)
          =ᶠ[𝓝 z] fun z => the_102 M τ z (I j) / the_102 M τ z b := by
      rw [ae_all_iff]
      intro j
      rw [coe_evaluation_coordinate_div hM ρ hd]
      simpa using theta_evaluation_compatibility hAn h_loc_2886 hτ i ρ hρ (X (I j)) (X b)
    filter_upwards [szp_100] with z hz
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv_eq]
  have key : ∀ᵐ z, c * twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
      (((J : evaluation_field hM ρ)) : F) z =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
          (Pi.single k 1)).det := by
    filter_upwards [h_arg_633, h_arg_9452, dif_105] with z h1 h2 h3
    rw [← h3, ← h2, h1, mul_comm]
  refine ⟨J, hR M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ L i y hy F ρ hρ b J
    ⟨fun z => (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
          (Pi.single k 1)).det / c,
      fun z hz => (analytic_theta_ratio_jacobian hAn hτ b I z hz).div_const, ?_⟩, h_arg_2171, key⟩
  filter_upwards [key] with z hz
  rw [← hz, mul_div_cancel_left₀ _ hc]

end w_arith.AbelianHeights_1
