module
public import P.AnalyticArithmeticReduction_M46089

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma theta_eval_hom_apply {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => the_102 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma continuous_theta_polynomial_eval (hAn : matrix_function_bound_1) {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (P : MvPolynomial (Der_100 g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P := by
  have hθ : ∀ c, Continuous fun z => the_102 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hθ c)

private lemma kernel_eq_untwisted_theta_ideal {L : Type} [Field L] {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
    (hρ : period_evaluation_compatible L i τ M F ρ) :
    RingHom.ker ρ = twisted_theta_relation_ideal L i τ M (Equiv.refl _) (fun _ => 1) := by
  rw [hρ]
  simp only [period_relation_ideal, twisted_theta_relation_ideal, one_mul, Equiv.refl_apply]

private lemma theta_relation_kernel_criterion (hAn : matrix_function_bound_1) (h_loc_2886 : analytic_number_field_transfer_condition) (hM : 0 < M)
    {L : Type} [Field L] (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
    (hρ : period_evaluation_compatible L i τ M F ρ) (h0 : ρ (X (standard_derivation_conditions hM)) ≠ 0)
    (c : Der_100 g M) :
    ∃ Q : MvPolynomial (Der_100 g M) L,
      (Continuous fun z => MvPolynomial.eval₂ i (fun c => the_102 M τ z c) Q) ∧
      (∀ᵐ z, MvPolynomial.eval₂ i (fun c => the_102 M τ z c) Q ≠ 0) ∧
      ∀ z, MvPolynomial.eval₂ i (fun c => the_102 M τ z c) Q ≠ 0 →
        the_102 M τ z (standard_derivation_conditions hM) ≠ 0 →
        twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
            (ρ (X c) / ρ (X (standard_derivation_conditions hM))) z =
          the_102 M τ z c / the_102 M τ z (standard_derivation_conditions hM) := by
  have hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X (standard_derivation_conditions hM)) = ρ PQ.1 / ρ PQ.2 :=
    ⟨(X c, X (standard_derivation_conditions hM)), h0, rfl⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have h_loc_10945 : hex.choose.2 ∉ period_relation_ideal L i τ M := by
    rw [← hρ]; exact fun h => hQ (RingHom.mem_ker.mp h)
  have hrel : X c * hex.choose.2 - hex.choose.1 * X (standard_derivation_conditions hM) ∈
      period_relation_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff h0 hQ).mp hPQ
  refine ⟨hex.choose.2, continuous_theta_polynomial_eval hAn i hτ _, h_loc_2886 g M τ hτ L i _ h_loc_10945,
    fun z hQz h_arg_14480 => ?_⟩
  have hz := congrFun (RingHom.mem_ker.mp hrel) z
  rw [theta_eval_hom_apply] at hz
  simp only [eval₂_sub, eval₂_mul, eval₂_X] at hz
  simp only [twisted_period_evaluation, hex, ↓reduceDIte]
  simp only [twisted_theta_evaluation, one_mul, Equiv.refl_apply]
  rw [div_eq_div_iff hQz h_arg_14480]
  exact (sub_eq_zero.mp hz).symm

theorem continuous_extension_criterion : core_hypothesis_16 := by
  intro h_loc_1609 h_loc_3615 hAn h_loc_2886 h_loc_392 h_loc_13004 g
  obtain ⟨M₁, hM₁, hS⟩ := h_loc_3615 g
  obtain ⟨M₂, hM₂, hI⟩ := h_loc_392 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  have exists_det_difference_representation := kernel_eq_untwisted_theta_ideal hρ
  have hnorm : ∀ c : Der_100 g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => by simp
  have hsep := hS M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy F ρ hρ i τ
    (Equiv.refl _) (fun _ => 1) hτ hnorm exists_det_difference_representation
  obtain ⟨c, hc⟩ := h_loc_1609 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m hτ hnorm exists_det_difference_representation hsep hm
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have house_zero_2 : ∀ r : Fin g → evaluation_field hM ρ, ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
        ((r j : evaluation_field hM ρ) : F)) z (Pi.single k 1)).det = 0 := by
    intro r
    obtain ⟨J, -, blo_104⟩ := h_loc_13004 g M hM τ hτ L i F ρ hρ m r
    filter_upwards [blo_104, hc] with z hz hcz
    rw [← hz, hcz, mul_zero]
  by_cases h0 : ρ (X (standard_derivation_conditions hM)) = 0
  · have hg : g = 0 := by
      by_contra hg
      have hbot : evaluation_field hM ρ ≤ ⊥ := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨c, rfl⟩
        have h_loc_23187 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
        simp only [h_loc_23187, div_zero, SetLike.mem_coe]
        exact zero_mem _
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
        (hbot (m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : evaluation_field hM ρ).2)
      apply m.isTranscendenceBasis.1.transcendental ⟨0, Nat.pos_of_ne_zero hg⟩
      have hk : ((m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : evaluation_field hM ρ)) =
          algebraMap L (evaluation_field hM ρ) a := Subtype.ext ha.symm
      rw [hk]
      exact isAlgebraic_algebraMap a
    have : IsEmpty (Fin g) := by rw [hg]; infer_instance
    obtain ⟨z, -, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) (ae_restrict_of_ae (house_zero_2 isEmptyElim))
    simp [Matrix.det_isEmpty] at hz
  have hθ : ∀ c, Continuous fun z => the_102 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, the_102 M τ z₀ (standard_derivation_conditions hM) ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    apply h0
    have hX : X (standard_derivation_conditions hM) ∈ RingHom.ker ρ := by
      rw [hρ, period_relation_ideal, RingHom.mem_ker]
      funext z
      rw [theta_eval_hom_apply]
      simpa using szp_100 z
    exact RingHom.mem_ker.mp hX
  obtain ⟨I, hI⟩ :=
    hI M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ (standard_derivation_conditions hM) z₀ hz₀
  choose Q one_sub_commutes_ad h_ne_zero_860 hQ using fun j => theta_relation_kernel_criterion hAn h_loc_2886 hM i hτ hρ h0 (I j)
  have h_loc_1476 : ContinuousAt (fun z => (Matrix.of fun j k : Fin g => fderiv ℂ
      (fun z => the_102 M τ z (I j) / the_102 M τ z (standard_derivation_conditions hM)) z
        (Pi.single k 1)).det) z₀ := by
    have h_loc_21243 : ContinuousAt (fun z => Matrix.of fun j k : Fin g => fderiv ℂ
        (fun z => the_102 M τ z (I j) / the_102 M τ z (standard_derivation_conditions hM)) z
          (Pi.single k 1)) z₀ :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
        (((hAn g M τ hτ (I j) z₀ (Set.mem_univ _)).fun_div
          (hAn g M τ hτ _ z₀ (Set.mem_univ _)) hz₀).fderiv.continuousAt).clm_apply
          continuousAt_const
    exact continuous_id.matrix_det.continuousAt.comp h_loc_21243
  obtain ⟨U, hU, hUo, h_mem_1780⟩ :=
    eventually_nhds_iff.1 (((hθ _).continuousAt.eventually_ne hz₀).and (h_loc_1476.eventually_ne hI))
  obtain ⟨z, h_loc_11508, h_arg_2326, h_loc_12673⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hUo.measure_ne_zero volume ⟨z₀, h_mem_1780⟩)
    (ae_restrict_of_ae ((house_zero_2 fun j => evaluation_coordinate hM ρ (I j)).and (ae_all_iff.2 h_ne_zero_860)))
  obtain ⟨h_loc_8439, hDz⟩ := hU z h_loc_11508
  refine hDz (Eq.trans ?_ h_arg_2326)
  congr 1
  ext j k
  simp only [Matrix.of_apply]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((hθ _).continuousAt.eventually_ne h_loc_8439).and
    ((one_sub_commutes_ad j).continuousAt.eventually_ne (h_loc_12673 j))] with w hw
  exact (hQ j w hw.2 hw.1).symm

end w_arith.AbelianHeights_1
