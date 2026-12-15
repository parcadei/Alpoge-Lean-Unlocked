module
public import P.ProjectiveDifferentialForm_M39175
public import P.DifferentiableThetaValue_M59562

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem exists_polynomial_fraction_1 {L : Type} [Field L] (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (k : evaluation_field hM ρ) :
    ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  have hle : evaluation_field hM ρ ≤ IntermediateField.adjoin L (Set.range ρ) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  have hrange : Algebra.adjoin L (Set.range ρ) = ρ.range := by
    rw [← AlgHom.coe_range, Algebra.adjoin_eq]
  obtain ⟨r, hr, s, hs, hk⟩ := IntermediateField.mem_adjoin_iff_div.mp (hle k.2)
  rw [hrange] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : ρ Q = 0
  · refine ⟨(0, 1), by simp, ?_⟩
    simp [hk, hQ]
  · exact ⟨(P, Q), hQ, hk⟩

private theorem theta_eval_eq_twisted {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => the_102 M τ z c) P z =
      twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) P z := by
  have h := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P
  simp only [Pi.evalRingHom_apply] at h
  rw [coe_eval₂Hom, h]
  simp only [twisted_theta_evaluation, Equiv.refl_apply, one_mul]
  rfl

private theorem continuous_twisted_theta_evaluation {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (P : MvPolynomial (Der_100 g M) L) :
    Continuous (twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) P) := by
  have hθ : Continuous fun z : Fin g → ℂ =>
      fun c : Der_100 g M => (1 : ℂ) * the_102 M τ z ((Equiv.refl _) c) :=
    continuous_pi fun c => continuous_const.mul
      (ComplexDifferentialRank.differentiable_theta_value hτ.2 c).continuous
  have h : twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) P =
      fun z => eval (fun c => (1 : ℂ) * the_102 M τ z ((Equiv.refl _) c)) (map i P) := by
    funext z
    exact eval₂_eq_eval_map _ _ _
  rw [h]
  exact (continuous_eval _).comp hθ

theorem eq_zero_of_ae_eval_eq_zero : projective_arithmetic_polynomial_condition := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hcone k hk
  have hex := exists_polynomial_fraction_1 hM ρ k
  obtain ⟨hQ, h_arg_2084⟩ := hex.choose_spec
  simp only [twisted_period_evaluation, hex, ↓reduceDIte] at hk
  set P := hex.choose.1
  set Q := hex.choose.2
  have hcont : Continuous fun z => twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) P z *
      twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) Q z :=
    (continuous_twisted_theta_evaluation i hτ P).mul (continuous_twisted_theta_evaluation i hτ Q)
  have hae : (fun z => twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) P z *
      twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) Q z) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [hk] with z hz
    rcases div_eq_zero_iff.mp hz with h | h <;> simp [h]
  have house_zero_2 := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hmem : P * Q ∈ period_relation_ideal L i τ M := by
    rw [period_relation_ideal, RingHom.mem_ker]
    funext z
    rw [map_mul, Pi.mul_apply, theta_eval_eq_twisted,
      theta_eval_eq_twisted]
    exact congrFun house_zero_2 z
  rw [period_evaluation_compatible] at hcone
  rw [← hcone, RingHom.mem_ker, map_mul] at hmem
  have hP : ρ P = 0 := (mul_eq_zero.mp hmem).resolve_right hQ
  apply Subtype.ext
  rw [h_arg_2084, hP, zero_div]
  rfl

end w_arith.AbelianHeights_1
