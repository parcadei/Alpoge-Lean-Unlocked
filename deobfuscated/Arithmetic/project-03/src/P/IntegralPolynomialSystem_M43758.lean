module

public import P.PairedThetaEvaluation_M38560
public import P.ContinuousPolynomialEval_M92914

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma eval_coordinate_substitution_1 (𝒢 : SeparatingPolynomialData_1 ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.exists_embedding_tensor_retraction x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, SeparatingPolynomialData_1.exists_embedding_tensor_retraction]

private lemma chart_pair_eval_substitution (𝒢 : SeparatingPolynomialData_1 ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = chart_pair_evaluation E (𝒢.exists_embedding_tensor_retraction x) (eval x q) := by
  rw [chart_pair_evaluation, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.exists_embedding_tensor_retraction x) from
      RingHom.ext fun R => eval_coordinate_substitution_1 𝒢 x R]

private lemma mem_prime_of_vanishes_on_zero_locus [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) :
    q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma chart_pair_polynomial_relation [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : SeparatingPolynomialData_1 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, chart_pair_evaluation E (𝒢.exists_embedding_tensor_retraction x) (x i) = 0) (B : MvPolynomial ι ℂ) :
    ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have uniform_intermediate_valuation_condition_1 : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, h_loc_3361, hE⟩ := hint i
    refine ⟨E, h_loc_3361, ?_⟩
    rw [← Polynomial.aeval_def, uniform_intermediate_valuation_condition_1, Ideal.Quotient.eq_zero_iff_mem]
    refine mem_prime_of_vanishes_on_zero_locus hP _ fun x hx => ?_
    rw [chart_pair_eval_substitution, eval_X]
    exact hE x hx
  have hB : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P B) := by
    induction B using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk P (C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      exact hp.mul (hX i)
  obtain ⟨E, h_loc_3361, hE⟩ := hB
  refine ⟨E, h_loc_3361, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← uniform_intermediate_valuation_condition_1, Polynomial.aeval_def]
  exact hE

private lemma chart_pair_vanishing_criterion [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : SeparatingPolynomialData_1 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, chart_pair_evaluation E (𝒢.exists_embedding_tensor_retraction x) (x i) = 0)
    {B : MvPolynomial ι ℂ} (hB : B ∉ P) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) c ≠ 0 → eval x B ≠ 0 := by
  obtain ⟨E, h_loc_3361, hE⟩ := chart_pair_polynomial_relation hP 𝒢 hint B
  obtain ⟨q, h_loc_5482, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E h_loc_3361.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at h_loc_5482
  have h_loc_17231 : q.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
    rw [h_loc_5482, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hE
    exact (hP.mem_or_mem hE).resolve_left fun h => hB (hP.mem_of_pow_mem _ h)
  refine ⟨q.coeff 0, hq, fun x hx hc h0 => hc ?_⟩
  have h : eval x (q.eval₂ (aeval 𝒢.coord).toRingHom B) = 0 := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx _ h_loc_17231
  rw [chart_pair_eval_substitution, h0, chart_pair_evaluation,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

private def SeparatingPolynomialData_1.modify_separating_data (𝒢 : SeparatingPolynomialData_1 ι d) (c : MvPolynomial (Fin d) ℂ) :
    SeparatingPolynomialData_1 ι d :=
  { 𝒢 with scaled_ball_mean_le_integral := 𝒢.scaled_ball_mean_le_integral * c, auxiliary_variable_polynomial_transform := fun i => Polynomial.C c * 𝒢.auxiliary_variable_polynomial_transform i }

private lemma eval_factors_ne_zero (𝒢 : SeparatingPolynomialData_1 ι d) (c : MvPolynomial (Fin d) ℂ)
    (s : Fin d → ℂ) (hs : eval s (𝒢.modify_separating_data c).scaled_ball_mean_le_integral ≠ 0) :
    eval s 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧ eval s c ≠ 0 := by
  change eval s (𝒢.scaled_ball_mean_le_integral * c) ≠ 0 at hs
  rw [map_mul] at hs
  exact mul_ne_zero_iff.mp hs

private lemma bounded_integral_frame_of_ne_zero {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ}
    (𝒢 : SeparatingPolynomialData_1 ι d) (hG : 𝒢.BoundedIntegralFrame P h) {c : MvPolynomial (Fin d) ℂ}
    (hc : c ≠ 0) : (𝒢.modify_separating_data c).BoundedIntegralFrame P h := by
  obtain ⟨hm, hirr, hD, hind, hint, hF, hnum, hlo_133, hsep⟩ := hG
  refine ⟨hm, hirr, mul_ne_zero hD hc, hind, hint, hF, fun x hx hx0 => ?_,
    fun s y hs hy => hlo_133 s y (eval_factors_ne_zero 𝒢 c s hs).1 hy,
    fun s hs => hsep s (eval_factors_ne_zero 𝒢 c s hs).1⟩
  obtain ⟨hhx, h_ne_zero_1114⟩ := hnum x hx (eval_factors_ne_zero 𝒢 c _ hx0).1
  refine ⟨hhx, fun i => ?_⟩
  change eval (𝒢.exists_embedding_tensor_retraction x) (𝒢.scaled_ball_mean_le_integral * c) * x i =
    chart_pair_evaluation (Polynomial.C c * 𝒢.auxiliary_variable_polynomial_transform i) (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep)
  rw [map_mul, chart_pair_evaluation, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
    Polynomial.eval_C, ← chart_pair_evaluation, ← h_ne_zero_1114 i]
  ring

public theorem integral_polynomial_system : zero_locus_subset_closure_of_nonvanishing := by
  intro ι _ P h d 𝒢 B hP hG hB
  obtain ⟨c, hc, h_loc_13642⟩ := chart_pair_vanishing_criterion hP 𝒢 hG.2.2.2.2.1 hB
  refine (continuous_integral_polynomial_condition ι P h d (𝒢.modify_separating_data c) hP
    (bounded_integral_frame_of_ne_zero 𝒢 hG hc)).trans (closure_mono ?_)
  rintro x ⟨hx, hx0⟩
  obtain ⟨hD, hcx⟩ := eval_factors_ne_zero 𝒢 c _ hx0
  exact ⟨hx, hD, h_loc_13642 x hx hcx⟩

end w_arith.AbelianHeights_1
