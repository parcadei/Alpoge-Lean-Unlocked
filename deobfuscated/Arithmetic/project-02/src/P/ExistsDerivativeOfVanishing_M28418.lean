import P.CutOutInWeight_M09808
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.SubmoduleNorm

open Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem finite_dimensional_of_bounded_subspace_1 {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V} (h : is_bounded_subspace ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem exists_derivative_of_vanishing {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V} [FiniteDimensional Ω W] {a ε : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hW : ∀ W' ≤ W, weighted_subspace_height ν W' ≤ 0) :
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - weighted_subspace_height ν W ∧ subspace_norm_bound ν U (a + ε) := by
  set S : Set ℝ := {x | ∃ U ≤ W, x = weighted_subspace_height ν U + a * finrank Ω U}
  have eva_108 : S.Nonempty := ⟨_, W, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨a * finrank Ω W, ?_⟩
    rintro x ⟨U, hU, rfl⟩
    have h1 := hW U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith
  have hmax : ∀ U' ≤ W, weighted_subspace_height ν U' + a * finrank Ω U' ≤ sSup S := fun U' hU' =>
    le_csSup hbdd ⟨U', hU', rfl⟩
  obtain ⟨x, ⟨U, hU, rfl⟩, hx⟩ := exists_lt_of_lt_csSup eva_108 (sub_lt_self (sSup S) hε)
  refine ⟨U, hU, ?_, ?_⟩
  · have h1 := hmax W le_rfl
    have h2 := hW U hU
    linarith
  · intro U' hU'
    have h1 := hmax U' (hU'.trans hU)
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    by_cases heq : finrank Ω U' = finrank Ω U
    · have : U' = U := Submodule.eq_of_le_of_finrank_eq hU' heq
      subst this
      simp
    · have hle : finrank Ω U' ≤ finrank Ω U := Submodule.finrank_mono hU'
      have hlt : (finrank Ω U' : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast lt_of_le_of_ne hle heq
      nlinarith

theorem basis_density_of_rank_zero (ν : V → ℝ≥0) : ∀ (n : ℕ) (e : Fin n → V), n = 0 → compact_chart_density_gluing Ω ν e = 1 := by
  rintro n e rfl
  simp [compact_chart_density_gluing]

theorem weighted_subspace_height_bot (hA : ValuationNormMeanHypotheses) (hB : TrivialPolynomialReduction L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) :
    weighted_subspace_height ν (⊥ : Submodule Ω V) = 0 := by
  have hM := hA.mean L Ω t hB
  have h : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [basis_density_of_rank_zero _ _ _ (finrank_bot Ω V), multiplier_one]
    rfl
  unfold weighted_subspace_height
  rw [h]
  exact hM.valuation_extension_condition_77.exists_bounded_local_ideal_expansion

theorem subspace_norm_bound_mono_1 (hA : ValuationNormMeanHypotheses) (hB : TrivialPolynomialReduction L t) {ν ν' : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V}
    {a : ℝ} (hν : is_bounded_subspace ν W) (hν' : is_bounded_subspace ν' W) (hle : ∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) (hN : subspace_norm_bound ν W a) :
    subspace_norm_bound ν' W a := by
  have hD := hA.degree L Ω t hB V V V
  have hM := hA.mean L Ω t hB
  intro W' hW'
  have hsub := hN W' hW'
  obtain ⟨s1, e1⟩ := hD.drop_eq ν ν' W hν hν'
  obtain ⟨s2, e2⟩ := hD.drop_eq ν ν' W' (hD.sub ν W W' hν hW') (hD.sub ν' W W' hν' hW')
  have hmono : mul_volume_ball_le_lintegral_of_circle_average (fun b => drop (ν b) (ν' b) W) ≤ mul_volume_ball_le_lintegral_of_circle_average (fun b => drop (ν b) (ν' b) W') := by
    refine hM.valuation_extension_condition_77.mono hM.both s1 s2 fun b => ?_
    have h := (hA.norm Ω V V b.1).period_pair_comparison (ν b) (ν' b) W W' 1 (hν.1 b) (hν'.1 b) hW' one_pos
      (fun v wed_100 => by rw [one_mul]; exact hle b v wed_100)
    simpa [multiplier_one] using h
  linarith

theorem weighted_height_le_finrank_mul (hA : ValuationNormMeanHypotheses) (hB : TrivialPolynomialReduction L t) {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V}
    (hν : is_bounded_subspace ν W) {a : ℝ} (h : ∀ v ∈ W, v ≠ 0 → bivariate_polynomial_size ν v ≤ a) : weighted_subspace_height ν W ≤ finrank Ω W * a := by
  have hD := hA.degree L Ω t hB V V V
  have := finite_dimensional_of_bounded_subspace_1 hν
  by_cases hW : W = ⊥
  · subst hW
    rw [weighted_subspace_height_bot hA hB, finrank_bot]
    simp
  · have hpos : (0 : ℝ) < finrank Ω W := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
    have key : ∀ ε : ℝ, 0 < ε → weighted_subspace_height ν W / finrank Ω W ≤ a + ε := by
      intro ε hε
      obtain ⟨v, wed_100, height_cons_one_le_sum, hlv⟩ := hD.small ν W ε hν hW hε
      linarith [h v wed_100 height_cons_one_le_sum]
    have h2 : weighted_subspace_height ν W / finrank Ω W ≤ a := le_of_forall_pos_le_add key
    rwa [div_le_iff₀ hpos, mul_comm] at h2

end w_arith.IntermediateFieldIndependence_2.Pair.SubmoduleNorm
