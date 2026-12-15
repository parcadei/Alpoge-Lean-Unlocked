import P.NormEqThetaDerivativeNorm_M83294
import P.NormPhaseMulCoeff_M43923

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

theorem polynomial_elimination_hypothesis_holds : polynomial_elimination_hypothesis_2 := by
  intro g
  obtain ⟨N, hN⟩ := character_scale_of_relation g one_pos
  refine ⟨4 * (N + matrix_dimension_bound_1 g + 1), by positivity, fun M hM hd => ?_⟩
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have le := Nat.le_of_dvd hM hd
  have hL : matrix_dimension_bound_1 g ≤ M := by omega
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · by_cases h : ∀ i, ¬ (f i).isRight
    · exact ⟨Polynomial.X, Polynomial.monic_X, fun P _ => by simp [theta_polynomial_eq_zero_of_all_left h]⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact mixed_index_estimate hL h₄ f id (by omega) (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩) rfl
        fun s c d P Q k => by rw [mul_add 4, ← mul_assoc 4 2]; exact k.theta_coordinate_value_pow_four_transform f
  · exact mixed_index_estimate hL h₄ (fun i => .inr (f i)) (fun t => .inl (t.elim (.inl true) .inr)) (k := 2)
      (m := g + 1) (by omega) (by omega) (by simp) fun s c d P Q k => k.exists_nearby_value_with_bounded_finset f
  · obtain ⟨S, _, X, h₁, -, s, n, hn, h₂⟩ :=
      hN M (by omega) (even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄))
    rcases Set.eq_empty_or_nonempty {τ : Matrix (Fin g) (Fin g) ℂ | Siegel_1 τ} with e | ⟨Ω, h₀⟩
    · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
    obtain ⟨χ, hχ, ne⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero hM.ne' h₄ h₀
    obtain ⟨ξ, hξ, e, -⟩ := h₂ Ω h₀
    refine polynomial_dependence_on.approximation_of_scaled_pow hn four_ne_zero ((X.exists_nonvanishing_cone_polynomial (by unfold matrix_size_bound_3; omega) (h₁ χ hχ)
      (by positivity) s ⟨ξ, hξ, fun c => ?_⟩ f).transfer MvPolynomial.X fun ⟨τ, c⟩ hτ => ?_)
    · rw [e, theta_value_factorization h₀.1]
      exact mul_ne_zero (exp_ne_zero _) (ne c)
    · obtain ⟨ξ, hξ, e, e'⟩ := h₂ τ hτ
      exact ⟨(ξ, c), hξ, by simp only [e']; ring, fun i => by simp only [e, MvPolynomial.aeval_X]⟩

end NumberFieldEmbeddings_1
