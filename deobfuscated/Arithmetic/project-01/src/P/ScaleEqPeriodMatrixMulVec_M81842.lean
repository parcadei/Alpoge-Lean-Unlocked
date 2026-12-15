import P.AutomorphicNormComparison_M64402
import P.ContinuousMatrixSpec_M50149

namespace w_arith.AbelianHeights_1.Dual

open NumberFieldEmbeddings_1 Matrix

namespace number_field_fractional_ideal_condition

variable {g : ℕ}

private def rational_pair_vector (g : ℕ) (q : Fin g ⊕ Fin g → ℚ) : ComplexArithmetic.K.V (Fin g) :=
  (fun i => (q (.inl i) : ℝ), fun i => (q (.inr i) : ℝ))

private theorem scale_eq_period_matrix_mul_vec (τ : Matrix (Fin g) (Fin g) ℂ) : eve_101 τ = ComplexArithmetic.K.eve_101 τ ∘ rational_pair_vector g := by
  funext q
  have hc : ∀ v : Fin g → ℚ, (ComplexArithmetic.K.complex_of_rooted_direction_system fun i => (v i : ℝ)) = fun i => (v i : ℂ) := fun v => by
    funext i
    simp [ComplexArithmetic.K.complex_of_rooted_direction_system]
  simp [Function.comp_def, ComplexArithmetic.K.eve_101, rational_pair_vector, hc, eve_101, fromCols_mulVec]

private theorem coordinate_embedding_injective_1 : Function.Injective (rational_pair_vector g) := by
  intro q q' h
  funext j
  cases j with
  | inl i =>
    have e : ((q (.inl i) : ℚ) : ℝ) = q' (.inl i) := congrFun (congrArg Prod.fst h) i
    exact_mod_cast e
  | inr i =>
    have e : ((q (.inr i) : ℚ) : ℝ) = q' (.inr i) := congrFun (congrArg Prod.snd h) i
    exact_mod_cast e

private theorem coordinate_embedding_dense_range : DenseRange (rational_pair_vector g) := by
  have e : rational_pair_vector g = Homeomorph.sumArrowHomeomorphProdArrow ∘ fun (q : Fin g ⊕ Fin g → ℚ) j => (q j : ℝ) := rfl
  rw [e]
  exact Homeomorph.sumArrowHomeomorphProdArrow.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) Homeomorph.sumArrowHomeomorphProdArrow.continuous

end number_field_fractional_ideal_condition

open number_field_fractional_ideal_condition in
theorem multivariate_polynomial_criterion_21 : core_condition_sigma := by
  intro _ g M hM τ hE hτ
  have T := tor hM hE hτ
  have s : ComplexArithmetic.K.Adj_101 τ := hτ.1
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  have hper : eve_101 τ = P ∘ rational_pair_vector g := by rw [scale_eq_period_matrix_mul_vec, ← hP]
  refine ⟨T.ne, fun z w => (T.inj z w).trans (mem_period_subgroup_iff_2 _), fun σ z => ?_, ?_, ?_, fun c =>
    ⟨differentiable_theta_value s c, continuous_matrix_spec g M τ hτ.1 c⟩⟩
  · have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap base_field ℂ) = algebraMap base_field ℂ := RingHom.ext fun a => σ.commutes a
    obtain ⟨w, c, hc⟩ := T.ofl_100 (y := fun i => σ (the_102 M τ z i)) (fun h => T.ne z (funext fun i =>
      (map_eq_zero_iff σ σ.injective).1 (congrFun h i))) fun p d _ hp => by
        have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap base_field ℂ) (the_102 M τ z) p
        rw [hcomp, hp z, map_zero] at e
        exact e.symm
    exact ⟨w, c, hc⟩
  · rw [hper]
    exact P.surjective.denseRange.comp coordinate_embedding_dense_range P.continuous
  · rw [hper]
    exact P.injective.comp coordinate_embedding_injective_1

end w_arith.AbelianHeights_1.Dual
