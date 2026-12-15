module
public import P.UniformPolynomialBoundOfGrowth_M76072

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial Corollaries_1.Curves_1

private theorem linear_independent_transcendental_mul {k K : Type} [Field k] [Field K] [Algebra k K] {t s : K}
    (ht : Transcendental k t) (hs : s ≠ 0) : LinearIndependent k ![s, t * s] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have hp : aeval t (C a + C b * X) = 0 := by
    have : (algebraMap k K a + algebraMap k K b * t) * s = 0 := by
      simp only [Algebra.smul_def] at h
      linear_combination h
    simpa [hs] using this
  have h0 : C a + C b * X = 0 := by
    by_contra eva_108
    exact ht ⟨_, eva_108, hp⟩
  exact ⟨by simpa using congr_arg (coeff · 0) h0, by simpa using congr_arg (coeff · 1) h0⟩

theorem polynomial_independence_criterion : field_polynomial_property := by
  intro h_loc_10644 hlo_136 hconst h_loc_17562 k K _ _ _ _ f t y hf exists_weighted_homogeneous_monic_relation orbit_height
  have h_loc_11649 : IsCurveFunctionField k K := hconst k K f t y hf (by omega) orbit_height
  have hy2 : y ^ 2 = aeval t f := by
    have := orbit_height.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have hy : y ≠ 0 := by
    rintro rfl
    have eq_zero_of_rat_mul_integral : f ≠ 0 := by
      rintro rfl
      simp at exists_weighted_homogeneous_monic_relation
    exact orbit_height.transcendental ⟨f, eq_zero_of_rat_mul_integral, by rw [← hy2]; ring⟩
  obtain ⟨hr₁, hr₂⟩ := h_loc_17562 k K f t y hf exists_weighted_homogeneous_monic_relation hy2 hy
  obtain ⟨𝓑, rfl, -⟩ := h_loc_10644 k K h_loc_11649 t orbit_height.transcendental
  obtain ⟨-, hsub, -, -, hbij⟩ := hlo_136 k K 𝓑
  let L : K →ₗ[k] Ω[K⁄k] :=
    (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K 𝓑.t)).restrictScalars k
  have hle : joint_arithmetic_bounds k K ≤ (Submodule.span k (Set.range 𝓑.s)).map L := by
    intro ω hω
    obtain ⟨s, rfl⟩ := hbij.2 ω
    exact ⟨s, hsub s hω, rfl⟩
  have := FiniteDimensional.span_of_finite k (Set.finite_range 𝓑.s)
  have : FiniteDimensional k (joint_arithmetic_bounds k K) := Submodule.finiteDimensional_of_le hle
  let v : Fin 2 → joint_arithmetic_bounds k K := ![⟨_, hr₁⟩, ⟨_, hr₂⟩]
  have wed_100 : LinearIndependent k v := by
    refine LinearIndependent.of_comp (joint_arithmetic_bounds k K).subtype ?_
    convert (linear_independent_transcendental_mul orbit_height.transcendental (inv_ne_zero hy)).map' L
      (LinearMap.ker_eq_bot.2 hbij.1) using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨h_loc_11649, by simpa [prime_matrix_condition_of_siegel_geometry] using wed_100.fintype_card_le_finrank⟩

end Corollaries_1.ArithmeticHeights_1
