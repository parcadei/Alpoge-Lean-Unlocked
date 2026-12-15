import P.InseparableResidueComparison_M45289
import P.PolynomialCoordinateBound_M75287
import P.FiniteFieldOfAnalyticPolynomial_M75913
import P.ExistsPrimeLeOfDerivativeDetNotMem_M07098
set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties_1.E
open IntegralPolynomial_4

theorem finite_bound_of_height_transfer_1 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → bounded_polynomial_family_lift := fun o _ N n d a b e e' A L J _ _ _ ι Z G i int_109 _ => by
  refine ⟨fun ⟨P, P', q, h⟩ k _ _ φ => ?_, fun γ nN ⟨c1, c2⟩ => ?_⟩
  · let _ := ι.toAlgebra
    obtain ⟨ψ, hψ⟩ := IntegralExtensionMaps.ext (B := integralClosure A L) (fun x y u => i (congrArg Subtype.val u)) φ
    exact integral_solution_of_inverse_matrices q (fun m => ⟨(h m).1, fun j => ⟨int int_109 ((h m).2 j).1, int int_109 ((h m).2 j).2⟩⟩) ψ hψ
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {k : Type} [Field k] (φ : A →+* k) {x : Fin N → k} {l : Fin N} (m : ℕ), x l ≠ 0 →
      eval₂ φ x (X l ^ m : is_polynomial_map N A) ≠ 0 := fun φ x l m h => by
    rw [eval₂_pow, eval₂_X]
    exact pow_ne_zero m h
  have cont_diff_at_smul_fderiv_apply : polynomial_map_family_bound (N - (n + 1)) G := fun k _ φ x on => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
    obtain ⟨h, h1, m, -, h2⟩ := (c2 l).1
    choose h₀ e₀ using fun u => lift int_109 (h1 u).1.2
    have z := on.2 _ (exists_prime_le_of_derivative_det_not_mem i int_109 h2 (H₀ := G) (f₀ := X l ^ m - ∑ u, h₀ u * row_100 G u.1 u.2) (fun _ => rfl)
      (by simp only [map_sub, map_pow, map_X, map_sum, map_mul, e₀, exists_nonzero_single_mem_span]))
    rw [eval₂_sub, sub_eq_zero, eval₂_sum] at z
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (z ▸ exists_uniform_valuation_bound_of_is_algebraic φ m hl)
    exact ⟨u.1, u.2, h₀ u, fun j => exists_prime_le_of_derivative_det_not_mem i int_109 ((h1 u).2 j) (fun _ => rfl) (by rw [map_mul, e₀]; rfl), hu⟩
  choose γ₀ e₀ using fun l S => lift int_109 (c1 l S).2.2
  refine ⟨cont_diff_at_smul_fderiv_apply, γ₀, e₀, (o.finite_field_condition_9 N n a b e' A J G γ₀ cont_diff_at_smul_fderiv_apply nN fun l S => IsHomogeneous.of_map i
    ((e₀ l S).symm ▸ (c1 l S).1)).2 fun k _ φ x on => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
  refine ⟨by_contra fun z => ?_, fun s κ μ l₁ l₂ S S' => ?_⟩
  · obtain ⟨m, -, h⟩ := (c2 l).2.1
    refine exists_uniform_valuation_bound_of_is_algebraic φ m hl (exists_computable_phase_bound (H := Sum.elim G fun u : Fin N × _ => γ₀ u.1 u.2) ?_ _ (exists_prime_le_of_derivative_det_not_mem i int_109 h ?_ (by rw [map_pow, map_X])))
    · rintro (j | u)
      · exact on.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      · exact by_contra fun w => z ⟨u.1, u.2, w⟩
    · rintro (j | u)
      exacts [rfl, e₀ _ _]
  · obtain ⟨m, -, h⟩ := (c2 l).2.2 s κ μ l₁ l₂ S S'
    have z := on.2 _ (exists_prime_le_of_derivative_det_not_mem i int_109 h (H₀ := G) (f₀ := X l ^ m * rel e' γ₀ (G ∘ s) κ μ l₁ l₂ S S') (fun _ => rfl) (by
      rw [map_mul, map_pow, map_X, IntegralMatrixPolynomials_1.polynomial_coordinate_bound o.cramer]
      simp only [e₀]
      rfl))
    rw [eval₂_mul] at z
    exact (mul_eq_zero.1 z).resolve_left (exists_uniform_valuation_bound_of_is_algebraic φ m hl)

end ProjectiveVarieties_1.E
