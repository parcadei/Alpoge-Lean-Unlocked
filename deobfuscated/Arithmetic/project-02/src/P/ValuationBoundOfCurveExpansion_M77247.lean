import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_descent_of_closed

variable {K W σ κ : Type} [Field K] [AddCommGroup W] [Module K W]

theorem aeval_fraction_generators (e : Basis σ K W) (l : W →ₗ[K] K) (w : W) :
    aeval (fun i => l (e i)) (polynomial_expression_bound_map_of_monomials e w) = l w := by
  have h :
      (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap ∘ₗ polynomial_expression_bound_map_of_monomials e = l :=
    e.ext fun i => by simp [polynomial_expression_bound_map_of_monomials]
  exact LinearMap.congr_fun h w

theorem fraction_generators_comp (e : Basis σ K W) (f : Basis κ K W) (w : W) :
    bind₁ (fun k => polynomial_expression_bound_map_of_monomials e (f k)) (polynomial_expression_bound_map_of_monomials f w) = polynomial_expression_bound_map_of_monomials e w := by
  have h : (bind₁ (fun k => polynomial_expression_bound_map_of_monomials e (f k)) :
      MvPolynomial κ K →ₐ[K] MvPolynomial σ K).toLinearMap ∘ₗ polynomial_expression_bound_map_of_monomials f = polynomial_expression_bound_map_of_monomials e :=
    f.ext fun k => by simp [polynomial_expression_bound_map_of_monomials]
  exact LinearMap.congr_fun h w

theorem bind_fraction_generators_ne_zero (e : Basis σ K W) (f : Basis κ K W) {φ : MvPolynomial σ K} (h : φ ≠ 0) :
    bind₁ (fun i => polynomial_expression_bound_map_of_monomials f (e i)) φ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (bind₁ (fun k => polynomial_expression_bound_map_of_monomials e (f k))) h0
  rw [bind₁_bind₁, map_zero] at h1
  simp only [fraction_generators_comp] at h1
  simpa [polynomial_expression_bound_map_of_monomials, bind₁_X_left] using h1

theorem valuation_bound_of_curve_expansion {A : Type} [CommRing A] [Algebra K A] (V : ValuationSubring K) (ev : A →ₐ[K] K)
    (T : Set A) (γ : V.ValueGroup) (hT : ∀ a ∈ T, V.valuation (ev a) ≤ γ) :
    ∀ m : ℕ, ∀ a ∈ T ^ m, V.valuation (ev a) ≤ γ ^ m
  | 0, a, ha => by
    rw [pow_zero, Set.mem_one] at ha
    simp [ha]
  | m + 1, a, ha => by
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp ha
    rw [map_mul, map_mul, pow_succ]
    exact mul_le_mul' (valuation_bound_of_curve_expansion V ev T γ hT m b hb) (hT c hc)

end valuation_descent_of_closed

theorem valuation_descent_of_closed : valued_intermediate_field_lifting := by
  intro L Ω K _ _ _ _ _ t x hL hx W _ _ _ G
  have := hx.closed
  have := hL.is_alg_closed_1
  let f := Module.finBasis K W
  let S : Finset K := insert 1 (G.biUnion fun g => Finset.univ.image (f.repr g))
  have hS : polynomial_family_relation S := ⟨1, Finset.mem_insert_self _ _, one_ne_zero⟩
  refine ⟨is_algebraic_of_mem_adjoin_1 K S, fun σ _ e m D φ hφ hsym => ?_⟩
  have hinj : Function.Injective (algebraic_relation_of_cofinite_specializations Ω : L → K) := fun a b h =>
    (algebraMap L Ω).injective ((algebraMap Ω K).injective h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (finrank K W) → L,
      aeval (fun k => (algebraic_relation_of_cofinite_specializations Ω (ℓ k) : K)) (bind₁ (fun i => polynomial_expression_bound_map_of_monomials f (e i)) φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply valuation_descent_of_closed.bind_fraction_generators_ne_zero e f hφ
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraic_relation_of_cofinite_specializations Ω : L → K))
      (fun _ => Set.infinite_range_of_injective hinj) fun y hy => ?_
    choose ℓ hℓ using fun k => hy k (Set.mem_univ k)
    have hy' : y = fun k => algebraic_relation_of_cofinite_specializations Ω (ℓ k) := funext fun k => (hℓ k).symm
    rw [hy', ← coe_aeval_eq_eval, map_zero]
    exact hc ℓ
  let l : W →ₗ[K] K := ∑ k, (algebraic_relation_of_cofinite_specializations Ω (ℓ k) : K) • f.coord k
  have hl : ∀ w, l w = ∑ k, (algebraic_relation_of_cofinite_specializations Ω (ℓ k) : K) * f.repr w k := fun w => by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
      smul_eq_mul]
  have height_matrix_bound_of_local_estimates : (fun k => l (f k)) = fun k => (algebraic_relation_of_cofinite_specializations Ω (ℓ k) : K) := funext fun k => by
    simp [hl, Finsupp.single_apply]
  have exi_115 : aeval (fun i => l (e i)) φ ≠ 0 := by
    rw [← height_matrix_bound_of_local_estimates, aeval_bind₁] at hℓ
    simpa only [valuation_descent_of_closed.aeval_fraction_generators] using hℓ
  refine vanishing_iff_exists_bounded_section.mpr ⟨_, exi_115, fun V hV => ?_⟩
  have hg : ∀ a ∈ polynomial_expression_bound_map_of_monomials e '' (G : Set W),
      V.valuation (aeval (fun i => l (e i)) a) ≤ hom_100 (is_algebraic_of_mem_adjoin_1 K S) V := by
    rintro _ ⟨g, hg, rfl⟩
    rw [valuation_descent_of_closed.aeval_fraction_generators, hl]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    have h1 : V.valuation (algebraic_relation_of_cofinite_specializations Ω (ℓ k) : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hV (ℓ k))
    have h2 : V.valuation (f.repr g k) ≤ hom_100 (is_algebraic_of_mem_adjoin_1 K S) V := by
      have := matrix_lift_vanishing_bound (K := K) hS V (s := f.repr g k)
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩))
      simpa using this
    simpa using mul_le_mul' h1 h2
  have h3 :=
    variable_pow_eq_sum_iff_map (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap (hsym V hV)
  have h4 := valuation_le_of_relation (γ' := hom_100 (is_algebraic_of_mem_adjoin_1 K S) V ^ m) (fun s hs => by
    obtain ⟨a, ha, rfl⟩ := hs
    exact valuation_descent_of_closed.valuation_bound_of_curve_expansion V _ _ _ hg m a ha) h3
  rw [vanishing_bound_add, vanishing_bound_nsmul]
  exact h4

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
