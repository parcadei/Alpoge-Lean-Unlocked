module
public import P.DirectionalDerivativeNonnegCriterion_M94209

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial Module

variable {K : Type} [Field K] {q N : ℕ}

private theorem homogeneous_exponent_injective : Function.Injective (polynomial_bound_data_1.homogeneous_exponent (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa [polynomial_bound_data_1.homogeneous_exponent] using DFunLike.congr_fun h i

private theorem homogeneous_exponent_degree (μ : polynomial_bound_data_1 q N) : μ.homogeneous_exponent.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [polynomial_bound_data_1.homogeneous_exponent] using μ.2

private def map_coefficients_additive : MvPolynomial (Fin q) K →ₗ[K] (polynomial_bound_data_1 q N → K) :=
  LinearMap.pi fun μ => lcoeff K μ.homogeneous_exponent

private theorem linear_coordinate_eq_sum (g : MvPolynomial (Fin q) K) (μ : polynomial_bound_data_1 q N) :
    map_coefficients_additive g μ = g.coeff μ.homogeneous_exponent := rfl

private theorem exists_auxiliary_of_orbit_approximation (c : polynomial_bound_data_1 q N → K) :
    ∃ g : MvPolynomial (Fin q) K, g.IsHomogeneous N ∧ map_coefficients_additive g = c := by
  classical
  refine ⟨∑ μ, monomial μ.homogeneous_exponent (c μ), ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun μ _ => isHomogeneous_monomial _ (homogeneous_exponent_degree μ)
  · funext ν
    simp only [linear_coordinate_eq_sum, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      rw [ite_eq_right_iff]
      exact fun h => absurd (homogeneous_exponent_injective h) hμ
    · simp

private theorem span_map_coefficients_eq_top {β : Type} (e : β → MvPolynomial (Fin q) K)
    (he : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) :
    Submodule.span K (Set.range fun b => map_coefficients_additive (N := N) (e b)) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨g, hg, rfl⟩ := exists_auxiliary_of_orbit_approximation c
  have := Submodule.mem_map_of_mem (f := map_coefficients_additive (N := N)) (he g hg)
  rwa [Submodule.map_span, ← Set.range_comp] at this

theorem polynomial_span_condition_4 : number_field_absolute_value_condition_20 := by
  intro K _ q N β e _ he
  classical
  obtain ⟨s, hs, hlo_136, hli⟩ := exists_linearIndependent K (Set.range fun b => map_coefficients_additive (N := N) (e b))
  have : Finite s := hli.finite
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card (polynomial_bound_data_1 q N) = Fintype.card s := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hlo_136, span_map_coefficients_eq_top e he, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact h
  let σ := Fintype.equivOfCardEq hcard
  choose complexity_select_option aeval_factorization using fun k => hs (σ k).2
  refine ⟨complexity_select_option, ?_⟩
  have hcols : LinearIndependent K (monomial_coeff_matrix (e ∘ complexity_select_option)).col := by
    have hcol : (monomial_coeff_matrix (e ∘ complexity_select_option)).col = Subtype.val ∘ σ := by
      funext k μ
      rw [Function.comp_apply, ← aeval_factorization k]
      rfl
    rw [hcol]
    exact hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
