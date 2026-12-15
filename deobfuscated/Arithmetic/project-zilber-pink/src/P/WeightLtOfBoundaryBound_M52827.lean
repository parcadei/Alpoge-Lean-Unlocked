import P.ExistsCompatibleLevelOperators_M83538

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open IntermediateField

theorem exists_automorphism_determining_element (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ K, σ a = a := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun σ h a ha => ?_⟩
  exact DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hz.symm (φ₁ := (σ.toRingHom.toRatAlgHom.comp K.val).comp (val ⊤))
    (φ₂ := K.val.comp (val ⊤)) fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h) ⟨⟨a, ha⟩, mem_top⟩
theorem Loc.weight_lt_of_boundary_bound {p : ℕ} (e : Loc p) {x : ℂ} : e.w.V.valuation x < 1 ↔ e.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (e.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.valuation_le_pow_of_mem_pow]
theorem graded_fraction_submodule_bound (S : DerivationEmbeddingInvariance) (mod : integral_matrix_polynomial_bound.even_theta_ideal_condition_1 S) (all : integral_matrix_polynomial_bound.even_theta_integrality S) (exi_138 : integral_matrix_polynomial_bound.eventual_linear_change_height_criterion) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (exists_generators_and_derivations : exists_compatible_level_operators) : theta_relation_condition S := fun D complexity_select_option => by
  obtain ⟨𝔱, b⟩ := exi_138 D complexity_select_option
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, h1, h2, h3, h4, add_le_mul_add_div, h5, abv_100, h7, N₂, power_growth_estimate_of_le_pow, h_loc_9582⟩ := mod D _ 𝔱 b 1 one_pos
  obtain ⟨N₁, h_loc_102, hlo_156⟩ := all D D
  haveI := h7.fin.2.1
  obtain ⟨-, l₀, H₀, P₀, dyadic_quadratic_valuation_bound⟩ := exists_generators_and_derivations D 𝔱 complexity_select_option b
  haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (dyadic_quadratic_valuation_bound.2.2.1 _ _).isIntegral)
  obtain ⟨ζ, map_zeta_ratio_inv_action, unit_equation_ratio_height_le⟩ := exists_automorphism_determining_element (K ⊔ adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2))
  have determinant_product_equations_of_fintype := fun σ h a (ha : a ∈ K) => unit_equation_ratio_height_le σ h a ((le_sup_left : K ≤ _) ha)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, abv_100, h7⟩, l₀, H₀, P₀, dyadic_quadratic_valuation_bound⟩, N₀ + N₁ + N₂, ζ, map_zeta_ratio_inv_action, fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', h_loc_10734, w, valuation_le_pow_of_mem_pow, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := exists_bounded_degree_coefficients.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', h_loc_10734, w, valuation_le_pow_of_mem_pow, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (h_loc_9582 p (fun e => (Nat.le_of_dvd power_growth_estimate_of_le_pow e).not_gt (by omega)) w).2 fun a ha wed_100 => e.weight_lt_of_boundary_bound.2 (by
    have := (v'.fr a).2 ((valuation_le_pow_of_mem_pow a).1 wed_100)
    rwa [determinant_product_equations_of_fintype _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(exists_bounded_degree_coefficients.2 p e).2.2.1.2, v', h_loc_10734, valuation_le_pow_of_mem_pow⟩
  have a := (hlo_156 p hp.out (fun e => (Nat.le_of_dvd h_loc_102 e).not_gt (by omega)) w).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, abv_100, h7⟩, l₀, H₀, P₀, dyadic_quadratic_valuation_bound, δ, 𝒜, Φ, ⟨n0, determinant_product_equations_of_fintype _ hz, fun i j =>
    unit_equation_ratio_height_le _ hz _ ((le_sup_right : _ ≤ K ⊔ _) (subset_adjoin _ _ ⟨(i, j), rfl⟩))⟩, sp, cr, a.1, a.2, add_le_mul_add_div⟩, rfl, rfl⟩

end finite_scale_index.RankedValueSpace
