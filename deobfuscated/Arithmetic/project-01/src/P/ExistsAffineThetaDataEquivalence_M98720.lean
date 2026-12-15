import P.DifferentiableThetaValue_M12865
import P.ExistsCommonNumberField_M49325
import P.MemPeriodLatticeIff_M06372
import P.Core_M04962

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem Pro_100.shift (h : Pro_100 f Λ) (v : Fin g → ℂ) : Pro_100 (fun z => f (z + v)) Λ := by
  obtain ⟨K, hK, cover⟩ := h.compact
  refine ⟨h.differentiable.comp (differentiable_id.add_const v), fun _ => h.ne_zero _, fun z t c e => ?_,
    fun z w => by rw [h.fibre, add_sub_add_right_eq_sub], K, hK, cover⟩
  rw [fderiv_comp_add_right] at e
  exact h.projective_derivative_injective _ _ _ e

private theorem theta_coordinate_scaling (h : Adj_101 Ω) (w : Fin g → ℂ) : ∃ d : ℂ, d ≠ 0 ∧ ∀ b : FiniteRelationWitnesses (Fin g) 2,
    theta_coordinates 2 Ω ((2 : ℂ) • w) b = d * complex_relation_coefficient b * weierstrass_root_parameters 2 Ω w b := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := P.surjective w
  obtain ⟨c, c₀, hc⟩ := weierstrass_root_parameters_double h a
  obtain ⟨d, d₀, hd⟩ := normalized_point_identity (M := 2) h ((2 : ℝ) • a)
  refine ⟨d * c, mul_ne_zero d₀ c₀, fun b => ?_⟩
  have e := hd b
  rw [scale_estimate_real_smul, Complex.ofReal_ofNat, hc, Pi.smul_apply, smul_eq_mul] at e
  rw [hP, theta_coordinates, e]
  ring

private theorem theta_vectors_proportional (h : Adj_101 Ω) (h' : Adj_101 Ω') (w w' : Fin g → ℂ) :
    theta_data_equivalent 2 Ω Ω' ((2 : ℂ) • w) ((2 : ℂ) • w') ↔ ∃ a : ℂ, weierstrass_root_parameters 2 Ω w = a • weierstrass_root_parameters 2 Ω' w' := by
  obtain ⟨d, d₀, hd⟩ := theta_coordinate_scaling h w
  obtain ⟨d', d₁, hd'⟩ := theta_coordinate_scaling h' w'
  constructor
  · rintro ⟨κ, infinite_place_bounds_1, e⟩
    refine ⟨d' / (κ * d), funext fun b => ?_⟩
    have e₁ := congrFun e b
    have n : complex_relation_coefficient b ≠ 0 := ex_ne_zero_2 _
    rw [Pi.smul_apply, hd, hd', smul_eq_mul] at e₁
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero infinite_place_bounds_1 d₀)]
    exact mul_left_cancel₀ n (by linear_combination -e₁)
  · rintro ⟨a, e⟩
    have a₀ : a ≠ 0 := fun o => (torus_embedding_of_approximation h).ne_zero w (by rw [e, o, zero_smul])
    refine ⟨d' / (d * a), div_ne_zero d₁ (mul_ne_zero d₀ a₀), funext fun b => ?_⟩
    rw [Pi.smul_apply, hd, hd', e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

theorem exists_affine_theta_data_equivalence : multivariate_polynomial_condition_2 := by
  intro g Ω Ω' h h' k
  have mat_110 (z : Fin g → ℂ) : (2 : ℂ) • (2 : ℂ)⁻¹ • z = z := smul_inv_smul₀ two_ne_zero z
  have k₁ (w) : ∃ w', ∃ a : ℂ, weierstrass_root_parameters 2 Ω w = a • weierstrass_root_parameters 2 Ω' w' := by
    obtain ⟨z', e⟩ := k ((2 : ℂ) • w)
    exact ⟨_, (theta_vectors_proportional h h' w _).1 (mat_110 z' ▸ e)⟩
  obtain ⟨v, wed_100⟩ := k₁ 0
  obtain ⟨T, -, hT⟩ := (torus_embedding_of_approximation h).bounded_numerator_lift ((torus_embedding_of_approximation h').shift v)
    (fun w => by
      obtain ⟨w', e⟩ := k₁ w
      exact ⟨w' - v, by rwa [sub_add_cancel]⟩) (by rwa [zero_add])
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • v, fun z => ?_⟩
  have e := (theta_vectors_proportional h h' _ _).2 (hT ((2 : ℂ)⁻¹ • z))
  rwa [smul_add, map_smul, mat_110, mat_110, ← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec] at e

end NumberFieldEmbeddings_1
