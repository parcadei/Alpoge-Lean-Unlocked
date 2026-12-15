import P.ExistsCommonNumberField_M49325
import P.MemPeriodLatticeIff_M06372
import P.EvalSmulOfHomogeneousTernary_M65570
import P.MultivariatePolynomialCondition_M84517

noncomputable section

namespace w_arith.AbelianHeights_1.CoordinateMap

open Complex Matrix ComplexArithmetic.K NumberFieldEmbeddings_1

variable {g : ℕ} {ι : Type} [Fintype ι]

theorem projective_torus_embedding_translate {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    (h : Pro_100 f Λ) (w₀ : Fin g → ℂ) : Pro_100 (fun w => f (w + w₀)) Λ where
  differentiable := h.differentiable.comp (differentiable_id.add_const w₀)
  ne_zero z := h.ne_zero (z + w₀)
  projective_derivative_injective z t c e := by
    rw [fderiv_comp_add_right] at e
    exact h.projective_derivative_injective (z + w₀) t c e
  fibre z w := by
    rw [h.fibre (z + w₀) (w + w₀), add_sub_add_right_eq_sub]
  compact := by
    obtain ⟨K, hK, hc⟩ := h.compact
    refine ⟨(fun x => x - w₀) '' K, hK.image (continuous_id.sub continuous_const), fun z => ?_⟩
    obtain ⟨w, hw, hm⟩ := hc (z + w₀)
    refine ⟨w - w₀, ⟨w, hw, rfl⟩, ?_⟩
    rwa [show z - (w - w₀) = z + w₀ - w by abel]

private def eval_witt_coordinate_1 (c : Der_100 g 2) : ℂ :=
  ex (-(rank_condition_vector_1 2 c ⬝ᵥ rank_condition_vector 2 c))

private theorem eval_witt_coordinate_ne_zero (c : Der_100 g 2) : eval_witt_coordinate_1 c ≠ 0 :=
  ex_ne_zero_2 _

private theorem theta_factor_at_double {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Ω.IsSymm) (w : Fin g → ℂ)
    (c : Der_100 g 2) :
    weierstrass_root_parameters 2 Ω w c = eval_witt_coordinate_1 c * theta_coordinates 2 Ω ((2 : ℂ) • w) c := by
  rw [weierstrass_root_parameters_eq_ex_mul_theta_value h_mem_2487 w c]
  simp [eval_witt_coordinate_1, theta_coordinates]

private theorem theta_proportional_iff {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Ω.IsSymm)
    (h_loc_12475 : Ω'.IsSymm) (w w' : Fin g → ℂ) (a : ℂ) :
    weierstrass_root_parameters 2 Ω w = a • weierstrass_root_parameters 2 Ω' w' ↔
      theta_coordinates 2 Ω ((2 : ℂ) • w) = a • theta_coordinates 2 Ω' ((2 : ℂ) • w') := by
  constructor <;> intro e <;> funext c <;> have e' := congrFun e c <;>
    simp only [Pi.smul_apply, smul_eq_mul, theta_factor_at_double h_mem_2487, theta_factor_at_double h_loc_12475] at e' ⊢
  · exact mul_left_cancel₀ (eval_witt_coordinate_ne_zero c) (by rw [e']; ring)
  · rw [e']; ring

theorem exists_affine_theta_data_equivalence : multivariate_polynomial_condition_2 := by
  intro g τ τ' hτ hτ' h_loc_1503
  have h : Adj_101 τ := hτ
  have h' : Adj_101 τ' := hτ'
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have k : ∀ w, ∃ w', ∃ a : ℂ, weierstrass_root_parameters 2 τ w = a • weierstrass_root_parameters 2 τ' w' := by
    intro w
    obtain ⟨z', κ, hκ, e⟩ := h_loc_1503 ((2 : ℂ) • w)
    refine ⟨(2 : ℂ)⁻¹ • z', κ⁻¹, (theta_proportional_iff h.1 h'.1 _ _ _).2 ?_⟩
    rw [smul_inv_smul₀ two, e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  obtain ⟨w₀, a₀, e₀⟩ := k 0
  have emb' := projective_torus_embedding_translate (torus_embedding_of_approximation h') w₀
  have k' : ∀ w, ∃ w', ∃ a : ℂ, weierstrass_root_parameters 2 τ w = a • (fun v => weierstrass_root_parameters 2 τ' (v + w₀)) w' := by
    intro w
    obtain ⟨w', a, e⟩ := k w
    exact ⟨w' - w₀, a, by simpa using e⟩
  obtain ⟨T, -, hT⟩ := (torus_embedding_of_approximation h).bounded_numerator_lift emb' k' ⟨a₀, by simpa using e₀⟩
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • w₀, fun z => ?_⟩
  obtain ⟨a, e⟩ := hT ((2 : ℂ)⁻¹ • z)
  have e2 := (theta_proportional_iff h.1 h'.1 _ _ a).1 e
  rw [smul_inv_smul₀ two, smul_add, ← map_smul, smul_inv_smul₀ two] at e2
  have ha : a ≠ 0 := by
    rintro rfl
    exact (torus_embedding_of_approximation h).ne_zero _ (by rw [e, zero_smul])
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [LinearMap.toMatrix'_mulVec, e2, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rfl

end w_arith.AbelianHeights_1.CoordinateMap
