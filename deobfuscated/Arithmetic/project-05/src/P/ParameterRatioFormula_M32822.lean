module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module MvPolynomial ProperIntegralSchemeData

private theorem formal_series_relation_generization {X : Scheme.{0}} [IsIntegral X] {x x' : X}
    (h : x ⤳ x') {y : X.functionField} (hy : formal_series_relation x' y) : formal_series_relation x y := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(X.presheaf.stalkSpecializes h).hom c, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf _ h c

private theorem formal_series_relation_iff_stalk_range {X : Scheme.{0}} [IsIntegral X] (x : X)
    (y : X.functionField) :
    formal_series_relation x y ↔ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  (RingHom.mem_range).symm

private theorem formal_series_relation.mul' {X : Scheme.{0}} [IsIntegral X] {x : X}
    {y z : X.functionField} (hy : formal_series_relation x y) (hz : formal_series_relation x z) :
    formal_series_relation x (y * z) := by
  rw [formal_series_relation_iff_stalk_range] at *
  exact mul_mem hy hz

variable {k : Type} [Field k] {V : ProperIntegralSchemeData k}

private theorem formal_series_relation_scalar {b : Fin (V.M + 1)} {x : V.X} (hx : x ∈ (V.exists_chart_for_parameter_fiber b).1) (c : k) :
    formal_series_relation x (algebraMap k V.K c) :=
  (V.chart_relation_iff b _).2 (Subalgebra.algebraMap_mem _ c) x hx

variable [NumberField k]

private theorem parameter_ratio_formula (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) :
    V.exists_homogeneous_tensor_poly θ i / V.exists_homogeneous_tensor_poly θ j =
      V.coord ⟨i / 2, by have := i.isLt; omega⟩ / V.coord ⟨j / 2, by have := j.isLt; omega⟩ *
        algebraMap k V.K ((θ : k) ^ (i.val % 2) / (θ : k) ^ (j.val % 2)) := by
  have h0 := V.diagonal_generator_ne_zero_1 0
  simp only [exists_homogeneous_tensor_poly, integral_parameter_coordinate, map_div₀, map_pow]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ h0, div_mul_div_comm]

private theorem chart_membership_of_index (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.exists_chart_for_parameter_fiber ⟨j / 2, by have := j.isLt; omega⟩).1) :
    formal_series_relation x (V.exists_homogeneous_tensor_poly θ i / V.exists_homogeneous_tensor_poly θ j) := by
  rw [parameter_ratio_formula]
  exact ((V.mem_chart_iff_exists_polynomial _ x).1 hx _).mul' (formal_series_relation_scalar hx _)

private theorem chart_fiber_of_half_index (θ : 𝓞 k) (j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.exists_chart_for_parameter_fiber ⟨j / 2, by have := j.isLt; omega⟩).1)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) :
    formal_series_relation x (aeval (fun i => V.exists_homogeneous_tensor_poly θ i / V.exists_homogeneous_tensor_poly θ j) g) := by
  rw [formal_series_relation_iff_stalk_range]
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_intCast]; exact intCast_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp ((formal_series_relation_iff_stalk_range _ _).1 (chart_membership_of_index θ i j hx))

private theorem exterior_derivation_on_generators {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    {aev_100 : Basis (Fin n) K (Derivation ℚ K K)} {E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K}
    (hE : derivation_basis_compatibility aev_100 E) (u : Fin n → K) :
    E (exteriorPower.ιMulti K n fun i => (u i)⁻¹ • KaehlerDifferential.D k K (u i)) =
      (Matrix.of fun i j => aev_100 j (u i) / u i).det := by
  rw [AlternatingMap.map_smul_univ, map_smul, hE, smul_eq_mul, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem intermediate_field_degree_condition_holds_1 : intermediate_field_degree_condition_5 := by
  intro hCS h_arg_12402 h_le_8086 k _ _ V D hD d E hE a ω hω j q
  obtain ⟨x, hx, hreg⟩ := hCS k V D d j q
  have hj : j.val / 2 < V.M + 1 := by have : j.val < 2 * V.M + 1 + 1 := j.isLt; omega
  obtain ⟨x', hx', hxx', nonvanishing_on_closed_ball_of_frequently⟩ := h_arg_12402 k V x (V.exists_chart_for_parameter_fiber ⟨j / 2, hj⟩).1 hx
  obtain ⟨T, c, u, hc, hu, hsum⟩ := h_le_8086 k V D hD a ω hω x' ⟨j / 2, hj⟩ nonvanishing_on_closed_ball_of_frequently hx'
  have hθ : algebraMap k V.K (d.θ : k) ≠ 0 := (map_ne_zero _).2 (by exact_mod_cast d.theta_ne_zero)
  refine ⟨T, fun τ => algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ, fun τ _ => u τ,
    fun τ => ?_, fun τ _ i => ?_, ?_⟩
  · rw [hreg]
    exact (formal_series_relation_scalar hx _).mul' (formal_series_relation_generization hxx' (hc τ))
  · obtain ⟨eva_108, nonvanishing_on_closed_ball_of_preconnected, hoff⟩ := hu τ i
    have hf := chart_fiber_of_half_index d.θ j hx'
    refine ⟨eva_108, fun j' => ⟨1, (hreg _).2 ?_, (hreg _).2 ?_⟩⟩ <;> rw [pow_one]
    · exact formal_series_relation_generization hxx' ((hf (d.g j')).mul' nonvanishing_on_closed_ball_of_preconnected)
    · exact formal_series_relation_generization hxx' (hoff _ (hf (d.g j')) fun z hz h_loc_5154 =>
        d.vanishes_iff_valuation_lt_one j' z h_loc_5154 j (hz.mem_open (V.exists_chart_for_parameter_fiber ⟨j / 2, hj⟩).1.isOpen hx'))
  · have hle_121 : (V.coord 0 / V.coord ⟨j / 2, hj⟩) ^ a * E ω =
        ∑ τ, c τ * (Matrix.of fun i l => d.aev_100 l (u τ i) / u τ i).det := by
      have h := congrArg E hsum
      rw [map_smul, smul_eq_mul, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, smul_eq_mul, exterior_derivation_on_generators hE]
    have h0 := V.diagonal_generator_ne_zero_1 0
    have hb := V.diagonal_generator_ne_zero_1 ⟨j / 2, hj⟩
    change E ω / V.exists_homogeneous_tensor_poly d.θ j ^ a =
      ∑ τ, algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ *
        ∏ _e : Fin 1, (Matrix.of fun i l => d.aev_100 l (u τ i) / u τ i).det
    simp only [Fin.prod_univ_one, mul_assoc, ← Finset.mul_sum, ← hle_121, exists_homogeneous_tensor_poly, integral_parameter_coordinate, map_inv₀,
      map_pow]
    field_simp
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

end w_arith.V.SchemeSetting_1
