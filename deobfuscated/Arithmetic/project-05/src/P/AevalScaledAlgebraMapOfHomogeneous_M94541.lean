module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField MvPolynomial ProperIntegralSchemeData

private theorem aeval_scaled_algebra_map_of_homogeneous {n : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {φ : MvPolynomial (Fin n) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : K)
    (y : Fin n → K) : aeval (fun i => c * y i) φ = c ^ e * aeval y φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

private theorem generic_point_not_mem_support {k : Type} [Field k] (V : ProperIntegralSchemeData k)
    {D : V.X.IdealSheafData} (hD : ideal_sheaf_condition_2 D) : genericPoint V.X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, blo_104⟩ := hD (genericPoint V.X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (V.X.presheaf.stalk (genericPoint V.X)) = 0 :=
      ringKrullDim_eq_zero_of_field V.X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at blo_104
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, blo_104]; exact Submodule.mem_top)
    (by rwa [V.X.basicOpen_of_isUnit isUnit_one])

private theorem primitive_element_lifting (hoff : exists_stalk_unit_off_support) (hlift : integral_parameter_evaluation_identity)
    {k : Type} [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    {D : V.X.IdealSheafData} (hD : ideal_sheaf_condition_2 D) {θ : 𝓞 k} (hθ : θ ≠ 0)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) {r : ℕ}
    (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
    (hlo_136 : ∀ G e, G.IsHomogeneous e → V.ideal_sheaf_polynomial_condition θ D G →
      G ∈ Ideal.span (Set.range g)) :
    ∃ j, aeval (V.exists_homogeneous_tensor_poly θ) (g j) ≠ 0 := by
  obtain ⟨G, e, hG, h_loc_9608, hunit⟩ := hoff k V D _ (generic_point_not_mem_support V hD)
  obtain ⟨b, hb⟩ := V.exists_chart_mem (genericPoint V.X)
  obtain ⟨c, hc, combine_polynomial_atlases⟩ := hunit b hb
  obtain ⟨N, L, hN, hL⟩ := hlift k V D θ hθ hgen
  obtain ⟨g', h_arg_2552, h_arg_11262, hg'⟩ := hL G e hG h_loc_9608 b
  have h_loc_1919 : aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
    rw [← combine_polynomial_atlases]
    exact (hc.map _).ne_zero
  have analytic_polynomial_condition_of_special_linear : V.coord b / V.coord 0 ≠ 0 := div_ne_zero (V.diagonal_generator_ne_zero_1 b) (V.diagonal_generator_ne_zero_1 0)
  have eval_weighted_homogeneous_smul_1 : (fun i => V.coord i / V.coord 0) =
      fun i => V.coord b / V.coord 0 * (V.coord i / V.coord b) := by
    funext i
    field_simp [V.diagonal_generator_ne_zero_1 i, V.diagonal_generator_ne_zero_1 b, V.diagonal_generator_ne_zero_1 0]
  have com_102 : aeval (V.exists_homogeneous_tensor_poly θ) g' = N * (V.coord b / V.coord 0) ^ L *
      ((V.coord b / V.coord 0) ^ e *
        aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))) := by
    rw [← aeval_scaled_algebra_map_of_homogeneous (hG.map _), ← eval_weighted_homogeneous_smul_1]
    exact hg' V.K _
  have eva_108 : aeval (V.exists_homogeneous_tensor_poly θ) g' ≠ 0 := by
    rw [com_102]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (pow_ne_zero _ analytic_polynomial_condition_of_special_linear))
      (mul_ne_zero (pow_ne_zero _ analytic_polynomial_condition_of_special_linear) h_loc_1919)
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker (aeval (R := ℤ) (V.exists_homogeneous_tensor_poly θ)) :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.2 (h j))
  exact eva_108 (RingHom.mem_ker.1 (hle (hlo_136 g' (e + L) h_arg_2552 h_arg_11262)))

theorem number_field_specialization_condition_holds_2 : number_field_specialization_condition_14 := by
  intro hprim h_arg_11098 hrank has_deriv_at_radial_eval hoff hlift hfin k _ _ V D hD
  obtain ⟨θ, hθ, hgen⟩ := hprim k
  obtain ⟨r, g, deg, hhom, h_mem_816, hlo_136⟩ := hfin k V D θ
  exact ⟨⟨θ, hθ, hgen, h_arg_11098 k V θ hθ hgen,
    Classical.choice (has_deriv_at_radial_eval k V.K V.dim (hrank k V)), r, g, deg, hhom, h_mem_816, hlo_136,
    primitive_element_lifting hoff hlift V hD hθ hgen g hlo_136⟩⟩

end w_arith.V.SchemeSetting_1
