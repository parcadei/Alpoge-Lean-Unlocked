module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField MvPolynomial ProperIntegralSchemeData

private lemma aeval_scaled_algebra_map_of_homogeneous {σ R S : Type} [Fintype σ] [CommSemiring R]
    [CommSemiring S] [Algebra R S] {H : MvPolynomial σ R} {e : ℕ} (hH : H.IsHomogeneous e)
    (r : S) (x : σ → S) :
    aeval (fun i => r * x i) H = r ^ e * aeval x H := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have := hH (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']

private lemma global_section_germ_eq_generic_germ {k : Type} [Field k] (V : ProperIntegralSchemeData k) (x : V.X)
    (s : Γ(V.X, ⊤)) :
    algebraMap (V.X.presheaf.stalk x) V.K ((V.X.presheaf.germ ⊤ x trivial).hom s) =
      (V.X.presheaf.germ ⊤ (genericPoint V.X) trivial).hom s := by
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply]
  exact congrArg (fun f => CommRingCat.Hom.hom f s)
    (TopCat.Presheaf.germ_stalkSpecializes V.X.presheaf (U := ⊤) trivial _)

theorem arithmetic_extension_property : intermediate_field_generation_condition_3 := by
  intro complex_function_pairing k _ _ V D F _ _ _ P y hP com_102
  obtain ⟨w, a, hw, wed_100, ⟨i₀, hi₀⟩, hy⟩ := com_102
  obtain ⟨b, hb⟩ := V.exists_chart_mem P.pt
  obtain ⟨G, e, hG, h_loc_9608, hco_100⟩ := complex_function_pairing k V D P.pt hP
  obtain ⟨c, hc, combine_polynomial_atlases⟩ := hco_100 b hb
  refine ⟨G, e, hG, h_loc_9608, ?_⟩
  set H := G.map (algebraMap (𝓞 k) k)
  have hH : H.IsHomogeneous e := hG.map _
  have hinj : Function.Injective (algebraMap (V.X.presheaf.stalk P.pt) V.K) :=
    IsFractionRing.injective _ _
  have hv' : ∀ i, V.coord i = algebraMap _ V.K (a i) * w := fun i => by
    simpa [smul_eq_mul] using wed_100 i
  have h_loc_2765 : algebraMap _ V.K (a b) ≠ 0 := fun h => V.diagonal_generator_ne_zero_1 b (by rw [hv' b, h, zero_mul])
  have h_loc_12721 : ∀ i, V.coord i / V.coord b =
      (algebraMap _ V.K (a b))⁻¹ * algebraMap _ V.K (a i) := fun i => by
    rw [hv', hv', mul_div_mul_right _ _ hw, div_eq_inv_mul]
  have hunit : IsUnit (a b) := by
    obtain ⟨r, hr⟩ := (V.mem_chart_iff_exists_polynomial b P.pt).1 hb i₀
    have : a i₀ = r * a b := hinj (by
      rw [map_mul, hr, h_loc_12721, mul_right_comm, inv_mul_cancel₀ h_loc_2765, one_mul])
    exact isUnit_of_mul_isUnit_right (this ▸ hi₀)
  let φ : k →+* V.X.presheaf.stalk P.pt := (V.X.presheaf.germ ⊤ P.pt trivial).hom.comp V.const
  have h_loc_7227 : (algebraMap _ V.K).comp φ = algebraMap k V.K := by
    ext t
    rw [RingHom.comp_apply, V.algebraMap_eq]
    exact global_section_germ_eq_generic_germ V P.pt (V.const t)
  have h_le_3485 : eval₂ φ a H = c * a b ^ e := hinj (by
    rw [eval₂_comp_left, h_loc_7227, ← aeval_def, map_mul, map_pow, combine_polynomial_atlases]
    simp_rw [h_loc_12721]
    rw [aeval_scaled_algebra_map_of_homogeneous hH, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h_loc_2765,
      one_pow, one_mul]
    rfl)
  let ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  have h_loc_5296 : ρ.comp φ = algebraMap k F := RingHom.ext fun t => P.residue_const t
  have h_lt_1033 : aeval y H = ρ (eval₂ φ a H) := by
    rw [eval₂_comp_left, h_loc_5296, aeval_def]
    congr 1
    funext i
    exact hy i
  rw [h_lt_1033, h_le_3485, map_mul, map_pow]
  exact mul_ne_zero (hc.map ρ).ne_zero (pow_ne_zero _ (hunit.map ρ).ne_zero)

end w_arith.V.SchemeSetting_1
