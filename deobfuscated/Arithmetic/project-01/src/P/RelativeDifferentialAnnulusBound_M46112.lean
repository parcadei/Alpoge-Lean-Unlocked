import P.DifferentialMembershipIff_M91202
import P.EffectiveFaltingsData_M61286
import P.PrescribedLocalFactors_M08116
import P.ExistsComputablePolynomialBound_M97519

namespace ArithmeticLattices

open CategoryTheory MonObj NumberField Module Eff_100 NumberFieldEmbeddings_1 regular_derivation_fiberwise_tower_principle

theorem exists_computable_polynomial_bound [Primcodable Algebraic_1] (add : Computable₂ fun a b : Algebraic_1 => a + b)
    (mul : Computable₂ fun a b : Algebraic_1 => a * b) : (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, ∃ L, Computable L ∧ bounded_algebraic_encoding L b) ∧
      (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ L, Computable L ∧ ∀ b, bounded_algebraic_encoding L b) :=
  (computable_shafarevich_bound ⟨add, mul⟩).imp (fun k h b => (k h b).imp fun _ => And.imp_right field_condition_of_integral_1)
    fun k h => (k h).imp fun _ => And.imp_right fun l b => field_condition_of_integral_1 (l b)

variable {K : Ground_1} {A B : AbelianVariety_1 K} {n : ℕ} {β : Basis (Fin n) ℚ K} {x : ExplicitConstantsForm_1 n}

theorem isomorphic_of_group_iso (f : A.toGrp ≅ B.toGrp) : Isomorphic_1 A.to_abelian_variety_2 B.to_abelian_variety_2 :=
  ⟨(Grp.forget _).mapIso f, .mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    fun P Q => mul_comp P.hom Q.hom f.hom.hom.hom, fun _ => rfl⟩

theorem CompatiblePolynomialPresentation.relative_differential_annulus_bound (h : CompatiblePolynomialPresentation (basis_coordinates_to_algebraic β) x A) : NumberFieldEmbeddings_1.CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A.to_abelian_variety_2 := by
  refine ⟨fun a ha => ?_, fun Q hQ t ht => ?_, (box_cone_iff_affine_ratio_cover.1 h).imp fun _ => And.imp_right fun k y =>
    (k y).trans (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm)⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

theorem finite_search_of_coefficient_bounds (h : eq_of_isomorphic_compatible_presentations) {e C} (pow_dvd_of_mem_sup_span : NumberFieldPolynomials_2.degree_coefficient_bounds e C) :
    matrix_height_condition_1 fun T δ b => bounded_integral_forms T δ e C b := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic_1)) = basis_coordinates_to_algebraic β := funext fun v => by
    rw [basis_coordinates_to_algebraic, Basis.equivFun_symm_apply]
  have e₂ : basis_coordinates_to_algebraic β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨sound, complete, once⟩ := h e C pow_dvd_of_mem_sup_span K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  obtain ⟨p, q⟩ := exists_theta_compatible_abelian_variety (fun x hx => (sound x hx).imp fun _ => And.imp_right .compatible_presentation_of_map)
    fun A k => (complete A k).imp fun _ => And.imp_right .compatible_presentation_of_map
  exact ⟨fun x hx => ⟨p x hx, fun A k => ⟨(q A).2 ⟨x, hx, k⟩, fun B f =>
    .compatible_presentation_of_map (k.relative_differential_annulus_bound.the_101 (isomorphic_of_group_iso f))⟩⟩, fun A good => ((q A).1 good).imp fun x k =>
      ⟨k, fun y l => once y l.1 x k.1 _ _ l.2.relative_differential_annulus_bound k.2.relative_differential_annulus_bound (isomorphic_of_group_iso (.refl _))⟩⟩

end ArithmeticLattices
