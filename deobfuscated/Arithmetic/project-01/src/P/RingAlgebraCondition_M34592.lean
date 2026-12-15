module
public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

theorem ring_algebra_condition_2 : field_expansion_with_fiber_coefficients := by
  intro g n n' ι B S R K _ _ _ _ _ _ 𝒟 E c hE
  let : Algebra S K := 𝒟.red.toAlgebra
  let : Algebra B K := (𝒟.red.comp (algebraMap B S)).toAlgebra
  have : IsScalarTower B S K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let L : S →ₗ[B] K :=
    { toFun := fun v => E (𝒟.red v)
      map_add' := fun v w => by simp
      map_smul' := fun b v => by
        change E (𝒟.red (b • v)) = 𝒟.red (algebraMap B S b) * E (𝒟.red v)
        rw [Algebra.smul_def, map_mul, 𝒟.residue_expansion_of_constant, E.leibniz, E.map_algebraMap,
          smul_zero, add_zero, smul_eq_mul] }
  let D : Derivation B S K := Derivation.mk' L fun v w => by
    change E (𝒟.red (v * w)) = 𝒟.red v * E (𝒟.red w) + 𝒟.red w * E (𝒟.red v)
    rw [map_mul, E.leibniz, smul_eq_mul, smul_eq_mul]
  let l : Fin g → K := fun a => D.liftKaehlerDifferential (𝒟.coframe a)
  have h_loc_10644 : ∀ v, E (𝒟.red v) = ∑ a, l a * 𝒟.red (𝒟.coordinate_derivations_1 a v) := fun v => by
    have := congrArg D.liftKaehlerDifferential (𝒟.expand v)
    rw [D.liftKaehlerDifferential_comp_D, map_sum] at this
    refine this.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [map_smul, mul_comm]
    rfl
  have hlo_136 : E = ∑ a, l a • 𝒟.field a := by
    refine Derivation.ext_of_adjoin_eq_top _ 𝒟.adjoin_range_red_eq_top ?_
    rintro _ ⟨v, rfl⟩
    rw [h_loc_10644, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp [𝒟.action_red]
  refine ⟨l, fun a => ?_, fun z => ?_⟩
  · obtain ⟨m, u, v, huv, h_loc_16134⟩ := 𝒟.dual c a
    have : l a = ∑ i, 𝒟.red (u i) * E (𝒟.red (v i)) := by
      simp_rw [h_loc_10644, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_left_comm (𝒟.red _), ← Finset.mul_sum, ← map_mul, ← map_sum, h_loc_16134]
      simp
    rw [this]
    exact Subalgebra.sum_mem _ fun i _ => mul_mem (𝒟.reduction_mem_chart c _ (huv i).1)
      (hE _ (𝒟.reduction_mem_chart c _ (huv i).2))
  · rw [hlo_136, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp

end w_arith.AbelianHeights_1.valuation_level_condition
