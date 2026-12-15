import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.IdealSetUnitSubgroup_M98714

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

variable {M : Type} [Field M] [NumberField M]

private noncomputable def units_equiv_characters : Additive (𝓞 M)ˣ ≃+ Additive (galois_unit_subgroup M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))

private instance finite_galois_unit_module : Module.Finite ℤ (Additive (galois_unit_subgroup M)) :=
  Module.Finite.equiv (units_equiv_characters (M := M)).toIntLinearEquiv

private theorem galois_unit_rank :
    Module.finrank ℤ (Additive (galois_unit_subgroup M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (units_equiv_characters (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl

theorem finite_galois_unit_torsion : Finite (AddCommGroup.torsion (Additive (galois_unit_subgroup M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((units_equiv_characters (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((units_equiv_characters (M := M)).symm x.1) :=
      (units_equiv_characters (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((units_equiv_characters (M := M)).symm.injective h)

private theorem finrank_augmentation_eq_card_sub_one (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (integer_relation_subgroup W) = Fintype.card W - 1 := by
  classical
  let s : (W → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun f : W → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).toIntLinearMap
  have hs : Function.Surjective s := by
    intro n
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨Pi.single w n, ?_⟩
    simp [s]
  have h1 := (LinearMap.ker s).finrank_quotient_add_finrank
  rw [(s.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  have hk : (LinearMap.ker s).toAddSubgroup = integer_relation_subgroup W := by
    ext f
    simp [s, integer_relation_subgroup]
  have e : integer_relation_subgroup W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega

theorem galois_unit_torsion_finite_index (ψ : integer_relation_subgroup (InfinitePlace M) →+ Additive (galois_unit_subgroup M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (galois_unit_subgroup M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (galois_unit_subgroup M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrank_augmentation_eq_card_sub_one, galois_unit_rank]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have tan_101 : Module.finrank ℤ (Additive (galois_unit_subgroup M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (galois_unit_subgroup M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp tan_101)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have h_loc_13710 : Finite (Additive (galois_unit_subgroup M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at h_loc_13710
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr h_loc_13710
  exact AddSubgroup.finiteIndex_of_le le_sup_left

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
