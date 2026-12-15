import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.IdealSetUnitSubgroup_M98714
import P.GaloisMapsIdealSet_M57215
import P.LevelAndCoeffOfPowEqOne_M49573
import P.LevelConditionAndCoefficientEq_M39092
import P.NonemptyKernelQuotientEquiv_M20016
import P.PermuteIntegerFunctionsMem_M49829
import P.GaloisPlacePowApply_M94737
import P.ExistsInvariantLeftIdentity_M45098
import P.GaloisUnitRank_M13686

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma coe_restrict_pow_apply {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((restrict_add_end φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((restrict_add_end φ H h) ^ (k + 1)) x : A)
        = (((restrict_add_end φ H h) ^ k) (restrict_add_end φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl

private lemma galois_unit_pow_apply (σ : Gal(M/K)) (k : ℕ) (x : Additive (galois_unit_subgroup M)) :
    ((((((restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ)) ^ k) x).toMul :
      galois_unit_subgroup M) : Mˣ) : M) = (σ ^ k) (((x.toMul : galois_unit_subgroup M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ)) ^ (k + 1)) x).toMul :
          galois_unit_subgroup M) : Mˣ) : M)
        = ((((((restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ)) ^ k)
            (restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ) x)).toMul :
            galois_unit_subgroup M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : galois_unit_subgroup M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : galois_unit_subgroup M) : Mˣ) : M) := by rw [pow_succ]; rfl

theorem unit_index_power_eq (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    endomorphism_level_condition (restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ)) (Module.finrank K M) ∧
      endomorphism_coefficient (restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ))
        (Module.finrank K M) = (2 ^ (real_places_1 K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with h_arg_13580
  set σA := restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ) with h_loc_12459
  set σS := restrict_add_end (permute_integer_functions (infinite_place_perm K M σ)) (integer_relation_subgroup (InfinitePlace M))
    (permute_integer_functions_mem _) with h_loc_10511
  have hn : σ ^ n = 1 := by
    rw [h_arg_13580, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (galois_unit_pow_apply σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, h_arg_893, hψ⟩ := exists_equivariant_unit_map σ
  set T := AddCommGroup.torsion (Additive (galois_unit_subgroup M)) with h_arg_13751
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set h_loc_21545 := restrict_add_end σA T hT with h_loc_23734
  have : Finite T := finite_galois_unit_torsion
  have h_loc_7910 : h_loc_21545 ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (coe_restrict_pow_apply σA T hT n t).trans (by rw [hA]; rfl)
  set h_loc_12283 : AddMonoid.End (integer_relation_subgroup (InfinitePlace M) × T) := AddMonoidHom.prodMap σS h_loc_21545 with h_loc_19612
  set Φ : integer_relation_subgroup (InfinitePlace M) × T →+ Additive (galois_unit_subgroup M) := ψ.coprod T.subtype with h_arg_12975
  have hΦ : ∀ p, Φ (h_loc_12283 p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((h_loc_21545 t : T) : Additive (galois_unit_subgroup M)) = σA (ψ f + (t : Additive (galois_unit_subgroup M)))
    rw [map_add, h_arg_893 f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (galois_unit_subgroup M)) = 0 := h
    have h1 : ψ f = -(t : Additive (galois_unit_subgroup M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (galois_unit_subgroup M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with h_arg_3458
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨h_loc_12283 p, hΦ p⟩
  set h_loc_10600 := restrict_add_end σA H hH with h_mem_644
  have : H.FiniteIndex := by
    have := galois_unit_torsion_finite_index ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [h_arg_12975]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [h_arg_12975]⟩
  obtain ⟨h_le_8069, h_mem_18⟩ := level_condition_and_coefficient_eq σA n hA H h_loc_10600 (fun _ => rfl)
  let e : (integer_relation_subgroup (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (h_loc_12283 a) = h_loc_10600 (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := iterate_fixed_points_add_equiv h_loc_12283 h_loc_10600 n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := integral_tensor_lattice_product σS h_loc_21545 h_loc_12283 (fun _ => rfl) n
  obtain ⟨⟨adj_101, pol_110⟩, h_loc_17165⟩ := level_and_coeff_of_pow_eq_one h_loc_21545 n h_loc_7910
  obtain ⟨⟨hS0, hS1⟩, h_mem_1460⟩ := permute_place_functions σ hσ
  let pair_eq_code_of_equality : integral_differential_tensor_lattice h_loc_10600 n ≃ integral_differential_tensor_lattice σS n × integral_differential_tensor_lattice h_loc_21545 n := (e0.symm.trans p0).toEquiv
  let f1 : iterate_fixed_points h_loc_10600 n ≃ iterate_fixed_points σS n × iterate_fixed_points h_loc_21545 n := (e1.symm.trans p1).toEquiv
  have hfH : endomorphism_level_condition h_loc_10600 n := ⟨Finite.of_equiv _ pair_eq_code_of_equality.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨h_le_8069.mp hfH, ?_⟩
  rw [← h_mem_18, ← h_mem_1460]
  have c0 : Nat.card (integral_differential_tensor_lattice h_loc_10600 n) = Nat.card (integral_differential_tensor_lattice σS n) * Nat.card (integral_differential_tensor_lattice h_loc_21545 n) := by
    rw [Nat.card_congr pair_eq_code_of_equality, Nat.card_prod]
  have c1 : Nat.card (iterate_fixed_points h_loc_10600 n) = Nat.card (iterate_fixed_points σS n) * Nat.card (iterate_fixed_points h_loc_21545 n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (iterate_fixed_points h_loc_21545 n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := iterate_fixed_points h_loc_21545 n)).ne'
  have hb : (Nat.card (integral_differential_tensor_lattice h_loc_21545 n) : ℚ) = Nat.card (iterate_fixed_points h_loc_21545 n) := (div_eq_one_iff_eq hd).mp h_loc_17165
  unfold endomorphism_coefficient
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
