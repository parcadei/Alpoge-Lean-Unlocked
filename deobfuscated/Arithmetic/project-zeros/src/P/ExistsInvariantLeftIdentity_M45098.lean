import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.IdealSetUnitSubgroup_M98714
import P.GaloisMapsIdealSet_M57215
import P.PermuteIntegerFunctionsMem_M49829
import P.ExistsUnitFixedByStabilizer_M85534
import P.EqZeroOfSumZeroOfMulVecZero_M00474

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem coe_galois_units_hom (σ : Gal(M/K)) (x : Mˣ) :
    ((galois_units_hom K M σ x : Mˣ) : M) = σ (x : M) := rfl

private noncomputable def galois_infinite_place (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out

private theorem exists_galois_translate_infinite_place (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • galois_infinite_place (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [galois_infinite_place, ← hg, inv_smul_smul]

private theorem galois_infinite_place_smul (σ : Gal(M/K)) (w : InfinitePlace M) :
    galois_infinite_place (K := K) (σ • w) = galois_infinite_place (K := K) w := by
  unfold galois_infinite_place
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))

private noncomputable def quartic_coordinate (w : InfinitePlace M) : Gal(M/K) :=
  (exists_galois_translate_infinite_place (K := K) w).choose

private theorem infinite_place_quartic_coordinate (w : InfinitePlace M) : quartic_coordinate (K := K) w • galois_infinite_place (K := K) w = w :=
  (exists_galois_translate_infinite_place (K := K) w).choose_spec

private noncomputable def infinite_place_unit (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (exists_unit_fixed_by_stabilizer (K := K) v).choose

private theorem log_unit_at_other_place (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((infinite_place_unit (K := K) v : Mˣ) : M)) < 0 :=
  (exists_unit_fixed_by_stabilizer (K := K) v).choose_spec.1 w h

private theorem stabilizer_fixes_unit (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((infinite_place_unit (K := K) v : Mˣ) : M) = (infinite_place_unit (K := K) v : Mˣ) :=
  (exists_unit_fixed_by_stabilizer (K := K) v).choose_spec.2 g h

private noncomputable def exi_112 (w : InfinitePlace M) : Mˣ :=
  galois_units_hom K M (quartic_coordinate (K := K) w) (infinite_place_unit (K := K) (galois_infinite_place (K := K) w))

private theorem infinite_place_invariant_identity (w : InfinitePlace M) : exi_112 (K := K) w ∈ galois_unit_subgroup M :=
  galois_units_stable _ _ ⟨_, rfl⟩

private theorem galois_stabilizer_infinite_place (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • galois_infinite_place (K := K) w = w) :
    exi_112 (K := K) w = galois_units_hom K M g (infinite_place_unit (K := K) (galois_infinite_place (K := K) w)) := by
  apply Units.ext
  rw [exi_112, coe_galois_units_hom, coe_galois_units_hom]
  have hfix : (g⁻¹ * quartic_coordinate (K := K) w) • galois_infinite_place (K := K) w = galois_infinite_place (K := K) w := by
    rw [mul_smul, infinite_place_quartic_coordinate, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (stabilizer_fixes_unit (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1

private theorem place_unit_equivariant (σ : Gal(M/K)) (w : InfinitePlace M) :
    galois_units_hom K M σ (exi_112 (K := K) w) = exi_112 (K := K) (σ • w) := by
  rw [galois_stabilizer_infinite_place (σ • w) (σ * quartic_coordinate (K := K) w) (by rw [galois_infinite_place_smul, mul_smul, infinite_place_quartic_coordinate]), galois_infinite_place_smul]
  apply Units.ext
  rw [exi_112, coe_galois_units_hom, coe_galois_units_hom, coe_galois_units_hom, AlgEquiv.mul_apply]

private theorem log_place_unit_ne (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((exi_112 (K := K) w : Mˣ) : M)) < 0 := by
  have eva_108 : (quartic_coordinate (K := K) w)⁻¹ • w' ≠ galois_infinite_place (K := K) w := by
    intro h'
    apply h
    rw [← infinite_place_quartic_coordinate (K := K) w, ← h', smul_inv_smul]
  have := log_unit_at_other_place (K := K) (galois_infinite_place (K := K) w) _ eva_108
  rw [InfinitePlace.smul_apply] at this
  simpa [exi_112, coe_galois_units_hom, AlgEquiv.aut_inv] using this

private noncomputable def place_unit_product_1 (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, exi_112 (K := K) w ^ f w

private theorem place_unit_product (f : InfinitePlace M → ℤ) : place_unit_product_1 (K := K) f ∈ galois_unit_subgroup M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (infinite_place_invariant_identity w) _

private noncomputable def marked_curve_uniformization : integer_relation_subgroup (InfinitePlace M) →+ Additive (galois_unit_subgroup M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨place_unit_product_1 (K := K) (f : InfinitePlace M → ℤ), place_unit_product (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change place_unit_product_1 (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      place_unit_product_1 (K := K) (f : InfinitePlace M → ℤ) * place_unit_product_1 (K := K) (g : InfinitePlace M → ℤ)
    simp only [place_unit_product_1, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])

private theorem multiplicative_place_transform (f : integer_relation_subgroup (InfinitePlace M)) :
    ((Additive.toMul (marked_curve_uniformization (K := K) f) : galois_unit_subgroup M) : Mˣ) = place_unit_product_1 (K := K) (f : InfinitePlace M → ℤ) := rfl

private theorem log_place_unit_product (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((place_unit_product_1 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((exi_112 (K := K) w : Mˣ) : M)) := by
  rw [place_unit_product_1, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'

theorem exists_equivariant_unit_map (σ : Gal(M/K)) :
    ∃ ψ : integer_relation_subgroup (InfinitePlace M) →+ Additive (galois_unit_subgroup M),
      (∀ f, ψ (restrict_add_end (permute_integer_functions (infinite_place_perm K M σ)) (integer_relation_subgroup (InfinitePlace M))
          (permute_integer_functions_mem _) f) =
        restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨marked_curve_uniformization (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change place_unit_product_1 (K := K) (fun w => (f : InfinitePlace M → ℤ) (infinite_place_perm K M σ w)) =
      galois_units_hom K M σ (place_unit_product_1 (K := K) (f : InfinitePlace M → ℤ))
    rw [place_unit_product_1, place_unit_product_1, map_prod]
    simp only [map_zpow, place_unit_equivariant]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [infinite_place_perm, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (place_unit_product_1 (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (marked_curve_uniformization (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (marked_curve_uniformization (K := K) f))).mp hfin
      exact (galois_unit_subgroup M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((place_unit_product_1 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((place_unit_product_1 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := eq_zero_of_sum_zero_of_mul_vec_zero
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((exi_112 (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (log_place_unit_ne w w' h))
      (fun w => by
        obtain ⟨v, wed_100⟩ := infinite_place_invariant_identity (K := K) w
        rw [← wed_100]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := log_place_unit_product (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((exi_112 (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((exi_112 (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
