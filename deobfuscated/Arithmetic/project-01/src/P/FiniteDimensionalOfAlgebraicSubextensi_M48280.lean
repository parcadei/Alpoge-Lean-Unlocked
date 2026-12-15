module
public import P.EtaleChartIsScalarTower_M01935

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1

namespace IntegralSpecialization

theorem exists_integral_multiple_mv_polynomial {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) q = (N : MvPolynomial σ ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨a.den, a.den_nz, monomial s a.num, ?_⟩
    have h : algebraMap ℤ ℚ a.num = (a.den : ℚ) * a := by
      rw [eq_intCast, mul_comm]; exact (Rat.mul_den_eq_num a).symm
    rw [map_monomial, h, ← C_mul_monomial, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ)]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : MvPolynomial σ ℤ) * q₁ + (N₁ : MvPolynomial σ ℤ) * q₂, ?_⟩
    rw [map_add, map_mul, map_mul, h₁, h₂, map_natCast, map_natCast, Nat.cast_mul]
    ring

theorem exists_clear_polynomial_denominators {σ : Type} (p : Polynomial (MvPolynomial σ ℚ)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : Polynomial (MvPolynomial σ ℤ), q.map (map (algebraMap ℤ ℚ)) = (N : _) * p := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨N, hN, q, hq⟩ := exists_integral_multiple_mv_polynomial a
    refine ⟨N, hN, Polynomial.monomial n q, ?_⟩
    rw [Polynomial.map_monomial, hq, ← Polynomial.C_mul_monomial, ← map_natCast Polynomial.C]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : Polynomial (MvPolynomial σ ℤ)) * q₁ + (N₁ : _) * q₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, h₁, h₂, Polynomial.map_natCast,
      Polynomial.map_natCast, Nat.cast_mul]
    ring

end IntegralSpecialization

open IntegralSpecialization

variable {E : FinitelyIndexedField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ProjectiveImageCriterion
variable (M : ProjectiveImageCriterion g w)

attribute [local instance] polynomial_algebra_structure rational_function_algebra_structure

def rational_coordinate_polynomial_1 : Polynomial (MvPolynomial (Fin M.dim) ℚ) := M.minimal.map (map (algebraMap ℤ ℚ))

theorem defining_polynomial_monic : M.rational_coordinate_polynomial_1.Monic := M.mapped_monic.map _

theorem nat_degree_eq_minimal : M.rational_coordinate_polynomial_1.natDegree = M.minimal.natDegree :=
  M.mapped_monic.natDegree_map _

theorem coe_aeval_mapped_polynomial (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (x : gen w) :
    ((Polynomial.aeval x (q.map (map (algebraMap ℤ ℚ))) : gen w) : E.K) =
      q.eval₂ (aeval (R := ℤ) M.multiindex_weight).toRingHom (x : E.K) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have h := Polynomial.hom_eval₂ q ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    (map (algebraMap ℤ ℚ))) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.multiindex_weight).toRingHom := RingHom.ext fun p => by
    show ((algebraMap _ (gen w) (map (algebraMap ℤ ℚ) p) : gen w) : E.K) = _
    rw [coe_algebra_map_eq_aeval, aeval_map_algebraMap]
    rfl
  rw [hc] at h
  exact h

theorem aeval_generator_eq_zero_iff_dvd (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    Polynomial.aeval M.distinguished_generator (q.map (map (algebraMap ℤ ℚ))) = 0 ↔ M.minimal ∣ q := by
  rw [← M.polynomial_tower_condition_2, polynomial_evaluation_identity_1]
  change _ ↔ Polynomial.eval₂ _ M.distinguished_field_element q = 0
  rw [← integral_element_coercion, ← coe_aeval_mapped_polynomial]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.val_injective h⟩

theorem aeval_defining_polynomial_eq_zero : Polynomial.aeval M.distinguished_generator M.rational_coordinate_polynomial_1 = 0 := (M.aeval_generator_eq_zero_iff_dvd _).mpr dvd_rfl

theorem coordinate_integral_over_polynomial_ring : IsIntegral (MvPolynomial (Fin M.dim) ℚ) M.distinguished_generator :=
  ⟨M.rational_coordinate_polynomial_1, M.defining_polynomial_monic, M.aeval_defining_polynomial_eq_zero⟩

theorem minpoly_integral_generator_eq : minpoly (MvPolynomial (Fin M.dim) ℚ) M.distinguished_generator = M.rational_coordinate_polynomial_1 := by
  refine Polynomial.eq_of_monic_of_associated (minpoly.monic M.coordinate_integral_over_polynomial_ring) M.defining_polynomial_monic
    (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd M.coordinate_integral_over_polynomial_ring M.aeval_defining_polynomial_eq_zero) ?_)
  obtain ⟨N, hN, q, hq⟩ := exists_clear_polynomial_denominators (minpoly (MvPolynomial (Fin M.dim) ℚ) M.distinguished_generator)
  have tan_101 : Polynomial.aeval M.distinguished_generator (q.map (map (algebraMap ℤ ℚ))) = 0 := by
    rw [hq, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨r, hr⟩ := (M.aeval_generator_eq_zero_iff_dvd q).mp tan_101
  have hunit : IsUnit ((N : Polynomial (MvPolynomial (Fin M.dim) ℚ))) := by
    have h := ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN : (N : ℚ) ≠ 0)).map
      (MvPolynomial.C : ℚ →+* MvPolynomial (Fin M.dim) ℚ)).map
      (Polynomial.C : MvPolynomial (Fin M.dim) ℚ →+* Polynomial (MvPolynomial (Fin M.dim) ℚ))
    simpa only [map_natCast] using h
  obtain ⟨u, hu⟩ := hunit
  refine ⟨↑u⁻¹ * r.map (map (algebraMap ℤ ℚ)), ?_⟩
  rw [← mul_assoc, mul_comm M.rational_coordinate_polynomial_1, mul_assoc, rational_coordinate_polynomial_1, ← Polynomial.map_mul, ← hr, hq, ← mul_assoc,
    ← hu, Units.inv_mul, one_mul]

theorem aeval_integer_substitution (p : MvPolynomial (Fin M.dim) ℤ) :
    aeval w (aeval (R := ℤ) M.base p) = aeval (R := ℤ) M.multiindex_weight p := by
  rw [← AlgHom.comp_apply, comp_aeval]; rfl

theorem aeval_eval_comp (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    aeval w (q.eval₂ (aeval (R := ℤ) M.base).toRingHom u) =
      q.eval₂ (aeval (R := ℤ) M.multiindex_weight).toRingHom (aeval w u) := by
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.multiindex_weight).toRingHom := RingHom.ext M.aeval_integer_substitution
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact h2

theorem eval_numerator_eq_aeval (l : ι) :
    algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) * generator_at w l =
      Polynomial.aeval M.distinguished_generator ((M.num l).map (map (algebraMap ℤ ℚ))) := by
  apply Subtype.val_injective
  have h := M.den_mul l
  rw [witt_constraint_polynomials, RingHom.mem_ker, map_sub, map_mul, aeval_X] at h
  change aeval w (aeval (R := ℤ) M.base M.den) * w l -
    aeval w ((M.num l).eval₂ (aeval (R := ℤ) M.base).toRingHom M.prim) = 0 at h
  rw [aeval_integer_substitution, aeval_eval_comp, sub_eq_zero] at h
  rw [IntermediateField.coe_mul, coe_algebra_map_eq_aeval, aeval_map_algebraMap, coe_aeval_mapped_polynomial, integral_element_coercion]
  exact h

theorem adjoin_primitive_element_eq_top : Algebra.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.distinguished_generator} = ⊤ := by
  have hint : IsIntegral (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.distinguished_generator := M.coordinate_integral_over_polynomial_ring.tower_top
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, eq_top_iff]
  intro x _
  let S := IntermediateField.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.distinguished_generator}
  let T : IntermediateField ℚ (gen w) := S.toSubfield.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have exists_mvpolynomial_of_bivariate : ∀ p : Polynomial (MvPolynomial (Fin M.dim) ℚ), Polynomial.aeval M.distinguished_generator p ∈ T := fun p => by
    show _ ∈ S
    rw [← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin M.dim) ℚ))]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hw : ∀ l, generator_at w l ∈ T := fun l => by
    have hd : algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.polynomial_algebra_map_injective.eq_iff,
        ← map_zero (map (algebraMap ℤ ℚ) : MvPolynomial (Fin M.dim) ℤ →+* _),
        (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int).eq_iff]
      exact M.den_ne_zero
    have hm : generator_at w l = Polynomial.aeval M.distinguished_generator ((M.num l).map (map (algebraMap ℤ ℚ))) /
        algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) := by
      rw [eq_div_iff hd, mul_comm, M.eval_numerator_eq_aeval]
    rw [hm]
    refine div_mem (exists_mvpolynomial_of_bivariate _) ?_
    show _ ∈ S
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (gen w)]
    exact IntermediateField.algebraMap_mem _ _
  have hle : gen w ≤ T.map (gen w).val :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact ⟨generator_at w l, hw l, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  show x ∈ S
  exact this ▸ hy

def generic_power_basis : PowerBasis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  PowerBasis.ofAdjoinEqTop M.coordinate_integral_over_polynomial_ring.tower_top M.adjoin_primitive_element_eq_top

theorem generic_power_basis_gen : M.generic_power_basis.gen = M.distinguished_generator := PowerBasis.ofAdjoinEqTop_gen _ _

instance finite_dimensional_of_algebraic_subextension : FiniteDimensional (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  M.generic_power_basis.finite

theorem power_basis_dim_eq_nat_degree : M.generic_power_basis.dim = M.minimal.natDegree := by
  rw [← PowerBasis.natDegree_minpoly, generic_power_basis_gen,
    minpoly.isIntegrallyClosed_eq_field_fractions' _ M.coordinate_integral_over_polynomial_ring, minpoly_integral_generator_eq,
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _), nat_degree_eq_minimal]

def order : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w) := Algebra.adjoin _ {M.distinguished_generator}

theorem order_eq_span_power_basis : Subalgebra.toSubmodule M.order =
    Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range M.generic_power_basis.basis) := by
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, order, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    have hpos : 0 < M.rational_coordinate_polynomial_1.natDegree := by
      rw [← M.minpoly_integral_generator_eq]; exact minpoly.natDegree_pos M.coordinate_integral_over_polynomial_ring
    have hne1 : M.rational_coordinate_polynomial_1 ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at hpos; exact lt_irrefl _ hpos
    have hlt := Polynomial.natDegree_modByMonic_lt p M.defining_polynomial_monic hne1
    rw [nat_degree_eq_minimal, ← power_basis_dim_eq_nat_degree] at hlt
    show Polynomial.aeval M.distinguished_generator p ∈ _
    rw [← Polynomial.aeval_modByMonic_eq_self_of_root M.aeval_defining_polynomial_eq_zero, Polynomial.aeval_eq_sum_range' hlt]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩)
    rw [PowerBasis.coe_basis, generic_power_basis_gen]
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [PowerBasis.coe_basis, generic_power_basis_gen]
    exact Subalgebra.pow_mem M.order (Algebra.subset_adjoin (Set.mem_singleton _)) (i : ℕ)

theorem linear_independent_of_fin_independent : LinearIndependent (MvPolynomial (Fin M.dim) ℚ) M.generic_power_basis.basis :=
  M.generic_power_basis.basis.linearIndependent.restrict_scalars (fun a b h => IsFractionRing.injective
    (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (by simpa only [Algebra.algebraMap_eq_smul_one] using h))

end ProjectiveImageCriterion

namespace IntegralSpecialization

theorem exists_integral_representative_of_local {A F : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field F]
    [Algebra A F] [IsFractionRing A F] (c : F)
    (h : ∀ π : A, Prime π → ∃ a : A, ¬π ∣ a ∧ ∃ r, algebraMap A F r = algebraMap A F a * c) :
    ∃ r, algebraMap A F r = c := by
  obtain ⟨u, v, huv, rfl⟩ := IsFractionRing.exists_reduced_fraction A c
  by_cases wed_100 : IsUnit (v : A)
  · obtain ⟨t, ht⟩ := wed_100
    refine ⟨u * ↑t⁻¹, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
    rw [← map_mul, mul_assoc, ← ht, Units.inv_mul, mul_one]
  · exfalso
    obtain ⟨π, hπ, uniformizer_valuation_lt_one⟩ := WfDvdMonoid.exists_irreducible_factor wed_100 (nonZeroDivisors.coe_ne_zero v)
    have hπ' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
    obtain ⟨a, ha, r, hr⟩ := h π hπ'
    have hrv : r * v = a * u := IsFractionRing.injective A F (by
      rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    have hdvd : π ∣ a * u := hrv ▸ dvd_mul_of_dvd_right uniformizer_valuation_lt_one r
    rcases hπ'.dvd_or_dvd hdvd with h1 | h1
    · exact ha h1
    · exact hπ'.not_isUnit (huv h1 uniformizer_valuation_lt_one)

end IntegralSpecialization

namespace ProjectiveImageCriterion
variable (M : ProjectiveImageCriterion g w)
attribute [local instance] polynomial_algebra_structure rational_function_algebra_structure

theorem order_submodule_integral : polynomial_submodule_integrality_condition (Subalgebra.toSubmodule M.order) := by
  intro x hx
  have hc : ∀ i, ∃ r, algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ)) r =
      M.generic_power_basis.basis.repr x i := fun i => by
    refine exists_integral_representative_of_local _ fun π hπ => ?_
    obtain ⟨a, ha, hax⟩ := hx π hπ
    refine ⟨a, ha, ?_⟩
    rw [order_eq_span_power_basis, Submodule.mem_span_range_iff_exists_fun] at hax
    obtain ⟨c, hc⟩ := hax
    refine ⟨c i, ?_⟩
    have h1 := congrArg (fun y => M.generic_power_basis.basis.repr y i) hc
    simp only [← algebraMap_smul (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (c _), ← algebraMap_smul
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) a, map_smul, Module.Basis.repr_sum_self] at h1
    simpa [Algebra.smul_def] using h1
  choose r hr using hc
  rw [← M.generic_power_basis.basis.sum_repr x, order_eq_span_power_basis]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← hr i, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end ProjectiveImageCriterion
end w_arith.number_field_absolute_value_condition_33
