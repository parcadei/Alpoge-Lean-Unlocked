module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace jacobian_derivation_kernel_spec

section Construction

local instance (priority := 10000) x_loc_2 : Algebra ℚ E := OreLocalization.instAlgebra

theorem coeff_derivative_inner (g : BinaryPolynomial_1) (n : ℕ) : (deriv_coordinate_ratio g).coeff n = derivative (g.coeff n) := by
  rw [deriv_coordinate_ratio, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem deriv_coordinate_eq_one : deriv_coordinate_ratio (C X) = 1 := by
  ext n : 1
  rw [coeff_derivative_inner, coeff_C, coeff_one]
  split_ifs <;> simp

def binary_coordinate_derivation : Derivation ℚ BinaryPolynomial_1 BinaryPolynomial_1 :=
  Derivation.mk'
    { toFun := deriv_coordinate_ratio
      map_add' := fun a b => by ext n : 1; simp [coeff_derivative_inner]
      map_smul' := fun q a => by ext n : 1; simp [coeff_derivative_inner] }
    (fun a b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm b]
      ext n : 1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_derivative_inner, coeff_mul, coeff_add, map_sum,
        derivative_mul, Finset.sum_add_distrib]
      rw [add_comm])

def binary_polynomial_derivation : Derivation ℚ BinaryPolynomial_1 BinaryPolynomial_1 := (derivative' : Derivation ℚ[X] BinaryPolynomial_1 BinaryPolynomial_1).restrictScalars ℚ

theorem binary_derivation_eq_derivative (g : BinaryPolynomial_1) : binary_polynomial_derivation g = derivative g := rfl

def exists_countable_compatible_extension (d : Derivation ℚ BinaryPolynomial_1 BinaryPolynomial_1) : Derivation ℚ E E :=
  (((Algebra.linearMap BinaryPolynomial_1 E).compDer d).liftKaehlerDifferential.liftBaseChange E ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ BinaryPolynomial_1 E).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ E)

theorem extend_derivation_apply (d : Derivation ℚ BinaryPolynomial_1 BinaryPolynomial_1) (g : BinaryPolynomial_1) : exists_countable_compatible_extension d (ι g) = ι (d g) := by
  simp [exists_countable_compatible_extension, ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def exists_nearby_value_with_bounded_finset (f : BinaryPolynomial_1) : Derivation ℚ E E :=
  exists_countable_compatible_extension binary_coordinate_derivation - (ι (deriv_coordinate_ratio f) / ι (derivative f)) • exists_countable_compatible_extension binary_polynomial_derivation

theorem derivation_ratio_formula (f g : BinaryPolynomial_1) :
    exists_nearby_value_with_bounded_finset f (ι g) = ι (deriv_coordinate_ratio g) - ι (deriv_coordinate_ratio f) / ι (derivative f) * ι (derivative g) := by
  simp [exists_nearby_value_with_bounded_finset, extend_derivation_apply, binary_coordinate_derivation, binary_derivation_eq_derivative]

end Construction

theorem exists_derivation_change_algebra {a₁ a₂ : Algebra ℚ E} {m₁ m₂ : Module ℚ E}
    (D : @Derivation ℚ E E _ _ _ a₁ _ m₁) :
    ∃ D' : @Derivation ℚ E E _ _ _ a₂ _ m₂, ∀ z, D' z = D z := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

def derivation_constant_field_3 (D : Derivation ℚ E E) : IntermediateField ℚ E where
  carrier := {z | D z = 0}
  mul_mem' {a b} ha hb := by simp_all [D.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := D.map_zero
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a ha := by simp_all [D.leibniz_inv]

theorem derivation_zero_of_algebraic_3 (D : Derivation ℚ E E) (k : IntermediateField ℚ E)
    (hk : ∀ c ∈ k, D c = 0) {z : E} (hz : IsAlgebraic k z) : D z = 0 := by
  let D' : Derivation k E E := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c a => by simp [Algebra.smul_def, D.leibniz, hk c c.2] }
    (fun a b => D.leibniz a b)
  have h := D'.map_aeval (minpoly k z) z
  rw [minpoly.aeval, D'.map_zero, smul_eq_mul] at h
  have hsep : aeval z (derivative (minpoly k z)) ≠ 0 :=
    (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k z)
  exact (mul_eq_zero.mp h.symm).resolve_left hsep

theorem trdeg_eq_two : Algebra.trdeg ℚ E = 2 := by
  have : FaithfulSMul BinaryPolynomial_1 E :=
    (faithfulSMul_iff_algebraMap_injective BinaryPolynomial_1 E).mpr (IsFractionRing.injective BinaryPolynomial_1 E)
  have h1 : Algebra.trdeg ℚ BinaryPolynomial_1 = 2 := by
    rw [← trdeg_add_eq ℚ ℚ[X] (A := BinaryPolynomial_1), Polynomial.trdeg_of_isDomain,
      Polynomial.trdeg_of_isDomain]
    norm_num
  have h2 : Algebra.trdeg BinaryPolynomial_1 E = 0 := by
    have := IsLocalization.isAlgebraic (S := E) (nonZeroDivisors BinaryPolynomial_1)
    exact trdeg_eq_zero
  have : @IsScalarTower ℚ BinaryPolynomial_1 E _ Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [← trdeg_add_eq ℚ BinaryPolynomial_1 (A := E), h1, h2, add_zero]

theorem transcendental_of_derivative_ne_zero (f : BinaryPolynomial_1) (hf : ι (derivative f) ≠ 0) : Transcendental ℚ (ι f) := by
  intro h
  obtain ⟨derivation_y_eq, hlo_117⟩ := exists_derivation_change_algebra (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (exists_countable_compatible_extension binary_polynomial_derivation)
  have h0 := derivation_zero_of_algebraic_3 derivation_y_eq ⊥
    (fun c hc => by obtain ⟨q, rfl⟩ := mem_bot.mp hc; exact Derivation.map_algebraMap _ q)
    (h.extendScalars (algebraMap ℚ (⊥ : IntermediateField ℚ E)).injective)
  rw [hlo_117, extend_derivation_apply] at h0
  exact hf h0

end jacobian_derivation_kernel_spec

open jacobian_derivation_kernel_spec in
theorem matrix_family_coordinate_derivation : jacobian_derivation_kernel_spec := by
  intro f hf hc
  have hfy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have h_ne_zero_1247 : ι (derivative f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr hfy
  obtain ⟨D, h_loc_1639⟩ := exists_derivation_change_algebra (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (exists_nearby_value_with_bounded_finset f)
  have hD : ∀ g, D (ι g) * ι (derivative f) = ι (deriv_coordinate_ratio g * derivative f - derivative g * deriv_coordinate_ratio f) := by
    intro g
    rw [h_loc_1639, derivation_ratio_formula]
    have h' := h_ne_zero_1247
    simp only [ι, map_sub, map_mul] at h' ⊢
    field_simp
  have hDf : D (ι f) = 0 := by
    have : D (ι f) * ι (derivative f) = 0 := by
      rw [hD f]
      simp [ι, mul_comm]
    exact (mul_eq_zero.mp this).resolve_right h_ne_zero_1247
  have hne_103 : D (ι (C X)) = 1 := by
    rw [h_loc_1639, derivation_ratio_formula, deriv_coordinate_eq_one, derivative_C]
    simp [ι]
  have exists_det_difference_representation : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := by
    intro z
    constructor
    · intro hz
      by_contra hnot
      have h_loc_9807 : ¬ IsAlgebraic ℚ⟮ι f⟯ z := fun h => hnot (hc z h)
      have h_le_3549 : Algebra.adjoin ℚ (Set.range fun _ : Unit => ι f) ≤ ℚ⟮ι f⟯.toSubalgebra :=
        Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact mem_adjoin_simple_self ℚ (ι f))
      have hind : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim z fun _ => ι f) :=
        AlgebraicIndependent.option_iff.mpr
          ⟨algebraicIndependent_unique_type_iff.mpr (transcendental_of_derivative_ne_zero f h_ne_zero_1247),
            fun h => h_loc_9807 (h.tower_top_of_subalgebra_le h_le_3549)⟩
      have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [trdeg_eq_two]; simp)
      have halg := hb.isAlgebraic
      have hle : Algebra.adjoin ℚ (Set.range fun o : Option Unit => o.elim z fun _ => ι f) ≤
          (derivation_constant_field_3 D).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨o, rfl⟩
        cases o
        exacts [hz, hDf]
      have h0 := derivation_zero_of_algebraic_3 D (derivation_constant_field_3 D) (fun c hc => hc)
        ((Algebra.IsAlgebraic.isAlgebraic (ι (C X))).tower_top_of_subalgebra_le hle)
      rw [hne_103] at h0
      exact one_ne_zero h0
    · intro hz
      exact (adjoin_simple_le_iff.mpr hDf : ℚ⟮ι f⟯ ≤ derivation_constant_field_3 D) hz
  exact ⟨D, hne_103, hD, exists_det_difference_representation⟩

end w_arith.Deduction_1.RationalValues_1
