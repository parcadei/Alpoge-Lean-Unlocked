import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175

namespace SchemeGeometry_7
namespace PolynomialGeometry

open MvPolynomial

section h_arg_214

variable (k : Type*) [CommRing k] (ι κ : Type*)

@[reducible] noncomputable def sum_variables_algebra_1 :
    Algebra (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  (MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) :
      MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ κ) k).toRingHom.toAlgebra

attribute [local instance] sum_variables_algebra_1

theorem scalar_tower_polynomial_sum :
    IsScalarTower k (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]

noncomputable def split_variable_algebra_hom :
    MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ (MvPolynomial ι k) :=
  aeval (Sum.elim (fun i : ι => (C (X i) : MvPolynomial κ (MvPolynomial ι k)))
    (fun j : κ => (X j : MvPolynomial κ (MvPolynomial ι k))))

@[reducible] noncomputable def sum_variables_algebra :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) :=
  (split_variable_algebra_hom k ι κ).toRingHom.toAlgebra

end h_arg_214

section h_arg_1720

variable (k : Type*) [CommRing k] (ι κ : Type*)

private noncomputable def flatten_polynomial_hom_1 :
    MvPolynomial κ (MvPolynomial ι k) →+* MvPolynomial (ι ⊕ κ) k :=
  eval₂Hom (eval₂Hom (C : k →+* MvPolynomial (ι ⊕ κ) k)
      (fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) k)))
    (fun j : κ => (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) k))

private theorem uncurry_constant (a : k) :
    flatten_polynomial_hom_1 k ι κ (C (C a)) = C a := by
  simp [flatten_polynomial_hom_1]

private theorem uncurry_inner_variable (i : ι) :
    flatten_polynomial_hom_1 k ι κ (C (X i)) = X (Sum.inl i) := by
  simp [flatten_polynomial_hom_1]

private theorem uncurry_outer_variable (j : κ) :
    flatten_polynomial_hom_1 k ι κ (X j) = X (Sum.inr j) := by
  simp [flatten_polynomial_hom_1]

private theorem curry_constant (a : k) :
    split_variable_algebra_hom k ι κ (C a) = C (C a) := by
  simp only [split_variable_algebra_hom, MvPolynomial.aeval_C]
  rfl

private theorem curry_left_variable (i : ι) :
    split_variable_algebra_hom k ι κ (X (Sum.inl i)) = C (X i) := by
  simp [split_variable_algebra_hom]

private theorem curry_right_variable (j : κ) :
    split_variable_algebra_hom k ι κ (X (Sum.inr j)) = X j := by
  simp [split_variable_algebra_hom]

private theorem flatten_split_polynomial (p : MvPolynomial (ι ⊕ κ) k) :
    flatten_polynomial_hom_1 k ι κ (split_variable_algebra_hom k ι κ p) = p := by
  induction p using MvPolynomial.induction_on
  next a => rw [curry_constant, uncurry_constant]
  next q r hq hr => simp only [map_add, hq, hr]
  next q v hq =>
    rcases v with i | j
    · simp only [map_mul, hq, curry_left_variable, uncurry_inner_variable]
    · simp only [map_mul, hq, curry_right_variable, uncurry_outer_variable]

private theorem split_flatten_constant (r : MvPolynomial ι k) :
    split_variable_algebra_hom k ι κ (flatten_polynomial_hom_1 k ι κ (C r)) = C r := by
  induction r using MvPolynomial.induction_on
  next a => rw [uncurry_constant, curry_constant]
  next p q hp hq => simp only [map_add, hp, hq]
  next p i hp => simp only [map_mul, hp, uncurry_inner_variable, curry_left_variable]

private theorem split_flatten_polynomial (q : MvPolynomial κ (MvPolynomial ι k)) :
    split_variable_algebra_hom k ι κ (flatten_polynomial_hom_1 k ι κ q) = q := by
  induction q using MvPolynomial.induction_on
  next r => exact split_flatten_constant k ι κ r
  next p p' hp hp' => simp only [map_add, hp, hp']
  next p j hp => simp only [map_mul, hp, uncurry_outer_variable, curry_right_variable]

private theorem bijective_split_polynomial :
    Function.Bijective (split_variable_algebra_hom k ι κ) := by
  constructor
  · exact Function.LeftInverse.injective (flatten_split_polynomial k ι κ)
  · exact fun q => ⟨flatten_polynomial_hom_1 k ι κ q, split_flatten_polynomial k ι κ q⟩

attribute [local instance] sum_variables_algebra

private theorem formally_etale_split_polynomial :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) := by
  have hb : Function.Bijective
      (algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) :=
    bijective_split_polynomial k ι κ
  exact Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective
      (Algebra.ofId (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) hb)

end h_arg_1720

section h_arg_8259

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S]

@[reducible] noncomputable def coefficient_extension_algebra :
    Algebra (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  (MvPolynomial.map (algebraMap (MvPolynomial ι k) S)).toAlgebra

attribute [local instance] coefficient_extension_algebra

theorem coefficient_extension_algebra_map (p : MvPolynomial κ (MvPolynomial ι k)) :
    algebraMap (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) p
      = MvPolynomial.map (algebraMap (MvPolynomial ι k) S) p := rfl

end h_arg_8259

section h_arg_13562

universe u v

private theorem formally_etale_polynomial_map (R : Type u) [CommRing R] (A : Type v) [CommRing A]
    [Algebra R A] [Algebra.FormallyEtale R A] (σ : Type*) :
    @Algebra.FormallyEtale (MvPolynomial σ R) (MvPolynomial σ A) _ _
      (RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))) := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ A) :=
    RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))
  have : Algebra.FormallyEtale (MvPolynomial σ R)
      (TensorProduct R (MvPolynomial σ R) A) := inferInstance
  have e : TensorProduct R (MvPolynomial σ R) A ≃ₐ[MvPolynomial σ R] MvPolynomial σ A :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.comm R (MvPolynomial σ R) A).toRingEquiv.trans
        (MvPolynomial.algebraTensorAlgEquiv R A).toRingEquiv)
      (fun p => by
        have hp : algebraMap (MvPolynomial σ R) (TensorProduct R (MvPolynomial σ R) A) p
            = p ⊗ₜ[R] (1 : A) := rfl
        have hq : algebraMap (MvPolynomial σ R) (MvPolynomial σ A) p
            = MvPolynomial.map (algebraMap R A) p := rfl
        rw [hp, hq]
        simp)
  exact Algebra.FormallyEtale.of_equiv e

end h_arg_13562

section affine_ratio_cover_point_coordinates

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S]

noncomputable def eval_left_variables : MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ S :=
  aeval (Sum.elim (fun i : ι => (C (exists_geometric_bound_of_generators k ι S i) : MvPolynomial κ S))
    (fun j : κ => (X j : MvPolynomial κ S)))

@[reducible] noncomputable def sum_variables_algebra_2 :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  (eval_left_variables k ι κ S).toRingHom.toAlgebra

attribute [local instance] sum_variables_algebra_2
attribute [local instance] sum_variables_algebra
attribute [local instance] coefficient_extension_algebra

theorem mv_polynomial_scalar_tower :
    IsScalarTower k (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => ((eval_left_variables k ι κ S).commutes x).symm

theorem sum_variables_algebra_map (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) p = eval_left_variables k ι κ S p := rfl

@[simp] theorem algebra_map_left_variable (i : ι) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inl i))
      = C (exists_geometric_bound_of_generators k ι S i) := by
  simp [sum_variables_algebra_map, eval_left_variables]

@[simp] theorem algebra_map_inr_variable (j : κ) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inr j))
      = (X j : MvPolynomial κ S) := by
  simp [sum_variables_algebra_map, eval_left_variables]

@[simp] theorem inl_variable_eq_constant (i : ι) :
    exists_geometric_bound_of_generators k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i) = C (exists_geometric_bound_of_generators k ι S i) :=
  (chart_coordinate_eq_pullback k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)).trans (algebra_map_left_variable k ι κ S i)

theorem inl_variable_eq_algebra_map (i : ι) :
    exists_geometric_bound_of_generators k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)
      = algebraMap S (MvPolynomial κ S) (exists_geometric_bound_of_generators k ι S i) := by
  rw [MvPolynomial.algebraMap_eq]
  exact inl_variable_eq_constant k ι κ S i

@[simp] theorem polynomial_sum_coord_inr (j : κ) :
    exists_geometric_bound_of_generators k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j) = (X j : MvPolynomial κ S) :=
  (chart_coordinate_eq_pullback k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j)).trans (algebra_map_inr_variable k ι κ S j)

private theorem sum_variables_algebra_map_1 (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) p
      = split_variable_algebra_hom k ι κ p := rfl

theorem coefficient_extension_scalar_tower [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    have h1 : algebraMap k (MvPolynomial κ (MvPolynomial ι k)) x
        = C (algebraMap k (MvPolynomial ι k) x) := rfl
    have h2 : algebraMap k (MvPolynomial κ S) x = C (algebraMap k S x) := rfl
    rw [h2, h1, coefficient_extension_algebra_map, MvPolynomial.map_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S]

theorem polynomial_scalar_tower [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
      (MvPolynomial κ S) := by
  have := coefficient_extension_scalar_tower k ι κ S
  refine IsScalarTower.of_algebraMap_eq' ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [sum_variables_algebra_map, RingHom.comp_apply, sum_variables_algebra_map_1,
      eval_left_variables, split_variable_algebra_hom, MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) r
  · rcases v with i | j <;>
      simp [RingHom.comp_apply, sum_variables_algebra_map, sum_variables_algebra_map_1,
        eval_left_variables, split_variable_algebra_hom, coefficient_extension_algebra_map, chart_coordinate_eq_pullback]

theorem formally_etale_sum_variables_1 [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) := by
  have := coefficient_extension_scalar_tower k ι κ S
  have := polynomial_scalar_tower k ι κ S
  have h1 : Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k)
      (MvPolynomial κ (MvPolynomial ι k)) := formally_etale_split_polynomial k ι κ
  have h2 : Algebra.FormallyEtale (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
    formally_etale_polynomial_map (MvPolynomial ι k) S κ
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
    (MvPolynomial κ S)

variable (T : Type*) [CommRing T]

theorem algebra_map_coordinate_1 [Algebra S T] [Algebra (MvPolynomial κ S) T]
    [IsScalarTower S (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T] (i : ι) :
    algebraMap S T (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k (ι ⊕ κ) T (Sum.inl i) := by
  rw [chart_coordinate_eq_pullback k (ι ⊕ κ) T (Sum.inl i),
    IsScalarTower.algebraMap_apply (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T,
    ← chart_coordinate_eq_pullback k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i),
    inl_variable_eq_algebra_map k ι κ S i,
    ← IsScalarTower.algebraMap_apply S (MvPolynomial κ S) T]

theorem formally_etale_polynomial_tower [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial κ S) T] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T := by
  have := formally_etale_sum_variables_1 k ι κ S
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T

end affine_ratio_cover_point_coordinates

end PolynomialGeometry
end SchemeGeometry_7
