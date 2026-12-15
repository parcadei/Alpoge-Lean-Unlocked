module
public import P.IsFractionFieldImage_M05035
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial

theorem injective_algebra_map_coordinate_family (s : ℕ) : Function.Injective (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  have e : ∀ z, ((algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s) z : integral_coordinate_family_1 s) : integral_index_type s) =
      algebraMap (extension_index_2 s) (integral_index_type s) (algebraMap (integral_parameter_space s) (extension_index_2 s) z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, e] at h'
  exact IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s) ((algebraMap (extension_index_2 s) (integral_index_type s)).injective h')

theorem torsion_free_of_injective_algebra_map {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] (h : Function.Injective (algebraMap R A)) : Module.IsTorsionFree R A :=
  ⟨fun r hr x y hxy => by
    have h0 : algebraMap R A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 MvPolynomial in
theorem w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.integral_polynomial_model : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_field_integrality_condition_3 := by
  intro s t
  classical
  let f : integral_parameter_space s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  haveI : Algebra.IsIntegral (integral_parameter_space s) (integral_coordinate_family_1 s) := ⟨fun x => integralClosure.isIntegral x⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := integral_coordinate_family_1 s) (RingHom.ker f) ⊥
    (fun a ha => by
      change algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s) a ∈ (⊥ : Ideal (integral_coordinate_family_1 s)) at ha
      rw [Ideal.mem_bot, ← map_zero (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))] at ha
      rw [injective_algebra_map_coordinate_family s ha]
      exact zero_mem _)
  have hQ' : Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s)) = RingHom.ker f := hQ
  haveI := hQp
  haveI : IsDomain (integral_coordinate_family_1 s ⧸ Q) := Ideal.Quotient.isDomain Q
  letI : Algebra (integral_parameter_space s ⧸ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))) (integral_coordinate_family_1 s ⧸ Q) :=
    (Ideal.quotientMap Q (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s)) le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (integral_parameter_space s ⧸ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))) (integral_coordinate_family_1 s ⧸ Q) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hqm, h_loc_5649⟩ := integralClosure.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk _), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂,
      h_loc_5649, map_zero]⟩
  haveI : Module.IsTorsionFree (integral_parameter_space s ⧸ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))) (integral_coordinate_family_1 s ⧸ Q) :=
    torsion_free_of_injective_algebra_map Ideal.quotientMap_injective
  haveI : Algebra.IsAlgebraic (integral_parameter_space s ⧸ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))) (integral_coordinate_family_1 s ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have H : ∀ a ∈ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s)), f a = 0 := fun a ha => by
    rw [hQ'] at ha
    exact (RingHom.mem_ker).1 ha
  letI : Algebra (integral_parameter_space s ⧸ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))) ℂ :=
    (Ideal.Quotient.lift (Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))) f H).toAlgebra
  haveI : Module.IsTorsionFree (integral_parameter_space s ⧸ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))) ℂ :=
    torsion_free_of_injective_algebra_map (RingHom.lift_injective_of_ker_le_ideal _ H hQ'.ge)
  let φ : (integral_coordinate_family_1 s ⧸ Q) →ₐ[integral_parameter_space s ⧸ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i => ?_⟩
  have e : Ideal.Quotient.mk Q (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s) (X i)) =
      algebraMap (integral_parameter_space s ⧸ Q.comap (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s))) (integral_coordinate_family_1 s ⧸ Q)
        (Ideal.Quotient.mk _ (X i)) := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
  change φ (Ideal.Quotient.mk Q (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s) (X i))) = t i
  rw [e, φ.commutes, RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk]
  simp [f]
