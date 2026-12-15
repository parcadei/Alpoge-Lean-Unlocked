module
public import P.BombieriLangConjecture_M17540
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open Module

variable {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]

private theorem derivation_vanishes_on_base_field (d : Derivation ℚ K K) (a : k) :
    d (algebraMap k K a) = 0 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible hint).separable
  have scaled_root_bound : Polynomial.aeval (algebraMap k K a) (minpoly ℚ a) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h := d.map_aeval (minpoly ℚ a) (algebraMap k K a)
  rw [scaled_root_bound, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero scaled_root_bound)

private noncomputable def derivation_over_intermediate_field (d : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, d.leibniz, derivation_vanishes_on_base_field, smul_zero, add_zero,
          RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    (fun a b => d.leibniz a b)

private theorem derivation_over_intermediate_apply (d : Derivation ℚ K K) (x : K) :
    derivation_over_intermediate_field (k := k) d x = d x := rfl

private noncomputable def restrict_derivation_to_rationals (d : Derivation k K K) : Derivation ℚ K K :=
  Derivation.mk' (d : K →ₗ[k] K).toAddMonoidHom.toRatLinearMap (fun a b => d.leibniz a b)

variable (k) in
private noncomputable def weighted_eval_linear {n : ℕ} (aev_100 : Fin n → Derivation ℚ K K) (j : Fin n) :
    Ω[K⁄k] →ₗ[K] K :=
  (derivation_over_intermediate_field (aev_100 j)).liftKaehlerDifferential

private theorem kaehler_lift_apply_deriv {n : ℕ} (aev_100 : Fin n → Derivation ℚ K K) (j : Fin n) (z : K) :
    weighted_eval_linear k aev_100 j (KaehlerDifferential.D k K z) = aev_100 j z := by
  simp [weighted_eval_linear, derivation_over_intermediate_apply]

private theorem differential_weighted_expansion {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Dual K (Ω[K⁄k])) : φ = ∑ j, aev_100.repr
      (restrict_derivation_to_rationals (φ.compDer (KaehlerDifferential.D k K))) j • weighted_eval_linear k aev_100 j := by
  apply Derivation.liftKaehlerDifferential_unique
  ext z
  set d := restrict_derivation_to_rationals (φ.compDer (KaehlerDifferential.D k K))
  have h : d z = ∑ j, aev_100.repr d j * aev_100 j z := by
    calc d z = (∑ j, aev_100.repr d j • aev_100 j) z := by rw [aev_100.sum_repr]
      _ = ∑ j, aev_100.repr d j * aev_100 j z := by
        rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
        simp
  show φ (KaehlerDifferential.D k K z) =
    (∑ j, aev_100.repr d j • weighted_eval_linear k aev_100 j) (KaehlerDifferential.D k K z)
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, kaehler_lift_apply_deriv, smul_eq_mul]
  exact h

private theorem linear_independent_derivation_evaluations {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) :
    LinearIndependent K (weighted_eval_linear k aev_100) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hd : ∑ j, g j • aev_100 j = 0 := by
    ext z
    have := LinearMap.congr_fun hg (KaehlerDifferential.D k K z)
    simpa [kaehler_lift_apply_deriv] using this
  exact Fintype.linearIndependent_iff.mp aev_100.linearIndependent g hd

variable (k) in
private noncomputable def torsion_galois_action_1 {n : ℕ} (aev_100 : Fin n → Derivation ℚ K K) :
    Ω[K⁄k] →ₗ[K] (Fin n → K) :=
  LinearMap.pi (weighted_eval_linear k aev_100)

private theorem differential_coordinates_apply {n : ℕ} (aev_100 : Fin n → Derivation ℚ K K) (z : K) :
    torsion_galois_action_1 k aev_100 (KaehlerDifferential.D k K z) = fun j => aev_100 j z := by
  ext j
  simp [torsion_galois_action_1, kaehler_lift_apply_deriv]

private theorem injective_differential_coordinates {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (torsion_galois_action_1 k aev_100) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine (forall_dual_apply_eq_zero_iff K w).mp fun φ => ?_
  rw [differential_weighted_expansion aev_100 φ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congr_fun hw j
  simp only [torsion_galois_action_1, LinearMap.pi_apply, Pi.zero_apply] at this
  rw [this, mul_zero]

private theorem bijective_differential_coordinates {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (torsion_galois_action_1 k aev_100) := by
  have hinj := injective_differential_coordinates (k := k) aev_100
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  have hle : finrank K (Ω[K⁄k]) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have has_independent_restrictions : n ≤ finrank K (Ω[K⁄k]) := by
    have := (linear_independent_derivation_evaluations (k := k) aev_100).fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at this
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  simp only [finrank_fin_fun]
  omega

variable (k) in
private noncomputable def derivation_volume_form {n : ℕ} (aev_100 : Fin n → Derivation ℚ K K) :
    ⋀[K]^n (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (torsion_galois_action_1 k aev_100))

private theorem wedge_differential_eq_jacobian_det {n : ℕ} (aev_100 : Fin n → Derivation ℚ K K) (z : Fin n → K) :
    derivation_volume_form k aev_100 (wedgeD_1 k n z) = (Matrix.of fun i j => aev_100 j (z i)).det := by
  rw [derivation_volume_form, wedgeD_1, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  simp only [differential_coordinates_apply]
  rfl

private theorem bijective_exterior_coordinates {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (derivation_volume_form k aev_100) := by
  obtain ⟨hinj, hsurj⟩ := bijective_differential_coordinates (k := k) aev_100
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  let e := LinearEquiv.ofBijective (torsion_galois_action_1 k aev_100) ⟨hinj, hsurj⟩
  have hrank : finrank K (Ω[K⁄k]) = n := by simpa using e.finrank_eq
  have bounded_field_representation_one : derivation_volume_form k aev_100 (exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1)) = 1 := by
    rw [derivation_volume_form, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.compLinearMap_apply]
    have : (fun i => torsion_galois_action_1 k aev_100 (e.symm (Pi.single i 1))) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      change e (e.symm (Pi.single i 1)) j = _
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Ne.symm hij]
    rw [this]
    exact Matrix.det_one
  have hs : Function.Surjective (derivation_volume_form k aev_100) := fun y =>
    ⟨y • exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1), by
      rw [map_smul, bounded_field_representation_one, smul_eq_mul, mul_one]⟩
  refine ⟨?_, hs⟩
  rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [exteriorPower.finrank_eq, hrank, Nat.choose_self, finrank_self]

theorem bombieri_lang_conjecture_holds_2 : bombieri_lang_conjecture_15 := by
  intro k K _ _ _ _ _ n m aev_100
  let φ := LinearEquiv.ofBijective (derivation_volume_form k aev_100) (bijective_exterior_coordinates aev_100)
  let ev : PluriForm_1 k K n m ≃ₗ[K] K :=
    (PiTensorProduct.congr fun _ => φ).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv
  refine ⟨ev.toLinearMap, ev.injective, fun z => ?_⟩
  simp only [ev, LinearEquiv.coe_coe, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    AlgEquiv.toLinearEquiv_apply, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact Finset.prod_congr rfl fun e _ => wedge_differential_eq_jacobian_det aev_100 (z e)

end w_arith.V.SchemeSetting_1
