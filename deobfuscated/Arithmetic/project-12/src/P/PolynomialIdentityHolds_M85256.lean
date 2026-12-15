module
public import P.DifferentialGenericPoint_M06456

@[expose] public section

noncomputable section
namespace w_arith.V.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData GrowthDualityHypotheses chart_good_locus)

theorem polynomial_identity_holds_2 : polynomial_degree_of_growth_duality := by
  intro growth_duality_hypotheses_of_size_bounds p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', exists_weighted_homogeneous_monic_relation, -, exi_115⟩ := (growth_duality_hypotheses_of_size_bounds p K n).2.2.2.2 k R hn hR
  refine ⟨R', exists_weighted_homogeneous_monic_relation, ?_⟩
  let u : WittCoordinateLift p (Option ζ) (AnalyticCoordinateData K n (Option ζ)) := exists_universal_support_polynomial p (fun _ : Option ζ => n) K
  let Y : WittCoordinateLift p ζ (AnalyticCoordinateData K n (Option ζ)) := fun w => u (some w)
  let x' : WittCoordinateLift p (Option ζ) (AnalyticCoordinateData K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : RelationTerm fun _ : Option ζ => n) := by
    simp [u, exists_universal_support_polynomial, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (AnalyticCoordinateData K n (Option ζ))) :=
      ((algebraMap (AnalyticCoordinateData K n (Option ζ)) (FractionRing (AnalyticCoordinateData K n (Option ζ)))).comp
        (algebraMap K (AnalyticCoordinateData K n (Option ζ)))).toAlgebra
    let φ : AnalyticCoordinateData K n (Option ζ) →ₐ[K] FractionRing (AnalyticCoordinateData K n (Option ζ)) :=
      { algebraMap (AnalyticCoordinateData K n (Option ζ)) (FractionRing (AnalyticCoordinateData K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (AnalyticCoordinateData K n (Option ζ)) (FractionRing (AnalyticCoordinateData K n (Option ζ))) h
    have e0 :
        (WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) x' (some w) =
        WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) x' none *
          WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) (x' none) *
          WittVector.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [map_coordinate_eval, exi_115 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, map_coordinate_eval]
  intro S _ _ x y
  let z : WittCoordinateLift p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact truncate_eval_universal_witt (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [map_coordinate_eval, map_mul, map_pow, map_pow, map_coordinate_eval] at h1
  have e1 : ev K _ (WittCoordinateLift.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : AnalyticCoordinateData K n (Option ζ) →ₐ[K] S => f R') (ev_eq_of_truncate_eq fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (WittCoordinateLift.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : AnalyticCoordinateData K n ζ →ₐ[K] S => f R) (ev_eq_of_truncate_eq fun w => hu (some w))
  have spe_100 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_variable z _
  rw [e1, e2, spe_100] at h1
  exact h1

end w_arith.V.local_taylor_congruence
