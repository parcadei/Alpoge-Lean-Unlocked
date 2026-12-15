import P.SatisfiesPresentation_M26491

noncomputable section

namespace ExplicitBounds_1.PolynomialDifferential_3
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem witt_lift_ext_of_aeval {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n k : ℕ} {R : IntegralPolynomialModel.polynomial_coordinate_index K n ζ} {R' : IntegralPolynomialModel.polynomial_coordinate_index K n (Option ζ)}
    (exi_115 : ∀ (S : Type) [Field S] [Algebra K S] (x : WittCoordinateLift p (Option ζ) S) (y : WittCoordinateLift p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (x : WittCoordinateLift p (Option ζ) A) (y : WittCoordinateLift p ζ A)
    (h0 : (x none).coeff 0 ≠ 0) (hx : ∀ w, x (some w) = x none * y w) :
    ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  let φ : A →ₐ[K] FractionRing A := IsScalarTower.toAlgHom K A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hc : ((WittCoordinateLift.map (φ : A →+* FractionRing A) x) none).coeff 0 = φ ((x none).coeff 0) :=
    WittVector.map_coeff _ _ _
  apply hφ
  rw [map_coordinate_eval, exi_115, hc, map_mul, map_pow, map_pow, map_coordinate_eval]
  · rwa [hc, map_ne_zero_iff _ hφ]
  · intro w
    simp only [WittCoordinateLift.map, hx, map_mul]

theorem extend_polynomial_index (growth_duality_hypotheses_of_size_bounds : IntegralPolynomialModel.polynomial_tower_condition) : polynomial_model_principle := by
  intro p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', exists_weighted_homogeneous_monic_relation, -, exi_115⟩ := (growth_duality_hypotheses_of_size_bounds p K n).2.2.2.2 k R hn hR
  refine ⟨R', exists_weighted_homogeneous_monic_relation, fun S _ _ x y => ?_⟩
  let u : WittCoordinateLift p (Option ζ) (IntegralPolynomialModel.polynomial_coordinate_index K n (Option ζ)) := exists_universal_support_polynomial p (fun _ => n) K
  let v : WittCoordinateLift p ζ (IntegralPolynomialModel.polynomial_coordinate_index K n (Option ζ)) := fun w => u (some w)
  let u' : WittCoordinateLift p (Option ζ) (IntegralPolynomialModel.polynomial_coordinate_index K n (Option ζ)) :=
      fun o => o.elim (u none) (u none * v ·)
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : RelationTerm fun _ : Option ζ => n) := by
    simp [u, exists_universal_support_polynomial, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ u' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ v R :=
    witt_lift_ext_of_aeval exi_115 u' v (hu0 ▸ X_ne_zero _) fun _ => rfl
  let z : WittCoordinateLift p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu (o : Option ζ) : WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    truncate_eval_universal_witt (K := K) (dep := fun _ => n) z o
  have hx : ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = ψ (ev K _ u' R') := by
    rw [map_coordinate_eval]
    refine congrArg
        (fun f : IntegralPolynomialModel.polynomial_coordinate_index K n (Option ζ) →ₐ[K] S => f R') (ev_eq_of_truncate_eq fun o => ?_)
    cases o with
    | none => exact (congrArg (WittVector.truncate n) (one_mul x)).trans (hu none).symm
    | some w =>
      change _ = WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u none * u (some w)))
      rw [map_mul, map_mul, map_mul, hu none, hu (some w)]
      exact mul_comm _ _
  have hy : ev K _ (WittCoordinateLift.map (ψ : _ →+* S) v) R = ev K _ y R :=
    congrArg (fun f : IntegralPolynomialModel.polynomial_coordinate_index K n ζ →ₐ[K] S => f R) (ev_eq_of_truncate_eq fun w => hu (some w))
  have hψ : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_variable z _
  rw [hx, key, map_mul, map_pow, map_pow, map_coordinate_eval, hy, hψ]

end ExplicitBounds_1.PolynomialDifferential_3
