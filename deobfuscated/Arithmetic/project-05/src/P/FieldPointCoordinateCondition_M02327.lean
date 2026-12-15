module
public import P.NonarchimedeanPlaceBound_M37235
public import P.IsAlgebraicAdjoinOfAlgOfSize_M38237
public import P.LinearRelationsBaseChange_M38682

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8

theorem field_point_coordinate_condition (S : SmoothHomogeneousPresentation) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {auxiliary_coefficient_polynomial : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.PointSubgroupData g₁ auxiliary_coefficient_polynomial o ξ T) {R : ℕ} (hR : R ≠ 0)
    {o' : Fin (S.r + 1)} {coordinate_values : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.FieldPointCoordinateData g₂ θ (R • auxiliary_coefficient_polynomial) o' coordinate_values C)
    {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (h_loc_5765 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0) (D : Derivation S.E Ω Ω)
    (hD : ∀ j l, D (algebraMap C Ω (y j l)) = 0) (l : Fin (S.r + 1)) : D (Ψ.η l) = 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap S.E C).injective
  have hC : ∀ c : C, D (algebraMap C Ω c) = 0 := fun c => by
    have halg := polynomial_absolute_value_bound.is_algebraic_of_derivations_vanish_1 (E := S.E) (fun symmetric_lift_of_box : Fin N × Fin (S.r + 1) => y symmetric_lift_of_box.1 symmetric_lift_of_box.2) c
      fun D' hD' => by rw [h_loc_5765 D' fun j l => hD' (j, l), Derivation.zero_apply]
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin
      (((D.compAlgebraMap C) : Derivation S.E C Ω).restrictScalars ℚ) (x := c) (by
        rintro _ ⟨symmetric_lift_of_box, rfl⟩
        exact hD symmetric_lift_of_box.1 symmetric_lift_of_box.2) halg
  have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := fun i => hC _
  have hΓ : ∀ i, ∑ b, Γ.lam i b • S.point_derivation_coordinate D auxiliary_coefficient_polynomial b = 0 := fun i => by
    have h := (Γ.kernel D).1 hu i
    rw [FractionalIdealHeight.point_derivation_coordinate_nsmul] at h
    simp only [Pi.smul_apply, smul_comm (Γ.lam i _) R, ← Finset.smul_sum] at h
    exact (smul_eq_zero.1 h).resolve_left hR
  have himp : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, Γ.lam i b * v b = 0) → ∀ i, ∑ a, Ψ.lam i a * v a = 0 := by
    intro v wed_100
    obtain ⟨D', hD'⟩ := (Γ.constant v).1 wed_100
    have hR' : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hw : ∃ D'', S.point_derivation_coordinate D'' auxiliary_coefficient_polynomial = fun a => algebraMap S.E Ω ((R : S.E)⁻¹ * v a) := by
      refine ⟨D', funext fun a => ?_⟩
      have h := congrFun hD' a
      rw [FractionalIdealHeight.point_derivation_coordinate_nsmul, Pi.smul_apply, nsmul_eq_mul] at h
      have h_loc_6901 : (R : Ω) ≠ 0 := Nat.cast_ne_zero.2 hR
      rw [map_mul, map_inv₀, map_natCast, ← h]
      field_simp
    intro i
    have h := (Ψ.frame _).2 hw i
    simp only [mul_left_comm (Ψ.lam i _), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hR')
  exact Ψ.scalar_mul_matrix_eq_zero D (polynomial_absolute_value_bound.linear_relations_base_change Γ.lam Ψ.lam himp _ hΓ) l

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
