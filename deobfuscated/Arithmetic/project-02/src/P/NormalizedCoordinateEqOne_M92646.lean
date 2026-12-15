module
public import P.RationalEvalOfProjectiveValuation_M45519

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
open MvPolynomial w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation)

private theorem normalized_coordinate_eq_one {e : ℕ} {Ω : Type} [Field Ω] [Algebra S.E Ω] {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} {w : Fin (S.r + 1) → S.E} (hξ : ξ o = 1)
    (hgen : projective_valuation_matrix_condition e ξ T w) : w o = 1 := by
  have h := hgen.1 (X o - 1) (by simp [hξ])
  simpa [sub_eq_zero] using h

theorem homogeneous_point_relation_1 {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.field_point_coordinate_condition_1 g P o ξ T) {x : S.G.FieldValuedPoint S.E}
    {w : Fin (S.r + 1) → S.E}
    (hx : x.BaseChangeCompatibility w) (hgen : projective_valuation_matrix_condition e ξ T w) : x ∈ S.binary_witt_polynomials P := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := normalized_coordinate_eq_one S hξ hgen
  exact (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing hP.2.1 hx hξ hw).2 hgen.1

theorem point_coordinate_condition_aut {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (hP : S.field_point_coordinate_condition_1 g P o ξ T) {τ : S.E ≃ₐ[S.k] S.E}
    (hloc : ∀ x, x ∈ S.binary_witt_polynomials P ↔ S.arithmeticAction_1 τ x ∈ S.binary_witt_polynomials P)
    {x : S.G.FieldValuedPoint S.E} {w : Fin (S.r + 1) → S.E} (hx : x.BaseChangeCompatibility w) (hgen : projective_valuation_matrix_condition e ξ T w) :
    (S.arithmeticAction_1 τ x).BaseChangeCompatibility (fun l => τ (w l)) ∧ projective_valuation_matrix_condition e ξ T (fun l => τ (w l)) := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := normalized_coordinate_eq_one S hξ hgen
  have h_le_367 : (S.arithmeticAction_1 τ x).BaseChangeCompatibility (fun l => τ (w l)) :=
    S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  refine ⟨h_le_367, ?_, ?_⟩
  · have hmem := (hloc x).1 (homogeneous_point_relation_1 S hP hx hgen)
    exact (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing hP.2.1 h_le_367 hξ (by rw [hw, map_one])).1 hmem
  · rintro ⟨H, h_ne_zero_173, h_loc_24104, hH⟩
    refine hgen.2 ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
    have is_unit_of_matrix_base_change : aeval (fun t : T => τ (w t)) H = τ (aeval (fun t : T => w t) H) :=
      (AlgHom.congr_fun (comp_aeval (R := ℤ) (fun t : T => w t)
        (τ : S.E →+* S.E).toIntAlgHom) H).symm
    rw [is_unit_of_matrix_base_change, map_eq_zero_iff _ τ.injective] at hH
    exact hH

end Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
