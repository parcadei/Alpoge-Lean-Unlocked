module
public import P.StableUnderBaseChangedEndomorphism_M49299
public import P.ExistsChartForParameterFiber_M04861

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace HomogeneousCoefficientSystem.projective_addition_of_nonvanishing

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem projective_chart_of_div_coordinate (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.projective_chart_condition_1 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) :
    ω.projective_chart_condition_1 b fun j => ξ j / ξ b := by
  obtain ⟨P, hP⟩ := FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hx : (fun j => ξ j / ξ b) = (ξ b)⁻¹ • ξ := funext fun j => by simp [div_eq_inv_mul]
  refine ⟨hb, div_self h0, fun i => ?_⟩
  rw [hx]
  exact FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ (hP.smul (inv_ne_zero h0)) i

theorem derivation_vanishes_of_empty_support (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.projective_chart_condition_1 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) (a : Fin ω.g)
    (D : Derivation k L L) : ω.value_1 a b (fun j => ξ j / ξ b) D = ω.value_1 a o ξ D := by
  rw [value_eq_affine_derivative_sum hρ hξ h0 a D]
  simp [HomogeneousCoefficientSystem.value_1, hb]

end HomogeneousCoefficientSystem.projective_addition_of_nonvanishing

open HomogeneousCoefficientSystem.projective_addition_of_nonvanishing in
theorem HomogeneousCoefficientSystem.projective_addition_of_nonvanishing (h_loc_4848 : projective_chart_derivation_formula) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws)
    (commuting_matrix_polynomial_relation : ω.IntegralSubsetMonomials) (nonvanishing_on_closed_ball_of_frequently : ω.Closed_1) (K : Type) [Field K] [Algebra k K] (o₁ : Fin (r + 1))
    (ζ : Fin (r + 1) → K) (hgen : ω.normalized_at o₁ ζ) (hΛ : ∀ b, ω.Λ b = ∅) {k' : Type} [Field k'] (f : k →+* k')
    {K' : Type} [Field K'] [Algebra k' K'] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K')
    (hξ : (ω.stable_under_base_changed_endomorphism f).projective_chart_condition_1 o ξ) : (ω.stable_under_base_changed_endomorphism f).homogeneous_point_condition o ξ := by
  intro D hD b l
  by_cases h0 : ξ b = 0
  · simp [h0]
  have h_loc_17569 : Homogeneous_1 fun i => map f (ρ i) := fun i => ⟨_, ((hρ i).choose_spec).map f⟩
  set x : Fin (r + 1) → K' := fun j => ξ j / ξ b
  have hx' : (ω.stable_under_base_changed_endomorphism f).projective_chart_condition_1 b x := projective_chart_of_div_coordinate h_loc_17569 _ hξ (hΛ b) h0
  obtain ⟨d, hd⟩ := h_loc_4848 k r ι ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently K o₁ ζ hgen b (hΛ b)
  letI : Algebra k k' := f.toAlgebra
  letI : Algebra k K' := ((algebraMap k' K').comp f).toAlgebra
  haveI : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : ∀ a, algebraMap k' K' (f a) = algebraMap k K' a := fun _ => rfl
  have hx : ω.projective_chart_condition_1 b x := (HomogeneousCoefficientSystem.base_change_chart_iff f ω hf b x).1 hx'
  have h := hd K' x hx (D.restrictScalars k) l
  change D (ξ l / ξ b) = _ at h
  rw [h]
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_
  · have wed_100 : ω.value_1 a b x (D.restrictScalars k) = (ω.stable_under_base_changed_endomorphism f).value_1 a o ξ D := by
      rw [← derivation_vanishes_of_empty_support h_loc_17569 _ hξ (hΛ b) h0 a D, HomogeneousCoefficientSystem.base_change_chart_derivative f ω hf]
      rfl
    obtain ⟨c, hc⟩ := hD a
    rw [wed_100, ← hc]
    exact Subalgebra.algebraMap_mem _ c
  · rw [← aeval_map_scalar_tower f hf, ← MvPolynomial.aeval_range]
    exact ⟨_, rfl⟩

end Corollaries_1.LogCotangent_1
