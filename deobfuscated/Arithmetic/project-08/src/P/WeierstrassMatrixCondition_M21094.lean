module
public import P.CurveOfInvariants_M50496

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces

open WeierstrassCurve

private lemma curve_of_invariants_discriminant (g₂ g₃ : ℂ) :
    (curve_of_invariants (g₂ / 108) (g₃ / 216)).Δ = g₂ ^ 3 - 27 * g₃ ^ 2 := by
  simp only [curve_of_invariants, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma invariant_curve_b_two_eq_zero (g₂ g₃ : ℂ) : (curve_of_invariants (g₂ / 108) (g₃ / 216)).b₂ = 0 := by
  simp [curve_of_invariants, WeierstrassCurve.b₂]

private lemma is_period_pair_curve_of_invariants (Λ : PeriodPair) :
    is_period_pair (curve_of_invariants (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
  · simp only [curve_of_invariants, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring

private lemma weierstrass_p_affine_equation (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    (curve_of_invariants (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Equation (Λ.weierstrassP z)
      (Λ.derivWeierstrassP z / 2) := by
  rw [Affine.equation_iff]
  have h := Λ.derivWeierstrassP_sq z hz
  simp only [curve_of_invariants]
  linear_combination h / 4

theorem weierstrass_matrix_condition_1 : weierstrass_arithmetic_condition_4 := by
  intro h_subset_71 Λ z n hΔ hz hnz
  have h_loc_14770 : (curve_of_invariants (Λ.g₂ / 108) (Λ.g₃ / 216)).Δ ≠ 0 := by rw [curve_of_invariants_discriminant]; exact hΔ
  have heq := weierstrass_p_affine_equation Λ hz
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero h_loc_14770).mp heq
  refine ⟨hns, ?_⟩
  obtain ⟨φ, -, exists_det_difference_representation, hx⟩ := h_subset_71 _ Λ (is_period_pair_curve_of_invariants Λ)
  have hnφ : n • φ z = 0 := by
    rw [← map_nsmul, exists_det_difference_representation, nsmul_eq_mul]
    exact hnz
  have hxz := hx z hz
  rw [invariant_curve_b_two_eq_zero, zero_div, sub_zero] at hxz
  cases hφ : φ z with
  | zero => exact absurd ((exists_det_difference_representation z).1 hφ) hz
  | some x' y' h' =>
    rw [hφ] at hxz hnφ
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hxz
    subst hxz
    rcases Affine.Y_eq_of_X_eq heq h'.1 rfl with hy | hy
    · subst hy
      exact hnφ
    · have hP : (Affine.Point.some _ _ hns) = -Affine.Point.some _ _ h' := by
        simp only [Affine.Point.neg_some, hy]
      rw [hP, smul_neg, hnφ, neg_zero]

end Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces
