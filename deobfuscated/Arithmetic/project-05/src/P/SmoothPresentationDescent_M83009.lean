module
public import P.GeneratingPointEmptySupportIdentity_M81822

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace absolute_value_comparison_condition

theorem smooth_presentation_descent (S : SmoothHomogeneousPresentation) (hC : number_field_valuation_hypothesis_2) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.normalized_at o ζ) (Φ : S.ω.GeneratingPointData o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (h_mem_1387 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {L : Type} [Field L] [Algebra S.k L] (x : Fin (S.r + 1) → L) (hx : S.ω.projective_chart_condition_1 b x)
    (D : Derivation S.k L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value_1 a b x D * aeval x (d a l) := by
  obtain ⟨K₀, _, _, _, _, Z, -, int_109⟩ := SmoothHomogeneousPresentation.exists_intermediate_field_model hC S hgen
  let Ω := AlgebraicClosure L
  let h_loc_12919 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_loc_12919.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_loc_12919.commutes c).symm
  obtain ⟨D₁, h_le_6526⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := S.k) (C := L) (K := Ω) D
  have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
    IntegralExtensions_2.derivation_zero_of_algebraic_3 D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
  obtain ⟨h_arg_3411, h_loc_21174⟩ := IntegralExtensions_2.specialization_comparison (E := S.k) (C := S.E) (K := Ω) D₁ hE
  have hc : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap L Ω (x m)) p = algebraMap L Ω (aeval x p) := fun p =>
    intermediate_field_condition_108.aeval_alg_hom_apply (IsScalarTower.toAlgHom S.k L Ω) x p
  have h_mem_1366 : S.ω.projective_chart_condition_1 b fun m => algebraMap L Ω (x m) :=
    ⟨hx.1, show algebraMap L Ω (x b) = 1 by rw [hx.2.1, map_one], fun i => by rw [hc, hx.2.2 i, map_zero]⟩
  have key := generating_point_empty_support_identity S hgen Φ hb h_mem_1387 d hd int_109 _ h_mem_1366 h_arg_3411 l
  apply (algebraMap L Ω).injective
  rw [← h_le_6526, ← h_loc_21174, key, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [HomogeneousCoefficientSystem.value_1, map_mul, map_sum, hc, h_loc_21174, h_le_6526]

end absolute_value_comparison_condition

theorem polynomial_absolute_value_comparison : absolute_value_comparison_condition := by
  intro hC h_ne_zero_828 k _ _ r ι ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently K _ _ o ζ hgen b hb
  classical
  by_cases h_mem_1387 : ζ b = 0
  · refine ⟨fun _ _ => 0, fun L _ _ x hx D l => absurd ?_ (one_ne_zero (α := L))⟩
    obtain ⟨P, hP⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
    have h0 := hgen.2.2 L P (X b) 1 (isHomogeneous_X k b) (by simp [h_mem_1387])
    obtain ⟨u, -, hxu⟩ := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P).exists_nonzero_smul_of_common_image hP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact this
  obtain ⟨Φ⟩ := h_ne_zero_828 k r ι ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently K o ζ hgen
  have hreg := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hreg
  choose h hh using hreg
  obtain ⟨lam, homogeneous_pred⟩ := absolute_value_comparison_condition.exists_right_inverse_of_linear_independent Φ.independent
  refine ⟨fun a l => ∑ j, C (lam a j) * h j l, fun L _ _ x hx D l => ?_⟩
  have hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
      Φ.D i (ζ l / ζ b) := by
    intro i l
    have e1 : ∀ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
        ∑ j, algebraMap k K (Φ.e i a * lam a j) * aeval (fun m => ζ m / ζ b) (h j l) := fun a => by
      simp only [map_sum, map_mul, aeval_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, homogeneous_pred]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp)]
    rw [if_pos rfl, map_one, one_mul, hh]
  exact absolute_value_comparison_condition.smooth_presentation_descent
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := commuting_matrix_polynomial_relation, closed := nonvanishing_on_closed_ball_of_frequently,
      E := AlgebraicClosure k } hC hgen Φ hb h_mem_1387 _ hd x hx D l

end Corollaries_1.LogCotangent_1
