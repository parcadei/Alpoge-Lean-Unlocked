module

public import P.ExistsResidueFamilyRefinement_M26283
public import P.ValuationSequenceOfPositiveDepth_M53224
import P.ExistsSiegelCombinationMatrix_M13140
import P.ThetaSeriesSpecialization_M96906

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c) {σ : Type} [Fintype σ]

theorem exists_small_bilinear_error {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.hom_100 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toEquivariantCone.LocalDivisorSpaces, τ.bound ≤ ε ∧
      ∀ x, matrix_family_bilinear_form x (W.K Z (indexed_coordinate_pair_weight o t)) - ε * isi_100 x ≤ τ.local_exponent_sum_sub_correction x := by
  set N := isi_100 (W.K Z (indexed_coordinate_pair_weight o t))
  have hN : 0 ≤ N := dist_nonneg
  obtain ⟨v, wed_100, h_le_8635, h_lt_65⟩ := ModularMeasure_4.exists_small_positive_scale N (5 * (N + ε / 2)) (half_pos hε)
  obtain ⟨τ, hm, depth_mul_dist_le, hg⟩ := ModularMeasure_4.theta_series_specialization W h o ht (by positivity : 0 < ε / 4) wed_100
  have h_cont_63 := ModularMeasure_4.three_quarters_power_bound (Nat.cast_nonneg τ.m) wed_100 hm
  refine ⟨τ, ?_, fun x => (hg x).trans' ?_⟩
  · rw [EquivariantCone.LocalDivisorSpaces.bound, depth_mul_dist_le]
    nlinarith [mul_le_mul_of_nonneg_right h_cont_63 (by positivity : 0 ≤ 5 * (N + ε / 2))]
  · nlinarith [mul_le_mul_of_nonneg_right h_le_8635 (dist_nonneg : 0 ≤ isi_100 x)]

theorem bilinear_form_le_diagonal {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α ∧ t α ≤ R.hom_100 (z α))
    (x : W.X) : matrix_family_bilinear_form x (W.K Z (indexed_coordinate_pair_weight o t)) ≤ W.D x := by
  have hx : 0 ≤ isi_100 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, hb, hg⟩ := W.exists_small_bilinear_error h o ht (ε := δ / (2 * (isi_100 x + 1))) (by positivity)
  have := W.weighted_sub_le τ x
  have : δ / (2 * (isi_100 x + 1)) * isi_100 x ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  nlinarith [hg x, mul_le_mul_of_nonneg_right hb hx]

end ValuedEquivariantCone
end Ari_102.number_field_zeta_condition
