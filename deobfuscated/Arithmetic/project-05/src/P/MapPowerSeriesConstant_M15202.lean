module
public import P.FieldOfSelectedSeries_M30960

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

private theorem map_power_series_constant {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {definable_exists_of_reindexing : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)} (c : F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (field_tuple F d)
      (Φ (algebraMap F (MvPowerSeries T F) c)) ∈ field_of_selected_series Φ w definable_exists_of_reindexing := by
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (field_tuple F d)]
  exact IntermediateField.algebraMap_mem _ _

private theorem power_series_coordinate_comparison {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {definable_exists_of_reindexing : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)}
    (hw : ∀ i, algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (field_tuple F d)
      (Φ (w i)) ∈ field_of_selected_series Φ w definable_exists_of_reindexing) (P : MvPolynomial ι F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (field_tuple F d)
      (Φ (aeval w P)) ∈ field_of_selected_series Φ w definable_exists_of_reindexing := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact map_power_series_constant a
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, aeval_X]
    exact mul_mem hp (hw i)

theorem reindexed_coordinate_cover {ι T F : Type} [Field F] {r d : ℕ} {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) (hcov : ∀ i, i = h_mem_467 ∨ ∃ l, i = definable_exists_of_reindexing l)
    (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_loc_3015 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f)) :
    ∃ ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing,
      ∀ f, (ψ f : field_tuple F d) = algebraMap _ (field_tuple F d) (Φ f) := by
  set A := MvPowerSeries (Fin d) (AlgebraicClosure F)
  set M := field_tuple F d
  have hmem : ∀ i, algebraMap A M (Φ (w i)) ∈ field_of_selected_series Φ w definable_exists_of_reindexing := by
    intro i
    rcases hcov i with rfl | ⟨l, rfl⟩
    · rw [h_loc_4089]
      exact map_power_series_constant _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have hreg : ∀ f : series_subalgebra x w, algebraMap A M (Φ f) ∈ field_of_selected_series Φ w definable_exists_of_reindexing := by
    rintro ⟨f, G, H, hH, hGH⟩
    have h_ne_zero_784 : algebraMap A M (Φ (aeval w H)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A M)]
      intro h0
      have hc := h_loc_3015 (aeval w H)
      rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
        at hc
      apply hH
      rw [← constant_coeff_mul_eval hw0 (f := aeval w H) (G := H) (H := 1)
        (by simp), hc, zero_mul]
    have hq : algebraMap A M (Φ f) =
        algebraMap A M (Φ (aeval w G)) / algebraMap A M (Φ (aeval w H)) := by
      rw [eq_div_iff h_ne_zero_784, ← map_mul, ← map_mul, hGH]
    change algebraMap A M (Φ f) ∈ _
    rw [hq]
    exact div_mem (power_series_coordinate_comparison hmem G) (power_series_coordinate_comparison hmem H)
  refine ⟨{ toFun := fun f => ⟨algebraMap A M (Φ f), hreg f⟩
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, fun f => rfl⟩
  · ext; simp
  · intro f g; ext; simp
  · ext; simp
  · intro f g; ext; simp
  · intro c; ext
    simp only [Subalgebra.coe_algebraMap, AlgHom.commutes]
    rw [← IsScalarTower.algebraMap_apply]
    rfl

end Corollaries_1.GeneratedCotangent_1
