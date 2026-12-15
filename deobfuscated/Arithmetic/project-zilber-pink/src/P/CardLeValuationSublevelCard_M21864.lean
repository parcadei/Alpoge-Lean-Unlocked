module

public import P.LocalComponentLifting_M33397
import P.EtaleEvalMemMinimalPrime_M19940

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_le_valuation_sublevel_card (j s : B → ℕ) :
    Fintype.card (PolarizedPeriodData p j s) =
      {I : PolynomialElimination_2.Mat_100 (relation_term_degree j) | ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

private theorem card_polarized_period_data_pos (j s : B → ℕ) : 0 < Fintype.card (PolarizedPeriodData p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [PolynomialElimination_2.exists_ring_maps_with_nilpotent_images]⟩⟩

theorem interval_quotient_lift_exists (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : Fin_101.{0} (preserves_product_and_polynomial p)) (w : SubobjectIntervalQuotient M j c), Nonempty (IntervalQuotientLift w s η) := by
  obtain ⟨s₀, negligible_height_of_weight_bound⟩ := exists_adjoint_span_weights p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  refine ⟨Finset.univ.sup fun β => s₀ β + c * p ^ j β, fun M w => ?_⟩
  have ht : ∀ β, s₀ β + c * p ^ j β ≤ Finset.univ.sup fun β => s₀ β + c * p ^ j β :=
    fun β => Finset.le_sup (f := fun β => s₀ β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (PolarizedPeriodData p j s₀) := by exact_mod_cast card_polarized_period_data_pos j s₀
  obtain ⟨C⟩ := exists_disjoint_reindexing w s₀
  obtain ⟨Z⟩ := MeasuredPolynomialSystem.exists_evaluation_chart_point C.𝕄 (Fintype.card (PolarizedPeriodData p j s₀) : ℝ≥0)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 (card_polarized_period_data_pos j s₀).ne'))
  obtain ⟨a, ha⟩ := MeasuredPolynomialSystem.witt_translation_compatibility C Z
  have hr : (((Fintype.card (PolarizedPeriodData p j s₀) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      (Fintype.card (PolarizedPeriodData p j s₀) : ℝ)⁻¹ := by simp
  refine ⟨{
    N := Z.N
    a := a
    lift := Z.lift
    lift_inf := Z.sum_infinite_places_comap
    lift_top := Z.exists_uniform_witt_bound
    value_le_lift := fun S => ?_
    multiplier_le_cubic := fun S => ?_
    singleton_le_lift_box := ha.singleton_le_lift_box ht
    lift_le_scaled_window := ha.lift_le_scaled_window ht
    move := ha.move }⟩
  · have := Z.card_mul_bound_le_lift (ι := PolarizedPeriodData p j s₀) (NNReal.coe_nonneg _)
      (f := fun I => ⟨I.1, fun β => (I.2 β).trans (Nat.le_add_right _ _)⟩)
      (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (by rw [← e]; exact I'.2)) S
    refine le_of_eq_of_le ?_ this
    rw [hr, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  · have := Z.germ_error_bound (NNReal.coe_nonneg _) S
    refine this.trans ?_
    rw [hr, ← mul_assoc, ← div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [div_le_iff₀ pos, card_le_valuation_sublevel_card, card_le_valuation_sublevel_card]
    exact negligible_height_of_weight_bound

end Ari_102.Pri_101.prime_power_bound_condition
