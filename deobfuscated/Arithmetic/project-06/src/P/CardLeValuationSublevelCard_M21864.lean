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
    Fintype.card (PolarizedPeriodData p j s) = {I : PolynomialElimination_2.Mat_100 (relation_term_degree j) | ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_polarized_period_data_pos (j s : B → ℕ) : 0 < Fintype.card (PolarizedPeriodData p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [PolynomialElimination_2.exists_ring_maps_with_nilpotent_images]⟩⟩

theorem interval_quotient_lift_exists (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : Fin_101.{0} (preserves_product_and_polynomial p)) (w : SubobjectIntervalQuotient M j c), Nonempty (IntervalQuotientLift w s η) := by
  obtain ⟨s, negligible_height_of_weight_bound⟩ := exists_adjoint_span_weights p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_le_valuation_sublevel_card j s, ← card_le_valuation_sublevel_card j fun β => s β + c * p ^ j β] at negligible_height_of_weight_bound
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (PolarizedPeriodData p j s) := Nat.cast_pos.2 (card_polarized_period_data_pos j s)
  obtain ⟨C⟩ := exists_disjoint_reindexing w s
  obtain ⟨Z⟩ : Nonempty (MeasuredPolynomialSystem.MonicPolynomialSystem C.𝕄 (Fintype.card (PolarizedPeriodData p j s) : ℝ)⁻¹) :=
    MeasuredPolynomialSystem.exists_evaluation_chart_point C.𝕄 (Fintype.card (PolarizedPeriodData p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (card_polarized_period_data_pos j s).ne'))
  obtain ⟨a, ha⟩ := MeasuredPolynomialSystem.witt_translation_compatibility C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.sum_infinite_places_comap, lift_top := Z.exists_uniform_witt_bound
            value_le_lift S := ?_, multiplier_le_cubic S := ?_, singleton_le_lift_box := ha.singleton_le_lift_box bound, lift_le_scaled_window := ha.lift_le_scaled_window bound, move := ha.move }⟩
  ·
    let incl : PolarizedPeriodData p j s → PolarizedPeriodData p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.card_mul_bound_le_lift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ eta_100 S := ENNReal.toReal_nonneg
    refine (Z.germ_error_bound (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 negligible_height_of_weight_bound) nonneg

end Ari_102.Pri_101.prime_power_bound_condition
