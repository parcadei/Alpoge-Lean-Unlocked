import P.MeasureBoundOfPrimeDecomposition_M57609
import P.CardLeValuationSublevelCard_M21864
import P.HomogeneousSystemOfIntegralExtension_M89446
import P.EtaleEvalMemMinimalPrime_M19940

open scoped NNReal
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101.prime_power_bound_condition

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem integer_box_card (j s : B → ℕ) : Fintype.card (PolarizedPeriodData p j s) =
    {I : Pri_101.PolynomialElimination_2.Mat_100 (relation_term_degree j) |
      ∀ β, Pri_101.PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem polarized_period_card_pos (j s : B → ℕ) : 0 < Fintype.card (PolarizedPeriodData p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [Pri_101.PolynomialElimination_2.exists_ring_maps_with_nilpotent_images]⟩⟩

private theorem transform_frame_le_self {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type}
    (G : MonodromySubspaceConditions M ι) {S : M.Sub Unit} (hS : G.GradedWittAction S) (H : Set ι) : S.transform_submodule (G.thi_100 H) ≤ S := by
  classical
  unfold MonodromySubspaceConditions.thi_100 Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.transform_submodule f ≤ S)
    (fun f g hf hg => (Sub.transform_add_le_sup f g S).trans (sup_le hf hg))
    ((Sub.transform_zero S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.transform_zero S).trans_le bot_le

theorem exists_group_factorization_1 : polynomial_measure_upper_bound := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, negligible_height_of_weight_bound⟩ := exists_adjoint_span_weights p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← integer_box_card j s, ← integer_box_card j fun β => s β + c * p ^ j β] at negligible_height_of_weight_bound
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (PolarizedPeriodData p j s) := Nat.cast_pos.2 (polarized_period_card_pos j s)
  obtain ⟨C⟩ := exists_disjoint_reindexing w s
  obtain ⟨Z⟩ : Nonempty (MeasuredPolynomialSystem.MonicPolynomialSystem C.𝕄 (Fintype.card (PolarizedPeriodData p j s) : ℝ)⁻¹) :=
    MeasuredPolynomialSystem.exists_evaluation_chart_point C.𝕄 (Fintype.card (PolarizedPeriodData p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (polarized_period_card_pos j s).ne'))
  obtain ⟨a, ha⟩ := MeasuredPolynomialSystem.witt_translation_compatibility C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.sum_infinite_places_comap S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.sum_infinite_places_comap
            lift_top := Z.exists_uniform_witt_bound
            length := fun S => ⟨?_, ?_⟩
            eventually_filtration_succ_eq := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : PolarizedPeriodData p j s → PolarizedPeriodData p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.card_mul_bound_le_lift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ eta_100 S := ENNReal.toReal_nonneg
    refine (Z.germ_error_bound (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 negligible_height_of_weight_bound) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.parabolic_conjugation_integrality, MeasuredPolynomialSystem.period_transform_apply]
    exact transform_frame_le_self w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.singleton_le_lift_box bound d).trans
      (mono (w.G.span_mono_of_nonzero_mem fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.lift_le_scaled_window bound H).trans (a.G.span_mono_of_nonzero_mem fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.transform_submodule_galois_connection _).monotone_l (w.G.span_mono_of_nonzero_mem fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end w_arith.PrimeSumEstimates
