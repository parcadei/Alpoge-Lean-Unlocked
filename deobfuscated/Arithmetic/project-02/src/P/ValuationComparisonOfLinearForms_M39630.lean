import P.AdmissibleSubobjectAction_M14858
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

namespace FiniteWeights

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem valuation_comparison_of_linear_forms (hC : Bou_101) : Nonempty (Frame L K) := by
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := L) (F := K)
  obtain ⟨D, hD⟩ := hC.continuous_polynomial_eq L K x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem specialization_pow_1 (h_arg_4449 : AdmissibleSubobjectAction) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : Place_1 L K) (hP : arithmeticAction_1 ψ P = P) (n : ℕ) :
    arithmeticAction_1 (ψ ^ n) P = P ∧ eventually_exists_algebraic_model (ψ ^ n) P = eventually_exists_algebraic_model ψ P ^ n := by
  obtain ⟨h1, -, hm⟩ := h_arg_4449 L K X
  have hfix : ∀ n : ℕ, arithmeticAction_1 (ψ ^ n) P = P := fun n => by
    rw [((hm ψ ψ).2.2.1 n).1]; exact Function.iterate_fixed hP n
  refine ⟨hfix n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (h1 P).2
  | succ n ih =>
    rw [pow_succ', ((hm ψ (ψ ^ n)).2.2.2.2.2.2 P hP).2.2 (hfix n), ih, pow_succ']

theorem eq_one_of_frame_mul_eq (hC : Bou_101) (h_arg_4449 : AdmissibleSubobjectAction) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : Place_1 L K)
    (hfin : IsOfFinOrder ψ) (hP : arithmeticAction_1 ψ P = P) (hr : eventually_exists_algebraic_model ψ P = 1) : ψ = 1 := by
  have := IsCurveFunctionField.field_identity_eq (k := L) (F := K)
  obtain ⟨-, -, hm⟩ := h_arg_4449 L K X
  by_contra eva_108
  obtain ⟨f, hf⟩ : ∃ f, ψ f ≠ f := not_forall.1 fun h => eva_108 (AlgEquiv.ext h)
  have h0 : ψ f - f ≠ 0 := sub_ne_zero.2 hf
  have hm0 : 0 < orderOf ψ := hfin.orderOf_pos
  have hsum : ∑ i ∈ range (orderOf ψ), (ψ ^ i) (ψ f - f) = 0 := by
    have h1 : ∀ i, (ψ ^ i) (ψ f - f) = (ψ ^ (i + 1)) f - (ψ ^ i) f := fun i => by
      rw [map_sub, pow_succ, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => (ψ ^ i) f),
      pow_orderOf_eq_one, pow_zero, AlgEquiv.one_apply, sub_self]
  have hu : ∀ i, P.finrank_le_sum_local_contributions 1 ((ψ ^ i) (ψ f - f) / (ψ f - f) - 1) := by
    intro i
    obtain ⟨hfx, hri⟩ := specialization_pow_1 h_arg_4449 X ψ P hP i
    obtain ⟨ho, wed_100⟩ := ((hm (ψ ^ i) 1).2.2.2.2.2.2 P hfx).1 _ h0
    rw [hri, hr, one_pow, one_zpow] at wed_100
    have hg : P.finrank_le_sum_local_contributions 0 ((ψ ^ i) (ψ f - f) / (ψ f - f)) := Or.inr ho.symm.le
    have h2 := P.sub_residue_mem_next hC.field_extension_condition_31 hg
    rwa [wed_100, map_one] at h2
  have has_independent_restrictions := P.local_bound_sum hC.to_add_valuation_1 (range (orderOf ψ)) 1 _ fun i _ => hu i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, zero_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_sub] at has_independent_restrictions
  have h5 : (-(orderOf ψ : L)) = 0 :=
    P.constant_eq_zero_of_vanishing hC.field_algebra_condition (by rw [map_neg, map_natCast]; exact has_independent_restrictions)
  have abv_100 : (orderOf ψ : L) = 0 := neg_eq_zero.1 h5
  exact hm0.ne' (by exact_mod_cast abv_100)

end FiniteWeights

theorem modular_linear_independence : modular_generator_bound := by
  intro hC h_arg_4449 L K _ _ _ _ φ P hfin hP
  obtain ⟨X⟩ := FiniteWeights.valuation_comparison_of_linear_forms (L := L) (K := K) hC
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← (FiniteWeights.specialization_pow_1 h_arg_4449 X φ P hP _).2, pow_orderOf_eq_one]
    exact ((h_arg_4449 L K X).1 P).2
  · rw [← (FiniteWeights.specialization_pow_1 h_arg_4449 X φ P hP l).2] at hl
    exact orderOf_dvd_of_pow_eq_one
      (FiniteWeights.eq_one_of_frame_mul_eq hC h_arg_4449 X (φ ^ l) P hfin.pow (FiniteWeights.specialization_pow_1 h_arg_4449 X φ P hP l).1 hl)

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
