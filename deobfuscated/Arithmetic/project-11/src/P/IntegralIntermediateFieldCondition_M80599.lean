import P.RowDependenceOrExistsInvertibleMinor_M90466
import P.ExistsAlgebraicallyClosedLift_M06394
import P.ExistsNumberFieldPresentation_M85350

section

noncomputable section

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
open _root_.NumberField Module Polynomial Finset

theorem integral_intermediate_field_condition_5 : bounded_conjugate_generating_family := by
  intro n K _ _ σ m hK h_loc_1568
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := height_bound_with_error.is_adapted_family.exists_number_field_presentation_1 K (n + 1) hK
  obtain ⟨e, he⟩ := NumberFieldIdeals_1.WeightedPolynomialBound.exists_embedding_equiv_zero σ hK
  subst he
  set D : ℝ := 1 + Real.log |(discr K : ℝ)| with hD
  set B : ℝ := Real.exp (((2 * (n + 1) + ArithmeticCoefficients.pairing_degree_bound (n + 1) : ℕ) : ℝ)
      * D) with hB
  have hα : ∀ π : Fin (n + 1) → Fin (n + 1), ∃ a : K, (a = 0 ∧ ∀ y, y ∉
      NumberFieldIdeals_1.WeightedPolynomialBound.bounded_embedding_set e π B) ∨
      (a ∈ NumberFieldIdeals_1.WeightedPolynomialBound.bounded_embedding_set e π B ∧ ∀ y ∈ NumberFieldIdeals_1.WeightedPolynomialBound.bounded_embedding_set e π B,
          ‖fun b => e b a‖ ≤ ‖fun b => e b y‖) := by
    intro π
    by_cases h : (NumberFieldIdeals_1.WeightedPolynomialBound.bounded_embedding_set e π B).Nonempty
    · obtain ⟨a, ha, stable_subspace_of_commuting_span⟩ := Set.exists_min_image (NumberFieldIdeals_1.WeightedPolynomialBound.bounded_embedding_set e π B)
        (fun y => ‖fun b => e b y‖)
        (NumberFieldIdeals_1.WeightedPolynomialBound.bounded_embedding_set_finite e π B) h
      exact ⟨a, Or.inr ⟨ha, stable_subspace_of_commuting_span⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, fun y hy => h ⟨y, hy⟩⟩⟩
  choose α hα using hα
  refine ⟨α, ?_, fun π => ?_⟩
  · by_contra hK₀
    set K₀ := IntermediateField.adjoin ℚ (Set.range α) with h_arg_8071
    set π := NumberFieldIdeals_1.WeightedPolynomialBound.restricted_embedding_index e K₀
    have h_loc_5152 : (θ : K) ∉ K₀ :=
        fun h => hK₀ (NumberFieldIdeals_1.WeightedPolynomialBound.eq_top_of_independent_powers hK θ hT.linearIndependent K₀ h)
    set β : K := finrank K₀ K • (θ : K) - algebraMap K₀ K (Algebra.trace K₀ K θ) with hβ
    have h_loc_16634 : Algebra.trace K₀ K β = 0 := by
      rw [hβ, map_sub, map_nsmul, Algebra.trace_algebraMap, sub_self]
    have h_ne_zero_507 : β ≠ 0 := by
      intro h0
      apply h_loc_5152
      have h1 : (finrank K₀ K : K) * (θ : K) ∈ K₀ := by
        have h_loc_23187 : finrank K₀ K • (θ : K) = algebraMap K₀ K (Algebra.trace K₀ K θ) := by
          rw [hβ] at h0
          exact sub_eq_zero.1 h0
        rw [← nsmul_eq_mul, h_loc_23187]
        exact (Algebra.trace K₀ K θ).2
      have h2 : (finrank K₀ K : K) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
      have h3 := K₀.mul_mem (K₀.inv_mem (K₀.natCast_mem (finrank K₀ K))) h1
      rwa [← mul_assoc, inv_mul_cancel₀ h2, one_mul] at h3
    have h_loc_4791 : IsIntegral ℤ (θ : K) := RingOfIntegers.isIntegral_coe θ
    have h_loc_20524 : IsIntegral ℤ β :=
      (h_loc_4791.nsmul _).sub ((Algebra.isIntegral_trace h_loc_4791).algebraMap)
    have exists_weighted_homogeneous_monic_relation : finrank K₀ K ≤ n + 1 := by
      have := Module.finrank_mul_finrank ℚ K₀ K
      rw [hK] at this
      have hpos : 0 < finrank ℚ K₀ := Module.finrank_pos
      calc finrank K₀ K ≤ finrank ℚ K₀ * finrank K₀ K := Nat.le_mul_of_pos_left _ hpos
        _ = n + 1 := this
    have hH : ∀ b, ‖e b β‖ ≤ 2 * (n + 1) * house (θ : K) := by
      intro b
      have hs := NumberFieldIdeals_1.WeightedPolynomialBound.sum_extensions_eq_trace e K₀
          (NumberFieldIdeals_1.WeightedPolynomialBound.exists_algebraically_closed_lift e K₀ b) (θ : K)
      have hb : e b (algebraMap K₀ K (Algebra.trace K₀ K θ)) = NumberFieldIdeals_1.WeightedPolynomialBound.exists_algebraically_closed_lift e
          K₀ b
          (Algebra.trace K₀ K θ) := rfl
      rw [hβ, map_sub, map_nsmul, hb, ← hs]
      have hsum : ‖∑ b' ∈ univ.filter
          (fun b' => NumberFieldIdeals_1.WeightedPolynomialBound.exists_algebraically_closed_lift e K₀ b' =
              NumberFieldIdeals_1.WeightedPolynomialBound.exists_algebraically_closed_lift e K₀ b),
          e b' (θ : K)‖ ≤
          (n + 1) * house (θ : K) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _
            (house (θ : K)) fun b' _ => norm_embedding_le_house _ _).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((univ.filter
            (fun b' => NumberFieldIdeals_1.WeightedPolynomialBound.exists_algebraically_closed_lift e K₀ b' =
                NumberFieldIdeals_1.WeightedPolynomialBound.exists_algebraically_closed_lift e K₀ b)).card :
            ℝ) ≤ n + 1 := by
          have := Finset.card_filter_le (univ : Finset (Fin (n + 1)))
            (fun b' => NumberFieldIdeals_1.WeightedPolynomialBound.exists_algebraically_closed_lift e K₀ b' =
                NumberFieldIdeals_1.WeightedPolynomialBound.exists_algebraically_closed_lift e K₀ b)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hc (house_nonneg _)
      have h_loc_15793 : ‖finrank K₀ K • e b (θ : K)‖ ≤ (n + 1) * house (θ : K) := by
        refine norm_nsmul_le.trans ?_
        have : ((finrank K₀ K : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast exists_weighted_homogeneous_monic_relation
        exact mul_le_mul this (norm_embedding_le_house _ _) (norm_nonneg _) (by positivity)
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ (n + 1) * house (θ : K) + (n + 1) * house (θ : K) := add_le_add h_loc_15793 hsum
        _ = 2 * (n + 1) * house (θ : K) := by ring
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
        have := Int.one_le_abs (NumberField.discr_ne_zero K)
        rw [← Int.cast_abs]
        exact_mod_cast this
      have := Real.log_nonneg h1
      linarith
    have h_loc_2879 : house (θ : K) ≤ Real.exp ((ArithmeticCoefficients.pairing_degree_bound (n + 1) : ℝ) *
        D) := by
      have h1 := hT.log_height_le_of_place_bound
      unfold translated_modular_norm.number_field_log_bound at h1
      calc house (θ : K) ≤ max 1 (house (θ : K)) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (house (θ : K)))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
        _ ≤ _ := Real.exp_le_exp.2 (by rw [hD]; exact h1)
    have h_le_7586 : ‖fun b => e b β‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun b => (hH b).trans ?_
      have hx : (2 * (n + 1) : ℝ) ≤ Real.exp (2 * (n + 1)) := by
        have := Real.add_one_le_exp (2 * (n + 1) : ℝ)
        linarith
      have hx' : Real.exp (2 * (n + 1)) ≤ Real.exp (2 * (n + 1) * D) :=
        Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hD1)
      calc 2 * (n + 1) * house (θ : K) ≤ Real.exp (2 * (n + 1) * D) * Real.exp
            ((ArithmeticCoefficients.pairing_degree_bound (n + 1) : ℝ) * D) :=
            mul_le_mul (hx.trans hx') h_loc_2879 (house_nonneg _) (Real.exp_pos _).le
        _ = B := by
          rw [hB, ← Real.exp_add]
          congr 1
          push_cast
          ring
    have h_loc_5999 : β ∈ NumberFieldIdeals_1.WeightedPolynomialBound.bounded_embedding_set e π B := ⟨h_loc_20524, h_ne_zero_507,
        NumberFieldIdeals_1.WeightedPolynomialBound.fiber_sum_zero_of_trace_zero e K₀ β h_loc_16634, h_le_7586⟩
    rcases hα π with ⟨_, hnone⟩ | ⟨hS, _⟩
    · exact hnone β h_loc_5999
    · have hmem : α π ∈ K₀ := IntermediateField.subset_adjoin ℚ _ ⟨π, rfl⟩
      exact hS.2.1 (NumberFieldIdeals_1.WeightedPolynomialBound.eq_zero_of_fiber_sum_zero e K₀ (α π) hmem hS.2.2.1)
  · rcases hα π with ⟨h0, _⟩ | ⟨hS, stable_subspace_of_commuting_span⟩
    · exact Or.inl h0
    · exact Or.inr
        ⟨fun b => e b (α π), NumberFieldIdeals_1.WeightedPolynomialBound.minimal_embedding_norm_estimate e π B h_loc_1568 (α π) hS stable_subspace_of_commuting_span,
            hS.2.2.2, rfl⟩


end ExplicitBounds_1.CountingFieldsBounds_1
