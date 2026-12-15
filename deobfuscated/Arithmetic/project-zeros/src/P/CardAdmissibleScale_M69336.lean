module
public import P.FamilyCoordinateLeRank_M49100
public import P.LogMulLeOfFactorialBound_M96641

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealGrowth_1

open ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem card_admissible_scale (Φ : Type) [Fintype Φ] (n : ℕ) :
    (Fintype.card (AdmissibleScale Φ (1 / 20) n) : ℝ) = Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (coordinates_of_weight_operator (1 / 20) n + 1)) : ℝ) = _
  rw [Fintype.card_prod (Φ × Fin (n + 1)), Fintype.card_fin]; push_cast; rw [coe_weight_coordinates_twentieth]

theorem finite_family_card_bounds_1 (Φ : Type) [Fintype Φ] [Nonempty Φ] (n h₀ : ℕ) (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (1 : ℝ) ≤ Fintype.card (finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1)) ∧
    (Fintype.card (finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) ≤
      Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) * 2 ^ h₀ ∧
    (Fintype.card (Φ × Fin (n + 1)) : ℝ) * (1200 * n + 1) * 2 ^ h₀ ≤
      640000 * Fintype.card (finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1)) := by
  haveI := nonempty_bounded_configuration (r := n) hh
  haveI : Nonempty (finite_family_type_1 Φ (1 / 20) n h₀) := inferInstanceAs (Nonempty (Φ × _))
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hΦ : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have e1 : Fintype.card (finite_family_type_1 Φ (1 / 20) n h₀) = Fintype.card Φ * Fintype.card (bounded_configuration_type (1 / 20) n h₀) :=
    Fintype.card_prod Φ (bounded_configuration_type (1 / 20) n h₀)
  have eL : (Fintype.card (finite_family_type_1 Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) =
      Fintype.card Φ * Fintype.card (bounded_configuration_type (1 / 20) n h₀) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, e1]; push_cast; ring
  have leibniz_defect_le_1 : (Fintype.card (Φ × Fin (n + 1)) : ℝ) = Fintype.card Φ * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  refine ⟨by exact_mod_cast Fintype.card_pos, ?_, ?_⟩
  · have h1 := card_finite_family_le Φ (1 / 20) n h₀
    rw [e1] at h1
    have h2 : (Fintype.card Φ * Fintype.card (bounded_configuration_type (1 / 20) n h₀) : ℝ) ≤
        Fintype.card Φ * ((coordinates_of_weight_operator (1 / 20) n + 1) * 2 ^ h₀) := by exact_mod_cast h1
    rw [coe_weight_coordinates_twentieth] at h2
    rw [eL, leibniz_defect_le_1]
    linarith only [mul_le_mul_of_nonneg_right h2 (by linarith only [form_nonneg_of_mem] : (0 : ℝ) ≤ n + 1)]
  · have h1 := dyadic_card_le_configuration_card (r := n) hh
    push_cast at h1; rw [coe_weight_coordinates_twentieth] at h1
    rw [eL, leibniz_defect_le_1]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hΦ (by linarith only [form_nonneg_of_mem] : (0 : ℝ) ≤ n + 1))]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealGrowth_1
