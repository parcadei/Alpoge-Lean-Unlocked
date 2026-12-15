import P.BaseCondition_M61969
import P.Jump_M35996

noncomputable section
namespace w_arith.Variants_1.number_field_valuation_comparison_condition_1
open w_arith.AllDegreesForm_1.height_bound_with_error

namespace base_condition

theorem polynomial_family_size_le_quartic (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g : ℕ) (C : ℝ)
    (hcard : Fintype.card ζ + Fintype.card φ + A ≤ g) (hC : C ≤ g) :
    polynomial_family_size_bound ζ φ A C ≤ 100 * (g + 2) ^ 4 := by
  unfold polynomial_family_size_bound
  rw [Nat.ceil_le]
  have hs : ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ≤ (g : ℝ) + 2 := by
    have : Fintype.card ζ + Fintype.card φ + 2 ≤ g + 2 := by omega
    exact_mod_cast this
  have hA : (A : ℝ) + 2 ≤ (g : ℝ) + 2 := by
    have : A ≤ g := by omega
    exact_mod_cast Nat.add_le_add_right this 2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hm : max C 0 + 1 ≤ (g : ℝ) + 2 := by
    have : max C 0 ≤ g := max_le hC hg
    linarith
  have hs₀ : (0 : ℝ) ≤ ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm₀ : (0 : ℝ) ≤ max C 0 + 1 := by have := le_max_right C 0; linarith
  calc 100 * ((A : ℝ) + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)
      ≤ 100 * ((g : ℝ) + 2) * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) := by gcongr
    _ = ((100 * (g + 2) ^ 4 : ℕ) : ℝ) := by push_cast; ring

theorem quartic_le_fourth_iterate {G : ℕ → ℕ} (hG : w_arith.V.EffectiveForm_1.Num_100 G) (g : ℕ) : 100 * (g + 2) ^ 4 ≤ G^[4] g := by
  have h₂ : 1000 ≤ G^[2] g := hG.thousand_le_majorant g
  have hb : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.add_two_le_majorant_1 g) (by norm_num)
  have hp : (g + 2) ^ 4 ≤ G^[3] g := hG.pow_le_span_bounded_monomials hb (by omega)
  have hc : 100 ≤ G^[3] g := hG.up (i := 2) (by omega) (by norm_num)
  exact hG.mat_101 hc hp

end base_condition

open base_condition in
theorem base_condition_of_polynomial_relation : base_condition := by
  intro h den dom adjoint_commutator_estimate G G' hL ζ φ _ _ A g C hcard hC
  refine ⟨polynomial_family_size_bound ζ φ A C, ?_, h den dom adjoint_commutator_estimate ζ φ A C⟩
  exact hL.le ((polynomial_family_size_le_quartic ζ φ A g C hcard hC).trans (quartic_le_fourth_iterate hL.1 g)) (by norm_num)

end w_arith.Variants_1.number_field_valuation_comparison_condition_1
