import P.GenusBound_M70335
import P.ExistsHeightPairAndMatrixConvexity_M67226
import P.EffectiveFormBoundMono_M83746
import P.EffectiveFormBoundedMono_M47828

namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Module w_arith.V w_arith.polynomial_submodule_integrality_condition w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

theorem height_pair_of_analytic_frame {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : NumberFieldProjectiveHeights.analytic_frame_condition P m k u f) (i : Fin N) : height_pair_condition P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem height_pair_of_regular {P : Pair} {m k : ℕ} {f : P.K} (h : P.is_regular_differential m k f) :
    height_pair_condition P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := NumberFieldProjectiveHeights.exists_height_pair_and_matrix_convexity P m k 1 (fun _ => f) fun _ => h
  height_pair_of_analytic_frame hu 0

theorem bombieri_lang_of_log_bound {B : ℕ → ℕ}
    (h : exceptional_or_normalized_height_le_error (fun g _ => B g) fun g d L => logarithmic_degree_bound (B g) d L) : SchemeSetting_1.bombieri_lang_conjecture_6 := by
  refine SchemeSetting_1.bombieri_lang_conjecture_7 (fun b => ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g) ?_
  have le : ∀ g b, g ≤ b → B g * (b + 1) ^ B g ≤ ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g := fun g b hg =>
    Finset.single_le_sum (f := fun g => B g * (b + 1) ^ B g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_loc_15676 F _ _ _ x hx hxb
  refine (h g k θ V b hb n m T f hθ hg ht hw hf h_loc_15676 F x hx hxb).imp
    (exceptional_mono_1 ((Nat.le_mul_of_pos_right _ (by positivity)).trans (le g g le_rfl))) fun h => h.trans ?_
  have hL := log_abs_number_field_discr_nonneg_1 F
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le g _ (Nat.le_add_right g _))) (by positivity))
  generalize finrank ℚ F = d at hd ⊢
  generalize Real.log |(discr F : ℝ)| = L at hL ⊢
  have hg₀ : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h₁ : (1 + Real.log d) ^ B g ≤ (g + d + 1 : ℝ) ^ B g :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hd))
      (by have := Real.log_le_self (zero_le_one.trans hd); linarith) _
  have h₂ : L / d ≤ (g + d + 1 : ℝ) ^ B g * L :=
    (div_le_self hL hd).trans (le_mul_of_one_le_left hL (one_le_pow₀ (by linarith)))
  simp only [logarithmic_degree_bound]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end w_arith.LogarithmicHeights_1
