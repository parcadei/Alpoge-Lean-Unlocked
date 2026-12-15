import P.HomCongruenceOfTraceNondegenerate_M05927
import P.EffectiveFormBoundMono_M83746

noncomputable section
namespace w_arith.NumberFieldNorms
open NumberField w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ArithmeticValuations w_arith.V.number_field_polynomial_2 w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace scheme_condition_of_effective_vojta

theorem effective_vojta_of_bounds {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : effective_vojta_conjecture e err)
    (he : ∀ g n d, e g n d ≤ e' g n d) (hlo_101 : ∀ g n d L, 0 ≤ L → err g n d L ≤ err' g n d L) :
    effective_vojta_conjecture e' err' := by
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g n k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (exceptional_mono_1 (he _ _ _))
    fun hb b T Y W c u v h_loc_2824 hc => (hb b T Y W c u v h_loc_2824 hc).trans
      (add_le_add le_rfl (hlo_101 _ _ _ _ (log_abs_number_field_discr_nonneg_1 F)))

theorem arithmetic_valuation_error_mono {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} {e' : ℕ → ℕ → ℕ} {err' : ℕ → ℕ → ℝ → ℝ}
    (h : effective_vojta_conjecture e err) (he : ∀ g d, e g g d ≤ e' g d) (hlo_101 : ∀ g d L, 0 ≤ L → err g g d L ≤ err' g d L) :
    ArithmeticValuations.uniform_error_condition e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (exceptional_mono_1 (he _ _))
    fun hb b T Y W c u v h_loc_2824 hc => (hb b T Y W c u v h_loc_2824 hc).trans
      (add_le_add le_rfl (hlo_101 _ _ _ (log_abs_number_field_discr_nonneg_1 F)))

theorem add_nat_cast_le_of_le {a b : ℕ} (L : ℝ) (h : a ≤ b) : L + a ≤ L + b := by
  gcongr

theorem log_le_binary_log_succ (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h₁ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂ := Real.log_le_log (by exact_mod_cast hN) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₄ : (0 : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := Nat.cast_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  push_cast at h₂ h₅
  linarith

theorem cubic_splitting_estimate (s N d : ℕ) :
    (d : ℝ) + d * (1 + 2 * Real.log N) ≤ d * ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
  have h := log_le_binary_log_succ N
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hc : (2 : ℝ) + 2 * Real.log N ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc (d : ℝ) + d * (1 + 2 * Real.log N) = d * (2 + 2 * Real.log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

theorem height_parameter_estimate_1 {X T Y d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d * T ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

theorem add_le_of_mul_sum_le {S Y s x d : ℕ} (h : S + (d + 1) * (s + x + 4) ≤ Y) : S + s ≤ Y := by
  have h₁ : s ≤ (d + 1) * (s + x + 4) := (show s ≤ s + x + 4 by omega).trans (Nat.le_mul_of_pos_left _ d.succ_pos)
  generalize (d + 1) * (s + x + 4) = M at h h₁
  omega

theorem scaled_degree_error_le {S Y s N d : ℕ} {L : ℝ} (h : S + (d + 1) * (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    L + S + d * (1 + 2 * Real.log N) ≤ L + Y := by
  have h₁ := cubic_splitting_estimate s N d
  have h₂ : ((S + (d + 1) * (s + 2 * Nat.log 2 N + 4) : ℕ) : ℝ) ≤ Y := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₂
  have hc : (0 : ℝ) ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  generalize ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) = c at h₁ h₂ hc
  nlinarith

theorem add_le_of_padded_sum_le {X Y s x : ℕ} (h : X + (s + x + 4) ≤ Y) : X + s ≤ Y := by
  omega

theorem logarithmic_growth_estimate {X Y s N d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d + d * (1 + 2 * Real.log N) ≤
      (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have h₁ := height_parameter_estimate_1 (d := d) hL h
  have h₂ := cubic_splitting_estimate s N d
  linarith

theorem norm_bound_of_effective_vojta (hB : algebraic_iteration_and_genus_bounds)
    (h : effective_vojta_conjecture (fun g n d => degree_growth_bound (g + d) (valuation_genus_bound_add_log_succ g n) + size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 3))
      fun g n d L => L + degree_growth_bound (g + d) (valuation_genus_bound_add_log_succ g n) + d * (1 + 2 * Real.log (positive_valuation_bound g : ℕ))) :
    NumberFieldNorms.effective_vojta_with_index_bound :=
  effective_vojta_of_bounds h (fun g n d => add_le_of_mul_sum_le (hB g n d).2.1) fun g n d _ _ => scaled_degree_error_le (hB g n d).2.1

theorem valuation_bound_of_shifted_growth {F : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hFG : ∀ g d, F (g + d) g ≤ G (g + d))
    (h : effective_vojta_conjecture (fun g n d => F (g + d) n) fun g n d L => L + F (g + d) n) : algebraic_place_condition G :=
  arithmetic_valuation_error_mono h hFG fun g d L _ => add_nat_cast_le_of_le L (hFG g d)

theorem valuation_estimate_of_effective_vojta (hB : algebraic_iteration_and_genus_bounds)
    (h : effective_vojta_conjecture (fun g n _ => weierstrass_scale_spec g n + size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 3)) fun g n d L =>
      weierstrass_scale_spec g n * (d * (1 + Real.log d) ^ weierstrass_scale_spec g n + L) + d + d * (1 + 2 * Real.log (positive_valuation_bound g : ℕ))) :
    effective_vojta_with_iteration_bound :=
  effective_vojta_of_bounds h (fun g n d => add_le_of_padded_sum_le (hB g n d).1) fun g n d _ hL => logarithmic_growth_estimate hL (hB g n d).1

end scheme_condition_of_effective_vojta

open scheme_condition_of_effective_vojta in
theorem number_field_valuation_criterion_3 : scheme_condition_of_effective_vojta := fun hB =>
  ⟨fun h => have hS := norm_bound_of_effective_vojta hB h
    ⟨hS, valuation_bound_of_shifted_growth (F := algebraic_iteration_bound) (G := genus_tower_bound) (fun g d => (hB g g d).2.2) hS⟩, valuation_estimate_of_effective_vojta hB⟩

end w_arith.NumberFieldNorms
