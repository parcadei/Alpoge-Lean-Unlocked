import P.LogResidueNorm_M68960
import P.LogNormSpanFormula_M17749
import P.ModularSizeMulLe_M64882
import P.ExistsSmallNonzeroIdealElement_M82500
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open _root_.NumberField Module

private theorem log_abs_norm_nonneg {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

theorem translated_height_bound {F : Type} [Field F] [NumberField F] (X : F) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ w_arith.translated_modular_norm.lie_hom_of_commutator c ≤ AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator a ≤ AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F + B ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (c - a) ≤ AbcStatement_1.ht X +
          w_arith.translated_modular_norm.number_field_log_bound F + B + 1 ∧
      finrank ℚ F * (AbcStatement_1.ht X - B) ≤ log_residue_norm c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_le_8600 : 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold w_arith.translated_modular_norm.number_field_log_bound
    linarith
  obtain ⟨a', c', hc', h_loc_5544⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, blo_104⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have h_le_6014 : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← blo_104]; simpa using hc0
  have hD : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ h_le_6014 (by rw [h, Ideal.bot_mul])
  have h_loc_16021 : J ≠ ⊥ := fun h ↦ h_le_6014 (by rw [h, Ideal.mul_bot])
  have h_loc_8441 : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h_loc_16021)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have h_lt_325 : 0 ≤ L := hL ▸ log_abs_norm_nonneg h_loc_16021
  have h_loc_416 : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F + L / finrank ℚ F := add_nonneg h_le_8600 (div_nonneg h_lt_325 hd.le)
  have hnorm : log_residue_norm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [log_residue_norm_eq_log_principal_norm, blo_104, map_mul, Nat.cast_mul, Real.log_mul _ h_loc_8441.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hD
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h_loc_19600 := log_norm_span_formula F a' c' hc0
  rw [h_loc_5544, hnorm, hS] at h_loc_19600
  obtain ⟨c, h_loc_7048, hc, h_loc_8932⟩ := exists_small_nonzero_ideal_element_2 J h_loc_16021
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_loc_416,
        ← hL, Real.exp_log h_loc_8441]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| blo_104 ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) h_loc_7048
    refine ⟨a, ?_⟩
    rw [← h_loc_5544, div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have h_le_576 : w_arith.translated_modular_norm.lie_hom_of_commutator c ≤ w_arith.translated_modular_norm.number_field_log_bound F + L / finrank ℚ F :=
    height_le_of_archimedean_bounds c hs fun w ↦ by
      rw [Real.exp_add]; exact h_loc_8932 w
  have h_le_725 : w_arith.translated_modular_norm.lie_hom_of_commutator a ≤ B + (w_arith.translated_modular_norm.number_field_log_bound F + L / finrank ℚ F) :=
    height_le_of_archimedean_bounds a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (h_loc_8932 w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have h_loc_22106 := log_norm_span_formula F a c hc
  rw [hac, hS] at h_loc_22106
  have h_loc_24802 := log_abs_norm_nonneg (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have h_le_2560 := (norm_le_finrank_mul c hc).2
  have hdc := mul_le_mul_of_nonneg_left h_le_576 hd.le
  rw [mul_add, h_loc_416] at hdc
  have hsub := modular_norm_bound c (-a)
  rw [norm_neg_2, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have h_loc_13903 : ℓ ≤ AbcStatement_1.ht X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (w_arith.translated_modular_norm.lie_hom_of_commutator c) (w_arith.translated_modular_norm.lie_hom_of_commutator a) ≤ AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F + B := max_le
      (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ExplicitBounds_1.NumberFieldIdeals_2
