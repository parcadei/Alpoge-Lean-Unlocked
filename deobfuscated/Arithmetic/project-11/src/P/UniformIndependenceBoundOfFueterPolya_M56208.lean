import P.Kappa40_M96122
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

theorem uniform_independence_bound_of_fueter_polya {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A) (hSP : packing_polynomial_condition)
    (hT : pairing_polynomial_fueter_polya_conjecture) (h0 : fueter_polya_condition_2) (h_loc_9366 : list_height_and_log_norm_bounds) : uniform_independence_bound (kappa40_1 A) := by
  intro n d t hn K _ _ hd x hsum h_loc_21909
  obtain ⟨T, h_loc_6440, arithmetic_parameter_bound_3, hfr, hN1, h_exists_126⟩ := hSP K n hn x hsum h_loc_21909
  obtain ⟨h_loc_7126, h_loc_10520⟩ := hT K n (by omega) x hsum h_loc_21909
  obtain ⟨_, hD0, h_arg_2140, _⟩ := h_loc_9366 K n 0 (fun _ => 0) T
  have h_loc_9470 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h_le_5404 : 0 ≤ coordinate_height_2 x := by rw [← hN1]; positivity
  have h_ne_zero_173 : log_height_linear_family (successor_vector_family (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h_le_7356 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h_le_4945 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (kappa40_1 A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [kappa40_1]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have h_loc_4342 : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have lie_103 : 0 ≤ Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) h_loc_4342
  have h_loc_25213 : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left h_le_4945 (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (finite_place_finset_weight T) / (Module.finrank
      ℚ K : ℝ)) :=
    by positivity
  have h_mem_2390 : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have h_loc_10691 : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases h_loc_15676 : (A n d t' : ℝ) * log_height_linear_family (successor_vector_family (K := K) n) < affineHeight_1 (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum h_loc_21909 h_loc_15676 T h_loc_6440 arithmetic_parameter_bound_3 hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight_1 (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight_1 x := mul_le_mul_of_nonneg_left h_loc_7126 (by positivity)
    have exists_square_parameter_configuration : ((n : ℝ) + 1) * affineHeight_1 x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight_1 x +
        (n.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have h_loc_20956 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have h_loc_6990 : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * affineHeight_1 x = affineHeight_1 x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left exists_square_parameter_configuration (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have h_loc_3471 : (t' : ℝ) * affineHeight_1 x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) +
        1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 lie_103
    have h3 := mul_le_mul_of_nonneg_right h_loc_20956 h_loc_10691
    have hfin : (t' : ℝ) * affineHeight_1 x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : affineHeight_1 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith
  · push_neg at h_loc_15676
    rw [h_ne_zero_173] at h_loc_15676
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith

end ExplicitBounds_1.EffectiveSubspace_1
