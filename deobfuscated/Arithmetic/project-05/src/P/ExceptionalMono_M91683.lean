module
public import P.PoleBoundData_M68380
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1

private theorem specialization_first_coordinate_eq_one {P : Pair} {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : Specialises_1 P.x y) : y 0 = 1 := by
  have h := hy (MvPolynomial.X 0 - 1) (by simp [P.x_zero])
  simpa [sub_eq_zero] using h

private theorem exceptional_mono_1 {e e' : ℕ} (he : e ≤ e') {σ F : Type} [CommRing F]
    {t : σ → F} (h : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, hz⟩ := h
  exact ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

private theorem height_le_of_normalized_bound_1 {F : Type} [Field F] [NumberField F] {h t A : ℝ} {a E b : ℕ}
    (hb : finrank ℚ F ≤ b) (hΔ : |(discr F : ℝ)| ≤ b) (ht : A * t ≤ a * b)
    (hy : h / finrank ℚ F ≤ A * t + E * (1 + Real.log |(discr F : ℝ)|)) :
    h ≤ (b * (a * b + E * (1 + b)) : ℕ) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have exh_100 : Real.log |(discr F : ℝ)| ≤ b := (Real.log_le_self (abs_nonneg _)).trans hΔ
  have hd : (finrank ℚ F : ℝ) ≤ b := by exact_mod_cast hb
  rw [div_le_iff₀ hpos] at hy
  have hE : (E : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ E * (1 + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hX : (0 : ℝ) ≤ a * b + E * (1 + b) := by positivity
  push_cast
  calc h ≤ (A * t + E * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F := hy
    _ ≤ (a * b + E * (1 + b)) * finrank ℚ F := mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ ≤ (a * b + E * (1 + b)) * b := mul_le_mul_of_nonneg_left hd hX
    _ = _ := by ring

theorem height_comparison_condition_holds_2 : height_comparison_condition_7 := by
  intro G G' hL h_loc_18314 h_arg_5763 hbl g b P T m f hP hQ hind F _ _ hd hΔ
  have hG := hL.1
  have h_loc_21985 : |(discr F : ℝ)| ≤ b := by rw [← Int.cast_abs]; exact_mod_cast hΔ
  have mem_bot_of_is_algebraic : g ≤ g + b := Nat.le_add_right g b
  have hbc : b ≤ g + b := Nat.le_add_left b g
  have hb1 : b ≤ G^[1] (g + b) := hbc.trans (hG.le_iterate_of_growth 1 _)
  have h_loc_12395 : 1 + b ≤ G^[1] (g + b) := by
    have := hG.add_two_le_majorant_1 (g + b)
    simp only [Function.iterate_one]
    omega
  have hsum : G g * b + G (g + b) * (1 + b) ≤ G^[3] (g + b) :=
    hG.lev_100 (hG.mat_101 (hG.1 mem_bot_of_is_algebraic) hb1) (hG.mat_101 (le_refl (G (g + b))) h_loc_12395)
  have hH : b * (G g * b + G (g + b) * (1 + b)) ≤ G^[4] (g + b) :=
    hG.mat_101 (hG.up hb1 (by norm_num)) hsum
  have h_loc_16384 : G g ≤ G' g :=
    (hG.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 g)
  have hsub : {y : Fin (P.M + 1) → F |
      Specialises_1 P.x y ∧ ¬ Exceptional_1 (G' g) (y ∘ T) ∧ P.projective_height_1 y ≤ b} ⊆
      {y : Fin (P.M + 1) → F | y 0 = 1 ∧ logHeight y ≤ (G^[4] (g + b) : ℕ)} := by
    rintro y ⟨hy, hex, hB⟩
    refine ⟨specialization_first_coordinate_eq_one hy, ?_⟩
    have hex' : ¬ Exceptional_1 (G g) (y ∘ T) := fun h => hex (exceptional_mono_1 h_loc_16384 h)
    have hE : G (g + finrank ℚ F) ≤ G (g + b) := hG.1 (by omega)
    have hle : logHeight y ≤ (b * (G g * b + G (g + finrank ℚ F) * (1 + b)) : ℕ) := by
      rcases hQ with hfr | hreg
      · refine height_le_of_normalized_bound_1 hd h_loc_21985 ?_
          ((h_arg_5763 g P T m f hP hfr hind F y hy).resolve_left hex')
        exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      · refine height_le_of_normalized_bound_1 (A := ((0 : ℕ) : ℝ)) hd h_loc_21985 ?_
          ((hbl g P T m f hP hreg hind F y hy).resolve_left hex')
        simp only [Nat.cast_zero, zero_mul]
        positivity
    refine hle.trans (Nat.cast_le.mpr (hH.trans' ?_))
    gcongr
  have h_le_5751 : P.M + finrank ℚ F ≤ G^[4] (g + b) := by
    have := hP.1.1
    exact (show P.M + finrank ℚ F ≤ g + b by omega).trans (hG.le_iterate_of_growth 4 _)
  have h_le_2751 : G (G^[4] (g + b)) ≤ G' (g + b) :=
    (hG.apply_le_iterate_succ le_rfl).trans
      ((hG.iterate_le_size_add_mul (i := 4 + 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 _))
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ (G (G^[4] (g + b)) : ℕ∞) := h_loc_18314 _ P.M F h_le_5751
    _ ≤ G' (g + b) := by exact_mod_cast h_le_2751

end w_arith.NumberFieldProjectiveHeights
