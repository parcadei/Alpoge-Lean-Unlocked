module
public import P.ExplicitInequalities_M28577
public import P.EffectiveFormBoundMono_M38879
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.NumberFieldProjectiveHeights w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

namespace GeometricAuxiliaryHypotheses

variable {G L G' : ℕ → ℕ}

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F} (ht : Exceptional_1 e t) :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

theorem one_add_sum_pos_and_ge (hG : Lift G G') (g : ℕ) : g ≤ G g := (hG.1.weight_lt_of_boundary_bound g).le

theorem comp_le_of_lift (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g : ℕ) : L (G g) ≤ G' g :=
  hG.le (i := 2) ((hL _).trans le_rfl) (by norm_num)

theorem lift_comp_add_le (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g d : ℕ) : L (G g + d) ≤ G' (g + d) := by
  have h₁ : G g ≤ G^[1] (g + d) := hG.1.1 (Nat.le_add_right g d)
  have h₂ : d ≤ G^[1] (g + d) := (Nat.le_add_left d g).trans (hG.1.le_iterate_of_growth 1 _)
  exact hG.le (i := 3) ((hL _).trans (hG.1.apply_le_iterate_succ (hG.1.lev_100 h₁ h₂))) (by norm_num)

theorem pair_height_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.projective_height_1 y := by
  unfold Pair.projective_height_1
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem exp_bound_of_scale_separation (k : ℕ) {g g' : ℕ} (h : g ≤ g') {x : ℝ} (hx : 0 ≤ x) :
    ((k : ℝ) + 1 / (g' + 1)) * x ≤ (k + 1 / (g + 1)) * x := by
  have : (1 : ℝ) / (g' + 1) ≤ 1 / (g + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  exact mul_le_mul_of_nonneg_right (by linarith) hx

theorem valuation_bound_of_window (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : arithmetic_valuation_condition_6 G) (hV : height_comparison_principle L) :
    linear_valuation_error_bound G' := by
  intro g P T m k N f p q hfb exh_100 hp hq F _ _ y hy
  have hg := one_add_sum_pos_and_ge hG g
  rcases hV (G g) P T m k N f p q (height_pair_condition_mono hg hfb) (hF g P T m k N f hfb.1 exh_100)
    (fun i => effective_form_bound_mono hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (exceptional_mono_1 (comp_le_of_lift hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := exp_bound_of_scale_separation k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast lift_comp_add_le hG hL g _
    have hΛ := log_abs_discr_nonneg_2 F
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem valuation_bound_of_degree_height (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : arithmetic_valuation_condition_6 G) (hV : degree_height_condition_1 L) :
    coset_valuation_error_bound G' := by
  intro g P T m k N f p q hfb exh_100 hp hq F _ _ y hy
  have hg := one_add_sum_pos_and_ge hG g
  rcases hV (G g) P T m k N f p q (height_pair_condition_mono hg hfb) (hF g P T m k N f hfb.1 exh_100)
    (fun i => effective_form_bound_mono hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (exceptional_mono_1 (lift_comp_add_le hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := exp_bound_of_scale_separation k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast lift_comp_add_le hG hL g _
    simp only at hI ⊢
    linarith

theorem valuation_bound_of_bombieri_lang (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : arithmetic_valuation_condition_6 G) (hV : bombieri_lang_height_condition_5 L) :
    arithmetic_valuation_comparison G' := by
  intro g P T m f hfb exh_100 hind F _ _ y hy
  have hg := one_add_sum_pos_and_ge hG g
  rcases hV (G g) P T m f (height_pair_condition_mono hg hfb) (hF g P T m 0 _ f hfb.1 exh_100) hind F y hy with hE | hI
  · exact Or.inl (exceptional_mono_1 (comp_le_of_lift hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast comp_le_of_lift hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast lift_comp_add_le hG hL g _
    have hΛ := log_abs_discr_nonneg_2 F
    have ht := mul_le_mul_of_nonneg_right hA (pair_height_nonneg P y)
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem valuation_transfer_of_window (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : arithmetic_valuation_condition_6 G) (hV : bombieri_lang_height_condition_1 L) :
    valuation_compatibility_condition_3 G' := by
  intro g P T m f hfb exh_100 hind F _ _ y hy
  have hg := one_add_sum_pos_and_ge hG g
  rcases hV (G g) P T m f (height_pair_condition_mono hg hfb) (hF g P T m 0 _ f hfb.1 exh_100) hind F y hy with hE | hI
  · exact Or.inl (exceptional_mono_1 (lift_comp_add_le hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast comp_le_of_lift hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast lift_comp_add_le hG hL g _
    have hd : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := div_nonneg (log_abs_discr_nonneg_2 F) (Nat.cast_nonneg _)
    have ht := mul_le_mul_of_nonneg_right hA (pair_height_nonneg P y)
    have hm := mul_le_mul_of_nonneg_right hA hd
    simp only at hI ⊢
    linarith

end GeometricAuxiliaryHypotheses

theorem valuation_of_number_field_form : valuation_bounds_of_height_lift := fun _ _ _ hG hL hF =>
  ⟨GeometricAuxiliaryHypotheses.valuation_bound_of_window hG hL hF, GeometricAuxiliaryHypotheses.valuation_bound_of_degree_height hG hL hF, GeometricAuxiliaryHypotheses.valuation_bound_of_bombieri_lang hG hL hF,
    GeometricAuxiliaryHypotheses.valuation_transfer_of_window hG hL hF⟩

end w_arith.log_derivative_unit_det_criterion
