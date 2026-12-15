import Mathlib
import P.ExtendFiveTupleEq_M85954
import P.LogAbsNormNonneg_M45849

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.DedekindModels

open NumberField IsDedekindDomain

noncomputable section

theorem finrank_field_range {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L]
    (f : E →+* L) : Module.finrank ℚ f.toRatAlgHom.fieldRange = Module.finrank ℚ E :=
  ((AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq).symm

theorem finrank_two_embeddings_le_sq {E L : Type} [Field E] [Field L] [NumberField E] [CharZero L]
    (ι τ : E →+* L) : Module.finrank ℚ (IntegralLieBracketBasis ι τ) ≤ Module.finrank ℚ E ^ 2 := by
  have h := IntermediateField.finrank_sup_le ι.toRatAlgHom.fieldRange τ.toRatAlgHom.fieldRange
  rw [finrank_field_range, finrank_field_range] at h
  unfold IntegralLieBracketBasis
  rw [sq]
  exact h

theorem map_extend_five_tuple {E F : Type} [Field E] [Field F] (φ : E →+* F) (y : Fin 5 → E) :
    (fun i => φ (G.extend_five_tuple y i)) = G.extend_five_tuple (fun i => φ (y i)) := by
  funext i
  fin_cases i <;> simp [G.extend_five_tuple]

theorem extend_five_tuple_ne_zero {E : Type} [Field E] (y : Fin 5 → E) : G.extend_five_tuple y ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [G.extend_five_tuple] at this

theorem prime_power_window_embedding_separation (h_arg_12846 : Core.Core) (h_arg_9743 : G.number_field_condition_41) (h_le_7173 : G.finite_embedding_condition)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (frame_residual : Fin 5 → E) (hlo_168 : Num_100 frame_residual) (ht : τ (frame_residual 0) ≠ ι (frame_residual 0)) (coordinate_bilinear_form : ℕ) (h_le_2489 : 1024 ≤ coordinate_bilinear_form)
    (hh : ¬ affineHeight_1 (frame_residual 0) ≤ (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ)) (h_loc_17243 : ¬ Core.IntegralMatrixWitness frame_residual (Core.valuation_intertwining_error_le coordinate_bilinear_form)) (h_loc_6597 : ℝ)
    (hB : Height.logHeight (G.extend_five_tuple frame_residual) / (Module.finrank ℚ E : ℝ) ≤ h_loc_6597)
    (P : Finset ℕ) (wei_121 : ℕ → HeightOneSpectrum (𝓞 (IntegralLieBracketBasis ι τ))) (hinj : Set.InjOn wei_121 P)
    (exh_100 : ∀ p ∈ P, Real.log p ≤
      Real.log (Core.finite_place_absolute_value (wei_121 p) (IntegralLieBracketBasis.right ι τ (frame_residual 0) - IntegralLieBracketBasis.left ι τ (frame_residual 0)))⁻¹)
    (hT : ∀ p ∈ P, ∀ k ≤ Core.valuation_intertwining_error_le coordinate_bilinear_form,
      Core.local_taylor_congruence (wei_121 p) (fun i => IntegralLieBracketBasis.left ι τ (frame_residual i)) (fun i => IntegralLieBracketBasis.right ι τ (frame_residual i)) k) :
    ∑ p ∈ P, Real.log p ≤
      (Module.finrank ℚ (IntegralLieBracketBasis ι τ) : ℝ) * (2 * h_loc_6597 / coordinate_bilinear_form + (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ)) := by
  classical
  set analytic_relation_fraction : Fin 5 → IntegralLieBracketBasis ι τ := fun i => IntegralLieBracketBasis.left ι τ (frame_residual i) with definable_irreducible_chart_criterion
  set h_loc_8556 : Fin 5 → IntegralLieBracketBasis ι τ := fun i => IntegralLieBracketBasis.right ι τ (frame_residual i) with h_loc_17049
  have gy : Num_100 analytic_relation_fraction := (h_le_7173 E (IntegralLieBracketBasis ι τ) (IntegralLieBracketBasis.left ι τ) frame_residual 0).1.mpr hlo_168
  have inv_height_bound_iff_mul_mem : Num_100 h_loc_8556 := (h_le_7173 E (IntegralLieBracketBasis ι τ) (IntegralLieBracketBasis.right ι τ) frame_residual 0).1.mpr hlo_168
  have ht' : h_loc_8556 0 - analytic_relation_fraction 0 ≠ 0 := by
    intro h0
    apply ht
    have := congrArg Subtype.val (sub_eq_zero.mp h0)
    exact this
  have h_loc_10630 : (0 : ℝ) < Module.finrank ℚ (IntegralLieBracketBasis ι τ) := by exact_mod_cast Module.finrank_pos
  have h_loc_4519 : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < coordinate_bilinear_form := by exact_mod_cast (show (0 : ℕ) < coordinate_bilinear_form by omega)
  rcases h_arg_12846 (IntegralLieBracketBasis ι τ) analytic_relation_fraction h_loc_8556 gy inv_height_bound_iff_mul_mem ht' coordinate_bilinear_form h_le_2489 with h1 | h1 | h1
  · exfalso; apply hh
    rwa [show analytic_relation_fraction 0 = IntegralLieBracketBasis.left ι τ (frame_residual 0) from rfl, residue_matrix_condition_6.G.number_field_local_condition_holds_1] at h1
  · exfalso; exact h_loc_17243 ((h_le_7173 E (IntegralLieBracketBasis ι τ) (IntegralLieBracketBasis.left ι τ) frame_residual _).2.mp h1)
  · have hS := h1 (P.image wei_121) (by
      intro w hw k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hT p hp k hk)
    have h_loc_18248 := residue_matrix_condition_6.G.arithmetic_valuation_condition_holds_1 E (IntegralLieBracketBasis ι τ) (IntegralLieBracketBasis.left ι τ) (Fin 6) (G.extend_five_tuple frame_residual) (extend_five_tuple_ne_zero frame_residual)
    have hq3 := residue_matrix_condition_6.G.arithmetic_valuation_condition_holds_1 E (IntegralLieBracketBasis ι τ) (IntegralLieBracketBasis.right ι τ) (Fin 6) (G.extend_five_tuple frame_residual) (extend_five_tuple_ne_zero frame_residual)
    rw [map_extend_five_tuple] at h_loc_18248 hq3
    have h4 := h_arg_9743 (IntegralLieBracketBasis ι τ) analytic_relation_fraction h_loc_8556
    have wed_100 : Height.logHeight (Core.paired_coordinate_vector analytic_relation_fraction h_loc_8556) / (Module.finrank ℚ (IntegralLieBracketBasis ι τ) : ℝ) ≤ 2 * h_loc_6597 := by
      rw [div_le_iff₀ h_loc_10630]
      have e1 : Height.logHeight (G.extend_five_tuple analytic_relation_fraction) =
          Height.logHeight (G.extend_five_tuple frame_residual) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (IntegralLieBracketBasis ι τ) := by
        rw [← h_loc_18248, div_mul_cancel₀ _ h_loc_10630.ne']
      have e2 : Height.logHeight (G.extend_five_tuple h_loc_8556) =
          Height.logHeight (G.extend_five_tuple frame_residual) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (IntegralLieBracketBasis ι τ) := by
        rw [← hq3, div_mul_cancel₀ _ h_loc_10630.ne']
      nlinarith
    have hsum : ∑ p ∈ P, Real.log p ≤ ∑ w ∈ P.image wei_121, Real.log (Core.finite_place_absolute_value w (h_loc_8556 0 - analytic_relation_fraction 0))⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum exh_100
    rw [← Finset.sum_div] at hS
    rw [div_le_iff₀ h_loc_10630] at hS
    have : Height.logHeight (Core.paired_coordinate_vector analytic_relation_fraction h_loc_8556) / (Module.finrank ℚ (IntegralLieBracketBasis ι τ) : ℝ) / (coordinate_bilinear_form : ℝ) ≤
        2 * h_loc_6597 / coordinate_bilinear_form := div_le_div_of_nonneg_right wed_100 hK.le
    nlinarith

theorem sum_log_le_of_fiber_bound {Z : Type} [DecidableEq Z] (Ps : Finset ℕ) (g : ℕ → Z) (D : ℕ)
    (hD : (Ps.image g).card ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Ps.image g, ∑ p ∈ Ps with g p = z, Real.log p ≤ B) :
    ∑ p ∈ Ps, Real.log p ≤ D * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ps.image g) (g := g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  calc _ ≤ ∑ _z ∈ Ps.image g, B := Finset.sum_le_sum hB
    _ = (Ps.image g).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hD

section h_arg_2978

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_abs_add_le_max (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finite_place_absolute_value w (a + b) ≤ max (Core.finite_place_absolute_value w a) (Core.finite_place_absolute_value w b) := by
  rw [DedekindWeierstrass.finite_place_absolute_value_eq, DedekindWeierstrass.finite_place_absolute_value_eq, DedekindWeierstrass.finite_place_absolute_value_eq]
  exact FinitePlace.add_le _ _ _

theorem finite_place_abs_neg (w : HeightOneSpectrum (𝓞 F)) (a : F) : Core.finite_place_absolute_value w (-a) = Core.finite_place_absolute_value w a :=
  AbsoluteValue.map_neg _ a

theorem finite_place_abs_eq_one_of_close (w : HeightOneSpectrum (𝓞 F)) {a b : F} (hb : Core.finite_place_absolute_value w b = 1)
    (hab : Core.finite_place_absolute_value w (a - b) < 1) : Core.finite_place_absolute_value w a = 1 := by
  have h1 : Core.finite_place_absolute_value w a ≤ 1 := by
    have := finite_place_abs_add_le_max w (a - b) b
    rw [sub_add_cancel, hb] at this
    exact this.trans (max_le hab.le le_rfl)
  have h2 : 1 ≤ Core.finite_place_absolute_value w a := by
    have := finite_place_abs_add_le_max w (-(a - b)) a
    rw [neg_sub, sub_add_cancel, hb] at this
    have hba : Core.finite_place_absolute_value w (b - a) < 1 := by rw [← neg_sub, finite_place_abs_neg]; exact hab
    rcases le_max_iff.mp this with h | h
    · exact absurd h (not_le.mpr hba)
    · exact h
  exact le_antisymm h1 h2

end h_arg_2978

end

end residue_matrix_condition_6.F.DedekindModels
