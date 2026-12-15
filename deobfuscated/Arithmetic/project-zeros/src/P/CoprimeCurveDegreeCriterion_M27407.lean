module
public import P.SmoothHomogeneousPresentation_M15920
public import P.ReduceCoordinatesApply_M41598

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticIndexChoice
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coprime_curve_degree_criterion : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'], E.RelativeDifferentialPointData m r q → E.RelativeDifferentialPointData m r q' →
      ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : mem_of_coordinate_extension E.w.D q → Θ → mem_of_coordinate_extension E.w.D q'),
        (∀ (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (W : characteristic_locus → Θ) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ),
          siegel_uniformization_1 (exi_114 (exi_114 X W) V) → siegel_uniformization_1 (exi_114 (fun o => f (X o) (W o)) V)) ∧
        ∀ (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (W : characteristic_locus → Θ), siegel_uniformization_1 (exi_114 X W) →
          thi_100 (fun o => E.exists_residue_specialization r X o ≠ E.exists_residue_specialization r (fun o => f (X o) (W o)) o) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, fun E hE m r q q' _ _ hq hq' => ?_⟩
  set a : ℕ := E.P ^ r with h_arg_1638
  have : NeZero a := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h_lt_473 : 0 < E.Υ ^ 2 := pow_pos (NeZero.pos _) _
  have haq : a ≤ q := le_trans (Nat.le_mul_of_pos_right _ h_lt_473) hq.2.1
  have h_le_6631 : a ≤ q' := le_trans (Nat.le_mul_of_pos_right _ h_lt_473) hq'.2.1
  have hn : 0 < q / a := Nat.div_pos haq (NeZero.pos a)
  have hn' : 0 < q' / a := Nat.div_pos h_le_6631 (NeZero.pos a)
  refine ⟨(E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) × (E.w.D → ZMod q'), inferInstance,
    ⟨(fun _ => (0, ⟨0, hn⟩), fun _ => ⟨0, hn'⟩, fun _ => 0)⟩,
    fun x w => PlaceMeasure_7.combine_modular_digits (q := q') (m := a)
      ((fun j => ((Quantitative_1.ArithmeticMass.residue_fiber_map (q := q) (m := a) (x j, w.1 j)).1, w.2.1 j)), w.2.2), ?_, ?_⟩
  · intro X W Γ _ V h
    have h1 : siegel_uniformization_1 (fun o => ((X o, (W o).1), (((W o).2.1, (W o).2.2), V o))) :=
      h.comp (uniform_fibers_of_equiv (Γ := (mem_of_coordinate_extension E.w.D q × ((E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) ×
          (E.w.D → ZMod q'))) × Γ)
        (Δ := (mem_of_coordinate_extension E.w.D q × (E.w.D → ZMod a × Fin (q / a))) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => ((p.1.1, p.1.2.1), ((p.1.2.2.1, p.1.2.2.2), p.2))
          invFun := fun p => ((p.1.1, (p.1.2, p.2.1.1, p.2.1.2)), p.2.2)
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h2 : siegel_uniformization_1 (fun o => (Quantitative_1.ArithmeticMass.residue_block_coordinates (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1),
        (((W o).2.1, (W o).2.2), V o))) :=
      h1.comp (Quantitative_1.ArithmeticMass.padic_coefficient_prod_map (Y := ((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ)
        (Quantitative_1.ArithmeticMass.residue_coordinates_padic (σ := E.w.D) (q := fun _ => q) (m := a)))
    have h3 : siegel_uniformization_1 (fun o => ((fun j => (Quantitative_1.ArithmeticMass.residue_block_coordinates (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).2),
        ((fun j => ((Quantitative_1.ArithmeticMass.residue_block_coordinates (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).1, (W o).2.1 j),
          (W o).2.2), V o))) :=
      h2.comp (uniform_fibers_of_equiv (Γ := (E.w.D → ZMod a × Fin (q / a)) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        (Δ := (E.w.D → Fin (q / a)) × (((E.w.D → ZMod a × Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => (fun j => (p.1 j).2, ((fun j => ((p.1 j).1, p.2.1.1 j), p.2.1.2), p.2.2))
          invFun := fun p => (fun j => ((p.2.1.1 j).1, p.1 j), ((fun j => (p.2.1.1 j).2, p.2.1.2), p.2.2))
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h4 := FiniteMeasureModels.uniformization_right h3
    exact h4.comp (Quantitative_1.ArithmeticMass.padic_coefficient_prod_map (Y := Γ)
      (PlaceMeasure_7.padic_coefficient_condition_finite (q := q') (m := a) (D := E.w.D)))
  · intro X W h_le_2645
    have hX : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_le_2645
    have hW : siegel_uniformization_1 W := FiniteMeasureModels.uniformization_right h_le_2645
    have hY : siegel_uniformization_1 (fun o => (W o).2.2) :=
      FiniteMeasureModels.uniformization_right (E := fun o => (W o).2.1)
        (FiniteMeasureModels.uniformization_right (E := fun o => (W o).1) (E' := fun o => (W o).2) hW)
    have hres : ∀ {q₀ : ℕ} (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q₀) (o : characteristic_locus),
        E.exists_residue_specialization r Y o = fun j => (((Y o j).val : ℕ) : ZMod a) :=
      fun Y o => PlaceMeasure_7.reduce_coordinates_apply _ _ _
    have hsub : ∀ o, E.exists_residue_specialization r X o ≠ E.exists_residue_specialization r (fun o => PlaceMeasure_7.combine_modular_digits (q := q') (m := a)
        ((fun j => ((Quantitative_1.ArithmeticMass.residue_fiber_map (q := q) (m := a) (X o j, (W o).1 j)).1, (W o).2.1 j)), (W o).2.2)) o →
        ∃ j ∈ (Finset.univ : Finset E.w.D),
          (¬ (X o j).val < q / a * a ∨ ¬ ((W o).2.2 j).val < q' / a * a) := by
      intro o eva_108
      by_contra szp_100
      push Not at szp_100
      apply eva_108
      rw [hres, hres]
      funext j
      obtain ⟨level_ne_one, exc_100⟩ := szp_100 j (Finset.mem_univ _)
      simp only [PlaceMeasure_7.combine_modular_digits, PlaceMeasure_7.lifted_residue, exc_100, ite_true, Quantitative_1.ArithmeticMass.residue_fiber_map, level_ne_one,
        dite_true]
      rw [Quantitative_1.ArithmeticMass.assemble_residue_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hmono : ∀ {A A' : characteristic_locus → Prop}, (∀ o, A o → A' o) → thi_100 A ≤ thi_100 A' := by
      intro A A' h; unfold thi_100; exact measureReal_mono fun o ho => h o ho
    have exists_linear_derivation_matrix : ∀ (A A' : characteristic_locus → Prop), thi_100 (fun o => A o ∨ A' o) ≤ thi_100 A + thi_100 A' := by
      intro A A'; unfold thi_100; exact (measureReal_mono fun o ho => ho).trans (measureReal_union_le _ _)
    have h_loc_13721 : ∀ {q₀ : ℕ} [NeZero q₀] (Z : characteristic_locus → ZMod q₀), siegel_uniformization_1 Z →
        thi_100 (fun o => ¬ (Z o).val < q₀ / a * a) ≤ (a : ℝ) / q₀ := by
      intro q₀ _ Z int_109
      rw [FiniteMeasureModels.uniform_event_pullback_eq int_109 (fun x => ¬ x.val < q₀ / a * a), complex_function_condition_2.thi_100, ZMod.card]
      have hlt := Nat.lt_div_mul_add (a := q₀) (NeZero.pos a)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hc := Quantitative_1.ArithmeticMass.card_residue_tail_1 (q := q₀) (m := a)
      refine Nat.cast_le.2 ?_
      calc _ = q₀ - q₀ / a * a := by convert hc
        _ ≤ a := by omega
    refine (hmono hsub).trans ((ResidueFinset_1.finite_union_le_sum _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (a : ℝ) / q + a / q') fun j _ => ?_).trans ?_
    · exact (exists_linear_derivation_matrix _ _).trans (add_le_add (h_loc_13721 _ (ResidueFinset_1.uniformization_row_sum hX j)) (h_loc_13721 _ (ResidueFinset_1.uniformization_row_sum hY j)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_loc_25212 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast h_lt_473
    have tangent_size_one_of_height_axioms : (a : ℝ) / q ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q) h_loc_25212, one_mul]
      exact_mod_cast hq.2.1
    have h_ne_zero_835 : (a : ℝ) / q' ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q') h_loc_25212, one_mul]
      exact_mod_cast hq'.2.1
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D :=
        Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound)
      have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at h2
      exact h2.trans E.pow_le
    have h_le_2553 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.lower_scale_sq_le_prime_pow
      simp only [BlowupSequenceOpenCover.Υ]
      push_cast
      exact this
    have h_mem_1684 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
    have hW' := E.log_terms_le_fractional_powers.1.2
    have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := hW'.2.2.1
    have h_le_5813 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := hW'.2.2.2.1
    have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
    have hcR : 1 ≤ E.nat_matrix_to_real := hE.1
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    have h_le_1699 : 1 ≤ E.g.β := (one_le_pow₀ (by linarith)).trans h_loc_22088
    have h_loc_8098 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 (by linarith)
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := (le_self_pow₀ h_loc_8098 (by omega)).trans h_le_5813
    have h_le_2528 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
      calc (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
        _ = (E.sc.lo ^ 2) ^ 2 := by ring
        _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h_le_2553 2
    have combined_bound_eq : 16 ≤ E.sc.T ^ 3 := by
      have : (100 : ℝ) ^ 3 ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
      linarith
    have integral_base_eq : 16 * E.Z ≤ E.sc.T ^ 4 := by
      have e : E.sc.T ^ 4 = E.sc.T * E.sc.T ^ 3 := by ring
      have : E.sc.T * 16 ≤ E.sc.T * E.sc.T ^ 3 := mul_le_mul_of_nonneg_left combined_bound_eq (by linarith)
      linarith
    have h_lt_1299 : E.g.β ≤ E.g.β ^ 4 := le_self_pow₀ h_le_1699 (by norm_num)
    have key : E.g.β * (16 * E.Z) ≤ (E.Υ : ℝ) ^ 2 := by
      calc E.g.β * (16 * E.Z) ≤ E.g.β ^ 4 * E.sc.T ^ 4 :=
            mul_le_mul h_lt_1299 integral_base_eq (by linarith) (by positivity)
        _ = (E.g.β * E.sc.T) ^ 4 := by ring
        _ ≤ _ := h_le_2528
    have h_ne_zero_1056 : E.g.β ≠ 0 := by linarith
    have h_diff : (0 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
    calc (Fintype.card E.w.D : ℝ) * ((a : ℝ) / q + a / q')
        ≤ E.Z * (1 / (E.Υ : ℝ) ^ 2 + 1 / (E.Υ : ℝ) ^ 2) :=
          mul_le_mul hd (add_le_add tangent_size_one_of_height_axioms h_ne_zero_835) (by positivity) h_diff
      _ = 2 * E.Z * 8 / (E.Υ : ℝ) ^ 2 / 8 := by ring
      _ ≤ E.g.β⁻¹ / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          rw [div_le_iff₀ h_loc_25212]
          calc 2 * E.Z * 8 = E.g.β⁻¹ * (E.g.β * (16 * E.Z)) := by rw [inv_mul_cancel_left₀ h_ne_zero_1056]; ring
            _ ≤ E.g.β⁻¹ * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ E.sc.τ / 8 := by linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticIndexChoice

end
