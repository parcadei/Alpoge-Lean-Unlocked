module

public import P.SquareCornerBounds_M08298
public import P.IndepCoordRestrict_M21759
public import P.ExistsSiegelUniformizationExtension_M85948

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

namespace FiniteIndependence

theorem bounded_parameter_set_mono {h_arg_10458 h_arg_14000 : Type} {Z : characteristic_locus → h_arg_10458} {Z' : characteristic_locus → h_arg_14000}
    (h : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω') {u : w.A.M.F} (hu : PrimeLocalAnalysis.bou_100 Z u) : PrimeLocalAnalysis.bou_100 Z' u := by
  intro g hg
  apply hu g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem uniformization_of_bijective_action {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : characteristic_locus → Γ} {X : characteristic_locus → Δ}
    (h : siegel_uniformization_1 fun o => (A o, X o)) : siegel_uniformization_1 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact siegel_uniformization_1.comp h (uniform_fibers_of_equiv (Equiv.ofBijective _ hg))

theorem uniform_probability_le_of_card {Θ : Type} [Fintype Θ] {T : characteristic_locus → Θ} (hT : siegel_uniformization_1 T) (P : Θ → Prop)
    [DecidablePred P] {τ : ℝ} (h_loc_6163 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Θ) : thi_100 (fun o => P (T o)) ≤ τ := by
  classical
  rw [FiniteMeasureModels.uniform_event_pullback_eq hT P, complex_function_condition_2.thi_100]
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact h_loc_6163
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    convert h using 3
    ext x
    simp only [Finset.mem_filter]

theorem filtration_estimate_of_indep {h_arg_10458 h_arg_14000 : Type} {Z₁ : characteristic_locus → h_arg_10458} {Z₂ : characteristic_locus → h_arg_14000} (hi : PrimeLocalAnalysis.Indep Z₁ Z₂) {a p v : w.A.M.F}
    (ha : PrimeLocalAnalysis.bou_100 Z₁ a) (hp : PrimeLocalAnalysis.bou_100 Z₁ p) (wed_100 : PrimeLocalAnalysis.bou_100 Z₂ v) (ha0 : a.mul_volume_ball_le_lintegral_of_circle_average = 0) (hp0 : p.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (a ⊞₂ v) ⊞₂ p = (a ⊞₂ p) ⊞₂ v := by
  have hap : (a ⊞₂ p).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, ha0, hp0, add_zero]
  have h := (polar_cone_of_indep hi (mem_polar_cone_of_eq_zero w.A.prod ha0) (mem_polar_cone_of_eq_zero w.A.prod hp0)
    (mem_polar_cone_of_eq_zero w.A.prod hap) ha hp wed_100 (fun g _ => pri_109 g)).2.2
  rwa [box_zero_eq_top, box_zero_eq_top] at h

end FiniteIndependence

variable {DifferentialHeightData Γ Γ' Δ : Type} [Fintype DifferentialHeightData] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Nonempty DifferentialHeightData]

open Classical in
theorem comparison_of_bijective_action {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} (h_loc_16211 : ∀ d, Function.Bijective fun b => act' b d)
    {j : DifferentialHeightData × Γ' → Γ} (hj : padic_coefficient_condition j) (ρ : ℝ≥0) {ξ : Inv_100 w Γ} {coordinate_values : Inv_100 w Γ'} {y : Inv_100 w Δ}
    {δ e e' S Λ τ : ℝ}
    (hn : SquareCornerBounds (square_corner_bounds_map ρ Prod.fst (exi_108 j hj ξ)) (square_corner_bounds_map ρ Prod.fst (exi_108 Prod.snd snd_projection_condition coordinate_values)) e)
    (hM : dist_le_of_observable_family_close ξ S Λ e') (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : DifferentialHeightData × Γ' × Δ =>
        act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card DifferentialHeightData * Fintype.card Γ' * Fintype.card Δ))
    (h : Le act ξ y δ) : Le act' coordinate_values y (δ + 2 * e + e' + Λ * int_to_lex_product τ S) := by
  refine ⟨h_loc_16211, fun B X hBX => ?_⟩
  obtain ⟨U, hT⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.exists_siegel_uniformization_extension (Θ := DifferentialHeightData) (fun o => (B o, X o)) hBX
  have hT₂ : siegel_uniformization_1 fun o => ((U o, B o), X o) := by
    let eq : (Γ' × Δ) × DifferentialHeightData ≃ (DifferentialHeightData × Γ') × Δ :=
      { toFun := fun p => ((p.2, p.1.1), p.1.2), invFun := fun q => ((q.1.2, q.2), q.1.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact siegel_uniformization_1.comp hT (uniform_fibers_of_equiv eq)
  have hT₃ : siegel_uniformization_1 fun o => (U o, B o, X o) := siegel_uniformization_1.comp hT₂ (uniform_fibers_of_equiv (Equiv.prodAssoc _ _ _))
  have hT₄ : siegel_uniformization_1 fun o => ((U o, act' (B o) (X o)), X o) := by
    have hg : Function.Bijective fun p : (DifferentialHeightData × Γ') × Δ => ((p.1.1, act' p.1.2 p.2), p.2) := by
      constructor
      · rintro ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := he
        rw [(h_loc_16211 d).1 h1]
      · rintro ⟨⟨a, c⟩, d⟩
        obtain ⟨b, hb⟩ := (h_loc_16211 d).2 c
        exact ⟨((a, b), d), by simp only at hb ⊢; rw [hb]⟩
    exact siegel_uniformization_1.comp hT₂ (uniform_fibers_of_equiv (Equiv.ofBijective _ hg))
  obtain ⟨h_loc_2730, hX, h_arg_2392⟩ := uniform_pair_iff.1 hT₂
  obtain ⟨h_arg_10899, -, h_arg_86⟩ := uniform_pair_iff.1 hT₄
  obtain ⟨-, hU, hiV⟩ := uniform_pair_iff.1 hT
  obtain ⟨hB, -, -⟩ := uniform_pair_iff.1 hBX
  obtain ⟨-, hB₂, -⟩ := uniform_pair_iff.1 h_arg_10899
  have hV₂ : siegel_uniformization_1 fun o => (act' (B o) (X o), X o) := FiniteIndependence.uniformization_of_bijective_action h_loc_16211 hBX
  have hA : siegel_uniformization_1 fun o => j (U o, B o) := siegel_uniformization_1.comp h_loc_2730 hj
  have hA₂ : siegel_uniformization_1 fun o => j (U o, act' (B o) (X o)) := siegel_uniformization_1.comp h_arg_10899 hj
  have h_le_5470 : siegel_uniformization_1 fun o => (j (U o, B o), X o) :=
    uniform_pair_iff.2 ⟨hA, hX, h_arg_2392.mono (fun _ _ h => congrArg j h) (fun _ _ h => h)⟩
  have hA₁ : siegel_uniformization_1 fun o => act (j (U o, B o)) (X o) := (uniform_pair_iff.1 (FiniteIndependence.uniformization_of_bijective_action h.1 h_le_5470)).1
  have hδ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X)
      (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ≤ δ := h.2 _ X h_le_5470
  have hpr : thi_100 (fun o => act (j (U o, B o)) (X o) ≠ j (U o, act' (B o) (X o))) ≤ τ :=
    FiniteIndependence.uniform_probability_le_of_card hT₃
      (fun p : DifferentialHeightData × Γ' × Δ => act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)) h_loc_6163
      (by rw [Fintype.card_prod, Fintype.card_prod]; push_cast; convert hτ using 1; ring)
  have orbit_height : dist (ξ.Y fun o => act (j (U o, B o)) (X o)) (ξ.Y fun o => j (U o, act' (B o) (X o))) ≤
      e' + Λ * int_to_lex_product τ S := hM _ _ hA₁ hA₂ τ h_loc_6163 hτ₁ hpr
  have hn₁ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
      (coordinate_values.Y B ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) ≤ e := hn _ h_loc_2730
  have hn₂ : dist (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
      (coordinate_values.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) ≤ e := hn _ h_arg_10899
  have hF₁ : PrimeLocalAnalysis.bou_100 (fun o => (U o, B o)) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) ∧
      (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    have hf := bounded_parameter_set_shift ρ Prod.fst (exists_bounded_local_ideal_expansion : Inv_100 w (DifferentialHeightData × Γ')) _ h_loc_2730
    have hm := valuation_shift_projection_zero ρ Prod.fst (exists_bounded_local_ideal_expansion : Inv_100 w (DifferentialHeightData × Γ')) _ h_loc_2730
    simp only [exists_bounded_local_ideal_expansion, zero_box_add_1] at hf hm
    exact ⟨hf, hm⟩
  have hF₂ : PrimeLocalAnalysis.bou_100 (fun o => (U o, act' (B o) (X o))) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) := by
    have hf := bounded_parameter_set_shift ρ Prod.fst (exists_bounded_local_ideal_expansion : Inv_100 w (DifferentialHeightData × Γ')) _ h_arg_10899
    simp only [exists_bounded_local_ideal_expansion, zero_box_add_1] at hf
    exact hf
  have h_loc_24323 : PrimeLocalAnalysis.bou_100 U (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) := fun g hg => by
    rw [smul_comm, bounded_parameter_set_of_loc (W := w.A.toNormalizedMeasureAction) (uniform_pair_iff.1 h_loc_2730).1.1 g hg]
  have wed_100 := y.fix X hX
  have r₀ := FiniteIndependence.filtration_estimate_of_indep h_arg_2392 (FiniteIndependence.bounded_parameter_set_mono (fun _ _ h => congrArg Prod.snd h) (coordinate_values.fix B hB))
    hF₁.1 wed_100 (coordinate_values.mean B hB) hF₁.2
  have r₁ := FiniteIndependence.filtration_estimate_of_indep h_arg_2392 (FiniteIndependence.bounded_parameter_set_mono (fun _ _ h => congrArg j h) (ξ.fix _ hA))
    hF₁.1 wed_100 (ξ.mean _ hA) hF₁.2
  have r₂ := FiniteIndependence.filtration_estimate_of_indep h_arg_86 (FiniteIndependence.bounded_parameter_set_mono (fun _ _ h => congrArg j h) (ξ.fix _ hA₂))
    hF₂ wed_100 (ξ.mean _ hA₂) hF₁.2
  have r₃ := FiniteIndependence.filtration_estimate_of_indep h_arg_86
    (FiniteIndependence.bounded_parameter_set_mono (fun _ _ h => congrArg Prod.snd h) (coordinate_values.fix _ hB₂)) hF₂ wed_100 (coordinate_values.mean _ hB₂) hF₁.2
  have h_loc_22915 := (Inv_100.box coordinate_values y).fix _ hBX
  have h_loc_684 := FiniteIndependence.bounded_parameter_set_mono (Z := fun o => (act' (B o) (X o), X o)) (Z' := fun o => (B o, X o))
    (fun _ _ h => by simp only [Prod.mk.injEq] at h ⊢; rw [h.1, h.2]; exact ⟨rfl, rfl⟩) ((Inv_100.box coordinate_values y).fix _ hV₂)
  have iso := finite_action_zero_comparison hBX.1 hU.1 hiV h_loc_22915 h_loc_684 h_loc_24323 ((Inv_100.box coordinate_values y).mean _ hBX)
    ((Inv_100.box coordinate_values y).mean _ hV₂) hF₁.2
  simp only [Inv_100.box, Inv_100.joint_siegel_element] at iso
  rw [← iso]
  have t₁ := dist_translate_scaled_sum (coordinate_values.Y B ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) (y.Y X)
    (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) (y.Y X)
  have t₂ := dist_translate_scaled_sum (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
    (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
  have t₃ := dist_translate_scaled_sum (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
    (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
  have h_loc_20161 := dist_translate_scaled_sum (ξ.Y (fun o => act (j (U o, B o)) (X o))) (y.Y X)
    (ξ.Y (fun o => j (U o, act' (B o) (X o)))) (y.Y X)
  have t₄ := dist_translate_scaled_sum (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) (y.Y X)
    (coordinate_values.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) (y.Y X)
  rw [dist_self, add_zero] at t₁ t₂ t₃ h_loc_20161 t₄
  rw [dist_comm] at hn₁
  calc _ ≤ dist ((coordinate_values.Y B ⊞₂ y.Y X) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
          ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) +
        dist ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
          ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) +
        dist ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
          ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) +
        dist ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U)
          ((coordinate_values.Y (fun o => act' (B o) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle4 _ _ _ _) le_rfl)
    _ ≤ e + δ + (e' + Λ * int_to_lex_product τ S) + e := by
        rw [← r₀, ← r₁] at t₁
        rw [← r₂, ← r₃] at t₄
        linarith
    _ = δ + 2 * e + e' + Λ * int_to_lex_product τ S := by ring

end FiniteIndexData

end ExtendedRiemannHypothesis_1
