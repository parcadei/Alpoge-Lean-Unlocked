module

public import P.SquareCornerBounds_M08298
public import P.IndepCoordRestrict_M21759

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

namespace FiniteSetMeasure_10

open Classical in
theorem event_mass_le_of_card {Ω : Type} [Fintype Ω] {E : characteristic_locus → Ω} (hE : siegel_uniformization_1 E) (P : Ω → Prop) {τ : ℝ} (h_loc_6163 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Ω) : thi_100 (fun o => P (E o)) ≤ τ := by
  classical
  rw [FiniteMeasureModels.uniform_event_pullback_eq hE P, complex_function_condition_2.thi_100]
  by_cases hc : (Fintype.card Ω : ℝ) = 0
  · rw [hc, div_zero]
    exact h_loc_6163
  · rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc))]
    convert h using 3

theorem uniform_of_surjective_additive {Ω T : Type} [Fintype Ω] [Fintype T] {E : characteristic_locus → Ω} (hE : siegel_uniformization_1 E) {f : Ω → T}
    (hf : Function.Bijective f) : siegel_uniformization_1 fun o => f (E o) :=
  siegel_uniformization_1.comp hE (uniform_fibers_of_equiv (Equiv.ofBijective f hf))

theorem exists_uniform_witt_bound_1 {Ω : Type} {Z : characteristic_locus → Ω} {x y : w.A.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) : bou_100 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box_add, hx g hg, hy g hg]

theorem independent_sum_assoc {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {Z : characteristic_locus → Ω} {Z' : characteristic_locus → Ω'} (h_loc_13196 : Indep Z Z') {x y y' : w.A.M.F}
    (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : bou_100 Z x) (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  have hN := mem_polar_cone_of_eq_zero w.A.prod hx0
  have h0 : mem_polar_cone_1 (0 : w.A.M.F) := mem_polar_cone_of_eq_zero w.A.prod Mri_100.projection_eq_zero_of_galois
  have hN' : mem_polar_cone_1 (x ⊞₂ 0) := by rw [box_zero_eq_top]; exact hN
  have h := (polar_cone_of_indep h_loc_13196 hN h0 hN' hx (bounded_parameter_set_zero_2 Z) hy hy').2.2
  rw [zero_box_add_1, box_zero_eq_top] at h
  exact h.symm

theorem bijective_of_injective_of_card_eq {Ω T : Type} [Fintype Ω] [Fintype T] {f : Ω → T} (hf : Function.Injective f)
    (hc : Fintype.card Ω = Fintype.card T) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩

theorem siegel_uniformization_fst_of_prod_1 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : characteristic_locus → Γ} {X : characteristic_locus → Δ}
    (h : siegel_uniformization_1 fun o => (A o, X o)) : siegel_uniformization_1 A :=
  (uniform_pair_iff.1 h).1

theorem uniformization_of_bijective_action {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : characteristic_locus → Γ} {X : characteristic_locus → Δ}
    (h : siegel_uniformization_1 fun o => (A o, X o)) : siegel_uniformization_1 fun o => act (A o) (X o) := by
  have hu := uniform_of_surjective_additive (f := fun p : Γ × Δ => (act p.1 p.2, p.2)) h (bijective_of_injective_of_card_eq (by
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩) rfl)
  exact siegel_uniformization_fst_of_prod_1 hu

end FiniteSetMeasure_10

variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]

open Classical in
theorem filtered_pair_density_bound {act act' : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ S Λ e τ : ℝ} (h : Le act ξ y δ)
    (h_loc_16211 : ∀ d, Function.Bijective fun a => act' a d) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hM : dist_le_of_observable_family_close ξ S Λ e) : Le act' ξ y (δ + e + Λ * int_to_lex_product τ S) := by
  refine ⟨h_loc_16211, fun A X h_le_5470 => ?_⟩
  have hU := FiniteSetMeasure_10.uniformization_of_bijective_action h.1 h_le_5470
  have hU' := FiniteSetMeasure_10.uniformization_of_bijective_action h_loc_16211 h_le_5470
  have hpr : thi_100 (fun o => act (A o) (X o) ≠ act' (A o) (X o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact hτ
    have hp : thi_100 (fun o => act' (A o) (X o) ≠ act (A o) (X o)) ≤ τ :=
      FiniteSetMeasure_10.event_mass_le_of_card h_le_5470 (fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2) h_loc_6163 (by convert hc)
    exact le_trans (le_of_eq (FiniteMeasureModels.frame_matrix_congr fun o => ne_comm)) hp
  have hm := hM _ _ hU hU' τ h_loc_6163 hτ₁ hpr
  have h1 := h.2 A X h_le_5470
  have h2 := dist_translate_scaled_sum (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act' (A o) (X o)) (y.Y X)
  rw [dist_self, add_zero] at h2
  calc _ ≤ dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (ξ.Y (fun o => act' (A o) (X o)) ⊞₂ y.Y X) :=
        dist_triangle _ _ _
    _ ≤ δ + e + Λ * int_to_lex_product τ S := by linarith

open Classical in
theorem shift_box_relation_comp [Nonempty Δ] {act : Γ → Δ → Γ} {shift_box_pair : Δ → Θ → Δ} {h_arg_9646 : Γ → Θ → Γ} {ξ : Inv_100 w Γ}
    {η : Inv_100 w Δ} {y : Inv_100 w Θ} {α β S Λ e τ : ℝ} (h₁ : Le act ξ η α) (h₂ : Le shift_box_pair η y β)
    (h_loc_7464 : ∀ c, Function.Bijective fun a => h_arg_9646 a c) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (h_arg_9646 p.1 p.2.2) p.2.1 ≠ act p.1 (shift_box_pair p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ * Fintype.card Θ))
    (hM : dist_le_of_observable_family_close ξ S Λ e) : Le h_arg_9646 ξ y (2 * α + 2 * β + e + Λ * int_to_lex_product τ S) := by
  refine ⟨h_loc_7464, fun A X h_le_5470 => ?_⟩
  obtain ⟨D, hD, h_loc_20039⟩ := exists_independent_subset_rank_bound Δ h_le_5470.1
  have hB0 : siegel_uniformization_1 fun o => (D o, (A o, X o)) := uniform_pair_iff.2 ⟨hD, h_le_5470, h_loc_20039⟩
  have hcard : Fintype.card (Δ × Γ × Θ) = Fintype.card (Γ × Δ × Θ) := by
    simp only [Fintype.card_prod]; ring
  have h_loc_11165 : Fintype.card (Δ × Γ × Θ) = Fintype.card ((Γ × Δ) × Θ) := by
    simp only [Fintype.card_prod]; ring
  have i₁ := fun d => (h₁.1 d).1
  have i₂ := fun c => (h₂.1 c).1
  have i₃ := fun c => (h_loc_7464 c).1
  have u₀ : siegel_uniformization_1 fun o => (A o, (D o, X o)) :=
    FiniteSetMeasure_10.uniform_of_surjective_additive (f := fun p : Δ × Γ × Θ => (p.2.1, (p.1, p.2.2))) hB0
      (FiniteSetMeasure_10.bijective_of_injective_of_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        exact ⟨hh.2.1, hh.1, hh.2.2⟩) hcard)
  have u₁ : siegel_uniformization_1 fun o => ((A o, shift_box_pair (D o) (X o)), X o) :=
    FiniteSetMeasure_10.uniform_of_surjective_additive (f := fun p : Δ × Γ × Θ => ((p.2.1, shift_box_pair p.1 p.2.2), p.2.2)) hB0
      (FiniteSetMeasure_10.bijective_of_injective_of_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨ha, hd⟩, hc⟩ := hh
        subst hc
        exact ⟨i₂ c hd, ha, rfl⟩) h_loc_11165)
  have finite_index_system_data : siegel_uniformization_1 fun o => (act (A o) (shift_box_pair (D o) (X o)), (shift_box_pair (D o) (X o), X o)) :=
    FiniteSetMeasure_10.uniform_of_surjective_additive (f := fun p : Δ × Γ × Θ => (act p.2.1 (shift_box_pair p.1 p.2.2), (shift_box_pair p.1 p.2.2, p.2.2))) hB0
      (FiniteSetMeasure_10.bijective_of_injective_of_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc
        rw [hd] at hb
        exact ⟨i₂ c hd, i₁ _ hb, rfl⟩) hcard)
  have u₃ : siegel_uniformization_1 fun o => (act (h_arg_9646 (A o) (X o)) (D o), (D o, X o)) :=
    FiniteSetMeasure_10.uniform_of_surjective_additive (f := fun p : Δ × Γ × Θ => (act (h_arg_9646 p.2.1 p.2.2) p.1, (p.1, p.2.2))) hB0
      (FiniteSetMeasure_10.bijective_of_injective_of_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c (i₁ d hb), rfl⟩) hcard)
  have u₄ : siegel_uniformization_1 fun o => (h_arg_9646 (A o) (X o), (D o, X o)) :=
    FiniteSetMeasure_10.uniform_of_surjective_additive (f := fun p : Δ × Γ × Θ => (h_arg_9646 p.2.1 p.2.2, (p.1, p.2.2))) hB0
      (FiniteSetMeasure_10.bijective_of_injective_of_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hcard)
  have u₅ : siegel_uniformization_1 fun o => ((h_arg_9646 (A o) (X o), D o), X o) :=
    FiniteSetMeasure_10.uniform_of_surjective_additive (f := fun p : Δ × Γ × Θ => ((h_arg_9646 p.2.1 p.2.2, p.1), p.2.2)) hB0
      (FiniteSetMeasure_10.bijective_of_injective_of_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨hb, hd⟩, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) h_loc_11165)
  obtain ⟨hA, hX, -⟩ := uniform_pair_iff.1 h_le_5470
  obtain ⟨-, hDX, iA⟩ := uniform_pair_iff.1 u₀
  have h_loc_24158 := (uniform_pair_iff.1 u₁).1
  obtain ⟨h_ne_zero_1238, h_loc_7340, mem_period_index_set⟩ := uniform_pair_iff.1 finite_index_system_data
  have h_loc_23085 := (uniform_pair_iff.1 h_loc_7340).1
  obtain ⟨h_loc_20016, -, iC⟩ := uniform_pair_iff.1 u₃
  obtain ⟨h_loc_3071, -, h_arg_12756⟩ := uniform_pair_iff.1 u₄
  have h_loc_16064 := (uniform_pair_iff.1 u₅).1
  have transformed_component := ξ.fix A hA
  have spec_sup_to_inverse := ξ.fix _ h_ne_zero_1238
  have definable_polynomial_system := ξ.fix _ h_loc_20016
  have h_loc_22904 := ξ.fix _ h_loc_3071
  have h_loc_23772 : bou_100 (fun o => (D o, X o)) (η.Y D) := (η.fix D hD).mono fun ω ω' h => congrArg Prod.fst h
  have h_loc_20458 : bou_100 (fun o => (D o, X o)) (y.Y X) := (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have h_loc_24286 : bou_100 (fun o => (D o, X o)) (η.Y fun o => shift_box_pair (D o) (X o)) :=
    (η.fix _ h_loc_23085).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have h_loc_5861 : bou_100 (fun o => (shift_box_pair (D o) (X o), X o)) (η.Y fun o => shift_box_pair (D o) (X o)) :=
    (η.fix _ h_loc_23085).mono fun ω ω' h => congrArg Prod.fst h
  have h_loc_11715 : bou_100 (fun o => (shift_box_pair (D o) (X o), X o)) (y.Y X) :=
    (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have e0 : (ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D = ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X) := by
    rw [← FiniteSetMeasure_10.independent_sum_assoc iA (ξ.mean A hA) transformed_component h_loc_20458 h_loc_23772, binary_sum_comm (y.Y X)]
  have e1 : ξ.Y A ⊞₂ ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X :=
    FiniteSetMeasure_10.independent_sum_assoc iA (ξ.mean A hA) transformed_component h_loc_24286 h_loc_20458
  have e2 := FiniteSetMeasure_10.independent_sum_assoc mem_period_index_set (ξ.mean _ h_ne_zero_1238) spec_sup_to_inverse h_loc_5861 h_loc_11715
  have finite_prime_condition_of_max_valuation_diff := FiniteSetMeasure_10.independent_sum_assoc iC (ξ.mean _ h_loc_20016) definable_polynomial_system h_loc_23772 h_loc_20458
  have integral_polynomial_hypothesis_of_aux_conditions : (ξ.Y (fun o => h_arg_9646 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X =
      (ξ.Y (fun o => h_arg_9646 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D := by
    rw [← FiniteSetMeasure_10.independent_sum_assoc h_arg_12756 (ξ.mean _ h_loc_3071) h_loc_22904 h_loc_23772 h_loc_20458, binary_sum_comm (η.Y D),
      FiniteSetMeasure_10.independent_sum_assoc h_arg_12756 (ξ.mean _ h_loc_3071) h_loc_22904 h_loc_20458 h_loc_23772]
  have h_loc_12375 := h₂.2 D X hDX
  have dα := h₁.2 A _ h_loc_24158
  have dα' := h₁.2 _ D h_loc_16064
  have hpr : thi_100 (fun o => act (A o) (shift_box_pair (D o) (X o)) ≠ act (h_arg_9646 (A o) (X o)) (D o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (h_arg_9646 p.1 p.2.2) p.2.1 ≠ act p.1 (shift_box_pair p.2.1 p.2.2)).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
      exact hτ.trans_eq (by ring)
    have hp : thi_100 (fun o => act (h_arg_9646 (A o) (X o)) (D o) ≠ act (A o) (shift_box_pair (D o) (X o))) ≤ τ :=
      FiniteSetMeasure_10.event_mass_le_of_card u₀ (fun p : Γ × Δ × Θ => act (h_arg_9646 p.1 p.2.2) p.2.1 ≠ act p.1 (shift_box_pair p.2.1 p.2.2))
        h_loc_6163 (by convert hc)
    exact le_trans (le_of_eq (FiniteMeasureModels.frame_matrix_congr fun o => ne_comm)) hp
  have matrix_directional_derivative := hM _ _ h_ne_zero_1238 h_loc_20016 τ h_loc_6163 hτ₁ hpr
  have m1 := dist_translate_scaled_sum (ξ.Y A) (η.Y D ⊞₂ y.Y X) (ξ.Y A) ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X)
  have dot_product_singleton_words := dist_translate_scaled_sum (ξ.Y A ⊞₂ η.Y fun o => shift_box_pair (D o) (X o)) (y.Y X)
    (ξ.Y (fun o => act (A o) (shift_box_pair (D o) (X o))) ⊞₂ η.Y fun o => shift_box_pair (D o) (X o)) (y.Y X)
  have ad_cube_apply_eq_ad_apply := dist_translate_scaled_sum (ξ.Y fun o => act (A o) (shift_box_pair (D o) (X o))) ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (h_arg_9646 (A o) (X o)) (D o)) ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X)
  have number_field_polynomial_data_2 := dist_translate_scaled_sum (ξ.Y fun o => act (h_arg_9646 (A o) (X o)) (D o)) ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (h_arg_9646 (A o) (X o)) (D o)) (η.Y D ⊞₂ y.Y X)
  have core_condition_22 := dist_translate_scaled_sum (ξ.Y (fun o => act (h_arg_9646 (A o) (X o)) (D o)) ⊞₂ η.Y D) (y.Y X)
    (ξ.Y (fun o => h_arg_9646 (A o) (X o)) ⊞₂ η.Y D) (y.Y X)
  rw [dist_self, zero_add] at m1 number_field_polynomial_data_2
  rw [dist_self, add_zero] at dot_product_singleton_words ad_cube_apply_eq_ad_apply core_condition_22
  rw [dist_comm] at dα'
  have h_loc_6761 : dist ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X) (η.Y D ⊞₂ y.Y X) ≤ β := by
    rw [dist_comm]; exact h_loc_12375
  have hcan : dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => h_arg_9646 (A o) (X o)) ⊞₂ y.Y X) =
      dist ((ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D) ((ξ.Y (fun o => h_arg_9646 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D) := by
    refine (finite_action_zero_comparison h_le_5470.1 hD.1 h_loc_20039.symm ?_ ?_ (η.fix D hD) ?_ ?_ (η.mean D hD)).symm
    · exact FiniteSetMeasure_10.exists_uniform_witt_bound_1 (transformed_component.mono fun ω ω' h => congrArg Prod.fst h)
        ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
    · refine FiniteSetMeasure_10.exists_uniform_witt_bound_1 (h_loc_22904.mono fun ω ω' h => ?_) ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · rw [Mri_100.filtration_sum_projection, ξ.mean A hA, y.mean X hX, add_zero]
    · rw [Mri_100.filtration_sum_projection, ξ.mean _ h_loc_3071, y.mean X hX, add_zero]
  rw [hcan, e0, ← integral_polynomial_hypothesis_of_aux_conditions]
  calc _ ≤ dist (ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X)) (ξ.Y A ⊞₂ ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X)) +
        dist (ξ.Y A ⊞₂ ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => h_arg_9646 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ β + (dist ((ξ.Y A ⊞₂ η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X)
          ((ξ.Y (fun o => act (A o) (shift_box_pair (D o) (X o))) ⊞₂ η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (shift_box_pair (D o) (X o))) ⊞₂ ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => h_arg_9646 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X)) := by
        refine add_le_add (by linarith) ?_
        rw [e1, ← e2]
        exact dist_triangle _ _ _
    _ ≤ β + (α + (e + Λ * int_to_lex_product τ S + (β + α))) := by
        refine add_le_add le_rfl (add_le_add (by linarith) ?_)
        refine (dist_triangle _
          (ξ.Y (fun o => act (h_arg_9646 (A o) (X o)) (D o)) ⊞₂ ((η.Y fun o => shift_box_pair (D o) (X o)) ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        refine (dist_triangle _ (ξ.Y (fun o => act (h_arg_9646 (A o) (X o)) (D o)) ⊞₂ (η.Y D ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        rw [finite_prime_condition_of_max_valuation_diff]
        linarith
    _ = 2 * α + 2 * β + e + Λ * int_to_lex_product τ S := by ring

end FiniteIndexData

end ExtendedRiemannHypothesis_1
