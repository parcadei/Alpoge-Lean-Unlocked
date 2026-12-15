import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

open Metric Filter Topology Set

theorem core_comparison_4 : core_reduction_2 := by
  intro hk hdiag n Y _ _ C F hC hF
  have := hC.t2
  have := hC.second
  have hG := hk.germ n Y C hC
  have hr : ∀ x ∈ C.prime_quotient_substitution_relations, ∃ r > 0, ∃ b : ℝ, (∀ᶠ k in atTop,
      DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) r) ∧
      ∀ z ∈ ball (C.p x) r, ‖F k (C.sec x z)‖ ≤ b) ∧
      ∀ ξ ∈ ball (C.p x) r, C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x := by
    intro x hx
    obtain ⟨s, hs, b, hb⟩ := hF x hx
    obtain ⟨t, ht, polynomial_criterion_of_level_bounds⟩ := Metric.eventually_nhds_iff_ball.1 (hG.eventually_section_compatible x hx)
    refine ⟨min s t, lt_min hs ht, b, ?_, ?_⟩
    · filter_upwards [hb] with k h_le_515
      exact ⟨h_le_515.1.mono (ball_subset_ball (min_le_left _ _)),
        fun z hz => h_le_515.2 z (ball_subset_ball (min_le_left _ _) hz)⟩
    · intro ξ hξ
      exact (polynomial_criterion_of_level_bounds ξ (ball_subset_ball (min_le_right _ _) hξ)).2.2
  choose! r hr0 b hb h_loc_2874 using hr
  let W : C.prime_quotient_substitution_relations → Set Y := fun x =>
    interior {y | C.sec (x : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (x : Y)) (r x)}
  have h_loc_22970 : ∀ x, IsOpen (W x) := fun x => isOpen_interior
  have h_loc_281 : ∀ x : C.prime_quotient_substitution_relations, (x : Y) ∈ W x := by
    rintro ⟨x, hx⟩
    show x ∈ interior {y | C.sec x (C.p y) = y ∧ C.p y ∈ ball (C.p x) (r x)}
    rw [mem_interior_iff_mem_nhds]
    have h2 : ∀ᶠ y in 𝓝 x, C.p y ∈ ball (C.p x) (r x) :=
      hC.cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr0 x hx)))
    exact (hC.sec x hx).2.and h2
  obtain ⟨T, hme_102, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W h_loc_22970
  have hcov : ∀ y ∈ C.prime_quotient_substitution_relations, ∃ x ∈ T,
      C.sec (x : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (x : Y)) (r x) := by
    intro y hy
    have hyU : y ∈ ⋃ x ∈ T, W x := by
      rw [hTU]; exact mem_iUnion.2 ⟨⟨y, hy⟩, h_loc_281 ⟨y, hy⟩⟩
    obtain ⟨x, h_loc_6446, hyx⟩ := mem_iUnion₂.1 hyU
    have hy' : y ∈ {y' | C.sec (x : Y) (C.p y') = y' ∧ C.p y' ∈ ball (C.p (x : Y)) (r x)} :=
      interior_subset hyx
    exact ⟨x, h_loc_6446, hy'⟩
  rcases C.prime_quotient_substitution_relations.eq_empty_or_nonempty with hE | ⟨frame_residual, hy0⟩
  · refine ⟨0, id, strictMono_id, fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hE] at hx
  obtain ⟨x0, h_arg_3943, -⟩ := hcov frame_residual hy0
  obtain ⟨e, he⟩ := hme_102.exists_eq_range ⟨x0, h_arg_3943⟩
  let P : ℕ → (ℕ → ℕ) → Prop := fun i ν => ∃ g : Hyperbolic_1.Space_1 n → ℂ,
    DifferentiableOn ℂ g (ball (C.p (e i : Y)) (r (e i))) ∧ ∀ ξ ∈ ball (C.p (e i : Y)) (r (e i)),
      Tendsto (fun k => F (ν k) (C.sec (e i : Y) ξ)) atTop (𝓝 (g ξ))
  have exists_square_parameter_configuration : ∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ) := by
    intro i ν hν
    have hci : (e i : Y) ∈ C.prime_quotient_substitution_relations := (e i).2
    obtain ⟨g, σ, hσ, hgd, hgt⟩ := ((hk.integral_of_derivation_valuation_bounds n _ isOpen_ball).2
      (fun k => F (ν k) ∘ C.sec (e i : Y)) (by
        intro y hy
        refine ⟨r (e i) - dist y (C.p (e i : Y)), sub_pos.2 hy, b (e i), ?_⟩
        have hsub : ball y (r (e i) - dist y (C.p (e i : Y))) ⊆ ball (C.p (e i : Y)) (r (e i)) :=
          ball_subset_ball' (by linarith)
        filter_upwards [hν.tendsto_atTop.eventually (hb (e i) hci)] with k h_le_515
        exact ⟨h_le_515.1.mono hsub, fun z hz => h_le_515.2 z (hsub hz)⟩))
    exact ⟨σ, hσ, g, hgd, fun ξ hξ => hgt.tendsto_at hξ⟩
  have h_mem_1736 : ∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ →
      P i ν' := by
    rintro i ν ν' ρ ⟨g, hgd, hgt⟩ hρ h_loc_21778
    refine ⟨g, hgd, fun ξ hξ => ((hgt ξ hξ).comp hρ).congr' ?_⟩
    filter_upwards [h_loc_21778] with k h_le_515
    show F (ν (ρ k)) _ = F (ν' k) _
    rw [h_le_515]; rfl
  obtain ⟨ν, hν, hP⟩ := hdiag P exists_square_parameter_configuration h_mem_1736
  have hP' : ∀ i, ∃ g : Hyperbolic_1.Space_1 n → ℂ,
      DifferentiableOn ℂ g (ball (C.p (e i : Y)) (r (e i))) ∧ ∀ ξ ∈ ball (C.p (e i : Y)) (r (e i)),
        Tendsto (fun k => F (ν k) (C.sec (e i : Y) ξ)) atTop (𝓝 (g ξ)) := hP
  choose g hgd hgt using hP'
  have hcov' : ∀ y ∈ C.prime_quotient_substitution_relations, ∃ i,
      C.sec (e i : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (e i : Y)) (r (e i)) := by
    intro y hy
    obtain ⟨x, h_loc_6446, h1, h2⟩ := hcov y hy
    rw [he] at h_loc_6446
    obtain ⟨i, rfl⟩ := h_loc_6446
    exact ⟨i, h1, h2⟩
  refine ⟨fun y => limUnder atTop (fun k => F (ν k) y), ν, hν, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, h1, h2⟩ := hcov' x hx
    have hs := h_loc_2874 (e i : Y) (e i).2 (C.p x) h2
    rw [h1] at hs
    have hd : DifferentiableAt ℂ (g i) (C.p x) :=
      (hgd i).differentiableAt (isOpen_ball.mem_nhds h2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hs, isOpen_ball.mem_nhds h2] with ξ hξ h_mem_1352
    show limUnder atTop (fun k => F (ν k) (C.sec x ξ)) = g i ξ
    rw [hξ]
    exact (hgt i ξ h_mem_1352).limUnder_eq
  · intro y hy
    obtain ⟨i, h1, h2⟩ := hcov' y hy
    have h_loc_18247 := hgt i (C.p y) h2
    rw [h1] at h_loc_18247
    exact tendsto_nhds_limUnder ⟨_, h_loc_18247⟩

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
