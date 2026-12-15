module

public import P.PairedCoordinateMap_M60257

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g : ℕ}

private theorem paired_locus_subset_zero_locus (g M : ℕ) :
    paired_coordinate_locus g M ⊆ zeroLocus ℂ (rank_relation_ideal g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem paired_coordinate_map_zero (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ) :
    paired_coordinate_map M τ (0, z₀, 1, 1) = theta_coordinate_pair_1 M τ z₀ := by
  have h0 : upper_triangular_deformation τ 0 = τ := by simp [upper_triangular_deformation]
  simp only [paired_coordinate_map, paired_theta_evaluation, h0, one_smul]
  rfl

private theorem eval_rank_polynomial_mul_variable {M : ℕ} (T : Finset (Der_100 g M)) (c : Der_100 g M)
    (x : Der_100 g M ⊕ Der_100 g M → ℂ) :
    eval x (rename Sum.inl (rank_condition_polynomial_1 T) * X (Sum.inr c)) =
      eval (fun c' => x (Sum.inl c')) (rank_condition_polynomial_1 T) * x (Sum.inr c) := by
  rw [eval_mul, eval_rename, eval_X]
  rfl

theorem theta_polynomial_criterion_2 : polynomial_height_hypothesis_2 := by
  intro h_arg_6247 h_loc_9444 h_loc_392 h_loc_3699 h_loc_15878 g
  obtain ⟨M₁, hM₁, hI⟩ := h_loc_392 g
  obtain ⟨M₂, hM₂, hC⟩ := h_loc_3699 g
  refine ⟨4 * M₁ * M₂, by positivity, fun M hM hdvd τ z₀ hτ hz₀ => ?_⟩
  have h4 : 4 ∣ M := ((dvd_mul_right 4 M₁).mul_right M₂).trans hdvd
  have h1 : M₁ ∣ M := ((dvd_mul_left M₁ 4).mul_right M₂).trans hdvd
  have h2 : M₂ ∣ M := (dvd_mul_left M₂ (4 * M₁)).trans hdvd
  obtain ⟨T, hT, hχ⟩ := h_arg_6247 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  have hp : theta_coordinate_pair_1 M τ z₀ ∈ zeroLocus ℂ (rank_relation_ideal g M) := by
    refine paired_locus_subset_zero_locus g M ⟨τ, hτ, z₀, 1, 1, ?_⟩
    simp only [one_smul]
    rfl
  have h_loc_4681 : eval (theta_coordinate_pair_1 M τ z₀) (rename Sum.inl (rank_condition_polynomial_1 T) * X (Sum.inr c)) ≠ 0 := by
    rw [eval_rank_polynomial_mul_variable]
    exact mul_ne_zero hχ hc
  obtain ⟨ε, hε, hS, hsmooth, hinj⟩ := hI M hM h1 τ z₀ hτ
  have hV : IsOpen (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hw₀ : ((0, z₀, 1, 1) : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) ∈
      Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)) :=
    ⟨Metric.mem_ball_self hε, trivial⟩
  have hmaps : ∀ w ∈ Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)),
      paired_coordinate_map M τ w ∈ zeroLocus ℂ (rank_relation_ideal g M) := fun w hw =>
    paired_locus_subset_zero_locus g M
      ⟨upper_triangular_deformation τ w.1, hS w.1 (mem_ball_zero_iff.1 hw.1), w.2.1, w.2.2.1, w.2.2.2, rfl⟩
  obtain ⟨d, 𝒢, h𝒢, hD⟩ := h_loc_15878 _ (rank_relation_ideal g M) (h_loc_9444 g M hM)
    (rename Sum.inl (rank_condition_polynomial_1 T) * X (Sum.inr c)) (theta_coordinate_pair_1 M τ z₀) hp h_loc_4681 _
    (paired_coordinate_map M τ) _ _ hV hw₀ hsmooth hinj (paired_coordinate_map_zero M τ z₀) hmaps
    (hC M hM h2 τ z₀ hτ ⟨c, hc⟩)
  refine ⟨d, 𝒢, rename Sum.inl (rank_condition_polynomial_1 T) * X (Sum.inr c), h𝒢, fun x hx hxh => ?_, hD⟩
  rw [eval_rank_polynomial_mul_variable] at hxh
  exact ⟨hx, ⟨T, hT, left_ne_zero_of_mul hxh⟩, ⟨c, right_ne_zero_of_mul hxh⟩⟩

end w_arith.AbelianHeights_1
