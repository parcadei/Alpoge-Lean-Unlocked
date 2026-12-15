module
public import P.ExistsBoundedLocalIdealExpansion_M07929

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace com_125.Field
open Ari_102 MetricCone Had_100

theorem step_integral_eq_grid_sum {𝔏 : Type} [CompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y : Mri_100 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : scale_radius_condition_1 y δ R) :
    ∫ a, χ (y.step a) =
      δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ), χ (y.step ((i : ℝ) * δ)) := by
  obtain ⟨hY, h_loc_3316⟩ := Ari_102.scale_radius_condition_1.discrete_filtration_and_step_eq_top hδ my (le_refl ⌊R / δ⌋₊)
  have h_loc_24996 : (fun a => χ (y.step a)) =
      fun a => (fun i : ℤ => χ (y.step ((i : ℝ) * δ))) ⌈a / δ⌉ := by
    funext a
    exact congrArg χ (Ari_102.scale_radius_condition_1.local_derivative_bound_of_unit my a)
  rw [h_loc_24996]
  refine Ari_102.integral_ceil_step hδ (fun i : ℤ => χ (y.step ((i : ℝ) * δ)))
    (Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have h1 : y.step ((i : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← h_loc_3316]
      exact hY.anti hi
    simp only [h1, htop]
  · simp only [hY.bot i hi, hbot]

theorem integral_step_eq_lattice_sum {𝔏 : Type} [CompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y z : Mri_100 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : scale_radius_condition_1 y δ R) (prime_ideal_matrix_lift : scale_radius_condition_1 z δ R) :
    ∫ c, χ ((y ⊞₂ z).step c) =
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ),
        χ (Ari_102.arithmetic_coordinate_condition.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
          (fun j : ℤ => z.step ((j : ℝ) * δ)) i) := by
  obtain ⟨hY, h_loc_3316⟩ := Ari_102.scale_radius_condition_1.discrete_filtration_and_step_eq_top hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨int_109, h_loc_11800⟩ := Ari_102.scale_radius_condition_1.discrete_filtration_and_step_eq_top hδ prime_ideal_matrix_lift (le_refl ⌊R / δ⌋₊)
  have h_loc_24996 : (fun c => χ ((y ⊞₂ z).step c)) =
      fun c => (fun i : ℤ => χ (Ari_102.arithmetic_coordinate_condition.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i)) ⌈c / δ⌉ := by
    funext c
    exact congrArg χ (Ari_102.scale_radius_condition_1.step_convolution_formula hδ my prime_ideal_matrix_lift c)
  rw [h_loc_24996]
  refine Ari_102.integral_ceil_step hδ (fun i : ℤ => χ (Ari_102.arithmetic_coordinate_condition.conv ⌊R / δ⌋₊
    (fun j : ℤ => y.step ((j : ℝ) * δ)) (fun j : ℤ => z.step ((j : ℝ) * δ)) i))
    (Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have coordinate_height_bound_one : z.step (((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← h_loc_11800]
      exact int_109.anti (by omega)
    have h1 : Ari_102.arithmetic_coordinate_condition.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i = ⊤ := by
      refine le_antisymm le_top ?_
      have hle := Ari_102.arithmetic_coordinate_condition.inf_le_convolution hY int_109.anti i (-(⌊R / δ⌋₊ : ℤ))
      simp only [h_loc_3316, coordinate_height_bound_one, top_inf_eq] at hle
      exact hle
    simp only [h1, htop]
  · simp only [Ari_102.arithmetic_coordinate_condition.conv_eq_bot_of_two_mul_lt int_109 hi, hbot]

theorem approximate_supermodular_bound {𝔏 : Type} [CompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : Mri_100 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (h_le_8008 : δ ≤ R)
    (my : scale_radius_condition_1 y δ R) (prime_ideal_matrix_lift : scale_radius_condition_1 z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hx : (1 : ℝ) ≤ R / δ := (one_le_div hδ).mpr h_le_8008
  obtain ⟨q, hq, hqb⟩ := Ari_102.exists_dyadic_log_bound hx
  obtain ⟨hY, h_loc_3316⟩ := Ari_102.scale_radius_condition_1.discrete_filtration_and_step_eq_top hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨int_109, h_loc_11800⟩ := Ari_102.scale_radius_condition_1.discrete_filtration_and_step_eq_top hδ prime_ideal_matrix_lift (le_refl ⌊R / δ⌋₊)
  have h_loc_3471 := Ari_102.arithmetic_coordinate_condition.sublattice_induction_estimate hY int_109 hq (h_loc_3316.trans h_loc_11800.symm) (fun a => a ∈ P)
    (fun j => ⟨hy _, hz _⟩) (fun a b ha hb => hsup a ha b hb) (fun a b ha hb => hinf a ha b hb) χ hbot e
    (fun a b ha hb => hχ a ha b hb)
  rw [Finset.sum_add_distrib] at h_loc_3471
  beta_reduce at h_loc_3471
  rw [step_integral_eq_grid_sum χ hbot htop hδ my, step_integral_eq_grid_sum χ hbot htop hδ prime_ideal_matrix_lift,
    integral_step_eq_lattice_sum χ hbot htop hδ my prime_ideal_matrix_lift]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have h_loc_3226 : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left h_loc_3471 hδ.le
  have h5 := mul_le_mul_of_nonneg_left h_loc_3226 he
  nlinarith [h4, h5]

end com_125.Field
