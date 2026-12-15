import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix

variable {g : ℕ}

private lemma exists_int_of_den_dvd (q : ℚ) (D : ℕ) (hD0 : 0 < D) (hD : q.den ∣ D) :
    ∃ z : ℤ, (q : ℂ) = z / D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hD0
    exact_mod_cast this
  refine ⟨q.num * m, ?_⟩
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ hm]

private lemma exists_integral_period_shift (L : ℕ) (hL : 0 < L) (γ : GermExpressionBound g) (hγ : congruent_at_prime (4 * L ^ 2) γ.1 1)
    (y : coordinate_linear_map_2 g → ℤ) : ∃ k : coordinate_linear_map_2 g → ℤ,
      integral_matrix_over_ring ℂ γ *ᵥ (fun i => (y i : ℂ) / L) = fun i => (y i : ℂ) / L + 2 * L * k i := by
  choose E hE using hγ
  refine ⟨fun i => 2 * ∑ j, E i j * y j, ?_⟩
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have h_loc_11582 : ∀ j, ((γ.1 i j : ℤ) : ℂ) = (1 : upper_half_plane_relation g ℂ) i j + 4 * (L : ℂ) ^ 2 * E i j := by
    intro j
    have h := hE i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  simp only [integral_matrix_over_ring, Matrix.mulVec, dotProduct, Matrix.map_apply, h_loc_11582, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma complex_transform_invariant (analytic_independence_condition_9 : analytic_independence_hypothesis) (τ : WittCoordinateLift g) (L : ℕ) (hL : 0 < L) (γ : GermExpressionBound g)
    (hγ : congruent_at_prime (4 * L ^ 2) γ.1 1) (y : coordinate_linear_map_2 g → ℂ) (hy : ∀ i, ∃ z : ℤ, y i = z / L) :
    period_point_functional τ (integral_matrix_over_ring ℂ γ *ᵥ y) = period_point_functional τ y ∧ lifted_complex_coordinate τ (integral_matrix_over_ring ℂ γ *ᵥ y) = lifted_complex_coordinate τ y := by
  choose z hz using hy
  have hy' : y = fun i => (z i : ℂ) / L := funext hz
  obtain ⟨k, hk⟩ := exists_integral_period_shift L hL γ hγ z
  rw [hy', hk]
  exact analytic_independence_condition_9 g L τ z k hL

private def transform_germ_bound (γ : GermExpressionBound g) : GermExpressionBound g :=
  ⟨-γ.1, by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact SymplecticGroup.mem_iff.mp γ.2⟩

private lemma inv_neg_eq_neg_inv (Y : WittCoordinateLift g) : (-Y)⁻¹ = -Y⁻¹ := by
  by_cases h : IsUnit Y.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Y h]
  · have h' : ¬IsUnit (-Y).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

private lemma denominator_neg (γ : GermExpressionBound g) (τ : WittCoordinateLift g) : den (transform_germ_bound γ).1 τ = -den γ.1 τ := by
  simp only [den, transform_germ_bound]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Finset.sum_neg_distrib]
  ring

private lemma analytic_action_eq_of_matrix_transform (γ : GermExpressionBound g) (v : invariant_forms_submodule g) : act_on_analytic_coordinates (transform_germ_bound γ) v = act_on_analytic_coordinates γ v := by
  have hnum : ((transform_germ_bound γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v +
      ((transform_germ_bound γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      -((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) := by
    simp only [transform_germ_bound]
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Finset.sum_neg_distrib]
    ring
  simp only [act_on_analytic_coordinates, arithmeticAction_1]
  rw [hnum, denominator_neg, inv_neg_eq_neg_inv, neg_mul_neg]

theorem finite_matrix_independence : analytic_dependence_criterion := by
  intro analytic_independence_2 analytic_independence_3 analytic_independence_condition_9 matrix_independence_2 analytic_frame_independence g y₀ v1 hv1 h_loc_3150
  obtain ⟨distinguished_filtration, uniform_points_of_torsion_orbit_sum⟩ := analytic_frame_independence g v1 hv1 ⟨y₀, h_loc_3150⟩
  set L₀ : ℕ := (∏ i, (y₀ i).den) * ∏ a, ∏ i, (distinguished_filtration a i).den with h_lt_952
  have h_lt_959 : 0 < L₀ := Nat.mul_pos (Finset.prod_pos fun i _ => (y₀ i).den_pos)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (distinguished_filtration a i).den_pos)
  have hy₀ : ∀ i, ∃ z : ℤ, ((y₀ i : ℚ) : ℂ) = z / L₀ := fun i =>
    exists_int_of_den_dvd _ _ h_lt_959
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (y₀ i).den) (Finset.mem_univ i)) _)
  have h_exists_207 : ∀ a i, ∃ z : ℤ, ((distinguished_filtration a i : ℚ) : ℂ) = z / L₀ := fun a i =>
    exists_int_of_den_dvd _ _ h_lt_959 (dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i => (distinguished_filtration a i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ i, (distinguished_filtration a i).den) (Finset.mem_univ a))) _)
  let W : invariant_forms_submodule g → WittCoordinateLift g := fun v => of fun j a => lifted_complex_coordinate (sym v) (fun i => (distinguished_filtration a i : ℂ)) j
  have core : ∀ γ : GermExpressionBound g, congruent_at_prime (4 * L₀ ^ 2) γ.1 1 → ∀ v ∈ weight_submonoid g,
      exists_rational_intertwiner_of_weight_vanishing (sym v) y₀ • W (act_on_analytic_coordinates γ v) = exists_rational_intertwiner_of_weight_vanishing (sym (act_on_analytic_coordinates γ v)) y₀ • (den γ.1 (sym v) * W v) := by
    intro γ hγ v wed_100
    have h4 : congruent_at_prime 4 γ.1 1 := fun i j =>
      (Int.natCast_dvd_natCast.mpr (Dvd.intro (L₀ ^ 2) rfl)).trans (hγ i j)
    obtain ⟨κ, -, hκ⟩ := matrix_independence_2 g γ h4 v wed_100
    have hθ : exists_rational_intertwiner_of_weight_vanishing (sym v) y₀ = κ * exists_rational_intertwiner_of_weight_vanishing (sym (act_on_analytic_coordinates γ v)) y₀ := by
      rw [(analytic_independence_2 g).1, (analytic_independence_2 g).1, (hκ _).1, (complex_transform_invariant analytic_independence_condition_9 _ L₀ h_lt_959 γ hγ _ hy₀).1]
    have hW : den γ.1 (sym v) * W v = κ • W (act_on_analytic_coordinates γ v) := by
      ext j a
      have h := congrFun (hκ fun i => (distinguished_filtration a i : ℂ)).2 j
      rw [(complex_transform_invariant analytic_independence_condition_9 _ L₀ h_lt_959 γ hγ _ (h_exists_207 a)).2] at h
      simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [hW, hθ, smul_smul, mul_comm]
  refine ⟨2 * L₀ ^ 2, W, by positivity, fun i j => (analytic_independence_3 g (distinguished_filtration j)).2 i, uniform_points_of_torsion_orbit_sum, ?_⟩
  intro γ hγ
  have h2 : 2 * (2 * L₀ ^ 2) = 4 * L₀ ^ 2 := by ring
  rw [h2] at hγ
  rcases hγ with hγ | hγ
  · exact ⟨1, one_pow 2, fun v wed_100 => by rw [one_mul]; exact core γ hγ v wed_100⟩
  · refine ⟨-1, by norm_num, fun v wed_100 => ?_⟩
    have hneg : congruent_at_prime (4 * L₀ ^ 2) (transform_germ_bound γ).1 1 := fun i j => by
      have h := dvd_neg.mpr (hγ i j)
      convert h using 1
      simp only [transform_germ_bound, Matrix.sub_apply, Matrix.neg_apply]
      ring
    have h := core (transform_germ_bound γ) hneg v wed_100
    rw [analytic_action_eq_of_matrix_transform, denominator_neg] at h
    rw [h, Matrix.neg_mul, smul_neg, neg_one_mul, neg_smul]

end SiegelGeometry.holds_for_admissible_forms
