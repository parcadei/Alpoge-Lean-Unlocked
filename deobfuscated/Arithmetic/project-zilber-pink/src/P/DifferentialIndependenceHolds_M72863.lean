import Mathlib
import P.RootPairingTrichotomy_M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.holds_for_admissible_forms

private lemma map_mul_rat_matrix {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (M : upper_half_plane_relation g ℝ) (N : upper_half_plane_relation g ℚ) :
    (M * N.map (Rat.cast : ℚ → ℝ)).map l = M.map l * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma map_rat_matrix_mul {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (N : upper_half_plane_relation g ℚ) (M : upper_half_plane_relation g ℝ) :
    (N.map (Rat.cast : ℚ → ℝ) * M).map l = N * M.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma map_smul_rat_cast {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (N : upper_half_plane_relation g ℚ) :
    (r • N.map (Rat.cast : ℚ → ℝ)).map l = l r • N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma integral_matrix_cast_real {g : ℕ} (γ : GermExpressionBound g) :
    integral_matrix_over_ring ℝ γ = (integral_matrix_over_ring ℚ γ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [integral_matrix_over_ring]

private lemma period_relation_action_rat_cast_1 {g : ℕ} (γ : GermExpressionBound g) (b : upper_half_plane_relation g ℚ) :
    period_relation_action ℝ γ (b.map (Rat.cast : ℚ → ℝ)) = (period_relation_action ℚ γ b).map (Rat.cast : ℚ → ℝ) := by
  have h : ∀ X Y : upper_half_plane_relation g ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [period_relation_action, period_relation_action, integral_matrix_cast_real, integral_matrix_cast_real, h, h]

private lemma period_relation_action_sub_rat_cast {g : ℕ} (γ : GermExpressionBound g) (b : upper_half_plane_relation g ℚ) :
    period_relation_action ℝ γ (b.map (Rat.cast : ℚ → ℝ)) - b.map (Rat.cast : ℚ → ℝ) =
      (period_relation_action ℚ γ b - b).map (Rat.cast : ℚ → ℝ) := by
  rw [period_relation_action_rat_cast_1]
  ext i j
  simp

private lemma period_relation_action_one {g : ℕ} (R : Type) [CommRing R] (γ : GermExpressionBound g) : period_relation_action R γ 1 = 1 := by
  have h : ∀ X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Y).map (Int.cast : ℤ → R) = X.map (Int.cast : ℤ → R) * Y.map (Int.cast : ℤ → R) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom R)
  have hγ : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [period_relation_action, Matrix.mul_one, integral_matrix_over_ring, integral_matrix_over_ring, ← h, hγ]
  ext i j
  simp [Matrix.one_apply]

private lemma symplectic_form_real_eq_rat_cast (g : ℕ) :
    Matrix.J (Fin g) ℝ = (Matrix.J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem differential_independence_holds_1 : prime_power_differential_independence_condition := by
  intro g Γ a l
  refine ⟨fun ⟨s, c, hs, h⟩ => ⟨s, fun γ => l (c γ), hs, fun b => ?_⟩, fun ha => ?_⟩
  ·
    have hsum : (∑ γ ∈ s, c γ) • (1 : upper_half_plane_relation g ℝ) = 0 := by
      have h1 := h 1
      simp only [Matrix.mul_one, Matrix.one_mul, sub_self, period_relation_action_one] at h1
      rw [Finset.sum_smul, ← h1]
    have key : ∀ B : upper_half_plane_relation g ℝ, a * B - B * a = ∑ γ ∈ s, c γ • (period_relation_action ℝ γ B - B) := by
      intro B
      have hB : ∑ γ ∈ s, c γ • B = 0 := by
        rw [← Finset.sum_smul, ← Matrix.mul_one B, ← Matrix.mul_smul, hsum, Matrix.mul_zero]
      simp only [smul_sub, Finset.sum_sub_distrib, hB, sub_zero]
      exact h B
    have hb := congrArg (fun M : upper_half_plane_relation g ℝ => M.map l) (key (b.map (Rat.cast : ℚ → ℝ)))
    simp only [period_relation_action_sub_rat_cast] at hb
    have is_unit_of_matrix_base_change : ∀ M N : upper_half_plane_relation g ℝ, (M - N).map l = M.map l - N.map l := fun M N => by
      ext i j; simp
    have h_loc_9348 : ∀ F : GermExpressionBound g → upper_half_plane_relation g ℝ, (∑ γ ∈ s, F γ).map l = ∑ γ ∈ s, (F γ).map l :=
      fun F => by ext i j; simp [Matrix.sum_apply]
    rw [is_unit_of_matrix_base_change, map_mul_rat_matrix, map_rat_matrix_mul, h_loc_9348] at hb
    simp only [map_smul_rat_cast] at hb
    have local_valuation_transfer_of_variable_family : ∀ M : upper_half_plane_relation g ℚ, M.map (Rat.cast : ℚ → ℚ) = M := fun M => by ext i j; simp
    simpa [local_valuation_transfer_of_variable_family] using hb
  ·
    unfold upper_half_plane_condition_1 at ha ⊢
    have h0 := congrArg (fun M : upper_half_plane_relation g ℝ => M.map l) ha
    rw [symplectic_form_real_eq_rat_cast] at h0
    have is_unit_of_matrix_base_change : ∀ M N : upper_half_plane_relation g ℝ, (M + N).map l = M.map l + N.map l := fun M N => by
      ext i j; simp
    rw [is_unit_of_matrix_base_change, map_mul_rat_matrix, map_rat_matrix_mul, Matrix.transpose_map] at h0
    rw [h0]
    exact Matrix.map_zero _ (map_zero l)

end SiegelGeometry.holds_for_admissible_forms
