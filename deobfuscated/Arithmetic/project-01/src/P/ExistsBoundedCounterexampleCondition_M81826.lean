import Mathlib
import P.DifferentialHeightData_M94773
import P.CoefficientNormEstimate_M19542
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def lie_form_compatibility (𝔩 : Lie g) (w : upper_half_plane_relation g ℝ) : Prop := ∀ A ∈ 𝔩, w * toR A = toR A * w

private lemma lie_form_compatibility.ad_mul_vec_eq_zero_of_mem {𝔩 : Lie g} {w : upper_half_plane_relation g ℝ} (hw : lie_form_compatibility 𝔩 w) :
    ∀ Y ∈ derivation_residue_set 𝔩, w * Y = Y * w := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨A, hA, rfl⟩ := hY
    exact hw A hA
  | zero => simp
  | add Y Z _ _ hY int_109 => rw [mul_add, add_mul, hY, int_109]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

private lemma lie_form_compatibility.add {𝔩 : Lie g} {v w : upper_half_plane_relation g ℝ} (wed_100 : lie_form_compatibility 𝔩 v) (hw : lie_form_compatibility 𝔩 w) :
    lie_form_compatibility 𝔩 (v + w) := fun A hA => by rw [add_mul, mul_add, wed_100 A hA, hw A hA]

private lemma lie_form_compatibility.exi_106 {𝔩 : Lie g} {w : upper_half_plane_relation g ℝ} (hw : lie_form_compatibility 𝔩 w) : lie_form_compatibility 𝔩 (-w) :=
  fun A hA => by rw [neg_mul, mul_neg, hw A hA]

private lemma lie_form_compatibility.smul {𝔩 : Lie g} {w : upper_half_plane_relation g ℝ} (c : ℝ) (hw : lie_form_compatibility 𝔩 w) : lie_form_compatibility 𝔩 (c • w) :=
  fun A hA => by rw [smul_mul_assoc, mul_smul_comm, hw A hA]

private lemma lie_form_compatibility.derivation_expansion_comparison {𝔩 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ) {w : upper_half_plane_relation g ℝ} (hw : lie_form_compatibility 𝔩 w) :
    lie_form_compatibility 𝔩 (complex_of_rooted_direction_system τ * w - w * complex_of_rooted_direction_system τ) := by
  intro A hA
  have h := hw.ad_mul_vec_eq_zero_of_mem _ (hN.2.2 A hA)
  have hA' := hw A hA
  calc (complex_of_rooted_direction_system τ * w - w * complex_of_rooted_direction_system τ) * toR A
      = complex_of_rooted_direction_system τ * (w * toR A) - w * (complex_of_rooted_direction_system τ * toR A - toR A * complex_of_rooted_direction_system τ) - w * toR A * complex_of_rooted_direction_system τ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = toR A * (complex_of_rooted_direction_system τ * w - w * complex_of_rooted_direction_system τ) := by
        rw [h, hA']; simp only [mul_sub, sub_mul, mul_assoc]; abel

private lemma symplectic_form_to_real : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [toR, Matrix.J, Matrix.one_apply, apply_ite]

private lemma symplectic_lie_relation_real {A : upper_half_plane_relation g ℚ} (hA : PlaceSpecialization A) :
    J (Fin g) ℝ * toR A = -((toR A)ᵀ * J (Fin g) ℝ) := by
  have e : ∀ M : upper_half_plane_relation g ℚ, (Rat.castHom ℝ).mapMatrix M = toR M := fun _ => rfl
  have exists_unique_adic_variable_lift : toR Aᵀ = (toR A)ᵀ := rfl
  have h := congrArg (Rat.castHom ℝ).mapMatrix hA
  rw [map_add, map_mul, map_mul, map_zero] at h
  simp only [e, symplectic_form_to_real, exists_unique_adic_variable_lift] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma mul_symplectic_eq_neg_mul_transpose {A : upper_half_plane_relation g ℚ} (hA : PlaceSpecialization A) :
    toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
  have h2 := symplectic_lie_relation_real hA
  have blo_104 := J_squared (Fin g) ℝ
  calc toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * J (Fin g) ℝ) * toR A * J (Fin g) ℝ := by
        rw [blo_104, neg_neg, one_mul]
    _ = -(J (Fin g) ℝ * (J (Fin g) ℝ * toR A) * J (Fin g) ℝ) := by
        simp only [neg_mul, mul_assoc]
    _ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
        rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, blo_104, mul_one]

private lemma lie_form_compatibility.exists_spanning_families_of_power_bound {𝔩 : Lie g} (commuting_matrix_polynomial_relation : upper_half_plane_condition_1 𝔩) {z : upper_half_plane_relation g ℝ} (hz : lie_form_compatibility 𝔩 z) :
    lie_form_compatibility 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
  intro A hA
  have ha := mul_symplectic_eq_neg_mul_transpose (commuting_matrix_polynomial_relation A hA)
  have hT : (toR A)ᵀ * zᵀ = zᵀ * (toR A)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hz A hA]
  have hb := symplectic_lie_relation_real (commuting_matrix_polynomial_relation A hA)
  calc J (Fin g) ℝ * zᵀ * J (Fin g) ℝ * toR A
      = -(J (Fin g) ℝ * ((toR A)ᵀ * zᵀ) * J (Fin g) ℝ) := by
        rw [hT]; simp only [mul_assoc, hb, mul_neg]
    _ = toR A * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
        rw [← mul_assoc (J (Fin g) ℝ) (toR A)ᵀ, ← neg_neg (J (Fin g) ℝ * (toR A)ᵀ), ← ha]
        simp only [mul_assoc, neg_mul, neg_neg]

private lemma inverse_period_action {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (z : upper_half_plane_relation g ℝ) :
    (finite_type_of_open_fiber_point τ)⁻¹ * zᵀ * finite_type_of_open_fiber_point τ = complex_of_rooted_direction_system τ * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) * complex_of_rooted_direction_system τ := by
  have hc := ((coefficient_norm_estimate g).1 τ hτ).1
  have hω := J_squared (Fin g) ℝ
  have hinv : (finite_type_of_open_fiber_point τ)⁻¹ = -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_left_inv
    calc -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) * finite_type_of_open_fiber_point τ = complex_of_rooted_direction_system τ * (J (Fin g) ℝ * J (Fin g) ℝ) * complex_of_rooted_direction_system τ := by
          simp only [finite_type_of_open_fiber_point, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = 1 := by rw [hω, mul_neg_one, neg_mul, hc, neg_neg]
  rw [hinv]
  simp only [finite_type_of_open_fiber_point, neg_mul, mul_neg, neg_neg, mul_assoc]

private lemma complex_structure_double_commutator {J u : upper_half_plane_relation g ℝ} (blo_104 : J * J = -1) :
    J * u * J = (1 / 2 : ℝ) • (-(2 : ℝ) • u - (J * (J * u - u * J) - (J * u - u * J) * J)) := by
  have h1 : J * (J * u) = -u := by rw [← mul_assoc, blo_104, neg_one_mul]
  have h2 : u * J * J = -u := by rw [mul_assoc, blo_104, mul_neg_one]
  rw [mul_sub, sub_mul, h1, h2]
  simp only [mul_assoc]
  module

theorem multivariate_relation_estimate : multivariate_relation_bound_1 := by
  intro g 𝔩 τ₀ z hN hz
  have hu : lie_form_compatibility 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := lie_form_compatibility.exists_spanning_families_of_power_bound hN.2.1 hz
  set u := J (Fin g) ℝ * zᵀ * J (Fin g) ℝ
  have hJ₀ := ((coefficient_norm_estimate g).1 τ₀ hN.1).1
  have hD : lie_form_compatibility 𝔩 (complex_of_rooted_direction_system τ₀ * u - u * complex_of_rooted_direction_system τ₀) := hu.derivation_expansion_comparison hN
  have h_loc_1639 := hD.derivation_expansion_comparison hN
  refine ⟨fun A hA => ?_, fun τ hτ => ?_⟩
  · rw [inverse_period_action hN.1, complex_structure_double_commutator hJ₀]
    have h := ((hu.smul (-(2 : ℝ))).add h_loc_1639.exi_106).smul (1 / 2 : ℝ)
    rw [← sub_eq_add_neg] at h
    exact h A hA
  · obtain ⟨h_mem_2368, hL⟩ := hτ
    have blo_104 := ((coefficient_norm_estimate g).1 τ h_mem_2368).1
    have h_le_4758 : ∀ w, lie_form_compatibility 𝔩 w → complex_of_rooted_direction_system τ * w - w * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ₀ * w - w * complex_of_rooted_direction_system τ₀ := by
      intro w hw
      have := hw.ad_mul_vec_eq_zero_of_mem _ hL
      rw [mul_sub, sub_mul] at this
      rw [← sub_eq_zero]
      calc complex_of_rooted_direction_system τ * w - w * complex_of_rooted_direction_system τ - (complex_of_rooted_direction_system τ₀ * w - w * complex_of_rooted_direction_system τ₀)
          = -(w * complex_of_rooted_direction_system τ - w * complex_of_rooted_direction_system τ₀ - (complex_of_rooted_direction_system τ * w - complex_of_rooted_direction_system τ₀ * w)) := by abel
        _ = 0 := by rw [this, sub_self, neg_zero]
    rw [inverse_period_action h_mem_2368, inverse_period_action hN.1, complex_structure_double_commutator blo_104, complex_structure_double_commutator hJ₀, h_le_4758 u hu, h_le_4758 _ hD]

end SiegelGeometry
