import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
import P.LiftingWeightLeRelativeWeight_M99660

noncomputable section
namespace SiegelGeometry.MatrixKernel_1
open Matrix Complex SiegelGeometry.SiegelMatrices
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem place_specialization_of_symplectic_residue {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔩) : PlaceSpecialization Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have blo_104 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    have h0 : (Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A).map (Rat.castHom ℝ) = 0 := by
      rw [h A hA]; simp
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h0
    unfold PlaceSpecialization
    simpa [blo_104, toR] using h0
  | zero => simp [PlaceSpecialization]
  | add x y _ _ hx hy =>
    unfold PlaceSpecialization at *
    rw [transpose_add, add_mul, mul_add]
    calc xᵀ * J (Fin g) ℝ + yᵀ * J (Fin g) ℝ + (J (Fin g) ℝ * x + J (Fin g) ℝ * y)
        = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold PlaceSpecialization at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem commutator_mem_residue_set {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔩) :
    complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have : complex_of_rooted_direction_system τ * (x + y) - (x + y) * complex_of_rooted_direction_system τ = (complex_of_rooted_direction_system τ * x - x * complex_of_rooted_direction_system τ) + (complex_of_rooted_direction_system τ * y - y * complex_of_rooted_direction_system τ) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx

theorem to_complex_smul (c : ℝ) (A : upper_half_plane_relation g ℝ) : toC (c • A) = (c : ℂ) • toC A := by
  ext i j; simp [toC]

theorem conj_mul_real_matrix (A : upper_half_plane_relation g ℝ) (M : upper_half_plane_relation g ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, conjugate_complexification_eq_self]

theorem conj_mul_to_complex (A : upper_half_plane_relation g ℝ) (M : upper_half_plane_relation g ℂ) :
    (M * toC A).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * toC A := by
  rw [Matrix.map_mul, conjugate_complexification_eq_self]

theorem matrix_conjugate_smul (c : ℂ) (M : upper_half_plane_relation g ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem siegel_transition_mem {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (s : WittCoordinateLift g) : siegel_transition_matrix τ s ∈ dist_le_of_approximates_linear τ := by
  have e1 := hermitian_pairing_neg_imaginary h s
  have e2 := hermitian_pairing_complex_structure h s
  have spe_100 := congrArg (fun M : upper_half_plane_relation g ℂ => M.map (starRingEnd ℂ)) e1
  have finite_prime_condition_of_max_valuation_diff := congrArg (fun M : upper_half_plane_relation g ℂ => M.map (starRingEnd ℂ)) e2
  simp only [conj_mul_real_matrix, conj_mul_to_complex, matrix_conjugate_smul, map_neg, conj_I, neg_neg] at spe_100 finite_prime_condition_of_max_valuation_diff
  simp only [dist_le_of_approximates_linear, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply complexification_injective
  rw [to_complex_add, to_complex_mul, to_complex_mul, transition_matrix_to_complex, mul_add, add_mul, e1, spe_100, e2, finite_prime_condition_of_max_valuation_diff]
  have : (toC (0 : upper_half_plane_relation g ℝ)) = 0 := by ext i j; simp [toC]
  rw [this]
  module

theorem recover_coordinates_by_evaluation {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (s : WittCoordinateLift g) :
    hermitian_pairing_eq_twice_norm_sq τ s = toC ((1 / 2 : ℝ) • siegel_transition_matrix τ s) + I • toC ((1 / 2 : ℝ) • (complex_of_rooted_direction_system τ * siegel_transition_matrix τ s)) := by
  have e1 := hermitian_pairing_neg_imaginary h s
  have spe_100 := congrArg (fun M : upper_half_plane_relation g ℂ => M.map (starRingEnd ℂ)) e1
  simp only [conj_mul_real_matrix, matrix_conjugate_smul, map_neg, conj_I, neg_neg] at spe_100
  rw [to_complex_smul, to_complex_smul, to_complex_mul, transition_matrix_to_complex, mul_add, e1, spe_100]
  push_cast
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring


theorem mul_mem_residue_set {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔩)
    (hA : Y ∈ dist_le_of_approximates_linear τ) : complex_of_rooted_direction_system τ * Y ∈ derivation_residue_set 𝔩 := by
  have hz : complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 := by
    simpa [dist_le_of_approximates_linear, LinearMap.mem_ker] using hA
  have e : complex_of_rooted_direction_system τ * Y = (1 / 2 : ℝ) • (complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ) := by
    rw [eq_neg_of_add_eq_zero_right hz]; module
  rw [e]; exact Submodule.smul_mem _ _ (commutator_mem_residue_set h hY)

theorem small_integral_iff_transition_mem {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) (s : WittCoordinateLift g) :
    hermitian_pairing_eq_twice_norm_sq τ s ∈ exists_uniform_bound_of_small_sq_integral 𝔩 ↔ siegel_transition_matrix τ s ∈ derivation_residue_set 𝔩 := by
  rw [recover_coordinates_by_evaluation h.1 s, ((period_coordinate_list_holds g).2.2 𝔩).1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := Submodule.smul_mem (derivation_residue_set 𝔩) (2 : ℝ) h1
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  · intro hY
    exact ⟨Submodule.smul_mem _ _ hY,
      Submodule.smul_mem _ _ (mul_mem_residue_set h hY (siegel_transition_mem h.1 s))⟩

def witt_lift_lie_submodule (𝔩 : Lie g) (τ : WittCoordinateLift g) : Submodule ℂ (WittCoordinateLift g) where
  carrier := {s | s.IsSymm ∧ hermitian_pairing_eq_twice_norm_sq τ s ∈ exists_uniform_bound_of_small_sq_integral 𝔩}
  add_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.add ht, by rw [hermitian_pairing_add]; exact add_mem hs' ht'⟩
  zero_mem' := ⟨isSymm_zero, by simp [hermitian_pairing_eq_twice_norm_sq]⟩
  smul_mem' := by
    rintro c s ⟨hs, hs'⟩
    exact ⟨hs.smul c, by rw [hermitian_pairing_smul_1]; exact Submodule.smul_mem _ c hs'⟩

theorem slice_eq_of_attains_bound (𝔩 : Lie g) (τ : WittCoordinateLift g) : slice 𝔩 τ = witt_lift_lie_submodule 𝔩 τ :=
  Submodule.span_eq (witt_lift_lie_submodule 𝔩 τ)

theorem siegel_transition_real_smul (τ s : WittCoordinateLift g) (c : ℝ) : siegel_transition_matrix τ ((c : ℂ) • s) = c • siegel_transition_matrix τ s := by
  unfold siegel_transition_matrix
  rw [hermitian_pairing_smul_1]
  ext i j
  simp
  ring

theorem siegel_transition_add (τ s t : WittCoordinateLift g) : siegel_transition_matrix τ (s + t) = siegel_transition_matrix τ s + siegel_transition_matrix τ t := by
  ext i j
  simp [siegel_transition_matrix, hermitian_pairing_add]
  ring

theorem siegel_transition_injective {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {s t : WittCoordinateLift g} (hst : siegel_transition_matrix τ s = siegel_transition_matrix τ t) :
    s = t := by
  have e := lifting_weight_le_relative_weight τ s
  rw [hst, lifting_weight_le_relative_weight τ t] at e
  have hy : IsUnit ((τ.map im).map ofReal) := by
    exact h.2.isUnit.map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin g) (Fin g) ℝ →+* Matrix (Fin g) (Fin g) ℂ)
  have e2 := smul_right_injective (WittCoordinateLift g) (by norm_num : (4 : ℂ) ≠ 0) e
  exact (hy.mul_left_cancel (hy.mul_right_cancel e2)).symm

theorem finrank_residue_inf {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ)
    (hex : ∀ Y ∈ dist_le_of_approximates_linear τ, PlaceSpecialization Y → ∃ s : WittCoordinateLift g, s.IsSymm ∧ siegel_transition_matrix τ s = Y) :
    Module.finrank ℝ ↥(derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ) = 2 * Module.finrank ℂ ↥(witt_lift_lie_submodule 𝔩 τ) := by
  rw [← finrank_real_of_complex]
  let f : ↥(witt_lift_lie_submodule 𝔩 τ) →ₗ[ℝ] ↥(derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ) :=
    { toFun := fun s => ⟨siegel_transition_matrix τ s.1, (small_integral_iff_transition_mem h s.1).1 s.2.2, siegel_transition_mem h.1 s.1⟩
      map_add' := fun s t => Subtype.ext (siegel_transition_add τ s.1 t.1)
      map_smul' := fun c s => Subtype.ext (siegel_transition_real_smul τ s.1 c) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => Subtype.ext (siegel_transition_injective h.1 (congrArg Subtype.val hst)), ?_⟩
    rintro ⟨Y, h_le_6454, h_le_5311⟩
    obtain ⟨s, hs, rfl⟩ := hex Y h_le_5311 (place_specialization_of_symplectic_residue h.2.1 h_le_6454)
    exact ⟨⟨s, hs, (small_integral_iff_transition_mem h s).2 h_le_6454⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

theorem slice_membership_iff {τ₀ : WittCoordinateLift g} (𝔩 : Lie g) (h : lie_subspace_compatible 𝔩 τ₀)
    (hex : ∀ Y ∈ dist_le_of_approximates_linear τ₀, PlaceSpecialization Y → ∃ s : WittCoordinateLift g, s.IsSymm ∧ siegel_transition_matrix τ₀ s = Y) :
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ siegel_transition_matrix τ₀ s ∈ derivation_residue_set 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ hermitian_pairing_eq_twice_norm_sq τ₀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = dyadic_quadratic_valuation_bound 𝔩 τ₀ ∧
      Module.finrank ℝ ↥(derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₀) = 2 * dyadic_quadratic_valuation_bound 𝔩 τ₀ := by
  have hr := finrank_residue_inf h hex
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [slice_eq_of_attains_bound]; exact and_congr_right fun _ => small_integral_iff_transition_mem h s
  · rw [slice_eq_of_attains_bound]; exact Iff.rfl
  · rw [slice_eq_of_attains_bound]; unfold dyadic_quadratic_valuation_bound; omega
  · unfold dyadic_quadratic_valuation_bound; omega

end SiegelGeometry.MatrixKernel_1
