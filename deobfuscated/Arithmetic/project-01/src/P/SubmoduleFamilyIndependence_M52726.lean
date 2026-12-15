import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma mem_symplectic_iff (A : upper_half_plane_relation g ℚ) : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ ↔ PlaceSpecialization A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, PlaceSpecialization, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma place_specialization_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : upper_half_plane_relation g R}
    (h : PlaceSpecialization a) : PlaceSpecialization (a.map f) := by
  have blo_104 : (Matrix.J (Fin g) R).map f = Matrix.J (Fin g) S := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  unfold PlaceSpecialization at h ⊢
  rw [← blo_104, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h,
    Matrix.map_zero _ (map_zero f)]

private lemma specialization_sub {R : Type} [CommRing R] {a b : upper_half_plane_relation g R} (ha : PlaceSpecialization a) (hb : PlaceSpecialization b) :
    PlaceSpecialization (a - b) := by
  unfold PlaceSpecialization at ha hb ⊢
  rw [transpose_sub, sub_mul, Matrix.mul_sub, sub_add_sub_comm, ha, hb, sub_zero]

private lemma specialization_commutator {R : Type} [CommRing R] {a b : upper_half_plane_relation g R} (ha : PlaceSpecialization a) (hb : PlaceSpecialization b) :
    PlaceSpecialization (a * b - b * a) := by
  unfold PlaceSpecialization at ha hb ⊢
  have ha' : aᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hb' : bᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * b) := eq_neg_of_add_eq_zero_left hb
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha', hb']
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hb', ha', Matrix.neg_mul, neg_neg, Matrix.mul_sub]
  abel

private lemma place_specialization_of_symplectic_residue {a : upper_half_plane_relation g ℝ} (h : a ∈ derivation_residue_set (LieAlgebra.Symplectic.sp (Fin g) ℚ)) :
    PlaceSpecialization a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact place_specialization_map (Rat.castHom ℝ) ((mem_symplectic_iff A).1 hA)
  | zero => simp [PlaceSpecialization]
  | add x y _ _ hx hy =>
    unfold PlaceSpecialization at hx hy ⊢
    rw [transpose_add, add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold PlaceSpecialization at hx ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma symplectic_mem_derivation_residue (finite_differential_condition_8 : differential_independence_condition_5) (differential_independence_2 : prime_power_differential_independence_condition) {a : upper_half_plane_relation g ℝ} (h : PlaceSpecialization a) :
    a ∈ derivation_residue_set (LieAlgebra.Symplectic.sp (Fin g) ℚ) :=
  (finite_differential_condition_8 g _ a).2 fun l => Submodule.subset_span ((mem_symplectic_iff _).2 ((differential_independence_2 g ⊥ a l).2 h))

private lemma symmetric_eval_of_specialization {τ : WittCoordinateLift g} (hτ : τ.IsSymm) {a : upper_half_plane_relation g ℂ} (ha : PlaceSpecialization a) : (ev τ a).IsSymm := by
  have hP : fromCols (1 : WittCoordinateLift g) (-τ) = (fromRows τ (1 : WittCoordinateLift g))ᵀ * Matrix.J (Fin g) ℂ := by
    rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, hτ]
    simp
  have ha' : aᵀ * Matrix.J (Fin g) ℂ = -(Matrix.J (Fin g) ℂ * a) := eq_neg_of_add_eq_zero_left ha
  unfold ev Matrix.IsSymm
  rw [hP, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc aᵀ, ha']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private lemma sym_of_symmetric_matrix {M : WittCoordinateLift g} (hM : M.IsSymm) : sym (scalar_tower_polynomial_comparison M) = M := by
  ext i j
  simp only [sym, scalar_tower_polynomial_comparison, of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

private def invariant_form_coordinates_1 (g : ℕ) : invariant_forms_submodule g →ₗ[ℂ] WittCoordinateLift g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by ext i j; simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

theorem submodule_family_independence : analytic_independence_criterion := by
  intro derivation_coordinate_eq_sum _ finite_differential_condition_8 differential_independence_2 matrix_continuity_4 g τ hτ
  have blo_104 : ∀ τ' ∈ exi_130 g, PlaceSpecialization (complex_of_rooted_direction_system τ') := fun τ' h => (derivation_coordinate_eq_sum g τ' h).2.1.2.1
  refine ⟨LieAlgebra.Symplectic.sp (Fin g) ℚ, ⟨hτ, fun A hA => (mem_symplectic_iff A).1 hA, fun A hA => ?_⟩,
    ?_, ?_⟩
  · exact symplectic_mem_derivation_residue finite_differential_condition_8 differential_independence_2 (specialization_commutator (blo_104 τ hτ) (place_specialization_map (Rat.castHom ℝ) ((mem_symplectic_iff A).1 hA)))
  · ext τ'
    exact ⟨fun h => h.1, fun h => ⟨h, symplectic_mem_derivation_residue finite_differential_condition_8 differential_independence_2 (specialization_sub (blo_104 τ' h) (blo_104 τ hτ))⟩⟩
  · have hL : derivation_residue_set (LieAlgebra.Symplectic.sp (Fin g) ℚ) ⊓ dist_le_of_approximates_linear τ ≤ pp (coordinate_relation_set τ) := fun a ha => by
      have h2 := ha.2
      simp only [dist_le_of_approximates_linear, pp, LinearMap.mem_ker, LinearMap.add_apply] at h2 ⊢
      rw [add_comm]
      exact h2
    have hE := matrix_continuity_4 g τ hτ _ (LinearMap.range (invariant_form_coordinates_1 g)) hL fun a ha =>
      ⟨scalar_tower_polynomial_comparison (ev τ (a.map ofReal)), sym_of_symmetric_matrix (symmetric_eval_of_specialization hτ.1
        (place_specialization_map Complex.ofRealHom (place_specialization_of_symplectic_residue ha.1)))⟩
    have hr : Module.finrank ℂ (LinearMap.range (invariant_form_coordinates_1 g)) ≤ Fintype.card (right_index_finset g) :=
      (LinearMap.finrank_range_le _).trans (by simp)
    unfold dyadic_quadratic_valuation_bound
    omega

end SiegelGeometry.holds_for_admissible_forms
