import P.LieRepresentationOfAdjointGeneration_M24506

set_option autoImplicit false
noncomputable section
namespace Sym_100.B
open Matrix Complex differential_continuity_condition Finset
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem exists_endomorphism_of_transcendence_basis {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem exists_integral_commutator_expansion {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def matrix_to_derivation_polynomial : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem ad_eq_structure_matrix (x : Fin n → R) : ad L R x = matrix_to_derivation_polynomial L R x := rfl

theorem ad_mul_vec_eq_commutator (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  exists_integral_commutator_expansion _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem ad_mul_vec_eq_neg_swap (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem dot_killing_mul_vec_eq_trace_2 (x y : Fin n → R) : x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, scaled_mul_mem_filtration L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [scaled_mul_mem_filtration, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem scaled_mul_mem_filtration_transpose : (scaled_mul_mem_filtration L R)ᵀ = scaled_mul_mem_filtration L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem ad_skew_adjoint_1 (x : Fin n → R) : (ad L R x)ᵀ * scaled_mul_mem_filtration L R + scaled_mul_mem_filtration L R * ad L R x = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2,
    ad_mul_vec_eq_commutator, ad_mul_vec_eq_commutator, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev exists_congruent_lift_of_small_coordinates (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem lift_mul_eq_lift_add (γ δ : GL (Fin n) ℤ) : exists_congruent_lift_of_small_coordinates R (γ * δ) = exists_congruent_lift_of_small_coordinates R γ * exists_congruent_lift_of_small_coordinates R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_lift_one : exists_congruent_lift_of_small_coordinates R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem lift_mul_inv_and_inv_mul (γ : GL (Fin n) ℤ) : exists_congruent_lift_of_small_coordinates R γ * exists_congruent_lift_of_small_coordinates R γ⁻¹ = 1 ∧ exists_congruent_lift_of_small_coordinates R γ⁻¹ * exists_congruent_lift_of_small_coordinates R γ = 1 :=
  ⟨by rw [← lift_mul_eq_lift_add, mul_inv_cancel, matrix_lift_one], by rw [← lift_mul_eq_lift_add, inv_mul_cancel, matrix_lift_one]⟩

theorem mul_ad_eq_ad_mul {γ : GL (Fin n) ℤ} (h : real_matrix_condition L J₀ γ) (x : Fin n → R) :
    exists_congruent_lift_of_small_coordinates R γ * ad L R x = ad L R (exists_congruent_lift_of_small_coordinates R γ *ᵥ x) * exists_congruent_lift_of_small_coordinates R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, exists_congruent_lift_of_small_coordinates R γ * matrix_to_derivation_polynomial L R (Pi.single i 1) = matrix_to_derivation_polynomial L R (exists_congruent_lift_of_small_coordinates R γ *ᵥ Pi.single i 1) * exists_congruent_lift_of_small_coordinates R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * exists_congruent_lift_of_small_coordinates R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [ad_eq_structure_matrix, ad_eq_structure_matrix, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem congruent_lift_transformation {γ : GL (Fin n) ℤ} (h : real_matrix_condition L J₀ γ) (x : Fin n → R) :
    ad L R (exists_congruent_lift_of_small_coordinates R γ *ᵥ x) = exists_congruent_lift_of_small_coordinates R γ * ad L R x * exists_congruent_lift_of_small_coordinates R γ⁻¹ := by rw [mul_ad_eq_ad_mul h, mul_assoc, (lift_mul_inv_and_inv_mul γ).1, mul_one]

theorem transpose_mul_form_mul_eq_1 {γ : GL (Fin n) ℤ} (h : real_matrix_condition L J₀ γ) : (exists_congruent_lift_of_small_coordinates R γ)ᵀ * scaled_mul_mem_filtration L R * exists_congruent_lift_of_small_coordinates R γ = scaled_mul_mem_filtration L R := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, congruent_lift_transformation h u, mul_assoc,
    congruent_lift_transformation h v, ← mul_assoc (exists_congruent_lift_of_small_coordinates R γ⁻¹), ← mul_assoc (exists_congruent_lift_of_small_coordinates R γ⁻¹), (lift_mul_inv_and_inv_mul γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (lift_mul_inv_and_inv_mul γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem killing_det_ne_zero (h : J₀ ∈ homogeneous_system_of_integral_extension L) : (scaled_mul_mem_filtration L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (scaled_mul_mem_filtration L S).det = ((scaled_mul_mem_filtration L ℤ).det : ℤ) := fun S _ => (Int.cast_det (scaled_mul_mem_filtration L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem eq_zero_of_ad_eq_zero (h : J₀ ∈ homogeneous_system_of_integral_extension L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero h) (funext fun i => by
    have := dot_killing_mul_vec_eq_trace_2 (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

variable (c : SeparatingFormFamily L J₀ g m)

variable (R) in
def real_linear_combination : (Fin n → R) →ₗ[R] upper_half_plane_relation g R := Fintype.linearCombination R fun i => (c.ρ i).map (Rat.cast : ℚ → R)
variable (R) in
def residue_subspace_element : (Fin m → R) →ₗ[R] upper_half_plane_relation g R := Fintype.linearCombination R fun i => (c.z i).map (Rat.cast : ℚ → R)
omit [CharZero R] in
theorem coordinate_map_eq_sum (x : Fin n → R) : real_linear_combination R c x = ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R) := rfl
omit [CharZero R] in
theorem residue_element_eq_sum (x : Fin m → R) : residue_subspace_element R c x = ∑ i, x i • (c.z i).map (Rat.cast : ℚ → R) := rfl
theorem translation_cocycle_identity (x : Fin n → ℝ) : c.mul_vec_mem_ideal x = (2 : ℝ) • real_linear_combination ℝ c x + residue_subspace_element ℝ c c.t := rfl

theorem real_linear_combination_injective : Function.Injective (real_linear_combination R c) := by
  have a : LinearIndependent ℚ fun i (p : power_series_order_ideal g × power_series_order_ideal g) => c.ρ i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 c.ind x (Matrix.ext fun p q => by simpa [Matrix.sum_apply] using congrFun h (p, q))
  refine (injective_iff_map_eq_zero _).2 fun x h => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [real_linear_combination, Fintype.linearCombination_apply, Matrix.sum_apply] using congrFun (congrFun h p.1) p.2

theorem linear_combination_commutator (x y : Fin n → R) : real_linear_combination R c (ad L R x *ᵥ y) = real_linear_combination R c x * real_linear_combination R c y - real_linear_combination R c y * real_linear_combination R c x :=
  exists_integral_commutator_expansion _ (fun i j => by
    have := congrArg (Rat.castHom R).mapMatrix (c.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => Matrix.ext fun p q => by simp)) x y

theorem coordinate_operators_commute (w : Fin m → R) (x : Fin n → R) : Commute (residue_subspace_element R c w) (real_linear_combination R c x) := by
  rw [residue_element_eq_sum, coordinate_map_eq_sum]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.exists_common_valuation_denominator k).1 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _
theorem residue_elements_commute (w w' : Fin m → R) : Commute (residue_subspace_element R c w) (residue_subspace_element R c w') := by
  rw [residue_element_eq_sum, residue_element_eq_sum]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.exists_common_valuation_denominator k).2 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _

theorem mul_add_residue_expansion (x y : Fin n → R) (w w' : Fin m → R) : (real_linear_combination R c x + residue_subspace_element R c w) * (real_linear_combination R c y + residue_subspace_element R c w') -
    (real_linear_combination R c y + residue_subspace_element R c w') * (real_linear_combination R c x + residue_subspace_element R c w) = real_linear_combination R c (ad L R x *ᵥ y) := by
  simp only [linear_combination_commutator, add_mul, mul_add, (coordinate_operators_commute c w y).eq, (coordinate_operators_commute c w' x).eq, (residue_elements_commute c w w').eq]
  abel

theorem eq_of_coordinates (h : J₀ ∈ homogeneous_system_of_integral_extension L) {x y : Fin n → R} {A B : upper_half_plane_relation g R} (a : ∀ u, Commute A (real_linear_combination R c u))
    (b : ∀ u, Commute B (real_linear_combination R c u)) (e : real_linear_combination R c x + A = real_linear_combination R c y + B) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_ad_eq_zero h (exists_endomorphism_of_transcendence_basis fun u v => congrArg _ (real_linear_combination_injective c ?_)))
  rw [linear_combination_commutator, zero_mulVec, map_zero, map_sub, show real_linear_combination R c x - real_linear_combination R c y = B - A from sub_eq_sub_iff_add_eq_add.2
    (e.trans (add_comm _ _)), ((b v).sub_left (a v)).eq, sub_self]

theorem coe_linear_combination (x : Fin n → ℚ) : toR (real_linear_combination ℚ c x) = real_linear_combination ℝ c fun i => x i := by
  ext p q; simp [toR, real_linear_combination, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem to_real_residue_subspace (x : Fin m → ℚ) : toR (residue_subspace_element ℚ c x) = residue_subspace_element ℝ c fun i => x i := by
  ext p q; simp [toR, residue_subspace_element, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem to_real_add (A B : upper_half_plane_relation g ℚ) : toR (A + B) = toR A + toR B := Matrix.map_add _ Rat.cast_add _ _

theorem residue_linear_combination_add (A : upper_half_plane_relation g ℚ) : A ∈ c.transfer_derivation_bounds ↔ ∃ x w, A = real_linear_combination ℚ c x + residue_subspace_element ℚ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · let H : Lie g := { (real_linear_combination ℚ c).range ⊔ (residue_subspace_element ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left ⟨_, (mul_add_residue_expansion c x y w w').symm⟩ }
    have : c.transfer_derivation_bounds ≤ H := LieSubalgebra.lieSpan_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩
      · exact Submodule.mem_sup_right ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [coordinate_map_eq_sum, residue_element_eq_sum]
    exact add_mem (sum_mem fun i _ => c.transfer_derivation_bounds.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)))
      (sum_mem fun i _ => c.transfer_derivation_bounds.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)))

theorem mem_real_span_of_rational_duals (Y : upper_half_plane_relation g ℝ) : Y ∈ derivation_residue_set c.transfer_derivation_bounds ↔ ∃ x w, Y = real_linear_combination ℝ c x + residue_subspace_element ℝ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · have : derivation_residue_set c.transfer_derivation_bounds ≤ (real_linear_combination ℝ c).range ⊔ (residue_subspace_element ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, w, rfl⟩ := (residue_linear_combination_add c A).1 a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, (coe_linear_combination c x).symm⟩, _, ⟨_, (to_real_residue_subspace c w).symm⟩, (to_real_add _ _).symm⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [coordinate_map_eq_sum, residue_element_eq_sum]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩))

theorem mul_vec_mem_residue (x : Fin n → ℝ) : c.mul_vec_mem_ideal x ∈ derivation_residue_set c.transfer_derivation_bounds := (mem_real_span_of_rational_duals c _).2 ⟨(2 : ℝ) • x, c.t, by rw [map_smul]; rfl⟩
theorem mul_vec_injective : Function.Injective c.mul_vec_mem_ideal := fun x y h =>
  real_linear_combination_injective c (smul_right_injective _ two_ne_zero (add_right_cancel h))
theorem adjoint_pairing_eq_twice (x y : Fin n → ℝ) (w : Fin m → ℝ) : c.mul_vec_mem_ideal x * (real_linear_combination ℝ c y + residue_subspace_element ℝ c w) - (real_linear_combination ℝ c y + residue_subspace_element ℝ c w) * c.mul_vec_mem_ideal x =
    (2 : ℝ) • real_linear_combination ℝ c (ad L ℝ x *ᵥ y) := by
  rw [translation_cocycle_identity, ← map_smul, mul_add_residue_expansion, ad_eq_structure_matrix, map_smul, smul_mulVec, map_smul, ad_eq_structure_matrix]
theorem real_adjoint_commutator (x y : Fin n → ℝ) : c.mul_vec_mem_ideal x * real_linear_combination ℝ c y - real_linear_combination ℝ c y * c.mul_vec_mem_ideal x = (2 : ℝ) • real_linear_combination ℝ c (ad L ℝ x *ᵥ y) := by
  simpa using adjoint_pairing_eq_twice c x y 0

theorem bounded_adjoin_generator_1 (exists_affine_fourth_power_repr : exponential_coordinate_list) : SiegelGeometry.upper_half_plane_condition_1 c.transfer_derivation_bounds := fun A h => by
  obtain ⟨𝔰, h1, -⟩ := (exists_affine_fourth_power_repr g).2.1
  exact (h1 A).1 ((LieSubalgebra.lieSpan_le (K := 𝔰)).2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(h1 _).2 (c.infinitesimally_symplectic i), (h1 _).2 (c.mem_of_same_polynomial_relations i)]) h)

theorem local_automorphism_compatibility (l1 : coefficientNorm_1) : c.LocalAutomorphismCompatibility c.τ₀ J₀ :=
  ⟨⟨c.mem, _, mul_vec_mem_residue c J₀, c.complex_of_rooted_direction_system⟩, ((((l1 g).1 _ c.mem).2.2.2.2 _).1 c.complex_of_rooted_direction_system).symm⟩
theorem local_automorphism_compatibility_of_eq (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (h : τ ∈ exi_130 g) (e : complex_of_rooted_direction_system τ = c.mul_vec_mem_ideal x) : c.LocalAutomorphismCompatibility τ x :=
  ⟨⟨h, _, mul_vec_mem_residue c x, (((l1 g).1 _ h).2.2.2.2 _).2 e.symm⟩, e⟩
variable {c}
theorem valuation_bound_of_canonical_data (exists_affine_fourth_power_repr : exponential_coordinate_list) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (h : c.LocalAutomorphismCompatibility τ x) : SmallRangeSequence c.transfer_derivation_bounds τ := ⟨h.1.1, bounded_adjoin_generator_1 c exists_affine_fourth_power_repr, h.2 ▸ mul_vec_mem_residue c x⟩

theorem inf_eq_map_ad_range (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (h : c.LocalAutomorphismCompatibility τ x) :
    derivation_residue_set c.transfer_derivation_bounds ⊓ dist_le_of_approximates_linear τ = (ad L ℝ x).mulVecLin.range.map (real_linear_combination ℝ c) := by
  have s := ((l1 g).1 τ h.1.1).1
  have ana_103 : ∀ A, A ∈ dist_le_of_approximates_linear τ ↔ complex_of_rooted_direction_system τ * A + A * complex_of_rooted_direction_system τ = 0 := fun A => Iff.rfl
  rw [h.2] at s ana_103
  refine Submodule.ext fun A => ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨y, w, e⟩ := (mem_real_span_of_rational_duals c A).1 a
    have e1 := adjoint_pairing_eq_twice c x y w
    have e2 := real_adjoint_commutator c x (ad L ℝ x *ᵥ y)
    have b' := eq_neg_of_add_eq_zero_right ((ana_103 A).1 b)
    rw [← e, b', sub_neg_eq_add, ← two_smul ℝ] at e1
    rw [← smul_right_injective _ two_ne_zero e1, mul_assoc, b', mul_neg, ← mul_assoc, s, sub_neg_eq_add, ← two_smul ℝ] at e2
    exact ⟨_, ⟨-(ad L ℝ x *ᵥ y), rfl⟩, by
      rw [mulVecLin_apply, mulVec_neg, map_neg, ← smul_right_injective _ two_ne_zero e2, neg_one_mul, neg_neg]⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨(mem_real_span_of_rational_duals c _).2 ⟨_, 0, ((congrArg _ (map_zero (residue_subspace_element ℝ c))).trans (add_zero _)).symm⟩,
      ((dist_le_of_approximates_linear τ).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((ana_103 _).2 ?_)⟩
    rw [mulVecLin_apply, ← real_adjoint_commutator, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s, mul_assoc (real_linear_combination ℝ c y), s,
      neg_one_mul, mul_neg_one]
    abel

theorem is_transcendence_basis_sum_elim (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) : field_valuation_condition_2 := fun g n m L J₀ c h => ⟨valuation_bound_of_canonical_data exists_affine_fourth_power_repr (local_automorphism_compatibility c l1), local_automorphism_compatibility c l1, by
  rw [dyadic_quadratic_valuation_bound, inf_eq_map_ad_range l1 (local_automorphism_compatibility c l1), ← (Submodule.equivMapOfInjective _ (real_linear_combination_injective c) _).finrank_eq]; rfl, killing_det_ne_zero h, residue_linear_combination_add c,
  fun R _ _ => ⟨real_linear_combination_injective c, (injective_iff_map_eq_zero (matrix_to_derivation_polynomial L R)).2 fun _ => eq_zero_of_ad_eq_zero h,
    fun x y => ⟨linear_combination_commutator c x y, ad_mul_vec_eq_commutator x y, dot_killing_mul_vec_eq_trace_2 x y, ad_skew_adjoint_1 x⟩⟩⟩

end Sym_100.B
