import P.ExistsBoundedAnnihilatorOfAeval_M37478

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset
variable {n : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem exists_endomorphism_of_transcendence_basis {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem ad_sum_eq_commutator {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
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
  ad_sum_eq_commutator _ (fun i j => by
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

theorem ad_injective_1 (h : J₀ ∈ homogeneous_system_of_integral_extension L) : Function.Injective (ad L R) := (injective_iff_map_eq_zero (matrix_to_derivation_polynomial L R)).2 fun _ => eq_zero_of_ad_eq_zero h
theorem exists_ad_eq_of_derivation (h : J₀ ∈ homogeneous_system_of_integral_extension L) {δ : Matrix (Fin n) (Fin n) R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) :
    ∃ y, δ = ad L R y := by
  have u := (killing_det_ne_zero (R := R) h).isUnit
  let φ : (Fin n → R) →ₗ[R] R := traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ matrix_to_derivation_polynomial L R
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ y = (ad L R x * δ).trace := ⟨(scaled_mul_mem_filtration L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (exists_endomorphism_of_transcendence_basis fun a b => ?_)⟩
  have := e (ad L R b *ᵥ a)
  rw [dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_commutator] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, d, ad_mul_vec_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm

section
variable {R : Type} [CommRing R]
theorem ad_add_3 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := (matrix_to_derivation_polynomial L R).map_add x y
theorem ad_sub_1 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := (matrix_to_derivation_polynomial L R).map_sub x y
theorem ad_neg_2 (x : Fin n → R) : ad L R (-x) = -ad L R x := (matrix_to_derivation_polynomial L R).map_neg x
theorem ad_smul_of_comm_ring (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := (matrix_to_derivation_polynomial L R).map_smul c x
theorem ad_zero_2 : ad L R 0 = 0 := (matrix_to_derivation_polynomial L R).map_zero
theorem ad_sum_1 {ι : Type} (s : Finset ι) (x : ι → Fin n → R) : ad L R (∑ i ∈ s, x i) = ∑ i ∈ s, ad L R (x i) := map_sum (matrix_to_derivation_polynomial L R) x s
theorem exists_section_derivative_matrix (x y z : Fin n → R) :
    ad L R x *ᵥ ad L R y *ᵥ z = ad L R (ad L R x *ᵥ y) *ᵥ z + ad L R y *ᵥ ad L R x *ᵥ z := by
  rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
theorem scaled_pairing_comm (x y : Fin n → R) : x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ y = y ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ x := by rw [dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, trace_mul_comm]
theorem transpose_ad_mul_eq_neg_mul_ad (x : Fin n → R) : (ad L R x)ᵀ * scaled_mul_mem_filtration L R = -(scaled_mul_mem_filtration L R * ad L R x) := eq_neg_of_add_eq_zero_left (ad_skew_adjoint_1 x)
theorem ad_skew_adjoint (x u v : Fin n → R) : (ad L R x *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ v = -(u ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ ad L R x *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_ad_mul_eq_neg_mul_ad, neg_mulVec, dotProduct_neg, mulVec_mulVec]
variable (L) in
def SurjectiveParabolicLieEndomorphism (g : Matrix (Fin n) (Fin n) R) : Prop := ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
variable {g g' : Matrix (Fin n) (Fin n) R}
theorem SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (h : SurjectiveParabolicLieEndomorphism L g) (x y : Fin n → R) : g *ᵥ ad L R x *ᵥ y = ad L R (g *ᵥ x) *ᵥ g *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem SurjectiveParabolicLieEndomorphism.mul (h : SurjectiveParabolicLieEndomorphism L g) (h' : SurjectiveParabolicLieEndomorphism L g') : SurjectiveParabolicLieEndomorphism L (g * g') := fun x => by
  rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (h : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (x : Fin n → R) : ad L R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem SurjectiveParabolicLieEndomorphism.exi_104 (h : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) : SurjectiveParabolicLieEndomorphism L g' := fun x => by
  have := h.adjoint_matrix_eq e (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (h : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) : gᵀ * scaled_mul_mem_filtration L R * g = scaled_mul_mem_filtration L R := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, h.adjoint_matrix_eq e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end
theorem ad_mul_vec_self_1 (x : Fin n → R) : ad L R x *ᵥ x = 0 := by
  have := ad_mul_vec_eq_neg_swap (L := L) x x
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem coeff_eq_zero_of_independent_powers {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y = ad L R y * ad L R x * ad L R y ^ 2 := by
  have a := congrArg (fun M => ad L R (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ad_neg_2, ad_mul_vec_eq_commutator] at a
  refine smul_right_injective _ (three_ne_zero : (3 : R) ≠ 0) ?_
  simp only [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  linear_combination (norm := noncomm_ring) h * ad L R x - ad L R x * h - a
theorem adjoint_square_mul_eq_neg {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y ^ 2 = -(ad L R y * ad L R x * ad L R y) := by
  linear_combination (norm := noncomm_ring) h * ad L R x * ad L R y - ad L R y * coeff_eq_zero_of_independent_powers h x
variable (L) in
def affine_map_intertwines (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
section
variable {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y)
theorem affine_matrix_mul_vec_self : affine_map_intertwines L y *ᵥ y = y := by
  rw [affine_map_intertwines, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mul_vec_self_1, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem SurjectiveParabolicLieEndomorphism.affine_map_intertwines {g g' : Matrix (Fin n) (Fin n) R} (a : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) : affine_map_intertwines L (g *ᵥ y) = g * affine_map_intertwines L y * g' := by
  have := mul_eq_one_comm.1 e
  simp only [finite_scale_index.L.affine_map_intertwines, a.adjoint_matrix_eq e, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (g * ad L R y * this * ad L R y * g') - e
include h
theorem intertwiner_mul_self : affine_map_intertwines L y * affine_map_intertwines L y = 1 := by
  simp only [affine_map_intertwines, two_smul]
  linear_combination (norm := noncomm_ring) 4 * (ad L R y * h)
theorem affine_map_mul_ad : affine_map_intertwines L y * ad L R y = -ad L R y := by
  simp only [affine_map_intertwines, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem ad_mul_affine_map : ad L R y * affine_map_intertwines L y = -ad L R y := by
  simp only [affine_map_intertwines, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem parabolic_lie_automorphism_affine : SurjectiveParabolicLieEndomorphism L (affine_map_intertwines L y) := fun x => by
  have : ad L R (affine_map_intertwines L y *ᵥ x) = affine_map_intertwines L y * ad L R x * affine_map_intertwines L y := by
    simp only [affine_map_intertwines, add_mulVec, one_mulVec, two_smul, pow_two, ← mulVec_mulVec, ad_add_3, ad_mul_vec_eq_commutator]
    linear_combination (norm := noncomm_ring) -4 * adjoint_square_mul_eq_neg h x
  rw [this, mul_assoc, intertwiner_mul_self h, mul_one]
end
theorem ad_complexification (x : Fin n → ℝ) : ad L ℂ (block_mem_lie_algebra_iff x) = (ad L ℝ x).map ofReal := by
  ext p q; simp [ad, block_mem_lie_algebra_iff, Matrix.sum_apply]
theorem complexify_mul_vec_1 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : block_mem_lie_algebra_iff (A *ᵥ x) = A.map ofReal *ᵥ block_mem_lie_algebra_iff x := by
  ext i; simp [block_mem_lie_algebra_iff, mulVec, dotProduct]
theorem complex_filtration_equals_real_image : scaled_mul_mem_filtration L ℂ = (scaled_mul_mem_filtration L ℝ).map ofReal := by ext i j; simp [scaled_mul_mem_filtration]
theorem ad_cube_eq_neg {y : Fin n → ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) : ad L ℂ (block_mem_lie_algebra_iff y) ^ 3 = -ad L ℂ (block_mem_lie_algebra_iff y) := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [map_pow, map_neg] at this
  rw [ad_complexification]; exact this
theorem SurjectiveParabolicLieEndomorphism.homogeneous_system_of_integral_extension {g g' : Matrix (Fin n) (Fin n) ℝ} (a : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) {y : Fin n → ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) : g *ᵥ y ∈ homogeneous_system_of_integral_extension L := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.adjoint_matrix_eq e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(finite_scale_index.scaled_mul_mem_filtration L ℝ * finite_scale_index.L.affine_map_intertwines L y) * g').PosDef at this
    change (-(finite_scale_index.scaled_mul_mem_filtration L ℝ * finite_scale_index.L.affine_map_intertwines L (g *ᵥ y))).PosDef
    convert this using 1
    rw [a.affine_map_intertwines e]
    linear_combination (norm := noncomm_ring) (a.exi_104 e).scaled_mul_mem_filtration e' * g * finite_scale_index.L.affine_map_intertwines L y * g' - g'ᵀ * finite_scale_index.scaled_mul_mem_filtration L ℝ * e' * finite_scale_index.L.affine_map_intertwines L y * g'

end finite_scale_index.L
