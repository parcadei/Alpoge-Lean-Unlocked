import P.GradedFractionGenerators_M58596
import P.MemOfCoordinateExtension_M00794
import P.ExistsIntegralCommutatorExpansion_M49511
import P.PowerBasisDifferentBound_M94213

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Sym_100.B
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR congruent_at_prime coefficientNorm_1 nondegenerate_matrix_conditions exponential_coordinate_list)
variable {g n : ℕ}
section
variable {R : Type} [CommRing R]
theorem exists_complex_absolute_value {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B :=
  exists_endomorphism_of_transcendence_basis fun _ v => congrArg _ (h v)
def exists_integral_adjoint_separator : (power_series_order_ideal g → R) →ₗ[R] (power_series_order_ideal g → R) →ₗ[R] R := Matrix.toBilin' (J (Fin g) R)
theorem characteristic_locus_eq_local_eval (u v : power_series_order_ideal g → R) : exists_integral_adjoint_separator u v = u ⬝ᵥ J (Fin g) R *ᵥ v := toBilin'_apply' _ u v
theorem separator_skew (u v : power_series_order_ideal g → R) : exists_integral_adjoint_separator u v = -exists_integral_adjoint_separator v u := by
  rw [characteristic_locus_eq_local_eval, characteristic_locus_eq_local_eval, dotProduct_mulVec u, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem symplectic_pairing_eq_dot_difference (u v : power_series_order_ideal g → R) : exists_integral_adjoint_separator u (J (Fin g) R *ᵥ v) = -(u ⬝ᵥ v) := by
  rw [characteristic_locus_eq_local_eval, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, dotProduct_neg]
theorem exists_graded_valuation_bounds {A : upper_half_plane_relation g R} : PlaceSpecialization A ↔ ∀ u v, exists_integral_adjoint_separator (A *ᵥ u) v = -exists_integral_adjoint_separator u (A *ᵥ v) := by
  have e : ∀ u v, u ⬝ᵥ (Aᵀ * J (Fin g) R + J (Fin g) R * A) *ᵥ v = exists_integral_adjoint_separator (A *ᵥ u) v + exists_integral_adjoint_separator u (A *ᵥ v) := fun u v => by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose, characteristic_locus_eq_local_eval, characteristic_locus_eq_local_eval]
  exact ⟨fun h u v => eq_neg_of_add_eq_zero_left (by rw [← e, h, zero_mulVec, dotProduct_zero]),
    fun h => exists_endomorphism_of_transcendence_basis fun u v => by rw [e, h, neg_add_cancel, zero_mulVec, dotProduct_zero]⟩
variable (g R) in
def matrix_subspace_2 : Submodule R (upper_half_plane_relation g R) where
  carrier := {A | PlaceSpecialization A}
  add_mem' := fun {A B} (a : PlaceSpecialization A) (b : PlaceSpecialization B) => show PlaceSpecialization (A + B) by
    unfold PlaceSpecialization at *; rw [transpose_add]; linear_combination (norm := noncomm_ring) a + b
  zero_mem' := show PlaceSpecialization 0 by simp [PlaceSpecialization]
  smul_mem' := fun c A (a : PlaceSpecialization A) => show PlaceSpecialization (c • A) by
    unfold PlaceSpecialization at *; rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
theorem commutator_mem_chart {A B : upper_half_plane_relation g R} (a : PlaceSpecialization A) (b : PlaceSpecialization B) : PlaceSpecialization (A * B - B * A) := by
  unfold PlaceSpecialization at *
  rw [transpose_sub, transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) Bᵀ * a - Aᵀ * b + a * B - b * A
theorem symplectic_mul_transpose_eq_neg : PlaceSpecialization (J (Fin g) R) := by rw [PlaceSpecialization, J_transpose, neg_mul, neg_add_cancel]
theorem finite_span_of_bounded_images {S : Type} [CommRing S] (f : R →+* S) {A : upper_half_plane_relation g R} (a : PlaceSpecialization A) : PlaceSpecialization (A.map f) := by
  have := congrArg f.mapMatrix a
  rw [map_add, map_mul, map_mul, map_zero] at this
  have e : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  rwa [e] at this
theorem vec_mul_vec_mul_vec (u v w : power_series_order_ideal g → R) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := funext fun i => by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
def sq_le_sum_norm_pow_sq (u v : power_series_order_ideal g → R) : upper_half_plane_relation g R := (vecMulVec u v + vecMulVec v u) * J (Fin g) R
theorem symmetric_tensor_mul_vec (u v z : power_series_order_ideal g → R) : sq_le_sum_norm_pow_sq u v *ᵥ z = exists_integral_adjoint_separator v z • u + exists_integral_adjoint_separator u z • v := by
  rw [sq_le_sum_norm_pow_sq, ← mulVec_mulVec, add_mulVec, vec_mul_vec_mul_vec, vec_mul_vec_mul_vec, characteristic_locus_eq_local_eval, characteristic_locus_eq_local_eval]
theorem mul_eq_smul_one_comm (u v : power_series_order_ideal g → R) : sq_le_sum_norm_pow_sq u v = sq_le_sum_norm_pow_sq v u := by rw [sq_le_sum_norm_pow_sq, sq_le_sum_norm_pow_sq, add_comm]
theorem pair_place_specialization (u v : power_series_order_ideal g → R) : PlaceSpecialization (sq_le_sum_norm_pow_sq u v) := exists_graded_valuation_bounds.2 fun a b => by
  simp only [symmetric_tensor_mul_vec, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [separator_skew a u, separator_skew a v]; ring
theorem commutator_bilinear_leibniz {A : upper_half_plane_relation g R} (a : PlaceSpecialization A) (u v : power_series_order_ideal g → R) : A * sq_le_sum_norm_pow_sq u v - sq_le_sum_norm_pow_sq u v * A = sq_le_sum_norm_pow_sq (A *ᵥ u) v + sq_le_sum_norm_pow_sq u (A *ᵥ v) :=
  exists_complex_absolute_value fun z => by
    simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, symmetric_tensor_mul_vec, mulVec_add, mulVec_smul, exists_graded_valuation_bounds.1 a]
    module
theorem rank_one_conjugation_formula (u : power_series_order_ideal g → R) (A : upper_half_plane_relation g R) : sq_le_sum_norm_pow_sq u u * A * sq_le_sum_norm_pow_sq u u = (2 * exists_integral_adjoint_separator u (A *ᵥ u)) • sq_le_sum_norm_pow_sq u u := exists_complex_absolute_value fun z => by
  simp only [smul_mulVec, ← mulVec_mulVec, symmetric_tensor_mul_vec, mulVec_add, mulVec_smul, map_add, map_smul, smul_eq_mul]
  module
theorem exists_difference_square_factor (u u' v : power_series_order_ideal g → R) : sq_le_sum_norm_pow_sq (u - u') v = sq_le_sum_norm_pow_sq u v - sq_le_sum_norm_pow_sq u' v := exists_complex_absolute_value fun z => by
  simp only [sub_mulVec, symmetric_tensor_mul_vec, map_sub, LinearMap.sub_apply]; module
theorem rank_one_smul_left (c : R) (u v : power_series_order_ideal g → R) : sq_le_sum_norm_pow_sq (c • u) v = c • sq_le_sum_norm_pow_sq u v := exists_complex_absolute_value fun z => by
  simp only [smul_mulVec, symmetric_tensor_mul_vec, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

variable (R) in
def commute_or_bounded_common_multiple (b : Fin n → upper_half_plane_relation g ℤ) : complex_coordinate_condition n R →ₗ[R] upper_half_plane_relation g R := Fintype.linearCombination R fun i => (b i).map (Int.cast : ℤ → R)
variable {b : Fin n → upper_half_plane_relation g ℤ}
theorem fixed_pair_count (x : complex_coordinate_condition n R) : commute_or_bounded_common_multiple R b x = ∑ i, x i • (b i).map (Int.cast : ℤ → R) := rfl
theorem map_common_multiple {S : Type} [CommRing S] (f : R →+* S) (x : complex_coordinate_condition n R) : (commute_or_bounded_common_multiple R b x).map f = commute_or_bounded_common_multiple S b (f ∘ x) := by
  ext p q; simp [fixed_pair_count, Matrix.sum_apply]
end
structure IntegralLieBracketBasis (L : IntegralLieBracket n) (b : Fin n → upper_half_plane_relation g ℤ) : Prop where
  inj : Function.Injective (commute_or_bounded_common_multiple ℤ b)
  sp : ∀ i, PlaceSpecialization (b i)
  lie_bracket_intertwining : ∀ A, PlaceSpecialization A → ∃ a, commute_or_bounded_common_multiple ℤ b a = A
  lie : ∀ i j, b i * b j - b j * b i = ∑ k, L.c i k j • b k

theorem exists_kernel_vector_or_bounded_multiplier (g : ℕ) : ∃ (n : ℕ) (L : IntegralLieBracket n) (b : Fin n → upper_half_plane_relation g ℤ), IntegralLieBracketBasis L b := by
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ (upper_half_plane_relation g ℤ)) (matrix_subspace_2 g ℤ)
  let b : Fin n → upper_half_plane_relation g ℤ := fun i => (B i).1
  have e : ∀ a, commute_or_bounded_common_multiple ℤ b a = (B.equivFun.symm a).1 := fun a => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]; rfl
  have inj : Function.Injective (commute_or_bounded_common_multiple ℤ b) := fun x y h => B.equivFun.symm.injective (Subtype.ext (by rw [← e, ← e, h]))
  have lie_bracket_intertwining : ∀ A, PlaceSpecialization A → ∃ a, commute_or_bounded_common_multiple ℤ b a = A := fun A a => ⟨B.equivFun ⟨A, a⟩, by rw [e, LinearEquiv.symm_apply_apply]⟩
  choose c hc using fun i j => lie_bracket_intertwining (b i * b j - b j * b i) (commutator_mem_chart (B i).2 (B j).2)
  have z : ∀ x, commute_or_bounded_common_multiple ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, commute_or_bounded_common_multiple ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * commute_or_bounded_common_multiple ℤ b x - commute_or_bounded_common_multiple ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨n, ⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => exists_complex_absolute_value fun x => inj ?_⟩, b, inj, fun i => (B i).2, lie_bracket_intertwining, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring

section
variable {L : IntegralLieBracket n} {b : Fin n → upper_half_plane_relation g ℤ} (h : IntegralLieBracketBasis L b)
include h
section
variable {R : Type} [CommRing R]
theorem IntegralLieBracketBasis.exists_integral_commutator_expansion (x y : complex_coordinate_condition n R) : commute_or_bounded_common_multiple R b (ad L R x *ᵥ y) = commute_or_bounded_common_multiple R b x * commute_or_bounded_common_multiple R b y - commute_or_bounded_common_multiple R b y * commute_or_bounded_common_multiple R b x :=
  Sym_100.B.exists_integral_commutator_expansion _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y
theorem IntegralLieBracketBasis.integral_matrix_over_ring (x : complex_coordinate_condition n R) : PlaceSpecialization (commute_or_bounded_common_multiple R b x) :=
  fixed_pair_count (b := b) x ▸ (matrix_subspace_2 g R).sum_mem fun i _ => (matrix_subspace_2 g R).smul_mem (x i) (finite_span_of_bounded_images (Int.castRingHom R) (h.sp i))
end
theorem IntegralLieBracketBasis.modular_map_injective_of_pos {N : ℕ} (p : 0 < N) : Function.Injective (commute_or_bounded_common_multiple (ZMod N) b) := (injective_iff_map_eq_zero _).2 fun x e => by
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  have : ∀ i j, ∃ c, commute_or_bounded_common_multiple ℤ b a i j = N * c := fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1
    (congrFun₂ ((map_common_multiple (Int.castRingHom (ZMod N)) a).trans ((congrArg _ (funext ha)).trans e)) i j)
  choose B hB using this
  have e' : commute_or_bounded_common_multiple ℤ b a = (N : ℤ) • of B := Matrix.ext hB
  obtain ⟨a', q⟩ := h.lie_bracket_intertwining (of B) (by
    have := h.integral_matrix_over_ring a
    rw [e', PlaceSpecialization, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at this
    exact (smul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 p.ne'))
  rw [← q, ← map_smul] at e'
  ext i
  rw [← ha, h.inj e']
  simp
variable {R : Type} [Field R] [CharZero R]
theorem IntegralLieBracketBasis.common_multiple_map_injective : Function.Injective (commute_or_bounded_common_multiple R b) := by
  have a : LinearIndependent ℤ fun i (p : power_series_order_ideal g × power_series_order_ideal g) => b i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x e =>
    congrFun (h.inj (a₁ := x) (a₂ := 0) (Matrix.ext fun p q => by
      simpa [fixed_pair_count, Matrix.sum_apply, -zsmul_eq_mul] using congrFun e (p, q)))
  refine (injective_iff_map_eq_zero _).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [fixed_pair_count, Matrix.sum_apply] using congrFun (congrFun e p.1) p.2
theorem IntegralLieBracketBasis.exists_specialization_preimage {A : upper_half_plane_relation g R} (a : PlaceSpecialization A) : ∃ x, commute_or_bounded_common_multiple R b x = A := by
  have e : ∀ S : upper_half_plane_relation g R, S - J (Fin g) R * -Sᵀ * J (Fin g) R ∈ (commute_or_bounded_common_multiple R b).range := fun S => by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q u v => simpa only [transpose_add, neg_add, mul_add, add_mul, add_sub_add_comm] using add_mem u v
    | h_std_basis i j x =>
      obtain ⟨c, hc⟩ := h.lie_bracket_intertwining (single i j 1 - J (Fin g) ℤ * -(single i j 1)ᵀ * J (Fin g) ℤ) (by
        have := J_squared (Fin g) ℤ
        rw [PlaceSpecialization, transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose, J_transpose]
        generalize (single i j 1 : upper_half_plane_relation g ℤ)ᵀ = T
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * single i j 1 * this + this * T * J (Fin g) ℤ)
      refine ⟨x • (Int.castRingHom R ∘ c), ?_⟩
      have eventually_eq_of_equal_invariants : (Int.castRingHom R).mapMatrix (J (Fin g) ℤ) = J (Fin g) R := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have s0 : ∀ i j, x • (Int.castRingHom R).mapMatrix (single i j 1 : upper_half_plane_relation g ℤ) = single i j x := fun i j => by
        ext p q; simp [single_apply]
      rw [map_smul, ← map_common_multiple, hc, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, map_neg, eventually_eq_of_equal_invariants, transpose_single,
        transpose_single, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, smul_neg, s0, s0]
  obtain ⟨x, hx⟩ := e A
  refine ⟨(2 : R)⁻¹ • x, ?_⟩
  have := J_squared (Fin g) R
  unfold PlaceSpecialization at a
  rw [map_smul, hx, inv_smul_eq_iff₀ two_ne_zero, two_smul]
  linear_combination (norm := noncomm_ring) J (Fin g) R * a - this * A
end
section
variable {R : Type} [Field R] [CharZero R]
theorem skew_pairing_self_eq_zero (u : power_series_order_ideal g → R) : exists_integral_adjoint_separator u u = 0 := CharZero.eq_neg_self_iff.1 (separator_skew u u)
omit [CharZero R] in
theorem exists_pairing_eq_one {w : power_series_order_ideal g → R} (h : w ≠ 0) : ∃ z, exists_integral_adjoint_separator w z = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨J (Fin g) R *ᵥ Pi.single i (-(w i)⁻¹), by rw [symplectic_pairing_eq_dot_difference, dotProduct_single, mul_neg, neg_neg, mul_inv_cancel₀ hi]⟩
theorem eq_zero_of_weighted_square_eq_zero {r w : power_series_order_ideal g → R} (h : w ≠ 0) (e : sq_le_sum_norm_pow_sq r w = 0) : r = 0 := by
  obtain ⟨z, hz⟩ := exists_pairing_eq_one h
  have a := symmetric_tensor_mul_vec r w z
  rw [e, zero_mulVec, hz, one_smul] at a
  have := congrArg (exists_integral_adjoint_separator · z) a
  simp only [map_zero, map_add, map_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, smul_eq_mul,
    mul_one] at this
  rwa [add_self_eq_zero.1 this.symm, zero_smul, add_zero, eq_comm] at a
theorem ad_annihilates_of_nilpotent_projection {A : upper_half_plane_relation g R} (a : PlaceSpecialization A) (h : ∀ u, u ≠ 0 → A * sq_le_sum_norm_pow_sq u u - sq_le_sum_norm_pow_sq u u * A = 0) : A = 0 := exists_complex_absolute_value fun u => by
  by_cases z : u = 0
  · rw [z, mulVec_zero, mulVec_zero]
  have := h u z
  rw [commutator_bilinear_leibniz a, mul_eq_smul_one_comm u, ← two_smul R] at this
  rw [eq_zero_of_weighted_square_eq_zero z ((smul_eq_zero.1 this).resolve_left two_ne_zero), zero_mulVec]
end

theorem rational_coordinate_cast {b : Fin n → upper_half_plane_relation g ℤ} (a : complex_coordinate_condition n ℤ) : exists_derivation_over_algebraic_extension (commute_or_bounded_common_multiple ℤ b a) = commute_or_bounded_common_multiple ℚ b (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := map_common_multiple (Int.castRingHom ℚ) a
theorem rational_common_multiple_cast {b : Fin n → upper_half_plane_relation g ℤ} (a : complex_coordinate_condition n ℚ) : toR (commute_or_bounded_common_multiple ℚ b a) = commute_or_bounded_common_multiple ℝ b (cartier_operator_of_perfect_field a) := map_common_multiple (Rat.castHom ℝ) a
theorem integral_matrix_transform_injective : Function.Injective (exists_derivation_over_algebraic_extension : upper_half_plane_relation g ℤ → _) := Matrix.map_injective Int.cast_injective
theorem rational_to_real_injective : Function.Injective (toR : upper_half_plane_relation g ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem theta_level_comparison {B : upper_half_plane_relation g ℤ} (h : PlaceSpecialization (exists_derivation_over_algebraic_extension B)) : PlaceSpecialization B := integral_matrix_transform_injective (by
  have e : (Int.castRingHom ℚ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply]
  change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
  rw [map_add, map_mul, map_mul, map_zero, e]
  exact h)
theorem linear_combination_single_one {b : Fin n → upper_half_plane_relation g ℤ} (i : Fin n) : commute_or_bounded_common_multiple ℚ b (Pi.single i 1) = exists_derivation_over_algebraic_extension (b i) :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)
theorem map_rat_cast_int_matrix {R : Type} [Field R] [CharZero R] (B : upper_half_plane_relation g ℤ) : (exists_derivation_over_algebraic_extension B).map (Rat.cast : ℚ → R) = B.map (Int.cast : ℤ → R) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
structure PadicComplexRealization (D : IsHypersurfacePresentation) (b : Fin D.n → upper_half_plane_relation g ℤ) (π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ) : Prop extends IntegralLieBracketBasis D.L b where
  bij : Set.BijOn π (exi_130 g) D.X
  complex_of_rooted_direction_system : ∀ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = (2 : ℝ) • commute_or_bounded_common_multiple ℝ b (π τ)
theorem exists_differential_span_certificate_1 {D : IsHypersurfacePresentation} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {π} (h : hypersurface_coordinate_condition D ρ π) : ∃ b, ρ = commute_or_bounded_common_multiple ℚ b ∧ PadicComplexRealization D b π := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := h
  choose b hb using fun i => (h3 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, e]⟩
  obtain rfl : ρ = commute_or_bounded_common_multiple ℚ b := (Pi.basisFun ℚ _).ext fun i => by rw [Pi.basisFun_apply, hb, linear_combination_single_one]
  refine ⟨b, rfl, ⟨fun x y e => funext fun i => Int.cast_injective (congrFun (h1 (a₁ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) (a₂ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) (by
    rw [← rational_coordinate_cast, ← rational_coordinate_cast, e])) i), fun i => theta_level_comparison ((h2 _).2 ⟨_, hb i⟩), fun A a => ?_, fun i j => integral_matrix_transform_injective ?_⟩, h5,
    fun τ t => (abv_100 τ t).trans (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hb, toR, map_rat_cast_int_matrix]))⟩
  · obtain ⟨x, hx⟩ := (h2 _).1 (finite_span_of_bounded_images (Int.castRingHom ℚ) a)
    obtain ⟨c, rfl⟩ := (h3 x).2 ⟨A, hx⟩
    exact ⟨c, integral_matrix_transform_injective ((rational_coordinate_cast c).trans hx)⟩
  · have := h4 (Pi.single i 1) (Pi.single j 1)
    rw [hb, hb, ← SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul, ← SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul] at this
    refine ((map_sub (Int.castRingHom ℚ).mapMatrix _ _).trans (this.symm.trans (congrArg _ ?_))).trans
      (rational_coordinate_cast (b := b) fun k => D.L.c i k j).symm
    rw [ad_eq_structure_matrix, matrix_to_derivation_polynomial, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl

theorem span_products_eq_prod_span (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (pt : Sym_100.etale_solution_specialization_lift) (on : Sym_100.local_automorphism_compatibility_criterion) : graded_fraction_analytic_growth_condition := fun g => by
  obtain ⟨n, L, b, h⟩ := exists_kernel_vector_or_bounded_multiplier g
  have p0 : ∀ τ, ∃ x, τ ∈ exi_130 g → complex_of_rooted_direction_system τ = (2 : ℝ) • commute_or_bounded_common_multiple ℝ b x := fun τ => by
    by_cases t : τ ∈ exi_130 g
    · obtain ⟨x, hx⟩ := h.exists_specialization_preimage ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : Sym_100.SeparatingFormFamily L (π τ₀) g 0 := ⟨fun i => exists_derivation_over_algebraic_extension (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.common_multiple_map_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => finite_span_of_bounded_images (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, fixed_pair_count]; simp only [map_rat_cast_int_matrix])⟩
  have io : ∀ x, c.mul_vec_mem_ideal x = (2 : ℝ) • commute_or_bounded_common_multiple ℝ b x := fun x => by
    rw [translation_cocycle_identity, residue_element_eq_sum, Fin.sum_univ_zero, add_zero, coordinate_map_eq_sum, fixed_pair_count]; simp only [c, map_rat_cast_int_matrix]
  have exists_invariant_of_bounded_degree : ∀ τ ∈ exi_130 g, c.LocalAutomorphismCompatibility τ (π τ) := fun τ t => local_automorphism_compatibility_of_eq c l1 t ((hπ τ t).trans (io _).symm)
  have o := exists_invariant_of_bounded_degree _ t₀
  have m : π τ₀ ∈ homogeneous_system_of_integral_extension L := open Sym_100.SymplecticSubspaces in
    ⟨mem_of_coordinate_extension c (local_matrix_sq_neg_one l1 o), .of_dotProduct_mulVec_pos (norm_pairing_le_of_orthogonal scaled_mul_mem_filtration_transpose (ad_skew_adjoint_1 _)) fun y frame_residual => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, ← trace_neg, ← mul_neg]
      refine trace_transpose_mul_pos_1 (neg_intertwiner_pos_def l1 exists_affine_fourth_power_repr o) ?_ fun e => frame_residual (h.common_multiple_map_injective ((ad_annihilates_of_nilpotent_projection (h.integral_matrix_over_ring y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := adjoint_skew_identity c y
        have b := matrix_transform_intertwines c (local_matrix_sq_neg_one l1 o) y
        change _ = _ * -ad L ℝ (exists_rational_intertwiner_of_weight_vanishing L _ *ᵥ y)
        generalize ad L ℝ (exists_rational_intertwiner_of_weight_vanishing L _ *ᵥ y) = E at *
        generalize exists_rational_intertwiner_of_weight_vanishing L _ = θ at *
        linear_combination (norm := noncomm_ring) aeval_mem_span_of_quotient_span c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.exists_specialization_preimage (pair_place_specialization u u)
        rw [← hx, ← h.exists_integral_commutator_expansion, e, zero_mulVec, map_zero]⟩
  refine ⟨⟨n, L, π τ₀, m⟩, commute_or_bounded_common_multiple ℚ b, π, h.common_multiple_map_injective, fun A => ⟨h.exists_specialization_preimage, fun ⟨x, e⟩ => e ▸ h.integral_matrix_over_ring x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (rational_coordinate_cast c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.exists_integral_commutator_expansion,
    ⟨fun τ t => Sym_100.SymplecticSubspaces.mem_substitution_of_local_compatibility pt m (exists_invariant_of_bounded_degree τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [linear_combination_single_one, toR, map_rat_cast_int_matrix]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.lie_bracket_intertwining B (theta_level_comparison (e ▸ h.integral_matrix_over_ring a))
    exact ⟨c, h.common_multiple_map_injective (e.trans (rational_coordinate_cast c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, mul_vec_injective c ((exists_invariant_of_bounded_degree τ o.1.1).2.symm.trans o.2)⟩

end finite_scale_index.fib_100.coordinate_neighborhood
