import P.GradedFractionGenerators_M58596
import P.OneMatrixAction_M12715
import P.MatrixBoundsOfEntrywiseApprox_M73508

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100
open Matrix Module finite_scale_index.L
variable {n m k N : ℕ}

open TensorProduct in
theorem exists_column_choice_for_det_product (B : Type) [CommRing B] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (f : B →+* A),
    ∀ b, f b = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ d • b = 0 :=
  ⟨ℚ ⊗[ℤ] B, inferInstance, inferInstance, (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B).toRingHom, fun _ =>
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ B 1)).trans
      ⟨fun ⟨s, h⟩ => ⟨s, nonZeroDivisors.coe_ne_zero s, h⟩, fun ⟨d, a, h⟩ => ⟨⟨d, mem_nonZeroDivisors_of_ne_zero a⟩, h⟩⟩⟩
structure SequenceAlgebraTarget where
  A : Type
  [r : CommRing A]
  [a : Algebra ℚ A]
  h : (ℕ → ℤ) →+* A
  z : ∀ x, h x = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ d * x N
theorem sequence_algebra_target_nonempty : Nonempty SequenceAlgebraTarget := by
  obtain ⟨A, _, _, f, h⟩ := exists_column_choice_for_det_product (∀ N : ℕ+, ZMod N)
  refine ⟨⟨A, f.comp (Pi.ringHom fun N : ℕ+ => (Int.castRingHom (ZMod N)).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) N)), fun x =>
    (h _).trans (exists_congr fun d => and_congr_right fun _ => ?_)⟩⟩
  have e : ∀ N : ℕ, d • (x N : ZMod N) = 0 ↔ (N : ℤ) ∣ d * x N := fun N => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, zsmul_eq_mul]
  exact ⟨fun a N p => (e N).1 (congrFun a ⟨N, p⟩), fun a => funext fun N => (e N).2 (a N N.2)⟩
def period_map_absolute_value_bound : Type := sequence_algebra_target_nonempty.some.A
instance : CommRing period_map_absolute_value_bound := sequence_algebra_target_nonempty.some.r
instance : Algebra ℚ period_map_absolute_value_bound := sequence_algebra_target_nonempty.some.a
def hat : (ℕ → ℤ) →+* period_map_absolute_value_bound := sequence_algebra_target_nonempty.some.h
theorem map_zeta_ratio_inv_action (x : ℕ → ℤ) (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ x N) : hat x = 0 :=
  (sequence_algebra_target_nonempty.some.z x).2 ⟨1, one_ne_zero, fun N p => (h N p).mul_left 1⟩
theorem determinant_product_equations_of_fintype (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') (h : hat x = 0) (N : ℕ) (p : 0 < N) :
    (N : ℤ) ∣ x N := by
  obtain ⟨d, a, h⟩ := (sequence_algebra_target_nonempty.some.z x).1 h
  have q := Nat.mul_pos (Int.natAbs_pos.2 a) p
  have e : d * N ∣ ((d.natAbs * N : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  simpa using dvd_add (c N _ q (Dvd.intro_left _ rfl)) ((mul_dvd_mul_iff_left a).1 (e.trans (h _ q)))
instance : Nontrivial period_map_absolute_value_bound := ⟨1, 0, fun h =>
  absurd (show (2 : ℤ) ∣ 1 from determinant_product_equations_of_fintype 1 (fun _ _ _ _ => by simp) ((map_one hat).trans h) 2 two_pos) (by decide)⟩
theorem hat_const_int (a : ℤ) : hat (fun _ => a) = algebraMap ℚ period_map_absolute_value_bound a := (map_intCast hat a).trans (map_intCast _ a).symm

abbrev InvolutionPreservingRepresentation (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev pairing_condition_of_abs_det_le (A : InvolutionPreservingRepresentation m n ℤ) : InvolutionPreservingRepresentation m n ℚ := A.map (Int.cast : ℤ → ℚ)
section
variable {A B C : InvolutionPreservingRepresentation m n ℤ}
theorem local_conjugacy_of_period_lattice : ConjugatePeriodLattice N A B ↔ A.map (Int.castRingHom (ZMod N)) = B.map (Int.castRingHom (ZMod N)) :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
theorem conjugate_period_lattice_refl : ConjugatePeriodLattice N A A := local_conjugacy_of_period_lattice.2 rfl
theorem is_symm_congr (h : ConjugatePeriodLattice N A B) : ConjugatePeriodLattice N B A := local_conjugacy_of_period_lattice.2 (local_conjugacy_of_period_lattice.1 h).symm
theorem conjugate_period_lattice_trans (h : ConjugatePeriodLattice N A B) (h' : ConjugatePeriodLattice N B C) : ConjugatePeriodLattice N A C := local_conjugacy_of_period_lattice.2 ((local_conjugacy_of_period_lattice.1 h).trans (local_conjugacy_of_period_lattice.1 h'))
theorem conjugate_period_lattice_mul {A' B' : InvolutionPreservingRepresentation n k ℤ} (h : ConjugatePeriodLattice N A B) (h' : ConjugatePeriodLattice N A' B') : ConjugatePeriodLattice N (A * A') (B * B') := local_conjugacy_of_period_lattice.2 (by
  rw [Matrix.map_mul, Matrix.map_mul, local_conjugacy_of_period_lattice.1 h, local_conjugacy_of_period_lattice.1 h'])
theorem conjugate_period_lattice_of_dvd_1 {N' : ℕ} (d : N ∣ N') (h : ConjugatePeriodLattice N' A B) : ConjugatePeriodLattice N A B := fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem dvd_mul_vec_sub_1 (h : ConjugatePeriodLattice N A B) (a : complex_coordinate_condition n ℤ) (i : Fin m) : (N : ℤ) ∣ (A *ᵥ a - B *ᵥ a) i := by
  rw [← sub_mulVec, mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (h i j).mul_right _
end
def representation_sequence_condition (u : ℕ → InvolutionPreservingRepresentation m n ℤ) : Prop := ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N')
def rational_matrix_bound_base (u : ℕ → InvolutionPreservingRepresentation m n ℤ) : InvolutionPreservingRepresentation m n period_map_absolute_value_bound := (Matrix.of fun i j N => u N i j).map hat
def wed_100 (x : ℕ → complex_coordinate_condition n ℤ) : complex_coordinate_condition n period_map_absolute_value_bound := hat ∘ fun i N => x N i
def map_mod_principal : InvolutionPreservingRepresentation m n ℚ →ₗ[ℚ] InvolutionPreservingRepresentation m n period_map_absolute_value_bound := (Algebra.linearMap ℚ period_map_absolute_value_bound).mapMatrix
def skew_adjoint_of_hermitian_contraction : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition n period_map_absolute_value_bound := (Algebra.linearMap ℚ period_map_absolute_value_bound).compLeft (Fin n)
variable {u v : ℕ → InvolutionPreservingRepresentation m n ℤ}
theorem representation_sequence_condition.const (A : InvolutionPreservingRepresentation m n ℤ) : representation_sequence_condition fun _ => A := fun _ _ _ _ => conjugate_period_lattice_refl
theorem representation_sequence_condition.mul {w : ℕ → InvolutionPreservingRepresentation n k ℤ} (a : representation_sequence_condition u) (b : representation_sequence_condition w) : representation_sequence_condition fun N => u N * w N :=
  fun N N' p d => conjugate_period_lattice_mul (a N N' p d) (b N N' p d)
theorem representation_sequence_condition.fg_adjoin_and_is_transcendence_basis (a : representation_sequence_condition u) (b : representation_sequence_condition v) : representation_sequence_condition fun N => u N - v N := fun N N' p d i j => by
  have := dvd_sub (a N N' p d i j) (b N N' p d i j)
  rwa [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm] at this
theorem surjective_intertwiner_comp_automorphism (u : ℕ → InvolutionPreservingRepresentation m n ℤ) (w : ℕ → InvolutionPreservingRepresentation n k ℤ) : rational_matrix_bound_base (fun N => u N * w N) = rational_matrix_bound_base u * rational_matrix_bound_base w := by
  rw [rational_matrix_bound_base, rational_matrix_bound_base, rational_matrix_bound_base, ← Matrix.map_mul]; congr 1; ext i j N; simp [mul_apply]
theorem matrix_bound_map_sub (u v : ℕ → InvolutionPreservingRepresentation m n ℤ) : rational_matrix_bound_base (fun N => u N - v N) = rational_matrix_bound_base u - rational_matrix_bound_base v :=
  Matrix.ext fun i j => map_sub hat (fun N => u N i j) fun N => v N i j
theorem parabolic_lie_automorphism_transform (A : InvolutionPreservingRepresentation m n ℤ) : rational_matrix_bound_base (fun _ => A) = map_mod_principal (pairing_condition_of_abs_det_le A) := Matrix.ext fun i j => hat_const_int (A i j)
theorem map_ad_mul_transform (h : ∀ N, 0 < N → ConjugatePeriodLattice N (u N) (v N)) : rational_matrix_bound_base u = rational_matrix_bound_base v :=
  sub_eq_zero.1 ((matrix_bound_map_sub u v).symm.trans (Matrix.ext fun i j => map_zeta_ratio_inv_action _ fun N p => h N p i j))
theorem conjugate_period_lattice_iff_local (a : representation_sequence_condition u) (b : representation_sequence_condition v) : (∀ N, 0 < N → ConjugatePeriodLattice N (u N) (v N)) ↔ rational_matrix_bound_base u = rational_matrix_bound_base v :=
  ⟨map_ad_mul_transform, fun h N p i j => determinant_product_equations_of_fintype (fun N => (u N - v N) i j) (fun N N' p d => a.fg_adjoin_and_is_transcendence_basis b N N' p d i j)
    (congrFun₂ ((matrix_bound_map_sub u v).trans (sub_eq_zero.2 h)) i j) N p⟩
theorem matrix_limit_mul_vec (u : ℕ → InvolutionPreservingRepresentation m n ℤ) (x : ℕ → complex_coordinate_condition n ℤ) : wed_100 (fun N => u N *ᵥ x N) = rational_matrix_bound_base u *ᵥ wed_100 x := funext fun i => by
  refine .trans (congrArg hat ?_) (hat.map_mulVec (Matrix.of fun i j N => u N i j) (fun j N => x N j) i)
  ext N; simp [mulVec, dotProduct]
theorem constant_sequence_embedding (a : complex_coordinate_condition n ℤ) : wed_100 (fun _ => a) = skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := funext fun i => hat_const_int (a i)
theorem limit_eq_of_coordinate_congruence {x y : ℕ → complex_coordinate_condition n ℤ} (h : ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (x N - y N) i) : wed_100 x = wed_100 y := funext fun i =>
  sub_eq_zero.1 ((map_sub hat (fun N => x N i) fun N => y N i).symm.trans (map_zeta_ratio_inv_action _ fun N p => h N p i))
theorem residue_transform_compatibility (c : representation_sequence_condition u) {a : complex_coordinate_condition n ℤ} {b : complex_coordinate_condition m ℤ} :
    (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i) ↔ rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) := by
  rw [← constant_sequence_embedding, ← constant_sequence_embedding, ← matrix_limit_mul_vec]
  exact ⟨limit_eq_of_coordinate_congruence, fun h N p i => determinant_product_equations_of_fintype (fun N => (u N *ᵥ a - b) i) (fun N N' p d => by simpa using dvd_mul_vec_sub_1 (c N N' p d) a i)
    ((map_sub hat (fun N => (u N *ᵥ a) i) fun _ => b i).trans (sub_eq_zero.2 (congrFun h i))) N p⟩
theorem aeval_complex_zero_iff : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (0 : complex_coordinate_condition n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem integer_matrix_map_injective : Function.Injective (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : complex_coordinate_condition n ℤ → _) := fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)
theorem int_mul_vec_cast_rat (A : InvolutionPreservingRepresentation m n ℤ) (a : complex_coordinate_condition n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ a) = pairing_condition_of_abs_det_le A *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem adjoint_residue_eq_zero (c : representation_sequence_condition u) {a : complex_coordinate_condition n ℤ} : (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a) i) ↔ rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0 := by
  have := residue_transform_compatibility c (a := a) (b := 0)
  simpa only [sub_zero, aeval_complex_zero_iff, map_zero] using this
theorem map_mod_principal_mul (α : InvolutionPreservingRepresentation m n ℚ) (β : InvolutionPreservingRepresentation n k ℚ) : map_mod_principal (α * β) = map_mod_principal α * map_mod_principal β := Matrix.map_mul (f := algebraMap ℚ period_map_absolute_value_bound)
theorem map_rat_matrix_one : map_mod_principal (1 : transform_compatible n ℚ) = 1 := Matrix.map_one _ (map_zero (algebraMap ℚ period_map_absolute_value_bound)) (map_one (algebraMap ℚ period_map_absolute_value_bound))
theorem assemble_one_eq_one : rational_matrix_bound_base (fun _ => (1 : transform_compatible n ℤ)) = 1 := by rw [parabolic_lie_automorphism_transform, pairing_condition_of_abs_det_le, Matrix.map_one _ Int.cast_zero Int.cast_one, map_rat_matrix_one]
theorem skew_adjoint_equivariant (α : InvolutionPreservingRepresentation m n ℚ) (x : complex_coordinate_condition n ℚ) : map_mod_principal α *ᵥ skew_adjoint_of_hermitian_contraction x = skew_adjoint_of_hermitian_contraction (α *ᵥ x) :=
  funext fun i => ((algebraMap ℚ period_map_absolute_value_bound).map_mulVec α x i).symm
theorem modulus_inj : Function.Injective (skew_adjoint_of_hermitian_contraction : complex_coordinate_condition n ℚ → complex_coordinate_condition n period_map_absolute_value_bound) :=
  fun _ _ h => funext fun i => (algebraMap ℚ period_map_absolute_value_bound).injective (congrFun h i)
theorem rational_matrix_cast_injective : Function.Injective (map_mod_principal : InvolutionPreservingRepresentation m n ℚ → InvolutionPreservingRepresentation m n period_map_absolute_value_bound) :=
  fun _ _ h => Matrix.ext fun i j => (algebraMap ℚ period_map_absolute_value_bound).injective (congrFun₂ h i j)
theorem retract_single (j : Fin n) : skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [skew_adjoint_of_hermitian_contraction, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, h]
theorem integral_of_prime_tests (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') {q : ℚ} (h : hat x = algebraMap ℚ period_map_absolute_value_bound q) :
    ∃ z : ℤ, q = z := by
  have e : hat ((fun _ => (q.den : ℤ)) * x - fun _ => q.num) = 0 := by
    rw [map_sub, map_mul, hat_const_int, hat_const_int, h, ← map_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num, sub_self]
  obtain ⟨z, a⟩ := determinant_product_equations_of_fintype _ (fun N N' p d => by simpa [mul_sub] using (c N N' p d).mul_left (q.den : ℤ)) e q.den q.den_pos
  refine ⟨x q.den - z, mul_right_cancel₀ (Nat.cast_ne_zero.2 q.den_nz) ?_⟩
  have : (q.den : ℚ) * x q.den - q.num = q.den * z := by exact_mod_cast (show (q.den : ℤ) * x q.den - q.num = q.den * z from a)
  rw [Rat.mul_den_eq_num]; push_cast; linear_combination -this
theorem exists_integral_matrix_lift (c : representation_sequence_condition u) {β : InvolutionPreservingRepresentation m n ℚ} (h : rational_matrix_bound_base u = map_mod_principal β) : ∃ B, β = pairing_condition_of_abs_det_le B := by
  choose B e using fun i j => integral_of_prime_tests (fun N => u N i j) (fun N N' p d => c N N' p d i j) (q := β i j) (congrFun₂ h i j)
  exact ⟨Matrix.of B, Matrix.ext e⟩
theorem integral_preimage_of_representation (c : representation_sequence_condition u) {a : complex_coordinate_condition n ℤ} {b : complex_coordinate_condition m ℚ} (h : rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = skew_adjoint_of_hermitian_contraction b) : ∃ B, b = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero B := by
  rw [← constant_sequence_embedding, ← matrix_limit_mul_vec] at h
  choose B e using fun i => integral_of_prime_tests (fun N => (u N *ᵥ a) i) (fun N N' p d => dvd_mul_vec_sub_1 (c N N' p d) a i) (q := b i) (congrFun h i)
  exact ⟨B, funext e⟩
theorem analytic_growth_of_local_bounds {M : Type} [AddCommGroup M] [Module ℚ M] {d : ℕ} (h : 0 < d) {x y : M} : (d : ℚ) • x = (d : ℚ) • y ↔ x = y :=
  (Nat.cast_ne_zero.2 h.ne').isUnit.smul_left_cancel
theorem exists_common_denominator_pair (x : complex_coordinate_condition n ℚ) (x' : complex_coordinate_condition m ℚ) : ∃ (d : ℕ) (A : complex_coordinate_condition n ℤ) (A' : complex_coordinate_condition m ℤ), 0 < d ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = (d : ℚ) • x ∧
    prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A' = (d : ℚ) • x' := by
  obtain ⟨d, p, r, h⟩ := SiegelGeometry.scaled_corrections_mem_valuation_subring.exists_common_matrix_denominator (Sum.elim x x')
  exact ⟨d, r ∘ .inl, r ∘ .inr, p, funext fun i => (h (.inl i)).symm, funext fun i => (h (.inr i)).symm⟩
theorem exists_common_positive_denominator (α β : InvolutionPreservingRepresentation m n ℚ) : ∃ (d : ℕ) (A B : InvolutionPreservingRepresentation m n ℤ), 0 < d ∧ pairing_condition_of_abs_det_le A = (d : ℚ) • α ∧ pairing_condition_of_abs_det_le B = (d : ℚ) • β := by
  obtain ⟨d, p, r, h⟩ := SiegelGeometry.scaled_corrections_mem_valuation_subring.exists_common_matrix_denominator (Sum.elim (fun p : Fin m × Fin n => α p.1 p.2) fun p : Fin m × Fin n => β p.1 p.2)
  exact ⟨d, of fun i j => r (.inl (i, j)), of fun i j => r (.inr (i, j)), p, Matrix.ext fun i j => (h (.inl (i, j))).symm,
    Matrix.ext fun i j => (h (.inr (i, j))).symm⟩

end finite_scale_index.fib_100
