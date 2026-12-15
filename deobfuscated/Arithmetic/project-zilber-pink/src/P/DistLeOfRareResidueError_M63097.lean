import P.ExistsMonicDivisionDegreeBound_M61512
import P.IntegerMatrixCertificateSpec_M43568

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E.comm_ring_condition
open Matrix Filter Topology IsUltrametricDist finite_scale_index.L
open finite_scale_index.R (pair_indexed_matrix map_lie_automorphism_iff)
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)
open scoped Kronecker
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {S : Subring R} {ι κ μ : Type}
variable (S) in
def GeneratedFunctionAlgebra (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ S
theorem GeneratedFunctionAlgebra.mul [Fintype κ] {A : Matrix ι κ R} {B : Matrix κ μ R} (h : GeneratedFunctionAlgebra S A) (h' : GeneratedFunctionAlgebra S B) : GeneratedFunctionAlgebra S (A * B) := fun i j =>
  S.sum_mem fun k _ => S.mul_mem (h i k) (h' k j)
theorem GeneratedFunctionAlgebra.trdeg_of_independent_coordinate_polynomials {A : Matrix ι κ R} (h : GeneratedFunctionAlgebra S A) : GeneratedFunctionAlgebra S Aᵀ := fun i j => h j i
theorem GeneratedFunctionAlgebra.smul {A : Matrix ι κ R} (h : GeneratedFunctionAlgebra S A) {c : R} (m : c ∈ S) : GeneratedFunctionAlgebra S (c • A) := fun i j => S.mul_mem m (h i j)
theorem GeneratedFunctionAlgebra.int (A : Matrix ι κ ℤ) : GeneratedFunctionAlgebra S (A.map (Int.cast : ℤ → R)) := fun _ _ => intCast_mem S _
variable (R) in
abbrev local_parameter : transform_compatible n ℤ →+* transform_compatible n R := (Int.castRingHom R).mapMatrix
theorem local_parameter_nsmul_1 (d : ℤ) (A : transform_compatible n ℤ) : local_parameter R (d • A) = (d : R) • local_parameter R A :=
  (map_zsmul _ d A).trans (Int.cast_smul_eq_zsmul R d _).symm
variable (L) in
def exists_limit_polynomial_system (T : complex_coordinate_condition n ℤ) (e e' : transform_compatible n R) : (Fin n × Fin n × Fin n) ⊕ Fin n → R :=
  Sum.elim (fun p => (e' * pair_indexed_matrix L R * (e ⊗ₖ e)) p.1 p.2) (e' *ᵥ fun i => (T i : R))
variable {T : complex_coordinate_condition n ℤ} {e e' g g' : transform_compatible n R}
theorem limit_polynomial_mem_algebra (h : GeneratedFunctionAlgebra S e) (h' : GeneratedFunctionAlgebra S e') (p) : exists_limit_polynomial_system L T e e' p ∈ S := by
  rcases p with p | p
  · exact ((h'.mul (B := pair_indexed_matrix L R) fun _ _ => intCast_mem S _).mul (B := e ⊗ₖ e) fun _ _ => S.mul_mem (h _ _) (h _ _)) _ _
  · show ∑ k, e' p k * (T k : R) ∈ S
    exact S.sum_mem fun k _ => S.mul_mem (h' p k) (intCast_mem S _)
theorem limit_system_map_matrix (f : R →+* R') (p) : f (exists_limit_polynomial_system L T e e' p) = exists_limit_polynomial_system L T (f.mapMatrix e) (f.mapMatrix e') p := by
  rcases p with p | p <;> simp [exists_limit_polynomial_system, mul_apply, pair_indexed_matrix, mulVec, dotProduct]
theorem limit_system_invariant (a : SurjectiveParabolicLieEndomorphism L g) (i : g' * g = 1) (t : (g *ᵥ fun i => (T i : R)) = fun i => (T i : R)) :
    exists_limit_polynomial_system L T (g * e) (e' * g') = exists_limit_polynomial_system L T e e' := by
  have t' : (g' *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
    conv_lhs => rw [← t, mulVec_mulVec, i, one_mulVec]
  rw [exists_limit_polynomial_system, exists_limit_polynomial_system, mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (e' * g'), ← map_lie_automorphism_iff.1 a, ← Matrix.mul_assoc,
    Matrix.mul_assoc e' g', i, Matrix.mul_one, ← mulVec_mulVec, t']
theorem exists_parabolic_map_fixing_vector (i : e * e' = 1) (i' : g * g' = 1) (h : exists_limit_polynomial_system L T e e' = exists_limit_polynomial_system L T g g') :
    SurjectiveParabolicLieEndomorphism L (g * e') ∧ ((g * e') *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
  have h1 : e' * pair_indexed_matrix L R * (e ⊗ₖ e) = g' * pair_indexed_matrix L R * (g ⊗ₖ g) := Matrix.ext fun p q => congrFun h (.inl (p, q))
  have h2 : (e' *ᵥ fun i => (T i : R)) = g' *ᵥ fun i => (T i : R) := funext fun p => congrFun h (.inr p)
  refine ⟨map_lie_automorphism_iff.2 ?_, by rw [← mulVec_mulVec, h2, mulVec_mulVec, i', one_mulVec]⟩
  have h3 := congrArg (fun X => g * (X * (e' ⊗ₖ e'))) h1
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, i, one_kronecker_one, Matrix.mul_one] at h3
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, i', Matrix.one_mul]
theorem parabolic_automorphism_map (f : R →+* R') (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (f.mapMatrix g) := map_lie_automorphism_iff.2 (by
  ext k p; simpa [mul_apply, pair_indexed_matrix] using congrArg f (congrFun (congrFun (map_lie_automorphism_iff.1 h) k) p))
theorem parabolic_lie_automorphism_pow (h : SurjectiveParabolicLieEndomorphism L g) (k : ℕ) : SurjectiveParabolicLieEndomorphism L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem fixed_ideal_epsilon_pow {x : complex_coordinate_condition n R} (h : g *ᵥ x = x) (k : ℕ) : g ^ k *ᵥ x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
theorem inv_pow' {Q : transform_compatible n R} (h : gᵀ * Q * g = Q) (k : ℕ) : (g ^ k)ᵀ * Q * g ^ k = Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, transpose_mul, ← mul_assoc, mul_assoc gᵀ, mul_assoc gᵀ, ih, h]
end

theorem exists_bounded_lattice_generators_1 (X : transform_compatible n ℤ) {d : ℤ} (h : d ≠ 0) : ∃ E P P' R S : transform_compatible n ℤ, E = X * P + d • P' ∧ X = E * R ∧ d • 1 = E * S := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (complex_coordinate_condition n ℤ), ∀ x, x ∈ N ↔ ∃ a b, x = X *ᵥ a + d • b :=
    ⟨LinearMap.range (X.mulVecLin.coprod (d • LinearMap.id)), fun x =>
      ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e.symm.trans (by simp)⟩, fun ⟨a, b, e⟩ => ⟨(a, b), by simp [e]⟩⟩⟩
  have r : Module.finrank ℤ N = n := by
    refine le_antisymm (N.finrank_le.trans_eq (by simp)) (le_of_eq_of_le (by simp) (LinearMap.finrank_le_finrank_of_injective
      (f := (d • (LinearMap.id : complex_coordinate_condition n ℤ →ₗ[ℤ] complex_coordinate_condition n ℤ)).codRestrict N fun x => (hN _).2 ⟨0, x, by simp⟩) fun x y e => ?_))
    exact smul_right_injective _ h (congrArg Subtype.val e)
  let b := Module.finBasisOfFinrankEq ℤ N r
  have k : ∀ Y : transform_compatible n ℤ, (∀ j, (fun i => Y i j) ∈ N) → ∃ R, Y = (of fun i j => (b j).1 i) * R := fun Y m =>
    ⟨of fun i j => b.repr ⟨_, m j⟩ i, Matrix.ext fun i j => by
      have := congrArg (LinearMap.proj i ∘ₗ N.subtype) (b.sum_repr ⟨_, m j⟩)
      rw [map_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm (b.repr ⟨_, m j⟩ k) ((b k).1 i))⟩
  obtain ⟨R, hR⟩ := k X fun j => (hN _).2 ⟨Pi.single j 1, 0, by ext i; simp⟩
  obtain ⟨S, hS⟩ := k (d • 1) fun j => (hN _).2 ⟨0, Pi.single j 1, by ext i; simp [one_apply, Pi.single_apply]⟩
  choose p p' hp using fun j => (hN _).1 (b j).2
  exact ⟨_, of fun i j => p j i, of fun i j => p' j i, R, S, Matrix.ext fun i j => congrFun (hp j) i, hR, hS⟩

variable (l) in
def lie_functional_bound : Subring ℚ where
  carrier := {x | ∃ (j : ℕ) (z : ℤ), (l : ℚ) ^ j * x = z}
  mul_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', z * z', by push_cast; rw [← e, ← e']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', l ^ j' * z + l ^ j * z', by push_cast; rw [← e, ← e']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, z, e⟩
    exact ⟨j, -z, by push_cast; rw [← e]; ring⟩

def AnalyticParametrization : Subring (ℕ → ℚ) where
  carrier := {f | ∃ C : ℝ, ∀ k, |(f k : ℝ)| ≤ C}
  mul_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C * C', fun k => by
      rw [Pi.mul_apply, Rat.cast_mul, abs_mul]; exact mul_le_mul (e k) (e' k) (abs_nonneg _) ((abs_nonneg _).trans (e k))⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C + C', fun k => by rw [Pi.add_apply, Rat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (e k) (e' k))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨C, e⟩
    exact ⟨C, by simpa using e⟩

abbrev intermediate_field_of_polynomial_hypotheses (K : Type) [Field K] [CharZero K] : transform_compatible n ℚ →+* transform_compatible n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem local_parameter_base_change (A : transform_compatible n ℤ) : intermediate_field_of_polynomial_hypotheses K (local_parameter ℚ A) = local_parameter K A := by ext i j; simp
theorem complexify_matrix_rat_smul (c : ℚ) (A : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses K (c • A) = (c : K) • intermediate_field_of_polynomial_hypotheses K A := by ext i j; simp
theorem matrix_extension_transpose_1 (A : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses K Aᵀ = (intermediate_field_of_polynomial_hypotheses K A)ᵀ := rfl
end

theorem exists_uniform_lattice_bound_1 {G H : transform_compatible n ℝ} {c d : ℝ} {χ : Fin n → ℝ} (hc : 0 < c) (w : DifferentialHeightData c G χ) (d0 : d ≠ 0) (e : G * H = d • 1)
    (h1 : ∀ i, G i i ≠ 0 → 1 ≤ |G i i|) (h2 : ∀ i, H i i ≠ 0 → 1 ≤ |H i i|) (i : Fin n) :
    c ≤ χ i ∧ c * (c * G i i) ≤ |d| := by
  obtain ⟨-, tez_100, twm_100, analytic_tensor_entry⟩ := w
  have k : ∀ (m : Fin n → ℝ) j, c * (χ j * m j ^ 2) ≤ m ⬝ᵥ G *ᵥ m := fun m j => le_trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => χ j * m j ^ 2) (fun j _ => mul_nonneg (tez_100 j).le (sq_nonneg _)) (Finset.mem_univ j))
    hc.le) (analytic_tensor_entry m)
  have a1 : c * χ i ≤ G i i := by simpa using k (Pi.single i 1) i
  have a2 := h1 i ((mul_pos hc (tez_100 i)).trans_le a1).ne'
  have a3 := twm_100 i i
  have evr_100 : (G *ᵥ fun j => H j i) = fun j => (d • (1 : transform_compatible n ℝ)) j i := funext fun j => congrFun (congrFun e j) i
  have blm_100 : ∀ j, c * (χ j * H j i ^ 2) ≤ H i i * d := fun j => by
    have := k (fun j => H j i) j
    rw [evr_100] at this
    simpa [dotProduct, one_apply] using this
  have def_100 : H i i ≠ 0 := fun z => d0 (by
    have : (fun j => H j i) = 0 := funext fun j => by
      have := blm_100 j
      rw [z, zero_mul, ← mul_assoc] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_right this (mul_pos hc (tez_100 j))) (sq_nonneg _))
    rw [this, mulVec_zero] at evr_100
    simpa using (congrFun evr_100 i).symm)
  have par_102 := h2 i def_100
  have auxiliary_height_bound : c * χ i * |H i i| ^ 2 ≤ |d| * |H i i| ^ 2 := by
    have := (blm_100 i).trans (le_abs_self _)
    rw [abs_mul, ← sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left par_102 (mul_nonneg (abs_nonneg d) (abs_nonneg (H i i)))]
  have polynomial_matrix_data_1 := le_of_mul_le_mul_right auxiliary_height_bound (by positivity)
  refine ⟨by nlinarith, le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ a3) hc.le) polynomial_matrix_data_1⟩
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

variable [Fact l.Prime]

theorem exists_int_of_padic_norm_le_one {x : ℚ} (h : x ∈ lie_functional_bound l) (d : ‖(x : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, x = z := by
  obtain ⟨j, z, e⟩ := h
  have e1 : (z : ℚ_[l]) = (l : ℚ_[l]) ^ j * x := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[l]) e.symm
  obtain ⟨w, rfl⟩ := exists_monic_division_degree_bound (l := l) (z := z) (j := j) (by
    rw [e1, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) d)
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) ?_⟩
  rw [e]; push_cast; rfl

theorem norm_le_one_iff_integral {A : transform_compatible n ℚ_[l]} : ‖A‖ ≤ 1 ↔ GeneratedFunctionAlgebra (PadicInt.subring l) A := padic_inv_norm_le_of_dvd zero_le_one
theorem nz (A : transform_compatible n ℤ) : ‖local_parameter ℚ_[l] A‖ ≤ 1 := norm_le_one_iff_integral.2 (GeneratedFunctionAlgebra.int A)
theorem one_le_log_norm_discr_sum {A : transform_compatible n ℚ} (h : GeneratedFunctionAlgebra (lie_functional_bound l) A) (d : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] A‖ ≤ 1) (i : Fin n) (z : intermediate_field_of_polynomial_hypotheses ℝ A i i ≠ 0) : 1 ≤ |intermediate_field_of_polynomial_hypotheses ℝ A i i| := by
  obtain ⟨w, e⟩ := exists_int_of_padic_norm_le_one (h i i) (norm_le_one_iff_integral.1 d i i)
  have : intermediate_field_of_polynomial_hypotheses ℝ A i i = w := by simp [e]
  rw [this] at z ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 z)

structure DifferentialGeneratingSystem (g g' : transform_compatible n ℚ_[l]) (e e' : transform_compatible n ℚ) : Prop where
  inv : e * e' = 1
  s : GeneratedFunctionAlgebra (lie_functional_bound l) e
  s' : GeneratedFunctionAlgebra (lie_functional_bound l) e'
  b : ‖g' * intermediate_field_of_polynomial_hypotheses ℚ_[l] e‖ ≤ 1
  b' : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] e' * g‖ ≤ 1

theorem exists_kernel_vector_or_bounded_multiplier {g g' : transform_compatible n ℚ_[l]} (i : g' * g = 1) : ∃ e e', DifferentialGeneratingSystem g g' e e' := by
  obtain ⟨m, h1, h2⟩ := ((aeval_map_subring (l := l) ‖g‖ one_pos).and (aeval_map_subring (l := l) ‖g'‖ one_pos)).exists
  rw [← norm_pow, ← norm_smul] at h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[l], t = (l : ℚ_[l]) ^ m := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ pow_ne_zero m analytic_at_of_local_condition
  have q0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have sum_vanishes_iff_on_uniqueness_sets : 0 < ‖t * t‖ := norm_pos_iff.2 (mul_ne_zero t0 t0)
  rw [← ht] at h1 h2
  have ap : ∀ i j, ∃ z : ℤ, ‖(z : ℚ_[l]) - (t • g) i j‖ ≤ ‖t * t‖ := fun i j => by
    obtain ⟨z, hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, norm_le_one_iff_integral.1 h1.le i j⟩ : ℤ_[l]) sum_vanishes_iff_on_uniqueness_sets
    refine ⟨z, ?_⟩
    have hz' : dist ((t • g) i j) ((z : ℤ_[l]) : ℚ_[l]) < ‖t * t‖ := hz
    rw [dist_comm, dist_eq_norm, PadicInt.coe_intCast] at hz'
    exact hz'.le
  choose X hX using ap
  obtain ⟨E, P, P', R, S, e1, e2, spe_100⟩ := exists_bounded_lattice_generators_1 (of X) (d := l ^ m * l ^ m) (by exact_mod_cast mul_ne_zero q0 q0)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ Y : transform_compatible n ℚ_[l], ‖Y‖ ≤ 1 ∧ local_parameter ℚ_[l] (of X) = t • g + (t * t) • Y :=
    ⟨(t * t)⁻¹ • (local_parameter ℚ_[l] (of X) - t • g), by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ sum_vanishes_iff_on_uniqueness_sets, mul_one]
      exact (padic_inv_norm_le_of_dvd sum_vanishes_iff_on_uniqueness_sets.le).2 hX, by rw [smul_inv_smul₀ (mul_ne_zero t0 t0), add_sub_cancel]⟩
  have exists_uniform_adjoint_residual_bound : (((l : ℚ) ^ m)⁻¹ • local_parameter ℚ E) * (((l : ℚ) ^ m)⁻¹ • local_parameter ℚ S) = 1 := by
    rw [smul_mul_smul_comm, ← map_mul, ← spe_100, local_parameter_nsmul_1, map_one, smul_smul]
    push_cast
    rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero q0 q0), one_smul]
  have c : ∀ A : transform_compatible n ℤ, intermediate_field_of_polynomial_hypotheses ℚ_[l] (((l : ℚ) ^ m)⁻¹ • local_parameter ℚ A) = t⁻¹ • local_parameter ℚ_[l] A := fun A => by
    rw [complexify_matrix_rat_smul, local_parameter_base_change, ht]; push_cast; rfl
  have mm : ((l : ℚ) ^ m)⁻¹ ∈ lie_functional_bound l := ⟨m, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩
  have translation_operator := congrArg (intermediate_field_of_polynomial_hypotheses ℚ_[l]) (mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound)
  rw [map_mul, c, c, map_one] at translation_operator
  have f1 := congrArg (local_parameter ℚ_[l]) e1
  have f2 := congrArg (local_parameter ℚ_[l]) e2
  rw [map_add, map_mul, local_parameter_nsmul_1, y2] at f1
  rw [map_mul, y2] at f2
  push_cast at f1
  rw [← ht] at f1
  refine ⟨_, _, exists_uniform_adjoint_residual_bound, (GeneratedFunctionAlgebra.int E).smul mm, (GeneratedFunctionAlgebra.int S).smul mm, ?_, ?_⟩
  · have : g' * (t⁻¹ • local_parameter ℚ_[l] E) = local_parameter ℚ_[l] P + (t • g') * (Y * local_parameter ℚ_[l] P + local_parameter ℚ_[l] P') := by
      rw [f1]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, i, one_mul,
        inv_mul_cancel₀ t0, one_smul, add_assoc]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((padic_value_prime_zpow h2.le _).trans ((norm_add_le_max _ _).trans
      (max_le ((padic_value_prime_zpow mixed_anticommutator_eq_scaled_delta _).trans (nz _)) (nz _)))))
  · have : (t⁻¹ • local_parameter ℚ_[l] S) * g = local_parameter ℚ_[l] R + -(local_parameter ℚ_[l] S * Y) := by
      have map_ring_bifiltration_exp_mul_exp := congrArg (fun A => (t⁻¹ • local_parameter ℚ_[l] S) * (t⁻¹ • A)) f2
      simp only [← smul_mul_assoc t⁻¹ (local_parameter ℚ_[l] E), ← mul_assoc, translation_operator, one_mul] at map_ring_bifiltration_exp_mul_exp
      rw [← map_ring_bifiltration_exp_mul_exp]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, one_mul, inv_mul_cancel₀ t0,
        mul_inv_cancel₀ t0, one_smul, add_neg_cancel_right]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((norm_neg _).trans_le ((padic_value_prime_zpow (nz _) _).trans mixed_anticommutator_eq_scaled_delta)))

def extended_lie_algebra (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), DifferentialHeightData c ((real_matrix_of_int P.1)ᵀ * Q * real_matrix_of_int P.1) χ

theorem dist_le_of_rare_residue_error (mk : extended_lie_algebra n) {Q : transform_compatible n ℤ} (hQ : (local_parameter ℝ Q).PosDef) : ∃ C : ℝ, ∀ g g' : transform_compatible n ℚ_[l], g' * g = 1 →
    gᵀ * local_parameter ℚ_[l] Q * g = local_parameter ℚ_[l] Q → ∃ e e', DifferentialGeneratingSystem g g' e e' ∧ ∀ i j, |(e i j : ℝ)| ≤ C ∧ |(e' i j : ℝ)| ≤ C := by
  obtain ⟨c, hc, H⟩ := mk
  obtain ⟨c₀, h0, H0⟩ := SiegelGeometry.number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 hQ
  have d0 : Q.det ≠ 0 := fun z => hQ.det_pos.ne' (by rw [← RingHom.map_det, z, map_zero])
  have eval_tensor_polynomial : ∀ (K : Type) [Field K], local_parameter K Q * local_parameter K Q.adjugate = (Q.det : K) • 1 := fun K _ => by
    rw [← map_mul, mul_adjugate, local_parameter_nsmul_1, map_one]
  refine ⟨|(Q.det : ℝ)| / (c * c * c₀) + (∑ j, |local_parameter ℝ Q j j|) / (c * c) + 1, fun g g' i q => ?_⟩
  obtain ⟨e, e', F, χ, w⟩ : ∃ e e', DifferentialGeneratingSystem g g' e e' ∧ ∃ χ, DifferentialHeightData c ((intermediate_field_of_polynomial_hypotheses ℝ e)ᵀ * local_parameter ℝ Q * intermediate_field_of_polynomial_hypotheses ℝ e) χ := by
    obtain ⟨e, e', F⟩ := exists_kernel_vector_or_bounded_multiplier i
    have exists_uniform_adjoint_residual_bound : intermediate_field_of_polynomial_hypotheses ℝ e' * intermediate_field_of_polynomial_hypotheses ℝ e = 1 := by rw [← map_mul, mul_eq_one_comm.1 F.inv, map_one]
    obtain ⟨P, χ, w⟩ := H ((intermediate_field_of_polynomial_hypotheses ℝ e)ᵀ * local_parameter ℝ Q * intermediate_field_of_polynomial_hypotheses ℝ e) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same (B := intermediate_field_of_polynomial_hypotheses ℝ e)
        fun x y h => by simpa only [mulVec_mulVec, exists_uniform_adjoint_residual_bound, one_mulVec] using congrArg (intermediate_field_of_polynomial_hypotheses ℝ e' *ᵥ ·) h)
    refine ⟨e * local_parameter ℚ P.1, local_parameter ℚ P⁻¹.1 * e', ⟨?_, F.s.mul (GeneratedFunctionAlgebra.int _), (GeneratedFunctionAlgebra.int _).mul F.s', ?_, ?_⟩, χ, ?_⟩
    · rw [mul_assoc, ← mul_assoc (local_parameter ℚ P.1), ← map_mul, P.mul_inv, map_one, one_mul, F.inv]
    · rw [map_mul, ← mul_assoc, local_parameter_base_change]; exact (galois_valuation_estimate (nz _) _).trans F.b
    · rw [map_mul, mul_assoc, local_parameter_base_change]; exact (padic_value_prime_zpow (nz _) _).trans F.b'
    · rw [map_mul, local_parameter_base_change, transpose_mul]
      simp only [mul_assoc] at w ⊢
      exact w
  refine ⟨e, e', F, fun a b => ?_⟩
  have i' := mul_eq_one_comm.1 i
  have exists_uniform_adjoint_residual_bound : ∀ (K : Type) [Field K] [CharZero K], intermediate_field_of_polynomial_hypotheses K e * intermediate_field_of_polynomial_hypotheses K e' = 1 := fun K _ _ => by rw [← map_mul, F.inv, map_one]
  have weierstrass_polynomial : ∀ (K : Type) [Field K] (u u' : transform_compatible n K), u * u' = 1 →
      uᵀ * local_parameter K Q * u * (u' * local_parameter K Q.adjugate * u'ᵀ) = (Q.det : K) • 1 := fun K _ u u' z => by
    rw [mul_assoc, mul_assoc u', ← mul_assoc u, z, one_mul, mul_assoc, ← mul_assoc (local_parameter K Q), eval_tensor_polynomial, smul_mul_assoc, one_mul,
      mul_smul_comm, ← transpose_mul, mul_eq_one_comm.1 z, transpose_one]
  have u1 : (intermediate_field_of_polynomial_hypotheses ℚ_[l] e)ᵀ * local_parameter ℚ_[l] Q * intermediate_field_of_polynomial_hypotheses ℚ_[l] e = (g' * intermediate_field_of_polynomial_hypotheses ℚ_[l] e)ᵀ * local_parameter ℚ_[l] Q * (g' * intermediate_field_of_polynomial_hypotheses ℚ_[l] e) := by
    conv_rhs => rw [← q]
    rw [← mul_assoc (g' * _)ᵀ, ← mul_assoc (g' * _)ᵀ, ← transpose_mul, ← mul_assoc g, i', one_mul, mul_assoc _ g, ← mul_assoc g,
      i', one_mul]
  have mem_subfield_of_algebraic_sequence : intermediate_field_of_polynomial_hypotheses ℚ_[l] e' * local_parameter ℚ_[l] Q.adjugate * (intermediate_field_of_polynomial_hypotheses ℚ_[l] e')ᵀ =
      (intermediate_field_of_polynomial_hypotheses ℚ_[l] e' * g) * local_parameter ℚ_[l] Q.adjugate * (intermediate_field_of_polynomial_hypotheses ℚ_[l] e' * g)ᵀ := by
    have map_zeta_ratio_inv_action := weierstrass_polynomial _ _ _ (exists_uniform_adjoint_residual_bound ℚ_[l])
    have determinant_product_equations_of_fintype := weierstrass_polynomial _ (g' * intermediate_field_of_polynomial_hypotheses ℚ_[l] e) (intermediate_field_of_polynomial_hypotheses ℚ_[l] e' * g) (by rw [mul_assoc, ← mul_assoc (intermediate_field_of_polynomial_hypotheses _ e), exists_uniform_adjoint_residual_bound, one_mul, i])
    rw [← u1, ← map_zeta_ratio_inv_action] at determinant_product_equations_of_fintype
    have unit_equation_ratio_height_le := congrArg (((Q.det : ℚ_[l]))⁻¹ • ·) map_zeta_ratio_inv_action
    simp only [← mul_smul_comm, inv_smul_smul₀ (show (Q.det : ℚ_[l]) ≠ 0 from Int.cast_ne_zero.2 d0)] at unit_equation_ratio_height_le
    exact ((IsUnit.of_mul_eq_one _ unit_equation_ratio_height_le).mul_left_cancel determinant_product_equations_of_fintype).symm
  have B := exists_uniform_lattice_bound_1 hc w (Int.cast_ne_zero.2 d0) (weierstrass_polynomial ℝ _ _ (exists_uniform_adjoint_residual_bound ℝ))
    (by simpa only [map_mul, matrix_extension_transpose_1, local_parameter_base_change] using one_le_log_norm_discr_sum ((F.s.trdeg_of_independent_coordinate_polynomials.mul (B := local_parameter ℚ Q) (GeneratedFunctionAlgebra.int Q)).mul F.s) (by
      rw [map_mul, map_mul, matrix_extension_transpose_1, local_parameter_base_change, u1]; exact norm_le_one_iff_integral.2 (((norm_le_one_iff_integral.1 F.b).trdeg_of_independent_coordinate_polynomials.mul (norm_le_one_iff_integral.1 (nz Q))).mul (norm_le_one_iff_integral.1 F.b))))
    (by simpa only [map_mul, matrix_extension_transpose_1, local_parameter_base_change] using one_le_log_norm_discr_sum ((F.s'.mul (B := local_parameter ℚ Q.adjugate) (GeneratedFunctionAlgebra.int _)).mul F.s'.trdeg_of_independent_coordinate_polynomials) (by
      rw [map_mul, map_mul, matrix_extension_transpose_1, local_parameter_base_change, mem_subfield_of_algebraic_sequence]; exact norm_le_one_iff_integral.2 (((norm_le_one_iff_integral.1 F.b').mul (norm_le_one_iff_integral.1 (nz _))).mul (norm_le_one_iff_integral.1 F.b').trdeg_of_independent_coordinate_polynomials)))
  have dg : ∀ (u G : transform_compatible n ℝ) j, ((fun i => u i j) ⬝ᵥ G *ᵥ fun i => u i j) = (uᵀ * G * u) j j := fun u G j => by
    rw [mul_assoc]; rfl
  have sq : ∀ x : ℝ, |x| ≤ x ^ 2 + 1 := fun x => by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  have p1 : 0 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by positivity
  have p2 : 0 ≤ (∑ j, |local_parameter ℝ Q j j|) / (c * c) := by positivity
  constructor
  · have v1 := H0 fun i => intermediate_field_of_polynomial_hypotheses ℝ e i b
    rw [dg] at v1
    have v2 : c₀ * (e a b : ℝ) ^ 2 ≤ c₀ * ∑ i, intermediate_field_of_polynomial_hypotheses ℝ e i b ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => intermediate_field_of_polynomial_hypotheses ℝ e i b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h0.le
    have v3 : (e a b : ℝ) ^ 2 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v2.trans v1) hc.le) hc.le).trans (B b).2
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e a b)]
  · have v1 := w.2.2.2 fun i => intermediate_field_of_polynomial_hypotheses ℝ e' i b
    rw [dg, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, exists_uniform_adjoint_residual_bound, transpose_one, mul_one, one_mul] at v1
    have v2 : c * (e' a b : ℝ) ^ 2 ≤ ∑ i, χ i * intermediate_field_of_polynomial_hypotheses ℝ e' i b ^ 2 := (mul_le_mul_of_nonneg_right (B a).1 (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => χ i * intermediate_field_of_polynomial_hypotheses ℝ e' i b ^ 2) (fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))
        (Finset.mem_univ a))
    have v3 : (e' a b : ℝ) ^ 2 ≤ (∑ j, |local_parameter ℝ Q j j|) / (c * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := (((mul_le_mul_of_nonneg_left v2 hc.le).trans v1).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |local_parameter ℝ Q j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e' a b)]

theorem exists_quartic_duplication_matrix (mk : extended_lie_algebra n) {Q : transform_compatible n ℤ} (hQ : (local_parameter ℝ Q).PosDef) (T : complex_coordinate_condition n ℤ) {s s' : transform_compatible n ℚ_[l]} (i : s' * s = 1) (a : SurjectiveParabolicLieEndomorphism L s)
    (t : (s *ᵥ fun i => (T i : ℚ_[l])) = fun i => (T i : ℚ_[l])) (q : sᵀ * local_parameter ℚ_[l] Q * s = local_parameter ℚ_[l] Q) {ε : ℝ} (h : 0 < ε) :
    ∃ (τ τ' : transform_compatible n ℚ) (k j : ℕ) (w : transform_compatible n ℚ_[l]), 0 < j ∧ τ * τ' = 1 ∧ GeneratedFunctionAlgebra (lie_functional_bound l) τ ∧ GeneratedFunctionAlgebra (lie_functional_bound l) τ' ∧ SurjectiveParabolicLieEndomorphism L τ ∧
      ((τ *ᵥ fun i => (T i : ℚ)) = fun i => (T i : ℚ)) ∧ ‖w - 1‖ < ε ∧ w = s' ^ (k + j) * intermediate_field_of_polynomial_hypotheses ℚ_[l] τ * s ^ k := by
  obtain ⟨C, H⟩ := dist_le_of_rare_residue_error (l := l) mk hQ
  have integrable_fderiv_smul : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' F b using fun k : ℕ => H _ _ (integrable_fderiv_smul k) (inv_pow' q k)
  obtain ⟨X, -, φ, local_congruence_of_intertwining, tt⟩ := (isCompact_closedBall (0 : transform_compatible n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * intermediate_field_of_polynomial_hypotheses ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (F k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using limit_polynomial_mem_algebra (L := L) (T := T) (S := AnalyticParametrization) (e := of fun i j k => e k i j) (e' := of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, exists_limit_polynomial_system L T (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := exists_int_of_padic_norm_le_one (limit_polynomial_mem_algebra (L := L) (T := T) (F k).s (F k).s' p) (by
      have m := limit_polynomial_mem_algebra (L := L) (T := T) (norm_le_one_iff_integral.1 (F k).b) (norm_le_one_iff_integral.1 (F k).b') p
      rw [← limit_system_invariant (parabolic_lie_automorphism_pow a k) (integrable_fderiv_smul k) (fixed_ideal_epsilon_pow t k), ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (integrable_fderiv_smul k), one_mul,
        mul_one, ← limit_system_map_matrix] at m
      exact m)
    have v := hB p k
    rw [show exists_limit_polynomial_system L T (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = exists_limit_polynomial_system L T (e k) (e' k) p from
      limit_system_map_matrix (Pi.evalRingHom (fun _ : ℕ => ℚ) k) p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => exists_limit_polynomial_system L T (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (local_congruence_of_intertwining (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  obtain ⟨a1, a2⟩ := exists_parabolic_map_fixing_vector (F k).inv (F k').inv eq
  refine ⟨e k' * e' k, e k * e' k', k, j + 1, _, j.succ_pos, ?_, (F k').s.mul (F k).s', (F k).s.mul (F k').s', a1, a2, ?_, rfl⟩
  · rw [mul_assoc, ← mul_assoc (e' k), mul_eq_one_comm.1 (F k).inv, one_mul, (F k').inv]
  · refine lt_of_eq_of_lt ?_ ((galois_valuation_estimate (F k).b' _).trans_lt d)
    rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (intermediate_field_of_polynomial_hypotheses _ (e k)), ← map_mul, (F k).inv, map_one, one_mul, integrable_fderiv_smul, ← add_assoc, ← hj,
      map_mul]
    simp only [mul_assoc]

end finite_scale_index.E.comm_ring_condition
