import Mathlib
import P.AffineRelationSystem_M94191

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring
open Matrix

def lie_ideal_independence_condition : Prop := ∀ N (c : Fin N → transform_compatible N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  matrix_relation_combine c h ^ 3 = matrix_relation_combine c h → (∀ z, matrix_relation_combine c z * matrix_relation_combine c h = 0 → z = 0) →
  ∃ (l : ℕ) (E : transform_compatible N ℂ) (C : Fin N → transform_compatible N ℤ) (wt : Fin N → Fin l → ℤ) (μ : Fin l → ℤ), IsUnit E.det ∧
    (∀ i, matrix_relation_combine c (fun r => E r i) * E = E * (C i).map (Int.cast : ℤ → ℂ)) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → matrix_relation_combine c (fun r => E r i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    matrix_relation_combine c h * E = E * diagonal (fun i => ((-(wt i ⬝ᵥ μ) : ℤ) : ℂ))


def root_independence_condition : Prop := ∀ N (c : Fin N → transform_compatible N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  matrix_relation_combine c h ^ 3 = matrix_relation_combine c h → (∀ z, matrix_relation_combine c z * matrix_relation_combine c h = 0 → z = 0) →
  ∃ (l : ℕ) (E : transform_compatible N ℂ) (C : Fin N → transform_compatible N ℚ) (wt : Fin N → Fin l → ℤ) (μ : Fin l → ℤ), IsUnit E.det ∧
    (∀ i, matrix_relation_combine c (fun r => E r i) * E = E * (C i).map (Rat.cast : ℚ → ℂ)) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → matrix_relation_combine c (fun r => E r i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    matrix_relation_combine c h * E = E * diagonal (fun i => ((-(wt i ⬝ᵥ μ) : ℤ) : ℂ))


def root_ideal_condition : Prop := ∀ N (c : Fin N → transform_compatible N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  matrix_relation_combine c h ^ 3 = matrix_relation_combine c h → (∀ z, matrix_relation_combine c z * matrix_relation_combine c h = 0 → z = 0) →
  ∃ (ι : Type) (_ : Fintype ι) (l : ℕ) (v : ι → complex_coordinate_condition N ℂ) (C : ι → ι → ι → ℚ) (wt : ι → Fin l → ℤ)
    (μ : Fin l → ℤ), LinearIndependent ℂ v ∧ Fintype.card ι = N ∧
    (∀ i j, matrix_relation_combine c (v i) *ᵥ v j = ∑ k, ((C i k j : ℚ) : ℂ) • v k) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → matrix_relation_combine c (v i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    ∀ i, matrix_relation_combine c h *ᵥ v i = (((-(wt i ⬝ᵥ μ) : ℤ)) : ℂ) • v i

section
variable {N : ℕ}

theorem matrix_inverse_identities (E : transform_compatible N ℂ) (hE : IsUnit E.det) : E⁻¹ * E = 1 ∧ E * E⁻¹ = 1 :=
  ⟨nonsing_inv_mul E hE, mul_nonsing_inv E hE⟩

theorem mul_vec_injective_of_unit_det (E : transform_compatible N ℂ) (hE : IsUnit E.det) (u v : complex_coordinate_condition N ℂ) (h : E *ᵥ u = E *ᵥ v) : u = v := by
  have := congrArg (fun w => E⁻¹ *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, nonsing_inv_mul E hE, Matrix.one_mulVec] using this

theorem mul_vec_single_eq_column (M : transform_compatible N ℤ) (j : Fin N) : (M *ᵥ Pi.single j 1) = fun k => M k j := by
  funext k; simp [mulVec, dotProduct, Pi.single_apply]

theorem mul_vec_single_one (M : transform_compatible N ℂ) (j : Fin N) : M *ᵥ Pi.single j 1 = fun k => M k j := by
  funext k; simp [mulVec, dotProduct, Pi.single_apply]

theorem alternating_columns_of_intertwining (E : transform_compatible N ℂ) (hE : IsUnit E.det) (A : Fin N → transform_compatible N ℂ) (C : Fin N → transform_compatible N ℤ)
    (hb : ∀ i, A i * E = E * (C i).map (Int.cast : ℤ → ℂ))
    (hanti : ∀ i j, A i *ᵥ (fun r => E r j) = -(A j *ᵥ (fun r => E r i))) (i j k : Fin N) :
    C i k j = -C j k i := by
  have wed_100 : ∀ i j, A i *ᵥ (fun r => E r j) = E *ᵥ (fun k => ((C i k j : ℤ) : ℂ)) := by
    intro i j
    rw [← mul_vec_single_one E j, Matrix.mulVec_mulVec, hb i, ← Matrix.mulVec_mulVec, mul_vec_single_one]
    rfl
  have e := hanti i j
  rw [wed_100, wed_100, ← Matrix.mulVec_neg] at e
  have e2 := congrFun (mul_vec_injective_of_unit_det E hE _ _ e) k
  simp only [Pi.neg_apply] at e2
  exact_mod_cast e2

theorem commutator_of_basis_expansions (E : transform_compatible N ℂ) (hE : IsUnit E.det) (c : Fin N → transform_compatible N ℂ) (C : Fin N → transform_compatible N ℤ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ))
    (h_loc_2086 : ∀ x y : complex_coordinate_condition N ℂ, (∑ a, x a • c a) * (∑ a, y a • c a) - (∑ a, y a • c a) * (∑ a, x a • c a) =
      ∑ a, ((∑ b, x b • c b) *ᵥ y) a • c a) (i j : Fin N) :
    C i * C j - C j * C i = ∑ k, C i k j • C k := by
  obtain ⟨h1, h2⟩ := matrix_inverse_identities E hE
  have hinj : Function.Injective (fun M : transform_compatible N ℤ => M.map (Int.cast : ℤ → ℂ)) :=
    Matrix.map_injective Int.cast_injective
  set has_scaled_derivative_denominators : Fin N → transform_compatible N ℂ := fun i => (C i).map (Int.cast : ℤ → ℂ) with h_loc_4856
  have hconj : ∀ i, has_scaled_derivative_denominators i = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hsum : ∀ y : complex_coordinate_condition N ℂ, (∑ k, y k • has_scaled_derivative_denominators k) = E⁻¹ * (∑ a, (E *ᵥ y) a • c a) * E := by
    intro y
    simp only [hconj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  have wed_100 : (∑ b, E b i • c b) *ᵥ (fun r => E r j) = E *ᵥ (fun k => has_scaled_derivative_denominators i k j) := by
    rw [← mul_vec_single_one E j, Matrix.mulVec_mulVec, hb i, ← Matrix.mulVec_mulVec, mul_vec_single_one]
  apply hinj
  have hs : (∑ k, C i k j • C k).map (Int.cast : ℤ → ℂ) = ∑ k, has_scaled_derivative_denominators i k j • has_scaled_derivative_denominators k := by
    ext a b; rw [Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply]; push_cast; simp [h_loc_4856]
  have hm : ∀ M M' : transform_compatible N ℤ, (M * M').map (Int.cast : ℤ → ℂ) = M.map Int.cast * M'.map Int.cast :=
    fun M M' => Matrix.map_mul (f := Int.castRingHom ℂ)
  have hsub : ∀ M M' : transform_compatible N ℤ, (M - M').map (Int.cast : ℤ → ℂ) = M.map Int.cast - M'.map Int.cast :=
    fun M M' => map_sub (Int.castRingHom ℂ).mapMatrix M M'
  simp only [hs]
  rw [hsub, hm, hm]
  change has_scaled_derivative_denominators i * has_scaled_derivative_denominators j - has_scaled_derivative_denominators j * has_scaled_derivative_denominators i = _
  rw [hsum (fun k => has_scaled_derivative_denominators i k j), ← wed_100]
  have hcol : ∀ i, (fun r => E r i) = E *ᵥ Pi.single i 1 := fun i => (mul_vec_single_one E i).symm
  rw [← h_loc_2086 (fun r => E r i) (fun r => E r j), hconj i, hconj j]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul, ← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul]

theorem conjugate_pow_1 (E A : transform_compatible N ℂ) (h1 : E⁻¹ * E = 1) (h2 : E * E⁻¹ = 1) (n : ℕ) :
    (E⁻¹ * A * E) ^ n = E⁻¹ * A ^ n * E := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, ih]
    calc E⁻¹ * A ^ n * E * (E⁻¹ * A * E) = E⁻¹ * A ^ n * (E * E⁻¹) * A * E := by
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [h2, Matrix.mul_one, pow_succ, Matrix.mul_assoc]

theorem trace_product_eq_gram_congruence (c : Fin N → transform_compatible N ℂ) (E : transform_compatible N ℂ) (i j : Fin N) :
    ((∑ a, E a i • c a) * (∑ a, E a j • c a)).trace =
      (Eᵀ * (of fun a b => (c a * c b).trace) * E) i j := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem cast_trace_product_eq_gram_congruence (E : transform_compatible N ℂ) (hE : IsUnit E.det) (c : Fin N → transform_compatible N ℂ) (C : Fin N → transform_compatible N ℤ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ)) (i j : Fin N) :
    ((((C i * C j).trace : ℤ)) : ℂ) = (Eᵀ * (of fun a b => (c a * c b).trace) * E) i j := by
  obtain ⟨h1, h2⟩ := matrix_inverse_identities E hE
  have hconj : ∀ i, (C i).map (Int.cast : ℤ → ℂ) = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [← trace_product_eq_gram_congruence]
  have : (((C i * C j).trace : ℤ) : ℂ) = ((C i).map (Int.cast : ℤ → ℂ) * (C j).map (Int.cast : ℤ → ℂ)).trace := by
    have hm : (C i * C j).map (Int.cast : ℤ → ℂ) = (C i).map (Int.cast : ℤ → ℂ) * (C j).map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    rw [← hm]
    simp [Matrix.trace, Matrix.diag]
  rw [this, hconj i, hconj j]
  calc (E⁻¹ * (∑ a, E a i • c a) * E * (E⁻¹ * (∑ a, E a j • c a) * E)).trace
      = (E⁻¹ * ((∑ a, E a i • c a) * (∑ a, E a j • c a) * E)).trace := by
        congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul]
    _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]

end

section
variable {N : ℕ}
theorem commutator_sum_eq_double_sum (c : Fin N → transform_compatible N ℂ) (x y : complex_coordinate_condition N ℂ) :
    (∑ i, x i • c i) * (∑ i, y i • c i) - (∑ i, y i • c i) * (∑ i, x i • c i) =
      ∑ i, ∑ j, (x i * y j) • (c i * c j - c j * c i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem structure_sum_mul_vec_expansion (c : Fin N → transform_compatible N ℂ) (x y : complex_coordinate_condition N ℂ) :
    (∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k) = ∑ i, ∑ j, (x i * y j) • ∑ k, c i k j • c k := by
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  calc _ = ∑ j, ∑ k, ∑ i, (x i * c i k j * y j) • c k := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, (x i * c i k j * y j) • c k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring_nf

theorem commutator_sum_eq_ad_sum (c : Fin N → transform_compatible N ℂ) (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (x y : complex_coordinate_condition N ℂ) :
    (∑ i, x i • c i) * (∑ i, y i • c i) - (∑ i, y i • c i) * (∑ i, x i • c i) =
      ∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k := by
  rw [commutator_sum_eq_double_sum, structure_sum_mul_vec_expansion]; simp only [hj]

theorem sum_smul_mul_vec_antisymm (c : Fin N → transform_compatible N ℂ) (ha : ∀ i j k, c i k j = -c j k i) (x y : complex_coordinate_condition N ℂ) :
    (∑ i, x i • c i) *ᵥ y = -((∑ i, y i • c i) *ᵥ x) := by
  funext k
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.neg_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha j i k]; ring

theorem sum_mul_vec_smul_eq_sum_columns (c : Fin N → transform_compatible N ℂ) (E : transform_compatible N ℂ) (y : complex_coordinate_condition N ℂ) :
    (∑ k, (E *ᵥ y) k • c k) = ∑ i, y i • ∑ k, E k i • c k := by
  simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
end

section
variable {N : ℕ}
theorem mul_vec_single_mem_span (C : transform_compatible N ℤ) (j : Fin N) (h : ∀ k, k ≠ j → C k j = 0) :
    C *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨C j j, ?_⟩
  funext k
  rw [mul_vec_single_eq_column]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk, h k hk]

theorem matrix_map_int_cast_self (M : transform_compatible N ℤ) : M.map (Int.cast : ℤ → ℤ) = M := by ext; simp

theorem is_unit_inverse_of_unit_det (E : transform_compatible N ℂ) (hE : IsUnit E.det) : IsUnit E⁻¹ :=
  (Matrix.isUnit_nonsing_inv_iff).mpr ((Matrix.isUnit_iff_isUnit_det E).mpr hE)

theorem cube_eq_zero_of_conjugate (E A : transform_compatible N ℂ) (hE : IsUnit E.det) (C : transform_compatible N ℤ) (hA : C.map (Int.cast : ℤ → ℂ) = E⁻¹ * A * E)
    (h3 : A ^ 3 = 0) : C ^ 3 = 0 := by
  obtain ⟨h1, h2⟩ := matrix_inverse_identities E hE
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℂ)) Int.cast_injective
  have hp : (C ^ 3).map (Int.cast : ℤ → ℂ) = (C.map (Int.cast : ℤ → ℂ)) ^ 3 :=
    map_pow (Int.castRingHom ℂ).mapMatrix C 3
  simp only
  rw [hp, hA, conjugate_pow_1 E _ h1 h2, h3]
  simp

theorem det_ne_zero_of_gram_congruence (E K : transform_compatible N ℂ) (hE : IsUnit E.det) (hK : K.det ≠ 0) (M : transform_compatible N ℚ)
    (hM : M.map (Rat.cast : ℚ → ℂ) = Eᵀ * K * E) : M.det ≠ 0 := by
  intro h0
  have := congrArg (Rat.castHom ℂ) h0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at this
  change (M.map (Rat.cast : ℚ → ℂ)).det = 0 at this
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
  have h_loc_1940 : E.det ≠ 0 := hE.ne_zero
  exact hK (by simpa [h_loc_1940] using this)
end

section
variable {N : ℕ}
theorem structure_action_add_left (c : Fin N → transform_compatible N ℂ) (x y z : complex_coordinate_condition N ℂ) :
    (∑ i, (x i + y i) • c i) *ᵥ z = (∑ i, x i • c i) *ᵥ z + (∑ i, y i • c i) *ᵥ z := by
  simp only [add_smul, Finset.sum_add_distrib]; rw [Matrix.add_mulVec]

theorem structure_action_self_eq_zero (c : Fin N → transform_compatible N ℂ) (ha : ∀ i j k, c i k j = -c j k i) (x : complex_coordinate_condition N ℂ) :
    (∑ i, x i • c i) *ᵥ x = 0 := by
  have e := sum_smul_mul_vec_antisymm c ha x x
  have : (2 : ℂ) • ((∑ i, x i • c i) *ᵥ x) = 0 := by
    rw [two_smul]; nth_rewrite 1 [e]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

theorem structure_action_jacobi (c : Fin N → transform_compatible N ℂ) (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k)
    (x y z : complex_coordinate_condition N ℂ) : (∑ i, x i • c i) *ᵥ ((∑ i, y i • c i) *ᵥ z) =
      (∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k) *ᵥ z + (∑ i, y i • c i) *ᵥ ((∑ i, x i • c i) *ᵥ z) := by
  rw [← commutator_sum_eq_ad_sum c hj, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

theorem structure_action_smul_right (c : Fin N → transform_compatible N ℂ) (t : ℂ) (x y : complex_coordinate_condition N ℂ) :
    (∑ i, x i • c i) *ᵥ (t • y) = t • ((∑ i, x i • c i) *ᵥ y) := Matrix.mulVec_smul _ _ _

def matrix_family_space (_c : Fin N → transform_compatible N ℂ) : Type := Fin N → ℂ

variable (c : Fin N → transform_compatible N ℂ)
instance matrix_family_space.lie_carrier_add_comm_group : AddCommGroup (matrix_family_space c) := inferInstanceAs (AddCommGroup (Fin N → ℂ))
instance matrix_family_space.is_integral_quotient_of_prime_tests : Module ℂ (matrix_family_space c) := inferInstanceAs (Module ℂ (Fin N → ℂ))
instance matrix_family_space.fderiv_block_component : FiniteDimensional ℂ (matrix_family_space c) := inferInstanceAs (FiniteDimensional ℂ (Fin N → ℂ))

variable {c}
@[reducible] def lie_ring_of_structure_constants (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) : LieRing (matrix_family_space c) where
  bracket x y := (∑ i, x i • c i) *ᵥ y
  add_lie x y z := structure_action_add_left c x y z
  lie_add _ _ _ := Matrix.mulVec_add _ _ _
  lie_self x := structure_action_self_eq_zero c ha x
  leibniz_lie x y z := structure_action_jacobi c hj x y z

@[reducible] def lie_algebra_of_structure_constants (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) :
    @LieAlgebra ℂ (matrix_family_space c) _ (lie_ring_of_structure_constants ha hj) :=
  @LieAlgebra.mk ℂ (matrix_family_space c) _ (lie_ring_of_structure_constants ha hj) (matrix_family_space.is_integral_quotient_of_prime_tests c) (fun t x y => structure_action_smul_right c t x y)
end

section
variable {N : ℕ} {c : Fin N → transform_compatible N ℂ}
theorem trace_product_eq_dot_gram (c : Fin N → transform_compatible N ℂ) (x y : complex_coordinate_condition N ℂ) :
    ((∑ a, x a • c a) * (∑ b, y b • c b)).trace = x ⬝ᵥ ((of fun a b => (c a * c b).trace) *ᵥ y) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, dotProduct, mulVec, Matrix.of_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem eq_zero_of_unit_matrix_mul_vec (K : transform_compatible N ℂ) (hu : IsUnit K.det) (x : complex_coordinate_condition N ℂ) (h : K *ᵥ x = 0) : x = 0 := by
  have : x = (K⁻¹ * K) *ᵥ x := by rw [nonsing_inv_mul K hu, Matrix.one_mulVec]
  rw [this, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem eq_zero_of_single_dot_eq_zero (v : complex_coordinate_condition N ℂ) (h : ∀ k, (Pi.single k 1 : complex_coordinate_condition N ℂ) ⬝ᵥ v = 0) : v = 0 := by
  funext k; simpa [dotProduct, Pi.single_apply] using h k

theorem is_killing_matrix_family (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (hK : (of fun i j => (c i * c j).trace).det ≠ 0) :
    @LieAlgebra.IsKilling ℂ (matrix_family_space c) _ (lie_ring_of_structure_constants ha hj) (lie_algebra_of_structure_constants ha hj) := by
  let _ := lie_ring_of_structure_constants ha hj
  let _ := lie_algebra_of_structure_constants ha hj
  refine LieAlgebra.IsKilling.mk ?_
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  set K : transform_compatible N ℂ := of fun a b => (c a * c b).trace with h_loc_10744
  have hkf : ∀ y : matrix_family_space c, killingForm ℂ (matrix_family_space c) y x = (y : Fin N → ℂ) ⬝ᵥ (K *ᵥ (x : Fin N → ℂ)) := by
    intro y
    rw [killingForm_apply_apply]
    have is_unit_of_matrix_base_change : (LieAlgebra.ad ℂ (matrix_family_space c) y ∘ₗ LieAlgebra.ad ℂ (matrix_family_space c) x) =
        (show matrix_family_space c →ₗ[ℂ] matrix_family_space c from
          Matrix.toLin' (m := Fin N) (n := Fin N) ((∑ a, y a • c a) * (∑ a, x a • c a))) := by
      refine LinearMap.ext fun z => ?_
      exact Matrix.mulVec_mulVec (m := Fin N) (n := Fin N) (o := Fin N) (show Fin N → ℂ from z)
        (∑ a, y a • c a) (∑ a, x a • c a)
    rw [is_unit_of_matrix_base_change]
    have ht : LinearMap.trace ℂ (matrix_family_space c) (show matrix_family_space c →ₗ[ℂ] matrix_family_space c from
          Matrix.toLin' (m := Fin N) (n := Fin N) ((∑ a, y a • c a) * (∑ a, x a • c a))) =
        LinearMap.trace ℂ (Fin N → ℂ) (Matrix.toLin' ((∑ a, y a • c a) * (∑ a, x a • c a))) := rfl
    rw [ht, Matrix.trace_toLin'_eq]
    exact trace_product_eq_dot_gram c y x
  have hKx : K *ᵥ (x : Fin N → ℂ) = 0 :=
    eq_zero_of_single_dot_eq_zero _ fun k => (hkf (Pi.single k 1 : Fin N → ℂ)).symm.trans (hx _ (LieSubmodule.mem_top _))
  rw [LieSubmodule.mem_bot]
  exact eq_zero_of_unit_matrix_mul_vec K (isUnit_iff_ne_zero.mpr hK) x hKx
end

section
variable {N : ℕ}
theorem exists_common_positive_denominator_3 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  refine ⟨(∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)) * (q i).num, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)]
  push_cast
  rw [mul_comm ((q i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

theorem exists_scaled_integral_structure_matrices (c : Fin N → transform_compatible N ℂ) (E : transform_compatible N ℂ) (CartierOperator : Fin N → transform_compatible N ℚ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (CartierOperator i).map (Rat.cast : ℚ → ℂ)) :
    ∃ (D : ℕ) (FiniteReductionBounds : Fin N → transform_compatible N ℤ), 0 < D ∧ (∀ i k j, FiniteReductionBounds i k j = 0 ↔ CartierOperator i k j = 0) ∧
      ∀ i, (∑ a, ((D : ℂ) • E) a i • c a) * ((D : ℂ) • E) = ((D : ℂ) • E) * (FiniteReductionBounds i).map (Int.cast : ℤ → ℂ) := by
  obtain ⟨D, hD, hz⟩ := exists_common_positive_denominator_3 (fun t : Fin N × Fin N × Fin N => CartierOperator t.1 t.2.1 t.2.2)
  choose z hz using hz
  refine ⟨D, fun i => Matrix.of fun k j => z (i, k, j), hD, fun i k j => ?_, fun i => ?_⟩
  · have e := hz (i, k, j)
    simp only at e
    simp only [Matrix.of_apply]
    constructor
    · intro h0; rw [h0] at e; simp at e
      rcases e with e | e
      · exact absurd e (by exact_mod_cast hD.ne')
      · exact e
    · intro h0; rw [h0] at e; simp at e; exact_mod_cast e.symm
  · have is_unit_of_matrix_base_change : (Matrix.of fun k j => z (i, k, j)).map (Int.cast : ℤ → ℂ) = (D : ℂ) • (CartierOperator i).map (Rat.cast : ℚ → ℂ) := by
      ext k j
      have e := congrArg (Rat.cast : ℚ → ℂ) (hz (i, k, j))
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at e
      simp [e]
    rw [is_unit_of_matrix_base_change]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul, hb i]
end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

omit [FiniteDimensional ℂ L] in
theorem mem_engel_iff_lie_eq_zero (h : L) (hs : ∀ y : L, ⁅h, ⁅h, y⁆⁆ = 0 → ⁅h, y⁆ = 0) (y : L) :
    y ∈ LieSubalgebra.engel ℂ h ↔ ⁅h, y⁆ = 0 := by
  rw [LieSubalgebra.mem_engel_iff]
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ n : ℕ, ∀ y : L, (LieAlgebra.ad ℂ L h ^ (n + 1)) y = 0 → ⁅h, y⁆ = 0 := by
      intro n
      induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih =>
        intro y hy
        have : (LieAlgebra.ad ℂ L h ^ (n + 1)) ⁅h, y⁆ = 0 := by
          rw [pow_succ, Module.End.mul_apply] at hy
          simpa using hy
        exact hs y (ih _ this)
    cases n with
    | zero => simp at hn; subst hn; simp
    | succ n => exact key n y hn
  · intro hy; exact ⟨1, by simpa using hy⟩

theorem exists_cartan_containing_of_kernel_stability (h : L) (hs : ∀ y : L, ⁅h, ⁅h, y⁆⁆ = 0 → ⁅h, y⁆ = 0) :
    ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧ h ∈ H := by
  set Z := LieSubalgebra.engel ℂ h with h_arg_7554
  have int_109 : ∀ y, y ∈ Z ↔ ⁅h, y⁆ = 0 := mem_engel_iff_lie_eq_zero h hs
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ Z
  set H' : LieSubalgebra ℂ Z := LieSubalgebra.engel ℂ x with h_le_7456
  have hinj : Function.Injective (Z.incl : Z →ₗ⁅ℂ⁆ L) := Subtype.val_injective
  set H : LieSubalgebra ℂ L := H'.map Z.incl with h_arg_11003
  have h_mem_1577 : ∀ w : L, w ∈ H ↔ ∃ hw : w ∈ Z, (⟨w, hw⟩ : Z) ∈ H' := by
    intro w
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨v, wed_100, rfl⟩; exact ⟨v.2, wed_100⟩
    · rintro ⟨hw, hw'⟩; exact ⟨⟨w, hw⟩, hw', rfl⟩
  have h_le_8398 : h ∈ Z := LieSubalgebra.self_mem_engel ℂ h
  have h_loc_13772 : (⟨h, h_le_8398⟩ : Z) ∈ H' := by
    rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro w _
    have : ⁅(⟨h, h_le_8398⟩ : Z), w⁆ = 0 := by
      apply Subtype.ext
      exact (int_109 w.1).mp w.2
    rw [this]; exact H'.zero_mem
  refine ⟨H, ⟨?_, ?_⟩, (h_mem_1577 h).mpr ⟨h_le_8398, h_loc_13772⟩⟩
  · exact (LieEquiv.nilpotent_iff_equiv_nilpotent (LieSubalgebra.equivMapOfInjective _ H' hinj)).mp hx.nilpotent
  · refine le_antisymm ?_ (LieSubalgebra.le_normalizer H)
    intro y hy
    rw [LieSubalgebra.mem_normalizer_iff] at hy
    have hyh : ⁅y, h⁆ ∈ H := hy h ((h_mem_1577 h).mpr ⟨h_le_8398, h_loc_13772⟩)
    obtain ⟨h_arg_236, _⟩ := (h_mem_1577 _).mp hyh
    have h_loc_17408 : y ∈ Z := by
      rw [int_109]
      apply hs
      have := (int_109 _).mp h_arg_236
      rw [← lie_skew y h, lie_neg, neg_eq_zero] at this
      exact this
    rw [h_mem_1577]
    refine ⟨h_loc_17408, ?_⟩
    rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro w hw
    have exists_norm_reduction : (w : L) ∈ H := (h_mem_1577 w).mpr ⟨w.2, hw⟩
    obtain ⟨hb, hb'⟩ := (h_mem_1577 _).mp (hy w exists_norm_reduction)
    exact hb'
end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

theorem weight_apply_of_tripotent_ad {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieAlgebra.IsKilling ℂ L]
    (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (α : LieModule.Weight ℂ H L) : α h = 0 ∨ α h = 1 ∨ α h = -1 := by
  obtain ⟨x, hx, hx0⟩ := α.exists_ne_zero
  have hx' : x ∈ LieAlgebra.rootSpace H α := hx
  have e1 : ∀ k : H, ⁅(k : L), x⁆ = α k • x := fun k => by
    have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx' k
    simpa using this
  have e := h3 x
  simp only [e1 h, lie_smul, smul_smul] at e
  have : (α h * α h * α h - α h) • x = 0 := by rw [sub_smul, e, sub_self]
  have hc : α h * α h * α h - α h = 0 := (smul_eq_zero.mp this).resolve_right hx0
  have : α h * (α h - 1) * (α h + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
end

section
variable {N : ℕ} {c : Fin N → transform_compatible N ℂ}
theorem mul_vec_eq_zero_of_tripotent (A : transform_compatible N ℂ) (hA : A ^ 3 = A) (y : complex_coordinate_condition N ℂ) (hy : A *ᵥ (A *ᵥ y) = 0) : A *ᵥ y = 0 := by
  rw [← hA, pow_succ, pow_succ, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]

theorem exists_cartan_of_tripotent_matrix (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (h : complex_coordinate_condition N ℂ)
    (h3 : (∑ i, h i • c i) ^ 3 = ∑ i, h i • c i) :
    ∃ H : @LieSubalgebra ℂ (matrix_family_space c) _ (lie_ring_of_structure_constants ha hj) (lie_algebra_of_structure_constants ha hj),
      @LieSubalgebra.IsCartanSubalgebra ℂ (matrix_family_space c) _ (lie_ring_of_structure_constants ha hj) (lie_algebra_of_structure_constants ha hj) H ∧
      (show matrix_family_space c from h) ∈ H := by
  let _ := lie_ring_of_structure_constants ha hj
  let _ := lie_algebra_of_structure_constants ha hj
  exact exists_cartan_containing_of_kernel_stability (L := matrix_family_space c) h fun y hy => mul_vec_eq_zero_of_tripotent _ h3 y hy
end

section
variable {N : ℕ}
theorem eigenvector_matrix_intertwines_rational {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (v : ι → complex_coordinate_condition N ℂ) (A : transform_compatible N ℂ) (C : ι → ι → ℚ)
    (wed_100 : ∀ j, A *ᵥ v j = ∑ k, ((C k j : ℚ) : ℂ) • v k) :
    A * (Matrix.of fun r a => v (e a) r) =
      (Matrix.of fun r a => v (e a) r) * (Matrix.of fun k j => C (e k) (e j)).map (Rat.cast : ℚ → ℂ) := by
  ext r j
  have := congrFun (wed_100 (e j)) r
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  rw [this, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem is_unit_det_of_independent_columns {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (v : ι → complex_coordinate_condition N ℂ) (wed_100 : LinearIndependent ℂ v) :
    IsUnit (Matrix.of fun r a => v (e a) r).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact wed_100.comp e e.injective
end

section
variable {N : ℕ}
theorem eigenvector_matrix_intertwines_diagonal {ι : Type} (e : Fin N ≃ ι) (v : ι → complex_coordinate_condition N ℂ) (A : transform_compatible N ℂ) (d : ι → ℂ)
    (wed_100 : ∀ i, A *ᵥ v i = d i • v i) :
    A * (Matrix.of fun r a => v (e a) r) = (Matrix.of fun r a => v (e a) r) * diagonal (fun a => d (e a)) := by
  ext r a
  have := congrFun (wed_100 (e a)) r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.of_apply, this]
  ring

theorem card_filter_reindex_equiv {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun a _ => e a) (by simp) (fun a₁ _ a₂ _ h => e.injective h) ?_
  intro b hb
  exact ⟨e.symm b, by simpa using hb, by simp⟩
end

section
variable {ι K M N' : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N'] [Module K N']
  {P : RootPairing ι K M N'} (b : P.Base)

theorem root_coefficients_unique (f g : b.support → ℤ)
    (h : ∑ j : b.support, f j • P.root j = ∑ j : b.support, g j • P.root j) : f = g := by
  have hli : LinearIndependent K (fun j : b.support => P.root j) := b.linearIndepOn_root
  have := Fintype.linearIndependent_iff.mp hli (fun j => ((f j - g j : ℤ) : K)) (by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
    rw [h, sub_self])
  funext j
  have hj := this j
  exact_mod_cast sub_eq_zero.mp (by exact_mod_cast hj)

noncomputable def support_exponent (i : ι) : b.support → ℤ := fun j => (b.exists_root_eq_sum_int i).choose j

theorem root_eq_sum_simple_roots (i : ι) : P.root i = ∑ j : b.support, support_exponent b i j • P.root j := by
  obtain ⟨-, -, h⟩ := (b.exists_root_eq_sum_int i).choose_spec
  rw [h]
  exact (Finset.sum_coe_sort b.support (fun j => (b.exists_root_eq_sum_int i).choose j • P.root j)).symm

theorem root_coordinates_sign (i : ι) : (∀ j, 0 ≤ support_exponent b i j) ∨ (∀ j, support_exponent b i j ≤ 0) := by
  obtain ⟨-, h, -⟩ := (b.exists_root_eq_sum_int i).choose_spec
  rcases h with h | h
  · exact Or.inl fun j => h.le j
  · exact Or.inr fun j => h.le j

theorem root_coordinates_add {i j k : ι} (h : P.root k = P.root i + P.root j) :
    support_exponent b k = support_exponent b i + support_exponent b j := by
  apply root_coefficients_unique b
  rw [← root_eq_sum_simple_roots, h, root_eq_sum_simple_roots b i, root_eq_sum_simple_roots b j, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem simple_root_coordinates_eq_single [DecidableEq ι] (i : b.support) : support_exponent b i = Pi.single i 1 := by
  apply root_coefficients_unique b
  rw [← root_eq_sum_simple_roots]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem root_coordinates_injective {i j : ι} (h : support_exponent b i = support_exponent b j) : i = j := by
  apply P.root.injective
  rw [root_eq_sum_simple_roots b i, root_eq_sum_simple_roots b j, h]

theorem basis_weight_ne_zero (i : ι) [NeZero (2 : K)] : support_exponent b i ≠ 0 := by
  intro h0
  have := root_eq_sum_simple_roots b i
  rw [h0] at this
  simp at this
  exact P.ne_zero i this
end

section
open LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

abbrev coefficient_space : Type := ↥(LieSubalgebra.root (H := H))

variable {H} (b : (LieAlgebra.IsKilling.rootSystem H).Base)

def support_coefficient_family : (b.support ⊕ coefficient_space H) → (H → ℂ) := Sum.elim (fun _ => 0) (fun α => (α.1 : H → ℂ))

theorem root_system_root_apply (α : coefficient_space H) (x : H) :
    (LieAlgebra.IsKilling.rootSystem H).root α x = (α.1 : H → ℂ) x := by
  rw [LieAlgebra.IsKilling.rootSystem_root_apply]; rfl

theorem weight_coordinates_neg {α β : coefficient_space H} (h : (β.1 : H → ℂ) = -(α.1 : H → ℂ)) :
    support_exponent b β = -support_exponent b α := by
  apply root_coefficients_unique b
  rw [← root_eq_sum_simple_roots]
  have e : (LieAlgebra.IsKilling.rootSystem H).root β = -(LieAlgebra.IsKilling.rootSystem H).root α := by
    ext x; rw [root_system_root_apply, LinearMap.neg_apply, root_system_root_apply, h]; rfl
  rw [e, root_eq_sum_simple_roots b α, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, neg_smul]

theorem weight_coordinates_add {α β γ : coefficient_space H} (h : (γ.1 : H → ℂ) = (α.1 : H → ℂ) + (β.1 : H → ℂ)) :
    support_exponent b γ = support_exponent b α + support_exponent b β := by
  apply root_coordinates_add b
  ext x; rw [root_system_root_apply, LinearMap.add_apply, root_system_root_apply, root_system_root_apply, h]; rfl

theorem coefficient_space_ext {α β : coefficient_space H} (h : (α.1 : H → ℂ) = (β.1 : H → ℂ)) : α = β := by
  apply Subtype.ext
  exact LieModule.Weight.ext fun x => congrFun h x

theorem coefficient_function_ne_zero (α : coefficient_space H) : (α.1 : H → ℂ) ≠ 0 := by
  intro h0
  have := (Finset.mem_filter.mp α.2).2
  exact this h0
def support_relation_matrix : (b.support ⊕ coefficient_space H) → b.support → ℤ := Sum.elim (fun _ => 0) (support_exponent b)

variable (v : Module.Basis (b.support ⊕ coefficient_space H) ℂ L)
  (hv1 : ∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L))
  (polynomial_span_condition_holds : ∀ α : coefficient_space H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ))
include hv1 polynomial_span_condition_holds

theorem vector_mem_generalized_weight_space (x) : v x ∈ genWeightSpace L (support_coefficient_family b x) := by
  rcases x with i | α
  · rw [hv1]
    change _ ∈ LieAlgebra.rootSpace H 0
    rw [LieAlgebra.rootSpace_zero_eq]
    exact ((LieAlgebra.IsKilling.rootSystem H).coroot i).2
  · exact polynomial_span_condition_holds α

omit hv1 polynomial_span_condition_holds in
theorem coeff_eq_zero_off_single (a : (b.support ⊕ coefficient_space H) → ℂ) (y) (c : ℂ)
    (h : ∑ z, a z • v z = c • v y) : ∀ z, z ≠ y → a z = 0 := by
  classical
  have := Fintype.linearIndependent_iff.mp v.linearIndependent (fun z => a z - if z = y then c else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, h, sub_self])
  intro z hz
  simpa [hz] using this z

theorem weight_eq_of_coeff_ne_zero (χ : H → ℂ) (a : (b.support ⊕ coefficient_space H) → ℂ) (hu : ∑ z, a z • v z ∈ genWeightSpace L χ) :
    ∀ z, a z ≠ 0 → support_coefficient_family b z = χ := by
  classical
  set T := ∑ z, (if support_coefficient_family b z = χ then 0 else a z) • v z with hT
  set S := ∑ z, (if support_coefficient_family b z = χ then a z else 0) • v z with hS
  have hST : ∑ z, a z • v z = S + T := by
    rw [hS, hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  have h_loc_22687 : S ∈ genWeightSpace L χ := by
    refine sum_mem fun z _ => ?_
    split_ifs with hz
    · rw [← hz]; exact SMulMemClass.smul_mem _ (vector_mem_generalized_weight_space b v hv1 polynomial_span_condition_holds z)
    · simp
  have pol_110 : T ∈ genWeightSpace L χ := by
    have : T = ∑ z, a z • v z - S := by rw [hST]; abel
    rw [this]; exact sub_mem hu h_loc_22687
  have polynomial_relation_iff : T ∈ ⨆ ψ, ⨆ (_ : ψ ≠ χ), genWeightSpace L ψ := by
    refine sum_mem fun z _ => ?_
    split_ifs with hz
    · simp
    · exact LieSubmodule.mem_iSup_of_mem (support_coefficient_family b z) (LieSubmodule.mem_iSup_of_mem hz
        (SMulMemClass.smul_mem _ (vector_mem_generalized_weight_space b v hv1 polynomial_span_condition_holds z)))
  have adj_101 : T = 0 := by
    have hd := LieModule.iSupIndep_genWeightSpace ℂ H L χ
    have : T ∈ genWeightSpace L χ ⊓ ⨆ ψ, ⨆ (_ : ψ ≠ χ), genWeightSpace L ψ := ⟨pol_110, polynomial_relation_iff⟩
    exact (LieSubmodule.mem_bot _).mp (hd.le_bot this)
  have hz := Fintype.linearIndependent_iff.mp v.linearIndependent _ (hT.symm.trans adj_101)
  intro z h_loc_8439
  by_contra eva_108
  have := hz z
  simp [eva_108] at this
  exact h_loc_8439 this

theorem support_coordinates_add_of_bracket (C : (b.support ⊕ coefficient_space H) → (b.support ⊕ coefficient_space H) → (b.support ⊕ coefficient_space H) → ℚ)
    (hC : ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z) (x y z) (eva_108 : C x z y ≠ 0) :
    support_relation_matrix b z = support_relation_matrix b x + support_relation_matrix b y := by
  have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace (vector_mem_generalized_weight_space b v hv1 polynomial_span_condition_holds x) (vector_mem_generalized_weight_space b v hv1 polynomial_span_condition_holds y)
  rw [hC] at hm
  have e := weight_eq_of_coeff_ne_zero b v hv1 polynomial_span_condition_holds _ _ hm z (by exact_mod_cast eva_108)
  rcases x with i | α <;> rcases y with j | β <;> rcases z with k | γ <;>
    simp only [support_coefficient_family, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero] at e <;>
    simp only [support_relation_matrix, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero]
  · exact absurd e (coefficient_function_ne_zero γ)
  · exact absurd e.symm (coefficient_function_ne_zero β)
  · rw [coefficient_space_ext e]
  · exact absurd e.symm (coefficient_function_ne_zero α)
  · rw [coefficient_space_ext e]
  · have : (β.1 : H → ℂ) = -(α.1 : H → ℂ) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e.symm
    rw [weight_coordinates_neg b this]; simp
  · exact weight_coordinates_add b e
end

section
open LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] (b : (LieAlgebra.IsKilling.rootSystem H).Base)

theorem exists_inl_of_support_coordinates_zero (x) (h : support_relation_matrix b x = 0) : ∃ i, x = Sum.inl i := by
  rcases x with i | α
  · exact ⟨i, rfl⟩
  · exact absurd h (basis_weight_ne_zero b α)

theorem support_coordinates_injective_of_ne_zero (x y) (h : support_relation_matrix b x = support_relation_matrix b y) (h0 : support_relation_matrix b x ≠ 0) : x = y := by
  rcases x with i | α <;> rcases y with j | β
  · exact absurd rfl h0
  · exact absurd h.symm (basis_weight_ne_zero b β)
  · exact absurd h (basis_weight_ne_zero b α)
  · rw [root_coordinates_injective b h]

theorem support_coordinates_sign (x) : 0 ≤ support_relation_matrix b x ∨ support_relation_matrix b x ≤ 0 := by
  rcases x with i | α
  · exact Or.inl le_rfl
  · rcases root_coordinates_sign b α with h | h
    · exact Or.inl fun j => h j
    · exact Or.inr fun j => h j

open Classical in
theorem support_coordinates_simple_root (k : b.support) : support_relation_matrix b (Sum.inr k.1) = Pi.single k 1 := simple_root_coordinates_eq_single b k

theorem card_zero_support_coordinates [DecidablePred fun x : b.support ⊕ coefficient_space H => support_relation_matrix b x = 0] :
    (Finset.univ.filter fun x : b.support ⊕ coefficient_space H => support_relation_matrix b x = 0).card = Fintype.card b.support := by
  have : (Finset.univ.filter fun x : b.support ⊕ coefficient_space H => support_relation_matrix b x = 0) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    rcases x with i | α
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq]
      exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, iff_false]
      exact basis_weight_ne_zero b α
  rw [this, Finset.card_map, Finset.card_univ]

theorem lie_coroot_coroot_eq_zero (i j : b.support) :
    ⁅(((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L), (((LieAlgebra.IsKilling.rootSystem H).coroot j : H) : L)⁆ = 0 := by
  rw [← LieSubalgebra.coe_bracket, trivial_lie_zero]; rfl

variable (v : Module.Basis (b.support ⊕ coefficient_space H) ℂ L)
  (hv1 : ∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L))
  (polynomial_span_condition_holds : ∀ α : coefficient_space H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ))
include hv1 polynomial_span_condition_holds

theorem lie_weight_vector (k : H) (y) : ⁅(k : L), v y⁆ = support_coefficient_family b y k • v y := by
  rcases y with j | β
  · simp only [support_coefficient_family, Sum.elim_inl, zero_smul]
    rw [hv1, ← LieSubalgebra.coe_bracket, trivial_lie_zero]
    simp
  · have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (polynomial_span_condition_holds β) k
    simpa [support_coefficient_family] using this

theorem structure_coeff_zero_of_zero_weight (C : (b.support ⊕ coefficient_space H) → (b.support ⊕ coefficient_space H) → (b.support ⊕ coefficient_space H) → ℚ)
    (hC : ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z) (x y z) (hx : support_relation_matrix b x = 0) (hzy : z ≠ y) :
    C x z y = 0 := by
  obtain ⟨i, rfl⟩ := exists_inl_of_support_coordinates_zero b x hx
  have key := lie_weight_vector b v hv1 polynomial_span_condition_holds ((LieAlgebra.IsKilling.rootSystem H).coroot i) y
  rw [← hv1, hC] at key
  have := coeff_eq_zero_off_single b v (fun z => ((C (Sum.inl i) z y : ℚ) : ℂ)) y _ key z hzy
  exact_mod_cast this

theorem lie_cartan_eq_weight_dot_smul (k : H) (n : b.support → ℤ) (hn : ∀ j : b.support, ((j.1).1 : H → ℂ) k = n j) (x) :
    ⁅(k : L), v x⁆ = (((-(support_relation_matrix b x ⬝ᵥ (-n))) : ℤ) : ℂ) • v x := by
  rw [lie_weight_vector b v hv1 polynomial_span_condition_holds]
  congr 1
  rcases x with i | α
  · simp [support_coefficient_family, support_relation_matrix]
  · simp only [support_coefficient_family, Sum.elim_inr, support_relation_matrix]
    have e : (α.1 : H → ℂ) k = (∑ j : b.support, support_exponent b α j • (LieAlgebra.IsKilling.rootSystem H).root j) k := by
      rw [← root_system_root_apply, ← root_eq_sum_simple_roots]
    rw [e, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, root_system_root_apply, hn, zsmul_eq_mul, dotProduct, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, neg_neg, Int.cast_sum, Int.cast_mul]
end

section
variable {N : ℕ}
theorem triple_mul_vec_of_tripotent (A : transform_compatible N ℂ) (hA : A ^ 3 = A) (y : complex_coordinate_condition N ℂ) : A *ᵥ (A *ᵥ (A *ᵥ y)) = A *ᵥ y := by
  have : A * A * A = A := by rw [← pow_two, ← pow_succ, hA]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, this]

theorem matrix_eq_zero_of_mul_vec_eq_zero_1 (M : transform_compatible N ℂ) (h : ∀ y, M *ᵥ y = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [mul_vec_single_one] at this
  simpa using this

theorem cube_eq_zero_of_triple_mul_vec (A : transform_compatible N ℂ) (h : ∀ y, A *ᵥ (A *ᵥ (A *ᵥ y)) = 0) : A ^ 3 = 0 := by
  apply matrix_eq_zero_of_mul_vec_eq_zero_1
  intro y
  rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact h y
end

def ideal_independence_condition_1 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (b : (LieAlgebra.IsKilling.rootSystem H).Base),
  ∃ (v : Module.Basis (b.support ⊕ coefficient_space H) ℂ L)
    (C : (b.support ⊕ coefficient_space H) → (b.support ⊕ coefficient_space H) → (b.support ⊕ coefficient_space H) → ℚ),
    (∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L)) ∧
    (∀ α : coefficient_space H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ)) ∧
    ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z

def ideal_independence_condition : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H),
  (∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆) → (∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0) →
  ∀ (α : coefficient_space H) (x : L), x ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ) → ∀ y : L, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0

section
variable {N : ℕ}
theorem ad_single_eq_structure_matrix (L : IntegralLieBracket N) (R : Type) [CommRing R] (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  unfold ad
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ i) h
end

theorem finite_condition_of_integral_data (h_loc_9143 : lie_ideal_independence_condition) : dot_product_vanishing_of_local_star := by
  intro N c h hc hK h3 hz
  obtain ⟨l, E, C, wt, μ, hE, hb, hgr, bounded_field_representation_one, h_loc_3012, h_loc_14487, hbase, hrank, hh⟩ := h_loc_9143 N c h hc hK h3 hz
  obtain ⟨h1, h2⟩ := matrix_inverse_identities E hE
  have hb' : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ) := hb
  have hanti : ∀ i j, (∑ a, E a i • c a) *ᵥ (fun r => E r j) = -((∑ a, E a j • c a) *ᵥ (fun r => E r i)) :=
    fun i j => sum_smul_mul_vec_antisymm c hc.1 _ _
  have halt := alternating_columns_of_intertwining E hE (fun i => ∑ a, E a i • c a) C hb' hanti
  have h_loc_2086 := commutator_of_basis_expansions E hE c C hb' (commutator_sum_eq_ad_sum c hc.2)
  let L : IntegralLieBracket N := ⟨C, halt, h_loc_2086⟩
  have h_loc_21380 : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)} := by
    intro i j hi
    rw [ad_single_eq_structure_matrix, matrix_map_int_cast_self]
    exact mul_vec_single_mem_span (C i) j fun k hk => h_loc_3012 i j k hi hk
  let H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l := ⟨L, wt, hgr, bounded_field_representation_one, h_loc_21380⟩
  have hconj : ∀ i, (C i).map (Int.cast : ℤ → ℂ) = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb' i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have eventually_det_norm_controls_sum : ∀ y, ad H.L ℂ y = E⁻¹ * matrix_relation_combine c (E *ᵥ y) * E := by
    intro y
    show (∑ i, y i • (C i).map (Int.cast : ℤ → ℂ)) = E⁻¹ * (∑ k, (E *ᵥ y) k • c k) * E
    rw [sum_mul_vec_smul_eq_sum_columns]
    simp only [hconj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨l, H, μ, E⁻¹, ⟨?_, ?_, hbase, hrank⟩, is_unit_inverse_of_unit_det E hE, ?_, ?_⟩
  · refine det_ne_zero_of_gram_congruence E _ hE hK _ ?_
    ext i j
    rw [← cast_trace_product_eq_gram_congruence E hE c C hb' i j]
    simp [scaled_mul_mem_filtration]
    rfl
  · intro i hi
    rw [ad_single_eq_structure_matrix, matrix_map_int_cast_self]
    exact cube_eq_zero_of_conjugate E (∑ a, E a i • c a) hE (C i) (hconj i) (h_loc_14487 i hi)
  · intro x
    rw [eventually_det_norm_controls_sum, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.mul_assoc (E⁻¹ * matrix_relation_combine c x) E E⁻¹, h2,
      Matrix.mul_one]
  · have := congrArg (fun M => E⁻¹ * M * E⁻¹) hh
    rw [← Matrix.mul_assoc E⁻¹ E, h1, Matrix.one_mul] at this
    rw [← this, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem integral_data_of_rational_data (hq : root_independence_condition) : lie_ideal_independence_condition := by
  intro N c h0 hc hK h3 hz
  obtain ⟨l, E, C, wt, μ, hE, hb, hgr, bounded_field_representation_one, h_loc_3012, h_loc_14487, hbase, hrank, hh⟩ := hq N c h0 hc hK h3 hz
  have hb' : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Rat.cast : ℚ → ℂ) := hb
  obtain ⟨D, FiniteReductionBounds, hD, house_zero_2, hbz⟩ := exists_scaled_integral_structure_matrices c E C hb'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨l, (D : ℂ) • E, FiniteReductionBounds, wt, μ, ?_, hbz, ?_, bounded_field_representation_one, ?_, ?_, hbase, hrank, ?_⟩
  · rw [Matrix.det_smul]; exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hD0)) hE
  · intro i j k h1; exact hgr i j k (fun h2 => h1 ((house_zero_2 i k j).mpr h2))
  · intro i j k hi hk; exact (house_zero_2 i k j).mpr (h_loc_3012 i j k hi hk)
  · intro i hi
    have e : (∑ a, ((D : ℂ) • E) a i • c a) = (D : ℂ) • ∑ a, E a i • c a := by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    have h_loc_24669 : (∑ a, E a i • c a) ^ 3 = 0 := h_loc_14487 i hi
    show (∑ a, ((D : ℂ) • E) a i • c a) ^ 3 = 0
    rw [e, smul_pow, h_loc_24669, smul_zero]
  · rw [Matrix.mul_smul, hh, Matrix.smul_mul]

theorem finite_condition_of_rational_data (hq : root_independence_condition) : dot_product_vanishing_of_local_star := finite_condition_of_integral_data (integral_data_of_rational_data hq)

theorem rational_data_of_linear_independence (hI : root_ideal_condition) : root_independence_condition := by
  intro N c h0 hc hK h3 hz
  obtain ⟨ι, _, l, v, C, wt, μ, hli, hcard, wed_100, hgr, bounded_field_representation_one, h_loc_3012, h_loc_14487, hbase, hrank, hh⟩ :=
    hI N c h0 hc hK h3 hz
  classical
  let e : Fin N ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hcol : ∀ a, (fun r => (Matrix.of fun r a => v (e a) r) r a) = v (e a) := fun a => rfl
  refine ⟨l, Matrix.of fun r a => v (e a) r, fun a => Matrix.of fun k j => C (e a) (e k) (e j),
    fun a => wt (e a), μ, is_unit_det_of_independent_columns e v hli, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    rw [hcol]
    exact eigenvector_matrix_intertwines_rational e v (matrix_relation_combine c (v (e a))) (C (e a)) (wed_100 (e a))
  · intro a j k h1; exact hgr (e a) (e j) (e k) h1
  · intro a b h1 h2; exact e.injective (bounded_field_representation_one _ _ h1 h2)
  · intro a j k hi hk; exact h_loc_3012 (e a) (e j) (e k) hi (fun h => hk (e.injective h))
  · intro a hi; rw [hcol]; exact h_loc_14487 (e a) hi
  · intro k; obtain ⟨i, hi⟩ := hbase.1 k; exact ⟨e.symm i, by simpa using hi⟩
  · intro a; exact hbase.2 (e a)
  · convert (card_filter_reindex_equiv e (fun i => wt i = 0)).trans hrank
  · exact eigenvector_matrix_intertwines_diagonal e v (matrix_relation_combine c h0) (fun i => (((-(wt i ⬝ᵥ μ) : ℤ)) : ℂ)) hh

theorem finite_condition_of_linear_independence (hI : root_ideal_condition) : dot_product_vanishing_of_local_star := finite_condition_of_rational_data (rational_data_of_linear_independence hI)

set_option maxHeartbeats 1000000 in
theorem linear_independence_of_algebra_conditions (hA : ideal_independence_condition_1) (hB : ideal_independence_condition) : root_ideal_condition := by
  intro N c h0 hc hK h3 hz
  letI := lie_ring_of_structure_constants hc.1 hc.2
  letI := lie_algebra_of_structure_constants hc.1 hc.2
  haveI := is_killing_matrix_family hc.1 hc.2 hK
  have h_loc_24669 : (∑ i, h0 i • c i) ^ 3 = ∑ i, h0 i • c i := h3
  obtain ⟨H, hH, finite_place_matrix_height⟩ := exists_cartan_of_tripotent_matrix hc.1 hc.2 h0 h_loc_24669
  haveI := hH
  obtain ⟨b⟩ := RootPairing.nonempty_base (LieAlgebra.IsKilling.rootSystem H)
  obtain ⟨v, C, hv1, polynomial_span_condition_holds, hC⟩ := hA (matrix_family_space c) H b
  let com_109 : H := ⟨h0, finite_place_matrix_height⟩
  have h_loc_2947 : ∀ y : matrix_family_space c, ⁅(com_109 : matrix_family_space c), ⁅(com_109 : matrix_family_space c), ⁅(com_109 : matrix_family_space c), y⁆⁆⁆ = ⁅(com_109 : matrix_family_space c), y⁆ :=
    fun y => triple_mul_vec_of_tripotent _ h_loc_24669 y
  have com_102 : ∀ j : b.support, ∃ n : ℤ, ((j.1).1 : H → ℂ) com_109 = n := by
    intro j
    rcases weight_apply_of_tripotent_ad com_109 h_loc_2947 j.1.1 with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose n hn using com_102
  have hinj : ∀ z : matrix_family_space c, (∀ y : matrix_family_space c, ⁅z, ⁅(com_109 : matrix_family_space c), y⁆⁆ = 0) → z = 0 := by
    intro z hzy
    apply hz z
    apply matrix_eq_zero_of_mul_vec_eq_zero_1
    intro y
    rw [← Matrix.mulVec_mulVec]
    exact hzy y
  let s : Fin (Fintype.card b.support) ≃ b.support := (Fintype.equivFin b.support).symm
  have hwt : ∀ x y : b.support ⊕ coefficient_space H, (fun k => support_relation_matrix b x (s k)) = (fun k => support_relation_matrix b y (s k)) →
      support_relation_matrix b x = support_relation_matrix b y := by
    intro x y h; funext j; have := congrFun h (s.symm j); simpa using this
  refine ⟨b.support ⊕ coefficient_space H, inferInstance, Fintype.card b.support, fun x => v x, C,
    fun x k => support_relation_matrix b x (s k), fun k => -n (s k), v.linearIndependent, ?_, fun x y => hC x y, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← Module.finrank_eq_card_basis v]; exact Module.finrank_fin_fun ℂ
  · intro x y z eva_108; funext k; simp [support_coordinates_add_of_bracket b v hv1 polynomial_span_condition_holds C hC x y z eva_108]
  · intro x y h1 h2
    apply support_coordinates_injective_of_ne_zero b x y (hwt x y h1)
    intro h_loc_23187; apply h2; funext k; simp [h_loc_23187]
  · intro x y z hx hzy
    apply structure_coeff_zero_of_zero_weight b v hv1 polynomial_span_condition_holds C hC x y z _ hzy
    funext j; have := congrFun hx (s.symm j); simpa using this
  · intro x hx
    rcases x with i | α
    · exact absurd (by funext k; rfl) hx
    · apply cube_eq_zero_of_triple_mul_vec
      intro y
      exact hB (matrix_family_space c) H com_109 h_loc_2947 hinj α (v (Sum.inr α)) (polynomial_span_condition_holds α) y
  · intro k
    refine ⟨Sum.inr (s k).1, ?_⟩
    funext k'
    classical
    show support_relation_matrix b (Sum.inr (s k).1) (s k') = _
    rw [support_coordinates_simple_root b (s k)]
    simp [Pi.single_apply, s.injective.eq_iff]
  · intro x
    rcases support_coordinates_sign b x with h | h
    · exact Or.inl fun k => by simpa using h (s k)
    · exact Or.inr fun k => by simpa using h (s k)
  · have : (Finset.univ.filter fun x : b.support ⊕ coefficient_space H => (fun k => support_relation_matrix b x (s k)) = 0) =
        (Finset.univ.filter fun x : b.support ⊕ coefficient_space H => support_relation_matrix b x = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; funext j; have := congrFun h (s.symm j); simpa using this
      · intro h; funext k; simp [h]
    rw [this]
    convert card_zero_support_coordinates b
  · intro x
    have e := lie_cartan_eq_weight_dot_smul b v hv1 polynomial_span_condition_holds com_109 n hn x
    have hd : ((fun k => support_relation_matrix b x (s k)) ⬝ᵥ fun k => -n (s k)) = support_relation_matrix b x ⬝ᵥ (-n) := by
      simp only [dotProduct, Pi.neg_apply]
      exact Equiv.sum_comp s (fun j => support_relation_matrix b x j * -n j)
    rw [hd]
    exact e

theorem finite_condition_of_algebra_conditions (hA : ideal_independence_condition_1) (hB : ideal_independence_condition) : dot_product_vanishing_of_local_star := finite_condition_of_linear_independence (linear_independence_of_algebra_conditions hA hB)

section
open LieAlgebra LieModule LieAlgebra.IsKilling

def weight_independence_condition : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H),
  (∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆) → (∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0) →
  ∀ α β : Weight ℂ H L, α.IsNonZero → chainLength α β ≤ 2

theorem algebra_condition_of_ring_data (hG : weight_independence_condition) : ideal_independence_condition := by
  intro L _ _ _ _ H _ h h3 hinj α x hx y
  have hα : (α.1).IsNonZero := (Finset.mem_filter.mp α.2).2
  have key : ∀ (χ : H → ℂ), ∀ y ∈ genWeightSpace L χ, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0 := by
    intro χ y hy
    have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace hx
      (lie_mem_genWeightSpace_of_mem_genWeightSpace hx (lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy))
    by_cases hχ : genWeightSpace L χ = ⊥
    · rw [hχ] at hy
      rw [(LieSubmodule.mem_bot y).mp hy]; simp
    let β : Weight ℂ H L := ⟨χ, hχ⟩
    by_contra eva_108
    have commuting_matrix_polynomial_relation : rootSpace H ((3 : ℤ) • (α.1 : H → ℂ) + β) ≠ ⊥ := by
      intro h0
      have e : (α.1 : H → ℂ) + ((α.1 : H → ℂ) + ((α.1 : H → ℂ) + χ)) = (3 : ℤ) • (α.1 : H → ℂ) + β := by
        change _ = (3 : ℤ) • (α.1 : H → ℂ) + χ
        funext k; simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]; push_cast
        simp only [Pi.mul_apply, Pi.ofNat_apply]; ring
      rw [e] at hm
      change _ ∈ rootSpace H _ at hm
      rw [h0] at hm
      exact eva_108 ((LieSubmodule.mem_bot _).mp hm)
    rw [rootSpace_zsmul_add_ne_bot_iff α.1 β hα 3] at commuting_matrix_polynomial_relation
    have h1 := chainTopCoeff_add_chainBotCoeff α.1 β
    have h2 := hG L H h h3 hinj α.1 β hα
    omega
  have hy : y ∈ (⊤ : LieSubmodule ℂ H L) := LieSubmodule.mem_top y
  rw [← iSup_genWeightSpace_eq_top ℂ H L] at hy
  induction hy using LieSubmodule.iSup_induction' with
  | mem χ y hy => exact key χ y hy
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, lie_add, lie_add, h₁, h₂, add_zero]
end

theorem finite_condition_of_ring_data (hA : ideal_independence_condition_1) (hG : weight_independence_condition) : dot_product_vanishing_of_local_star := finite_condition_of_algebra_conditions hA (algebra_condition_of_ring_data hG)


section
open LieAlgebra LieModule LieAlgebra.IsKilling

def lie_ideal_basis_condition : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra], ∃ e : coefficient_space H → L,
    (∀ α, e α ∈ rootSpace H (α.1 : H → ℂ) ∧ e α ≠ 0) ∧
    (∀ α β γ : coefficient_space H, (γ.1 : H → ℂ) = α.1 + β.1 → ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • e γ) ∧
    ∀ α β : coefficient_space H, (β.1 : H → ℂ) = -(α.1 : H → ℂ) → ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • ((coroot α.1 : H) : L)

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem sum_single_rat_smul {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → L) (z0 : ι) (c : ℚ) :
    ∑ z, (((Pi.single z0 c : ι → ℚ) z : ℚ) : ℂ) • w z = (c : ℂ) • w z0 := by
  rw [Finset.sum_eq_single z0]
  · simp
  · intro z _ hz; simp [Pi.single_apply, hz]
  · simp

theorem coroot_eq_sum_simple_coroots (b : (LieAlgebra.IsKilling.rootSystem H).Base) (α : coefficient_space H) :
    ∃ c : b.support → ℤ, ∑ i, (c i : ℂ) • (((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L) =
      ((coroot α.1 : H) : L) := by
  have h1 := b.coroot_mem_span_int α
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  rw [← rootSystem_coroot_apply, ← hc]
  simp [Int.cast_smul_eq_zsmul]
end

section
open LieAlgebra LieModule LieAlgebra.IsKilling

theorem algebra_condition_of_rational_data (hq : lie_ideal_basis_condition) : ideal_independence_condition_1 := by
  intro L _ _ _ _ H _ b
  classical
  obtain ⟨e, he, log_height_add_le_of_finrank_le, hneg⟩ := hq L H
  set cr : b.support → L := fun i => (((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L) with h_loc_16502
  set w : b.support ⊕ coefficient_space H → L := Sum.elim cr e with hw
  have hind : iSupIndep fun χ : H → ℂ => (genWeightSpace L χ : Submodule ℂ L) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H L)
  have h_mem_670 : ∀ i, cr i ∈ (genWeightSpace L (0 : H → ℂ) : Submodule ℂ L) := by
    intro i
    change cr i ∈ ((rootSpace H 0 : LieSubmodule ℂ H L) : Submodule ℂ L)
    rw [rootSpace_zero_eq]
    exact ((LieAlgebra.IsKilling.rootSystem H).coroot i).2
  have h_linIndep_5 : LinearIndependent ℂ cr := by
    have h0 : LinearIndependent ℂ (fun i : b.support => ((LieAlgebra.IsKilling.rootSystem H).coroot i : H)) :=
      b.linearIndepOn_coroot
    exact h0.map' H.toSubmodule.subtype (Submodule.ker_subtype _)
  have h_inj_75 : Function.Injective (fun α : coefficient_space H => (α.1 : H → ℂ)) := by
    intro α β h; exact coefficient_space_ext h
  have h_linIndep_78 : LinearIndependent ℂ e :=
    (hind.comp h_inj_75).linearIndependent _ (fun α => (he α).1) (fun α => (he α).2)
  have hdis : Disjoint (Submodule.span ℂ (Set.range cr)) (Submodule.span ℂ (Set.range e)) := by
    refine (hind (0 : H → ℂ)).mono ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h_mem_670 i
    · rw [Submodule.span_le]; rintro _ ⟨α, rfl⟩
      exact Submodule.mem_iSup_of_mem (α.1 : H → ℂ) (Submodule.mem_iSup_of_mem (coefficient_function_ne_zero α) (he α).1)
  have hli : LinearIndependent ℂ w := h_linIndep_5.sum_type h_linIndep_78 hdis
  have szp_100 : Submodule.span ℂ (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) = ⊤ := by
    have hr : (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) =
        (LieAlgebra.IsKilling.rootSystem H).coroot '' (b.support : Set (coefficient_space H)) := by
      ext x; simp
    rw [hr, b.span_coroot_support]
    exact RootPairing.IsRootSystem.span_coroot_eq_top
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    have h_mem_1482 : (⨆ χ : H → ℂ, (genWeightSpace L χ : Submodule ℂ L)) = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top, LieSubmodule.top_toSubmodule]
    rw [← h_mem_1482, iSup_le_iff]
    intro χ
    by_cases h_le_4882 : χ = 0
    · subst h_le_4882
      intro x hx
      change x ∈ ((rootSpace H 0 : LieSubmodule ℂ H L) : Submodule ℂ L) at hx
      rw [rootSpace_zero_eq] at hx
      have h1 : (⟨x, hx⟩ : H) ∈ Submodule.span ℂ (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) := by
        rw [szp_100]; exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := H.toSubmodule.subtype) h1
      rw [← Submodule.span_image, ← Set.range_comp] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
    · by_cases hbot : genWeightSpace L χ = ⊥
      · rw [hbot]; simp
      · let β : Weight ℂ H L := ⟨χ, hbot⟩
        have hβ : β.IsNonZero := fun h0 => h_le_4882 h0
        let α : coefficient_space H := ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
        intro x hx
        have h1 := finrank_rootSpace_eq_one β hβ
        have hex : e α ∈ rootSpace H (β : H → ℂ) := (he α).1
        have eva_108 : (⟨e α, hex⟩ : rootSpace H (β : H → ℂ)) ≠ 0 := by
          intro h0; apply (he α).2; exact congrArg Subtype.val h0
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ eva_108).mp h1 ⟨x, hx⟩
        have hx' : x = c • e α := by
          have := congrArg Subtype.val hc; simpa using this.symm
        rw [hx']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr α, rfl⟩)
  have log_height_rat_cast_le_1 : ∀ x y, ∃ q : (b.support ⊕ coefficient_space H) → ℚ, ⁅w x, w y⁆ = ∑ z, ((q z : ℚ) : ℂ) • w z := by
    rintro (i | α) (j | β)
    · refine ⟨0, ?_⟩
      simp only [hw, Sum.elim_inl, Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero]
      exact lie_coroot_coroot_eq_zero b i j
    · have hact := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he β).1 ((LieAlgebra.IsKilling.rootSystem H).coroot i)
      have hn := apply_coroot_eq_cast (i.1.1) β.1
      refine ⟨Pi.single (Sum.inr β) (((chainBotCoeff (i.1.1 : H → ℂ) β.1 : ℤ) - (chainTopCoeff (i.1.1 : H → ℂ) β.1 : ℤ) : ℤ) : ℚ), ?_⟩
      rw [sum_single_rat_smul]
      simp only [hw, h_loc_16502, Sum.elim_inl, Sum.elim_inr]
      rw [← LieSubalgebra.coe_bracket_of_module, hact, rootSystem_coroot_apply, hn]
      push_cast; rfl
    · have hact := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he α).1 ((LieAlgebra.IsKilling.rootSystem H).coroot j)
      have hn := apply_coroot_eq_cast (j.1.1) α.1
      refine ⟨Pi.single (Sum.inr α) (-(((chainBotCoeff (j.1.1 : H → ℂ) α.1 : ℤ) - (chainTopCoeff (j.1.1 : H → ℂ) α.1 : ℤ) : ℤ) : ℚ)), ?_⟩
      rw [sum_single_rat_smul]
      simp only [hw, h_loc_16502, Sum.elim_inl, Sum.elim_inr]
      rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module, hact, rootSystem_coroot_apply, hn]
      push_cast; rw [neg_smul]
    · by_cases hz : (β.1 : H → ℂ) = -(α.1 : H → ℂ)
      · obtain ⟨q0, tan_101⟩ := hneg α β hz
        obtain ⟨c, hc⟩ := coroot_eq_sum_simple_coroots b α
        refine ⟨Sum.elim (fun i => q0 * c i) 0, ?_⟩
        simp only [hw, Sum.elim_inr]
        rw [tan_101, ← hc, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero,
          add_zero, Finset.smul_sum, smul_smul, Rat.cast_mul, Rat.cast_intCast, h_loc_16502]
      · by_cases hγ : ∃ γ : coefficient_space H, (γ.1 : H → ℂ) = α.1 + β.1
        · obtain ⟨γ, hγ⟩ := hγ
          obtain ⟨q0, tan_101⟩ := log_height_add_le_of_finrank_le α β γ hγ
          refine ⟨Pi.single (Sum.inr γ) q0, ?_⟩
          rw [sum_single_rat_smul]; exact tan_101
        · refine ⟨0, ?_⟩
          simp only [Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero, hw, Sum.elim_inr]
          have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace (he α).1 (he β).1
          by_cases hbot : genWeightSpace L ((α.1 : H → ℂ) + (β.1 : H → ℂ)) = ⊥
          · rw [hbot] at hm; exact (LieSubmodule.mem_bot _).mp hm
          · exfalso
            let δ : Weight ℂ H L := ⟨_, hbot⟩
            have hδ : δ.IsNonZero := by
              intro h0
              apply hz
              have h_loc_23187 : (α.1 : H → ℂ) + (β.1 : H → ℂ) = 0 := h0
              funext k
              have := congrFun h_loc_23187 k
              simp only [Pi.add_apply, Pi.zero_apply] at this
              simp only [Pi.neg_apply]
              linear_combination this
            exact hγ ⟨⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ⟩⟩, rfl⟩
  choose C hC using log_height_rat_cast_le_1
  refine ⟨Module.Basis.mk hli commuting_matrix_polynomial_relation, fun x z y => C x y z, ?_, ?_, ?_⟩
  · intro i; rw [Module.Basis.mk_apply]; rfl
  · intro α; rw [Module.Basis.mk_apply]; exact (he α).1
  · intro x y; simp only [Module.Basis.mk_apply]; exact hC x y
end

theorem finite_condition_of_rational_algebra_data (hq : lie_ideal_basis_condition) (hG : weight_independence_condition) : dot_product_vanishing_of_local_star := finite_condition_of_ring_data (algebra_condition_of_rational_data hq) hG

end finite_scale_index.valuation_matrix_subring
