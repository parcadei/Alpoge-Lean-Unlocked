import P.ExistsNormalizedGenericPoint_M31616

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure IntegralSymplecticAffineMap (ν : Type) [Fintype ν] where
  map : period_coordinate_space ν ≃ₗ[ℝ] period_coordinate_space ν
  mat_110 : (ν → ℤ) × (ν → ℤ)
  map_lattice : ∀ l, ∃ l', map (period_lattice_vector l) = period_lattice_vector l'
  symm_preserves_lattice : ∀ l, ∃ l', map.symm (period_lattice_vector l) = period_lattice_vector l'
  sym_map : ∀ a b, real_pairing (map a) (map b) = real_pairing a b

def IntegralSymplecticAffineMap.symplectic_period_relation (T : IntegralSymplecticAffineMap ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a,
    period_vector W (T.map a) = A *ᵥ period_vector Ω a) ∧
    ∀ a, theta_value_1 Ω a = κ * stable_of_integral_pairing 1 (torsion_card_le_degree_pow 2 T.mat_110) (theta_value_1 W) (T.map a)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem taylor_substitution_of_scaled_coordinates {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ U', U * U' = 1 ∧ U' * U = 1 :=
  ⟨U⁻¹, mul_nonsing_inv U hU, nonsing_inv_mul U hU⟩

private theorem laurent_series_map_mul_1 {R : Type} [CommRing R] {U U' : Matrix ν ν ℤ} (h : U * U' = 1) :
    U.map ((↑) : ℤ → R) * U'.map (↑) = 1 := by
  have h1 := map_mul (Int.castRingHom R).mapMatrix U U'
  rw [h, map_one] at h1
  exact h1.symm

omit [DecidableEq ν] in
private theorem cast_mul_vec_zmod {R : Type} [CommRing R] (U : Matrix ν ν ℤ) (l : ν → ℤ) :
    (fun i => ((U *ᵥ l) i : R)) = U.map (↑) *ᵥ fun i => (l i : R) := by
  funext i
  simp [mulVec, dotProduct]

omit [DecidableEq ν] in
private theorem complexify_matrix_mul_vec (U : Matrix ν ν ℤ) (x : ν → ℝ) :
    complexify_vector_1 (U.map (↑) *ᵥ x) = U.map (↑) *ᵥ complexify_vector_1 x := by
  funext i
  simp [complexify_vector_1, mulVec, dotProduct]

private theorem even_quadratic_form_sub_diagonal {S : Matrix ν ν ℤ} (hS : S.IsSymm) (l : ν → ℤ) :
    Even (l ⬝ᵥ S *ᵥ l - l ⬝ᵥ S.diag) := by
  let f : ν × ν → ZMod 2 :=
    fun p => l p.1 * (S p.1 p.2 * l p.2) - if p.1 = p.2 then (l p.1 * S p.1 p.2 : ZMod 2) else 0
  have h : ∑ p, f p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
      (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
    · have : f p.swap = f p := by
        simp only [f, Prod.fst_swap, Prod.snd_swap, hS.apply p.1 p.2]
        obtain h | h := eq_or_ne p.1 p.2
        · simp only [h]
        · rw [ite_eq_right h, ite_eq_right h.symm]
          ring
      rw [this, CharTwo.add_self_eq_zero]
    · have h : p.2 = p.1 := congrArg Prod.fst e
      simp only [f, h, ite_true]
      generalize (l p.1 : ZMod 2) = x
      generalize (S p.1 p.1 : ZMod 2) = y
      revert x y
      decide
  rw [← ZMod.intCast_eq_zero_iff_even, ← h, Fintype.sum_prod_type]
  simp [f, dotProduct, mulVec, Finset.mul_sum]

omit [Fintype ν] [DecidableEq ν] in
theorem orbit_approximation_add_symmetric_integral (h : is_period_matrix Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    is_period_matrix (Ω + S.map (↑)) := by
  refine ⟨h.1.add (hS.map _), ?_⟩
  convert h.2 using 1
  ext i j
  simp

theorem orbit_approximation_unimodular_congruence (h : is_period_matrix Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    is_period_matrix ((U.map (↑))ᵀ * Ω * U.map (↑)) := by
  obtain ⟨U', h1, h2⟩ := taylor_substitution_of_scaled_coordinates hU
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.1.eq, Matrix.mul_assoc]
  · have h3 : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      simpa [mulVec_mulVec, laurent_series_map_mul_1 h2] using congrArg (U'.map ((↑) : ℤ → ℝ)).mulVec e
    convert h.2.conjTranspose_mul_mul_same h3 using 1
    ext i j
    simp [mul_apply, Finset.sum_mul]

omit [Fintype ν] [DecidableEq ν] in
theorem exists_symmetric_translation_preimage (h : is_period_matrix Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ W : Matrix ν ν ℂ, is_period_matrix W ∧ W + S.map (↑) = Ω := by
  refine ⟨_, orbit_approximation_add_symmetric_integral h hS.neg, ?_⟩
  ext i j
  simp

theorem exists_congruence_preimage (h : is_period_matrix Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ W : Matrix ν ν ℂ, is_period_matrix W ∧ (U.map (↑))ᵀ * W * U.map (↑) = Ω := by
  obtain ⟨U', h1, h2⟩ := taylor_substitution_of_scaled_coordinates hU
  refine ⟨_, orbit_approximation_unimodular_congruence h (isUnit_det_of_left_inverse h1), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, laurent_series_map_mul_1 h2,
    transpose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem symplectic_period_relation_translation {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ T : IntegralSymplecticAffineMap ν, ∀ Ω : Matrix ν ν ℂ, is_period_matrix Ω → T.symplectic_period_relation Ω (Ω + S.map (↑)) 1 := by
  let R : Matrix ν ν ℝ := S.map (↑)
  let T : IntegralSymplecticAffineMap ν :=
    { map :=
        { toFun := fun a => (a.1, a.2 - R *ᵥ a.1)
          invFun := fun a => (a.1, a.2 + R *ᵥ a.1)
          map_add' := fun a b => Prod.ext rfl (by
            simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel)
          map_smul' := fun c a => Prod.ext rfl (by simp [mulVec_smul, smul_sub])
          left_inv := fun a => by simp
          right_inv := fun a => by simp }
      mat_110 := (0, -S.diag)
      map_lattice := fun l => ⟨(l.1, l.2 - S *ᵥ l.1), Prod.ext rfl (by
        funext i
        simp [period_lattice_vector, R, mulVec, dotProduct])⟩
      symm_preserves_lattice := fun l => ⟨(l.1, l.2 + S *ᵥ l.1), Prod.ext rfl (by
        funext i
        change (period_lattice_vector l).2 i + (R *ᵥ (period_lattice_vector l).1) i = _
        simp [period_lattice_vector, R, mulVec, dotProduct])⟩
      sym_map := fun a b => by
        have h : a.1 ⬝ᵥ R *ᵥ b.1 = (R *ᵥ a.1) ⬝ᵥ b.1 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, (hS.map _ : R.IsSymm).eq]
        simp [real_pairing, h] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, period_vector (Ω + S.map (↑)) (T.map a) = period_vector Ω a := fun a => by
    change (Ω + S.map (↑)) *ᵥ complexify_vector_1 a.1 + complexify_vector_1
      (a.2 - R *ᵥ a.1) = Ω *ᵥ complexify_vector_1 a.1 + complexify_vector_1 a.2
    rw [sub_eq_add_neg, complexify_add_1, complexify_neg, complexify_matrix_mul_vec, add_mulVec]
    abel
  refine ⟨one_ne_zero, ⟨1, by simp, fun a => by rw [hper, one_mulVec]⟩, fun a => ?_⟩
  let d : ν → ℂ := fun i => (S i i : ℂ) / 2
  have h1 : period_vector (Ω + S.map (↑)) (torsion_card_le_degree_pow 2 T.mat_110) = -d := by
    funext i
    simp [period_vector, torsion_card_le_degree_pow, T, period_lattice_vector, complexify_vector_1, d, mulVec, dotProduct,
      div_eq_inv_mul]
  have h2 : (T.map a + torsion_card_le_degree_pow 2 T.mat_110).1 = a.1 := by
    funext i
    simp [torsion_card_le_degree_pow, T, period_lattice_vector]
  have h3 : ((real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map a) : ℝ) : ℂ) = complexify_vector_1 a.1 ⬝ᵥ d := by
    simp [real_pairing, torsion_card_le_degree_pow, T, period_lattice_vector, complexify_vector_1, d, dotProduct, div_eq_inv_mul,
      mul_comm]
  have h4 : riemann_theta (Ω + S.map (↑)) (period_vector Ω a + -d) = riemann_theta Ω
    (period_vector Ω a) := tsum_congr fun l => by
    obtain ⟨k, hk⟩ := even_quadratic_form_sub_diagonal hS l
    have h5 : (fun i => (l i : ℂ)) ⬝ᵥ S.map (↑) *ᵥ (fun i => (l i : ℂ)) - (fun i =>
      (l i : ℂ)) ⬝ᵥ (2 • d) = 2 * k := by
      have abv_100 : 2 • d = fun i => (S i i : ℂ) :=
        funext fun i => by simp only [d, Pi.smul_apply, nsmul_eq_mul]; ring
      rw [abv_100]
      simpa [dotProduct, mulVec, two_mul] using congrArg ((↑) : ℤ → ℂ) hk
    rw [← mul_one (complex_phase (_ ⬝ᵥ (Ω *ᵥ _ + _))), ← complex_phase_even k, ← complex_phase_add, ← h5]
    congr 1
    simp only [add_mulVec, dotProduct_add, smul_add, smul_neg, dotProduct_neg]
    ring
  rw [one_mul, stable_of_integral_pairing, theta_value_1, theta_value_1, period_vector_add, hper, h1, h2, h3, h4,
    ← mul_assoc, ← complex_phase_add]
  congr 2
  simp

theorem symplectic_period_relation_congruence {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ T : IntegralSymplecticAffineMap ν, ∀ Ω : Matrix ν ν ℂ, is_period_matrix Ω →
      T.symplectic_period_relation Ω ((U.map (↑))ᵀ * Ω * U.map (↑)) 1 := by
  obtain ⟨U', h1, h2⟩ := taylor_substitution_of_scaled_coordinates hU
  let R : Matrix ν ν ℝ := U.map (↑)
  let R' : Matrix ν ν ℝ := U'.map (↑)
  have h3 : R * R' = 1 := laurent_series_map_mul_1 h1
  have h4 : R' * R = 1 := laurent_series_map_mul_1 h2
  let T : IntegralSymplecticAffineMap ν :=
    { map :=
        { toFun := fun a => (R' *ᵥ a.1, Rᵀ *ᵥ a.2)
          invFun := fun a => (R *ᵥ a.1, R'ᵀ *ᵥ a.2)
          map_add' := fun a b => Prod.ext (mulVec_add ..) (mulVec_add ..)
          map_smul' := fun c a => Prod.ext (mulVec_smul ..) (mulVec_smul ..)
          left_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h3, transpose_one, one_mulVec]
          right_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h4, transpose_one, one_mulVec] }
      mat_110 := 0
      map_lattice := fun l => ⟨(U' *ᵥ l.1, Uᵀ *ᵥ l.2),
        Prod.ext (cast_mul_vec_zmod U' l.1).symm (cast_mul_vec_zmod Uᵀ l.2).symm⟩
      symm_preserves_lattice := fun l => ⟨(U *ᵥ l.1, U'ᵀ *ᵥ l.2),
        Prod.ext (cast_mul_vec_zmod U l.1).symm (cast_mul_vec_zmod U'ᵀ l.2).symm⟩
      sym_map := fun a b => by
        have h : ∀ x y : ν → ℝ, (R' *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ y) = x ⬝ᵥ y := fun x y => by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h3, one_mulVec]
        change (R' *ᵥ a.1) ⬝ᵥ (Rᵀ *ᵥ b.2) - (Rᵀ *ᵥ a.2) ⬝ᵥ (R' *ᵥ b.1) = _
        rw [h, dotProduct_comm (Rᵀ *ᵥ a.2), h, real_pairing, dotProduct_comm b.1] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, period_vector ((U.map (↑))ᵀ * Ω * U.map (↑)) (T.map a) =
    (U.map (↑))ᵀ *ᵥ period_vector Ω a := fun a => by
    change _ *ᵥ complexify_vector_1 (R' *ᵥ a.1) + complexify_vector_1 (Uᵀ.map (↑) *ᵥ a.2) = _
    rw [complexify_matrix_mul_vec, complexify_matrix_mul_vec, mulVec_mulVec, Matrix.mul_assoc, laurent_series_map_mul_1 h1,
      Matrix.mul_one, period_vector, mulVec_add,
      mulVec_mulVec, transpose_map]
  refine ⟨one_ne_zero, ⟨(U.map (↑))ᵀ, ?_, hper⟩, fun a => ?_⟩
  · rw [det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hU with h | h <;> rw [h] <;> norm_num
  · have h5 : torsion_card_le_degree_pow 2 T.mat_110 = 0 := by
      ext i <;> simp [torsion_card_le_degree_pow, T, period_lattice_vector]
    have abv_100 : complexify_vector_1 (T.map a).1 ⬝ᵥ (U.map (↑))ᵀ *ᵥ period_vector Ω a = complexify_vector_1 a.1 ⬝ᵥ
      period_vector Ω a := by
      change complexify_vector_1 (R' *ᵥ a.1) ⬝ᵥ _ = _
      rw [complexify_matrix_mul_vec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, laurent_series_map_mul_1 h1,
        one_mulVec]
    let e : (ν → ℤ) ≃ (ν → ℤ) :=
      ⟨U.mulVec, U'.mulVec, fun l => by rw [mulVec_mulVec, h2, one_mulVec],
        fun l => by rw [mulVec_mulVec, h1, one_mulVec]⟩
    have h7 : riemann_theta ((U.map (↑))ᵀ * Ω * U.map (↑)) ((U.map (↑))ᵀ *ᵥ period_vector Ω a) =
      riemann_theta Ω (period_vector Ω a) := by
      refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
      change _ = complex_phase ((fun i => ((U *ᵥ l) i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => ((U *ᵥ l) i : ℂ)) + _))
      rw [cast_mul_vec_zmod, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
        dotProduct_mulVec,
        vecMul_transpose, mulVec_mulVec]
    rw [one_mul, stable_of_integral_pairing, h5, add_zero, theta_value_1, theta_value_1, hper, abv_100, h7]
    simp [real_pairing, complex_phase_zero]

end NumberFieldEmbeddings_1

end
