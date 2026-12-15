import Mathlib.Algebra.Module.StablyFree.Basic
import P.ComplexPhaseNeZero_M65550
import P.WittFiltrationFinsetProd_M55407

section

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def period_function_condition_3 (Ω : Matrix n n ℂ) (L : AddSubgroup (matrix_parameter_space n)) (F : period_coordinate_space n → ℂ) :
    Prop :=
  period_transformation_law Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    stable_of_integral_pairing 1 (geometric_differential b) F = ε • F

structure AlgebraicPeriodLaws {M : padic_galois_group} (E : ℚ → rational_alg_closure) (θ : matrix_parameter_space n →
    rational_alg_closure) (Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)) :
    Prop where
  affine_map_intertwines : ∀ r, 2 ≤ r → EvenMatrixThetaRelations r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, period_operator_condition E θ g.1 N U ∧ ∀ a : matrix_parameter_space n,
    N • a ∈ prime_matrix_lattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset rational_alg_closure, ∀ g : number_field_extension_data_1 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  derivation_of_leibniz_1 : ∃ m, ∀ g : number_field_extension_data_1 M, galois_level_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  complex_of_rooted_direction_system : ∀ e : rational_alg_closure →+* ℂ, ∃ Ω F, is_period_matrix Ω ∧ period_function_condition_3 Ω (prime_matrix_lattice n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n,
    (∀ l ∈ prime_matrix_lattice n, U l ∈ prime_matrix_lattice n) ∧ ∀ a, N • a ∈ prime_matrix_lattice n →
      e (θ a) = F (geometric_differential (U a)) ∧
      ∀ b, N • b ∈ prime_matrix_lattice n →
        e (E (matrix_parameter_pairing a b)) = complex_phase (matrix_parameter_pairing (U a) (U b))

structure ComplexThetaRealization (e : rational_alg_closure →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    rational_alg_closure) (θ : matrix_parameter_space n → rational_alg_closure) : Prop where
  sg : is_period_matrix Ω
  ex : ∀ t, e (E t) = complex_phase t
  exists_rational_intertwiner_of_weight_vanishing : ∀ a, theta_value_1 Ω (geometric_differential a) = c * e (θ a)

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
open NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def matrix_parameter_map_compatible (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : matrix_parameter_space n → matrix_parameter_space n') :
    Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, period_vector Ω' (geometric_differential (φ a)) = N *ᵥ period_vector Ω
    (geometric_differential a)

end

end ExplicitBounds_1.ArithmeticLinearAlgebra

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
open NumberField

structure MatrixQuotientActionLaw {n : Type} [Fintype n] [DecidableEq n] {M : padic_galois_group} (E : ℚ →
    rational_alg_closure) (θ : matrix_parameter_space n → rational_alg_closure)
    (Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, period_operator_condition E θ g.1 N U ∧ ∀ a : matrix_parameter_space n,
    N • a ∈ prime_matrix_lattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset rational_alg_closure, ∀ g : number_field_extension_data_1 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure PeriodPairingDecomposition {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n') (N : ℕ) : Prop where
  lin : ∀ i, matrix_parameter_map_compatible Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, matrix_parameter_pairing (φ i a) (φ i b) = matrix_parameter_pairing a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ prime_matrix_lattice n, N • φ i a ∈ prime_matrix_lattice n'

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end

section

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : padic_galois_group} [NumberField M] {E : ℚ →
    rational_alg_closure} {θ : matrix_parameter_space n → rational_alg_closure}
  {Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)} {e : rational_alg_closure →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (matrix_parameter_space n)} {R : Finset (matrix_parameter_space n)} {F : period_coordinate_space n → ℂ}
section
open Complex

theorem exists_positive_symmetric_pairing (h : is_period_matrix Ω) :
    ∃ J : period_coordinate_space n → period_coordinate_space n, (∀ a, period_vector Ω (J a) = Complex.I • period_vector Ω a) ∧
    (∀ a b, real_pairing (J a) (J b) = real_pairing a b ∧
      real_pairing (J a) b = real_pairing (J b) a) ∧
      ∀ a ≠ 0, 0 < real_pairing (J a) a := by
  obtain ⟨E, hE⟩ := h.exists_period_linear_equiv
  choose J blo_104 using fun a => E.surjective (Complex.I • period_vector Ω a)
  rw [hE] at blo_104
  have d := period_vector_pairing_identity h.1
  have im : ∀ a b : period_coordinate_space n,
    (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [complexify_dot_im, ← im_mul_vec_complexify]
    simp [period_vector, complexify_vector_1]
  refine ⟨J, blo_104, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [blo_104, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (real_pairing (J a) (J b) : ℂ) = real_pairing a b + Complex.I *
      (real_pairing (J a) b - real_pairing (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (complexify_vector_1 b.1 ⬝ᵥ period_vector Ω a - complexify_vector_1 a.1 ⬝ᵥ period_vector Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg
      Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [blo_104, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (blo_104 a)).symm
    simpa [period_vector, a1, a2, complexify_vector_1, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def period_map_matrix (T : period_coordinate_space n → period_coordinate_space n) : Matrix n n ℂ :=
  (Matrix.of fun j => period_vector Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def period_coordinate_matrix (T : period_coordinate_space n → period_coordinate_space n) : Matrix n n ℂ :=
  (Matrix.of fun j => period_vector Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijective_of_preserves_real_pairing {T : period_coordinate_space n →ₗ[ℝ] period_coordinate_space n} (hs : ∀ a b,
    real_pairing (T a) (T b) = real_pairing a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [real_pairing, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by
      linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem period_matrix_transform_of_pairing_preserving (h : is_period_matrix Ω)
    {T₀ : period_coordinate_space n →ₗ[ℝ] period_coordinate_space n} (k : ∀ a b,
    real_pairing (T₀ a) (T₀ b) = real_pairing a b) :
    (period_coordinate_matrix Ω T₀).det ≠ 0 ∧
      is_period_matrix ((period_coordinate_matrix Ω T₀)⁻¹ * period_map_matrix Ω T₀) ∧
      ∀ a, period_vector Ω (T₀ a) = period_coordinate_matrix Ω T₀ *ᵥ period_vector
        ((period_coordinate_matrix Ω T₀)⁻¹ * period_map_matrix Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : period_coordinate_space n ≃ₗ[ℝ] period_coordinate_space n, T₀ = T :=
    ⟨.ofBijective T₀ (bijective_of_preserves_real_pairing k), rfl⟩
  replace k : ∀ a b, real_pairing (T a) (T b) = real_pairing a b := k
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := exists_positive_symmetric_pairing h
  obtain ⟨E, hE⟩ := h.exists_period_linear_equiv
  let φ := T.trans E.toLinearEquiv
  have h_loc_24077 : ∀ a, φ a = period_vector Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [h_loc_24077, h_loc_24077, T.apply_symm_apply, derivation_coordinate_eq_sum]
  have k' : ∀ a b, real_pairing (T.symm a) b = real_pairing a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have mul_106 : ∀ a b, real_pairing (K a) (K b) = real_pairing a b ∧
    real_pairing (K a) b = real_pairing (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (deriv_eq_sub_base_value _ _).1, k], by rw [k', k', (deriv_eq_sub_base_value _ _).2]⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ a ≠ 0, 0 < real_pairing (K a) a := fun a ha => k' _ _ ▸ tensor_valuation_bound _ (by simpa using ha)
  have e : ∀ a : period_coordinate_space n,
    φ a = period_map_matrix Ω T.toLinearMap *ᵥ complexify_vector_1 a.1 + period_coordinate_matrix Ω
    T.toLinearMap *ᵥ complexify_vector_1 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [h_loc_24077]
      ext i
      simp [period_map_matrix, period_coordinate_matrix, mulVec, dotProduct, complexify_vector_1, mul_comm]
  generalize period_map_matrix Ω T.toLinearMap = A, period_coordinate_matrix Ω T.toLinearMap = N at e ⊢
  have c0 : complexify_vector_1 (0 : n → ℝ) = 0 := complexify_zero_2
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = complexify_vector_1 (fun i => (v i).re) + Complex.I • complexify_vector_1 fun i =>
        (v i).im := by
        ext i
        simp [complexify_vector_1, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have frame_residual : ((0, y) : period_coordinate_space n) = 0 := by_contra fun m => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [real_pairing])
      obtain rfl : y = 0 := congrArg Prod.snd frame_residual
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ period_vector (N⁻¹ * A) a = φ a := fun a => by
    rw [period_vector, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [period_vector, complexify_vector_1, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := mul_106 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [real_pairing, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (h_loc_24077 a).symm.trans (p a).symm⟩
  have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [real_pairing] using this

end

omit [Fintype n] [DecidableEq n] in
theorem geometric_differential_add (a b : matrix_parameter_space n) :
    geometric_differential (a + b) = geometric_differential a + geometric_differential b := by ext <;> simp [geometric_differential]

omit [DecidableEq n] in
theorem geometric_pairing_eq (a b : matrix_parameter_space n) :
    real_pairing (geometric_differential a) (geometric_differential b) = matrix_parameter_pairing a b := by
      simp [real_pairing, matrix_parameter_pairing, geometric_differential, dotProduct]

theorem dense_range_geometric_differential : DenseRange (geometric_differential : matrix_parameter_space n → period_coordinate_space n) :=
  dense_admissible_period_coordinates.mono fun _ => exists_differential_of_admissible_periods

theorem exists_pairing_preserving_differential_map {T : matrix_parameter_space n ≃ₗ[ℚ] matrix_parameter_space n} (h : ∀ a b,
    matrix_parameter_pairing (T a) (T b) = matrix_parameter_pairing a b) :
    ∃ T' : period_coordinate_space n →L[ℝ] period_coordinate_space n, (∀ a, T' (geometric_differential a) = geometric_differential (T a)) ∧ ∀ a b,
      real_pairing (T' a) (T' b) = real_pairing a b := by
  let r : matrix_parameter_space n →ₗ[ℚ] period_coordinate_space n :=
    (AddMonoidHom.mk' geometric_differential geometric_differential_add).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => geometric_differential (T (b' i)))
  have e : ∀ a, T' (geometric_differential a) = geometric_differential (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : geometric_differential (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [geometric_differential, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (geometric_differential (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => dense_range_geometric_differential.induction_on₂ (p := fun x y =>
    real_pairing (T' x) (T' y) = real_pairing x y)
    (isClosed_eq (by unfold real_pairing; fun_prop) (by
      unfold real_pairing; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, geometric_pairing_eq, geometric_pairing_eq, h]

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : padic_galois_group} [NumberField M]
  {E : ℚ → rational_alg_closure} {θ : matrix_parameter_space n → rational_alg_closure} {Φ : number_field_extension_data_1 M →* AddMonoid.End
    (matrix_parameter_space n ⧸ prime_matrix_lattice n)} {θ' : matrix_parameter_space n' → rational_alg_closure}
  {Φ' : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n' ⧸ prime_matrix_lattice n')} {e : rational_alg_closure →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def period_matrix_linear_map (l : ℝ →ₗ[ℚ] ℚ) : period_coordinate_space n →ₗ[ℚ] matrix_parameter_space n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def period_coordinate_map : matrix_parameter_space n →ₗ[ℚ] period_coordinate_space n :=
  (AddMonoidHom.mk' geometric_differential geometric_differential_add).toRatLinearMap

omit [Fintype n] in
theorem geometric_differential_smul (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : matrix_parameter_space n) :
    period_matrix_linear_map l (t • geometric_differential a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [period_matrix_linear_map, geometric_differential, this]

omit [Fintype n] in
theorem period_coordinate_ext {x y : period_coordinate_space n} (h : ∀ l,
    period_matrix_linear_map l x = period_matrix_linear_map l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem exists_integral_lattice_basis :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (period_coordinate_space n)) (b' : Module.Basis (n ⊕ n) ℚ (matrix_parameter_space n)),
    (∀ i, geometric_differential (b' i) = b i) ∧ ∀ a ∈ prime_matrix_lattice n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [geometric_differential, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := mem_matrix_lattice_iff_1.1 ha
    rcases i with i | i <;> simp

theorem geometric_differential_induction {p : period_coordinate_space n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • geometric_differential a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_integral_lattice_basis (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem exists_period_coordinate_lift_1 (φ : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n') :
    ∃ φ' : period_coordinate_space n →ₗ[ℝ] period_coordinate_space n', (∀ a, φ' (geometric_differential a) = geometric_differential (φ a)) ∧
    ∀ l x, period_matrix_linear_map l (φ' x) = φ (period_matrix_linear_map l x) := by
  obtain ⟨b, b', e, -⟩ := exists_integral_lattice_basis (n := n)
  have k : ∀ a, b.constr ℝ (fun i => geometric_differential (φ (b' i))) (geometric_differential a) = geometric_differential
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => geometric_differential (φ (b' i))).restrictScalars ℚ).comp period_coordinate_map)
    (f₂ := period_coordinate_map.comp φ) fun i => by
      change b.constr ℝ _ (geometric_differential (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => geometric_differential_induction (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, geometric_differential_smul, geometric_differential_smul, map_smul]

end

structure PeriodComplexStructure (Ω : Matrix n n ℂ) (P : period_coordinate_space n ≃ₗ[ℝ] (n →
    ℂ)) (J : period_coordinate_space n →ₗ[ℝ] period_coordinate_space n)
    (j : (ℝ →ₗ[ℚ] ℚ) → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n) : Prop where
  p : ∀ a, P a = period_vector Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = period_matrix_linear_map l (J (geometric_differential a))
  adj : ∀ a b, real_pairing (J a) b = real_pairing (J b) a
  pos : ∀ a ≠ 0, 0 < real_pairing (J a) a

theorem exists_period_complex_structure_1 (h : is_period_matrix Ω) :
    ∃ P J j, PeriodComplexStructure Ω P J j := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := exists_positive_symmetric_pairing h
  rw [← hP] at derivation_coordinate_eq_sum
  let J' : period_coordinate_space n →ₗ[ℝ] period_coordinate_space n :=
    ⟨⟨J, fun a b => P.injective (by simp only [derivation_coordinate_eq_sum, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [derivation_coordinate_eq_sum, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l =>
    period_matrix_linear_map l ∘ₗ J'.restrictScalars ℚ ∘ₗ period_coordinate_map, congrFun hP, derivation_coordinate_eq_sum,
    fun _ _ => rfl, fun a b => (deriv_eq_sub_base_value a b).2, tensor_valuation_bound⟩

variable {P : period_coordinate_space n ≃ₗ[ℝ] (n → ℂ)} {J : period_coordinate_space n →ₗ[ℝ] period_coordinate_space n} {j : (ℝ →ₗ[ℚ] ℚ) →
    matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n}
  {P' : period_coordinate_space n' ≃ₗ[ℝ] (n' → ℂ)} {J' : period_coordinate_space n' →ₗ[ℝ] period_coordinate_space n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    matrix_parameter_space n' →ₗ[ℚ] matrix_parameter_space n'}

theorem PeriodComplexStructure.matrix_map_compatible_iff_commutes (h : PeriodComplexStructure Ω P J j)
    (h' : PeriodComplexStructure Ω' P' J' j') {φ : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n'} :
    matrix_parameter_map_compatible Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := exists_period_coordinate_lift_1 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := geometric_differential_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := geometric_differential_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (period_coordinate_ext fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end
