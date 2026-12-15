import Mathlib.Data.Rat.Star
import P.TendstoOfFlatValuationTransfer_M73443

open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def rational_vector_condition_2 (x : Fin g → ℚ) : Prop := ∀ i, ∃ k : ℤ, x i = k

theorem mem_prime_matrix_lattice_iff_2 {a : matrix_parameter_space (Fin g)} :
    a ∈ prime_matrix_lattice (Fin g) ↔ rational_vector_condition_2 a.1 ∧ rational_vector_condition_2 a.2 := by
  rw [mem_prime_matrix_lattice_iff]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun i => ⟨l.1 i, rfl⟩, fun i => ⟨l.2 i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v wed_100 using h2
    exact ⟨(u, v), Prod.ext (funext hu) (funext wed_100)⟩

theorem rational_condition_int_matrix_mul (A : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℚ} (h : rational_vector_condition_2 x) :
    rational_vector_condition_2 (A.map Int.cast *ᵥ x) := by
  choose u hu using h
  exact fun i => ⟨∑ j, A i j * u j, by simp [mulVec, dotProduct, hu]⟩

theorem rational_vector_condition_add {x y : Fin g → ℚ} (h : rational_vector_condition_2 x) (h' : rational_vector_condition_2 y) :
    rational_vector_condition_2 (x + y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a + b, by simp [e, e']⟩

theorem rational_vector_condition_sub_1 {x y : Fin g → ℚ} (h : rational_vector_condition_2 x) (h' : rational_vector_condition_2 y) :
    rational_vector_condition_2 (x - y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a - b, by simp [e, e']⟩

theorem map_int_cast_mul_2 {R : Type} [CommRing R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    ((A * B).map Int.cast : Matrix _ _ R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem cast_matrix_mul_eq_one_1 {R : Type} [CommRing R] {A B : Matrix (Fin g) (Fin g) ℤ}
    (h : A * B = 1) :
    (A.map Int.cast * B.map Int.cast : Matrix _ _ R) = 1 := by
  rw [← map_int_cast_mul_2, h, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem vector_condition_iff_unimodular_transform {A B : Matrix (Fin g) (Fin g) ℤ} (h : B * A = 1) {x : Fin g →
    ℚ} :
    rational_vector_condition_2 x ↔ rational_vector_condition_2 (A.map Int.cast *ᵥ x) := by
  refine ⟨rational_condition_int_matrix_mul A, fun k => ?_⟩
  have := rational_condition_int_matrix_mul B k
  rwa [mulVec_mulVec, cast_matrix_mul_eq_one_1 h, one_mulVec] at this

theorem complexify_integer_matrix_mul_vec (A : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℚ) :
    complexify_vector_1 (fun i => ((A.map Int.cast *ᵥ x : Fin g → ℚ) i : ℝ)) = A.map Int.cast *ᵥ
      complexify_vector_1 fun i => x i := by
  funext i; simp [complexify_vector_1, mulVec, dotProduct]

theorem period_matrix_congruence (s : is_period_matrix Ω) {U W : Matrix (Fin g) (Fin g) ℤ}
    (h : W * U = 1) :
    is_period_matrix ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, s.1.eq, Matrix.mul_assoc]
  · have e : ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
        (U.map Int.cast : Matrix _ _ ℝ)ᴴ * Ω.map Complex.im * U.map Int.cast := by
      ext i j
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [e]
    refine s.2.conjTranspose_mul_mul_same fun x y k => ?_
    have := congrArg ((W.map Int.cast : Matrix _ _ ℝ) *ᵥ ·) k
    simpa only [mulVec_mulVec, cast_matrix_mul_eq_one_1 h, one_mulVec] using this

theorem riemann_theta_change_basis {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (z : Fin g → ℂ) :
    riemann_theta ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ((U.map Int.cast)ᵀ *ᵥ z) = riemann_theta Ω
      z := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨(U *ᵥ ·), (W *ᵥ ·),
    fun x => by simp only [mulVec_mulVec, h, one_mulVec],
    fun x => by simp only [mulVec_mulVec, h', one_mulVec]⟩
  unfold riemann_theta
  rw [← e.tsum_eq (fun l : Fin g → ℤ =>
    complex_phase ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)))]
  refine tsum_congr fun l => ?_
  have k : (fun i => (e l i : ℂ)) = U.map Int.cast *ᵥ fun i => (l i : ℂ) := by
    funext i; simp [e, mulVec, dotProduct]
  rw [k, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
    dotProduct_mulVec, vecMul_transpose]

theorem theta_value_change_of_basis {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1)
    (h' : U * W = 1)
    (a : matrix_parameter_space (Fin g)) : theta_value_1 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (geometric_differential a) =
      theta_value_1 Ω (geometric_differential (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have k : period_vector ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (geometric_differential a) =
    (U.map Int.cast)ᵀ *ᵥ
      period_vector Ω (geometric_differential (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
    simp only [period_vector, geometric_differential, complexify_integer_matrix_mul_vec]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map (M := U),
      cast_matrix_mul_eq_one_1 h2, one_mulVec]
  unfold theta_value_1
  rw [k, riemann_theta_change_basis h h', dotProduct_mulVec, vecMul_transpose]
  simp only [geometric_differential, complexify_integer_matrix_mul_vec]

theorem period_values_congruence_transform (d : 2 ∣ r) (z : r ≠ 0) (s : is_period_matrix Ω)
    {U : Matrix (Fin g) (Fin g) ℤ} (u : IsUnit U) :
    is_period_matrix ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ∧
      ∃ M, CyclotomicMonomialOperator M ∧ period_residue_value r ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) = M
        (period_residue_value r Ω) := by
  obtain ⟨W, h', h⟩ := isUnit_iff_exists.1 u
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  refine ⟨period_matrix_congruence s h, ?_⟩
  obtain ⟨M, m, k⟩ := matrix_lattice_congruence d z (fun a : matrix_parameter_space (Fin g) =>
    (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) (fun _ => 0)
    (fun a a' m => by
      simp only [mem_prime_matrix_lattice_iff_2, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul, ← mulVec_smul,
        ← vector_condition_iff_unimodular_transform h, ← vector_condition_iff_unimodular_transform h2])
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact nsmul_mem (zero_mem _) _)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => ⟨_, 1, period_matrix_congruence s h, one_ne_zero, fun a => by
      simp [theta_value_change_of_basis h h', complex_phase_zero]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by
    simp [theta_value_change_of_basis h h', complex_phase_zero]).trans (one_smul _ _)⟩

theorem symmetric_quadratic_form_parity {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm)
    (l : Fin g → ℤ) :
    ∃ k : ℤ, l ⬝ᵥ B *ᵥ l = l ⬝ᵥ B.diag + 2 * k := by
  have : ((l ⬝ᵥ B *ᵥ l - l ⬝ᵥ B.diag : ℤ) : ZMod 2) = 0 := by
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    have ad : ∀ x : ZMod 2, x + x = 0 := by decide
    have e : ∑ p : Fin g × Fin g, (if p.1 = p.2 then 0 else
        (l p.1 : ZMod 2) * (B p.1 p.2 * l p.2)) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p k e => k ?_) (by simp) (by simp)
      · by_cases q : p.1 = p.2
        · simp [q]
        · simp only [Prod.fst_swap, Prod.snd_swap, ite_eq_right q, ite_eq_right (Ne.symm q)]
          rw [b.apply p.1 p.2]
          convert ad _ using 2
          ring
      · exact ite_eq_left (congrArg Prod.snd e)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    simp only [dotProduct, mulVec, Int.cast_sub, Int.cast_sum, Int.cast_mul, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, sub_eq_iff_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j k => (ite_eq_right (Finset.ne_of_mem_erase k).symm).symm
    · rw [mul_left_comm, sq, mul_comm]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact ⟨k, by push_cast at e; linarith⟩

theorem period_matrix_add_symmetric (s : is_period_matrix Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    is_period_matrix (Ω + B.map Int.cast) := by
  refine ⟨s.1.add (b.map _), ?_⟩
  convert s.2 using 1
  ext i j
  simp

theorem riemann_theta_add_integral {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (z : Fin g → ℂ) :
    riemann_theta (Ω + B.map Int.cast) z = riemann_theta Ω (z + fun i => (B i i : ℂ) / 2) := by
  unfold riemann_theta
  refine tsum_congr fun l => ?_
  obtain ⟨k, e⟩ := symmetric_quadratic_form_parity b l
  have e' : (fun i => (l i : ℂ)) ⬝ᵥ B.map Int.cast *ᵥ (fun i => (l i : ℂ)) =
      (fun i => (l i : ℂ)) ⬝ᵥ (2 • fun i => (B i i : ℂ) / 2) + 2 * k := by
    have := congrArg (Int.cast : ℤ → ℂ) e
    simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, diag_apply,
      Int.cast_ofNat] at this
    simp only [dotProduct, mulVec, map_apply, this, two_smul, Pi.add_apply, add_halves]
  rw [add_mulVec, dotProduct_add, dotProduct_add, e', smul_add, dotProduct_add, dotProduct_add,
    ← mul_one (complex_phase (_ + (_ + _))), ← complex_phase_even k, ← complex_phase_add]
  congr 1
  ring

theorem theta_value_add_symmetric {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm)
    (a : matrix_parameter_space (Fin g)) :
    theta_value_1 (Ω + B.map Int.cast) (geometric_differential a) = complex_phase ((-(a.1 ⬝ᵥ fun i =>
      (B i i : ℚ) / 2) : ℚ) : ℂ) *
      theta_value_1 Ω (geometric_differential (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) := by
  have k : period_vector Ω (geometric_differential (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i =>
    (B i i : ℚ) / 2)) =
      period_vector (Ω + B.map Int.cast) (geometric_differential a) + fun i => (B i i : ℂ) / 2 := by
    funext i
    simp [period_vector, geometric_differential, complexify_vector_1, mulVec, dotProduct, add_mul,
      Finset.sum_add_distrib, add_assoc]
  unfold theta_value_1
  rw [k, riemann_theta_add_integral b, ← mul_assoc, ← complex_phase_add, dotProduct_add]
  congr 2
  simp [geometric_differential, complexify_vector_1, dotProduct]

theorem period_residue_add_int_matrix (d : 2 ∣ r) (z : r ≠ 0) (s : is_period_matrix Ω)
    {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    is_period_matrix (Ω + B.map Int.cast) ∧ ∃ M, CyclotomicMonomialOperator M ∧
      period_residue_value r (Ω + B.map Int.cast) = M (period_residue_value r Ω) := by
  refine ⟨period_matrix_add_symmetric s b, ?_⟩
  obtain ⟨M, m, k⟩ := matrix_lattice_congruence d z (fun a : matrix_parameter_space (Fin g) =>
    (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2))
    (fun a => -(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2))
    (fun a a' m => by
      simp only [mem_prime_matrix_lattice_iff_2, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      refine and_congr_right fun h => ?_
      have h' := rational_condition_int_matrix_mul B h
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, smul_add, ← mulVec_smul]
      exact ⟨rational_vector_condition_add h', fun k => by simpa using rational_vector_condition_sub_1 k h'⟩)
    (mem_prime_matrix_lattice_iff_2.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨B i i, by simp; ring⟩⟩)
    (fun a h => by
      obtain ⟨t, rfl⟩ := d
      choose u hu using (mem_prime_matrix_lattice_iff_2.1 h).1
      refine ⟨-∑ i, t * u i * B i i, ?_⟩
      simp only [dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hu, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring)
    (fun Ω s => ⟨_, 1, period_matrix_add_symmetric s b, one_ne_zero, fun a => by
      rw [theta_value_add_symmetric b, one_mul]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by rw [theta_value_add_symmetric b, one_mul]).trans (one_smul _ _)⟩

theorem period_residue_partial_inversion (d : 2 ∣ r) (z : r ≠ 0) (s : is_period_matrix Ω)
    (i : Fin g) : ∃ (Ω' : _) (c : ℂ) (M : _), is_period_matrix Ω' ∧ CyclotomicMonomialOperator M ∧
    ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ period_residue_value r Ω' = c • M (period_residue_value r Ω) := by
  have e : ∀ a : matrix_parameter_space (Fin g), geometric_differential (Function.update a.1 i (a.2 i),
    Function.update a.2 i (-a.1 i)) =
      (Function.update (geometric_differential a).1 i ((geometric_differential a).2 i),
        Function.update (geometric_differential a).2 i (-(geometric_differential a).1 i)) := by
    intro a
    ext j <;> by_cases q : j = i <;> simp [geometric_differential, q]
  obtain ⟨M, m, k⟩ := matrix_lattice_congruence d z (fun a : matrix_parameter_space (Fin g) =>
    (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))) (fun _ => 0)
    (fun a a' m => by
      simp only [mem_prime_matrix_lattice_iff_2, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · simpa [q] using h2 i
        · simpa [q] using h1 j
        · obtain ⟨t, e⟩ := h1 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h2 j
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · obtain ⟨t, e⟩ := h2 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h1 j
        · simpa [q] using h1 i
        · simpa [q] using h2 j)
    (mem_prime_matrix_lattice_iff_2.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => by
      obtain ⟨Ω', c, s', -, c0, k⟩ := theta_value_partial_inversion s i
      exact ⟨Ω', c, s', c0, fun a => by simp [k, e, complex_phase_zero]⟩)
  obtain ⟨Ω', c, s', c1, c0, k'⟩ := theta_value_partial_inversion s i
  exact ⟨Ω', c, M, s', m, c1, c0, k Ω Ω' c s fun a => by simp [k', e, complex_phase_zero]⟩

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end
