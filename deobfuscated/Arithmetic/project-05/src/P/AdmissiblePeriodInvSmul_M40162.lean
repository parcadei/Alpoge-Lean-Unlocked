import P.ExistsBoundedLocalIdealExpansion_M16529

open ExplicitBounds_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : period_coordinate_space ν → ℂ}

theorem theta_value_scalar_identity [NeZero m] (h : is_period_matrix Ω) (hF : period_transformation_law Ω 1 F)
    (hl : ∀ l, period_translate ((m : ℤ) • l) F = F) (b : paired_residue_indices ν m) :
    ∃ c : ℂ, residue_action_on_period_function b F = c • stable_of_integral_pairing 1 (residue_period_coordinates b) (theta_value_1 Ω) := by
  have h₀ (l l') : period_translate (l + (m : ℤ) • l') F = period_translate l F := by
    conv_rhs => rw [← hl l', period_translate, period_translate_comp, smul_smul, ← complex_phase_add,
      ← two_mul, complex_phase_even, one_smul, add_comm]
  have h₁ : period_transformation_law Ω 1 (residue_action_on_period_function b F) :=
    Finset.sum_induction _ _ (fun _ _ => period_transformation_law.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.stable_of_integral_pairing h _).smul _).smul _
  obtain ⟨u, hu⟩ := smul_residue_coordinates_mem_lattice b
  have h₂ (l) :
    stable_of_integral_pairing 1 (period_lattice_vector l) (residue_action_on_period_function b F) = complex_phase (l.1 ⬝ᵥ l.2 : ℤ) • complex_phase
    (2 * real_pairing (residue_period_coordinates b) (period_lattice_vector l)) • residue_action_on_period_function b F := by
    rw [residue_action_on_period_function, integral_pairing_sum, ← sum_residue_translate (fun c =>
      complex_phase (-2 * real_pairing (residue_period_coordinates b) (period_lattice_vector c)) • period_translate c F)
        (fun c c' => by
      rw [h₀]
      congr 1
      refine complex_phase_eq_of_even_shift_1 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [period_lattice_vector_add, period_lattice_vector_zsmul, real_pairing_add_right_1, real_pairing_smul_right_2,
        ← real_pairing_smul_left_1, Int.cast_natCast, hu, real_pairing_period_vectors]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [period_operator_smul, period_translate_comp, smul_comm,
      smul_smul (complex_phase (2 * _)), ← complex_phase_add, period_lattice_vector_add, real_pairing_add_right_1]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.exists_smul_theta_of_periods (h₁.stable_of_integral_pairing h (-residue_period_coordinates b)) fun l => by
    have e := congrArg (stable_of_integral_pairing 1 (-residue_period_coordinates b)) (h₂ l)
    rw [phase_translate_comp, period_operator_smul, period_operator_smul,
      complex_phase_eq_neg_one_pow, smul_comm, ← inv_smul_eq_iff₀ (complex_phase_ne_zero _)] at e
    rw [← e, phase_translate_comp, add_comm, smul_smul,
      real_pairing_skew_2 (period_lattice_vector l), real_pairing_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (complex_phase_ne_zero _), ← complex_phase_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← period_operator_smul, ← hc, phase_translate_comp, real_pairing_neg_left,
    real_pairing_self, add_neg_cancel, pairing_action_one_zero]
  simp [complex_phase_zero]

omit [DecidableEq ν] in
theorem real_pairing_rational {a b : period_coordinate_space ν} (ha : admissible_period_coordinates a)
    (hb : admissible_period_coordinates b) : ∃ q : ℚ, (real_pairing a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := real_pairing_period_vectors l l'
  rw [← e, ← e', real_pairing_smul_left_1, real_pairing_smul_right_2] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem admissible_period_inv_smul {a : period_coordinate_space ν} (ha : admissible_period_coordinates a) {n : ℕ} (n₀ : n ≠ 0) :
    admissible_period_coordinates ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem complex_phase_pow (t : ℂ) (r : ℕ) : complex_phase t ^ r = complex_phase (r * t) := by
  rw [complex_phase, complex_phase, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem automorphic_germ_approximation (h : is_period_matrix Ω) {j : ℕ} (hF : period_transformation_law Ω 1 F) (hl : ∀ l,
    period_translate (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, complex_phase q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, admissible_period_coordinates a →
      κ * theta_value_1 Ω a ∈ R)
    (unit : ∀ a, admissible_period_coordinates a → ∃ l, ∃ z ∈ R, z * (κ * theta_value_1 Ω (a + torsion_card_le_degree_pow 3 l)) = 1)
    (small : ∀ l, F (torsion_card_le_degree_pow 3 l) ∈ Q) {a : period_coordinate_space ν} (ha : admissible_period_coordinates a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : period_coordinate_space ν} (ha : admissible_period_coordinates a) (hb : admissible_period_coordinates b) :
    complex_phase (k * real_pairing a b) ∈ R := by
    obtain ⟨q, e⟩ := real_pairing_rational ha hb
    simpa [e] using root (k * q)
  have e := congrFun (sum_residue_action (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _)
      (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := theta_value_scalar_identity h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (residue_coordinates_admissible b)
  have u : admissible_period_coordinates (torsion_card_le_degree_pow 3 l) :=
    admissible_period_inv_smul (period_lattice_vector_condition l) three_ne_zero
  have h₁ : residue_action_on_period_function b F (torsion_card_le_degree_pow 3 l) ∈ Q := by
    rw [residue_action_on_period_function, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by
      simpa using phase (-2) (residue_coordinates_admissible b)
        (period_lattice_vector_condition _))
      (mul (by simpa using root ((integer_series_to_laurent c).1 ⬝ᵥ (integer_series_to_laurent c).2 : ℤ)) (mul (by
        simpa using phase 1 (period_lattice_vector_condition _) u) ?_))
    convert small (l + (3 : ℤ) • integer_series_to_laurent c) using 2
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_lattice_vector_add, period_lattice_vector_zsmul, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (residue_coordinates_admissible b) ha)
    (int _ (admissible_coordinates_add ha (residue_coordinates_admissible b)))) hz)
    (phase (-1) (residue_coordinates_admissible b) u)) h₁ using 1
  have h₂ : complex_phase ((-1 : ℤ) * real_pairing (residue_period_coordinates b) (torsion_card_le_degree_pow 3 l)) * complex_phase
    ((1 : ℝ) * real_pairing (residue_period_coordinates b) (torsion_card_le_degree_pow 3 l)) = 1 := by
    simp [← complex_phase_add, complex_phase_zero]
  simp only [hc, Pi.smul_apply, smul_eq_mul, stable_of_integral_pairing, add_comm _ (residue_period_coordinates b),
    Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * complex_phase (1 * real_pairing (residue_period_coordinates b) a) * theta_value_1 Ω
    (residue_period_coordinates b + a)) * (one + z * κ * theta_value_1 Ω (residue_period_coordinates b + torsion_card_le_degree_pow 3 l) *
    h₂)

end

theorem Wei_100.even_weight_frame_estimate {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ}
    {G : period_coordinate_space ν → ℂ}
    (hG : Wei_100 N Ω 1 G) (h : is_period_matrix Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ}
      {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, complex_phase q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, admissible_period_coordinates a →
      κ * theta_value_1 Ω a ∈ R)
    (unit : ∀ a, admissible_period_coordinates a → ∃ l, ∃ z ∈ R, z * (κ * theta_value_1 Ω (a + torsion_card_le_degree_pow 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • torsion_card_le_degree_pow (3 ^ i) l) ∈ P) {a : period_coordinate_space ν}
      (ha : admissible_period_coordinates a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := admissible_period_inv_smul ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : admissible_period_coordinates (torsion_card_le_degree_pow 3 l₀) :=
    admissible_period_inv_smul (period_lattice_vector_condition l₀) three_ne_zero
  have val {x} (hx : admissible_period_coordinates x) :
    κ * stable_of_integral_pairing 1 (torsion_card_le_degree_pow 3 l₀) (theta_value_1 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := real_pairing_rational c hx
    rw [stable_of_integral_pairing, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (admissible_coordinates_add hx c))
  have key := automorphic_germ_approximation (j := k + k + 1) (Q := P) (F := fun x =>
    (κ * stable_of_integral_pairing 1 (torsion_card_le_degree_pow 3 l₀) (theta_value_1 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x =>
      ?_) root three int unit (fun l => ?_)
    (admissible_period_int_smul a' n)
  · obtain ⟨q, e⟩ := real_pairing_rational c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀),
      smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, stable_of_integral_pairing, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one,
        ← complex_phase_add]
    simp [complex_phase_zero]
  · obtain ⟨f, f₁, f₂⟩ := h.period_matrix_level_one.stable_of_integral_pairing h (torsion_card_le_degree_pow 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.integral_of_derivation_valuation_bounds
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by
      fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, period_map_real_smul, Prod.smul_fst, complexify_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, complex_phase_pow, mul_mul_mul_comm, ← complex_phase_add, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • period_lattice_vector (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = period_lattice_vector
      ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, period_lattice_vector_zsmul, Int.cast_natCast,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [period_translate, Pi.smul_apply, smul_eq_mul]
    rw [stable_of_integral_pairing, smul_add, e, smul_add, theta_translate_lattice_shift h,
      ArithmeticLinearAlgebra.stable_of_integral_pairing.eq_1 _ _ G, ← complex_phase_eq_neg_one_pow, ← complex_phase_add, ← complex_phase_add,
      mul_left_comm κ, mul_pow, complex_phase_pow,
      mul_left_comm (_ ^ r) (complex_phase _), mul_assoc (complex_phase _), ← mul_assoc, ← mul_assoc,
        ← complex_phase_add, ← complex_phase_add, pow_succ, ← hn]
    congr 1
    refine complex_phase_eq_of_even_shift_1 ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [torsion_card_le_degree_pow, period_lattice_vector_zsmul, real_pairing_smul_left_1, real_pairing_smul_right_2,
      real_pairing_period_vectors, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem
      (val (admissible_period_inv_smul (admissible_period_inv_smul (period_lattice_vector_condition l) three_ne_zero) n₀)) r)
      ?_
    convert small (k + k + 1) l using 3
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end NumberFieldEmbeddings_1
