import P.ThetaValueNeZero_M50493

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : period_coordinate_space n → ℂ} {m : ℕ}

section

theorem complex_phase_eq_neg_one_pow (k : ℤ) : complex_phase k = (-1) ^ k := by
  rw [complex_phase, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem complex_phase_eq_of_even_shift_1 {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : complex_phase s = complex_phase t := by
  rw [h, complex_phase_add, show (2 * k : ℂ) = (2 * k : ℤ) by
    push_cast; rfl, complex_phase_eq_neg_one_pow, _root_.zpow_mul]
  simp

theorem complex_phase_is_algebraic (r : ℚ) : IsAlgebraic ℚ (complex_phase r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [complex_phase, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num *
    (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ),
      ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : period_coordinate_space n) (l l' : (n → ℤ) × (n → ℤ))

theorem real_pairing_add_left :
    real_pairing (a + b) c = real_pairing a c + real_pairing b c := by
      simp [real_pairing]; ring

theorem real_pairing_add_right_1 :
    real_pairing a (b + c) = real_pairing a b + real_pairing a c := by
      simp [real_pairing]; ring

theorem real_pairing_smul_left_1 (t : ℝ) : real_pairing (t • a) b = t * real_pairing a b := by
  simp [real_pairing]; ring

theorem real_pairing_smul_right_2 (t : ℝ) : real_pairing a (t • b) = t * real_pairing a b := by
  simp [real_pairing]; ring

theorem real_pairing_neg_left : real_pairing (-a) b = -real_pairing a b := by
  simp [real_pairing]; ring

theorem real_pairing_skew_2 : real_pairing a b = -real_pairing b a := by
  simp [real_pairing, dotProduct_comm]

theorem real_pairing_self : real_pairing a a = 0 := by
  simp [real_pairing, dotProduct_comm]

theorem real_pairing_period_vectors :
    real_pairing (period_lattice_vector l) (period_lattice_vector l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [real_pairing, period_lattice_vector, dotProduct]

omit [Fintype n] in
theorem period_lattice_vector_add : period_lattice_vector (l + l') = period_lattice_vector l + period_lattice_vector l' := by
  ext <;> simp [period_lattice_vector]

omit [Fintype n] in
theorem period_lattice_vector_zsmul (k : ℤ) : period_lattice_vector (k • l) = (k : ℝ) • period_lattice_vector l := by
  ext <;> simp [period_lattice_vector]

omit [Fintype n] in
theorem period_lattice_vector_zero : period_lattice_vector (0 : (n → ℤ) × (n → ℤ)) = 0 := by
  ext <;> simp [period_lattice_vector]

theorem pairing_action_one_zero (F : period_coordinate_space n → ℂ) : stable_of_integral_pairing 1 0 F = F := by
  funext a; simp [stable_of_integral_pairing, real_pairing, complex_phase]

theorem period_operator_smul (z : ℂ) (F : period_coordinate_space n → ℂ) :
    stable_of_integral_pairing 1 a (z • F) = z • stable_of_integral_pairing 1 a F := by
  funext a; simp [stable_of_integral_pairing]; ring

theorem integral_pairing_sum {ι : Type} (s : Finset ι) (F : ι → period_coordinate_space n → ℂ) :
    stable_of_integral_pairing 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, stable_of_integral_pairing 1 a (F i) := by
  funext a; simp [stable_of_integral_pairing, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : period_coordinate_space n}

theorem period_lattice_vector_condition (l : (n → ℤ) × (n → ℤ)) :
    admissible_period_coordinates (period_lattice_vector l) := ⟨1, l, one_ne_zero, by simp⟩

theorem admissible_coordinates_add (ha : admissible_period_coordinates a) (hb : admissible_period_coordinates b) :
    admissible_period_coordinates (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [period_lattice_vector_add, period_lattice_vector_zsmul, period_lattice_vector_zsmul, ← h₂, ← h₄]
  push_cast
  module

theorem admissible_period_int_smul (ha : admissible_period_coordinates a) (k : ℤ) :
    admissible_period_coordinates ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [period_lattice_vector_zsmul, ← h₂, smul_comm]⟩

theorem residue_vector_eq_inv_smul_period (b : paired_residue_indices n m) :
    residue_period_coordinates b = (m : ℝ)⁻¹ • period_lattice_vector (integer_series_to_laurent b) := by
  ext <;> simp [residue_period_coordinates, period_lattice_vector, integer_series_to_laurent, div_eq_inv_mul]

theorem smul_residue_coordinates_mem_lattice (b : paired_residue_indices n m) :
    ∃ l, (m : ℝ) • residue_period_coordinates b = period_lattice_vector l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, period_lattice_vector_zero]⟩
  · exact ⟨integer_series_to_laurent b, by
      rw [residue_vector_eq_inv_smul_period, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem residue_coordinates_admissible (b : paired_residue_indices n m) :
    admissible_period_coordinates (residue_period_coordinates b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by
      rw [residue_vector_eq_inv_smul_period]; simp [h, period_lattice_vector_zero]⟩
  · exact (smul_residue_coordinates_mem_lattice b).elim fun l hl => ⟨m, l, h, hl⟩

theorem exists_laurent_congruence [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : paired_residue_indices n m, ∀ c, ∃ l', integer_series_to_laurent c + l = integer_series_to_laurent (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem sum_residue_translate [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : paired_residue_indices n m, φ (integer_series_to_laurent c + l) = ∑ c : paired_residue_indices n m, φ (integer_series_to_laurent c) := by
  obtain ⟨r, hr⟩ := exists_laurent_congruence (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : paired_residue_indices n m => φ (integer_series_to_laurent c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem is_algebraic_phase_int_pairing {a b : period_coordinate_space n} (ha : admissible_period_coordinates a)
    (hb : admissible_period_coordinates b) (k : ℤ) :
    IsAlgebraic ℚ (complex_phase (k * real_pairing a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := real_pairing_period_vectors l l'
  rw [← h₂, ← h₄, real_pairing_smul_left_1, real_pairing_smul_right_2] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * real_pairing a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have eventually_eq_of_equal_invariants : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert complex_phase_is_algebraic (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem period_lattice_pairing_eq_zero [NeZero m] {c : paired_residue_indices n m} (hc : c ≠ 0) :
    ∑ b : paired_residue_indices n m,
      complex_phase (-2 * real_pairing (residue_period_coordinates b) (period_lattice_vector (integer_series_to_laurent c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      real_pairing (period_lattice_vector l) (period_lattice_vector (integer_series_to_laurent c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by
        rw [real_pairing_period_vectors]; simp [integer_series_to_laurent]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by
        rw [real_pairing_period_vectors]; simp [integer_series_to_laurent]⟩
  have k := sum_residue_translate (m := m) (fun l =>
    complex_phase (-2 * real_pairing ((m : ℝ)⁻¹ • period_lattice_vector l) (period_lattice_vector (integer_series_to_laurent c))))
    (fun l l' => complex_phase_eq_of_even_shift_1 (-(l'.1 ⬝ᵥ (integer_series_to_laurent c).2 - l'.2 ⬝ᵥ (integer_series_to_laurent c).1)) (by
      rw [period_lattice_vector_add, period_lattice_vector_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ m0,
        real_pairing_add_left, real_pairing_period_vectors]
      push_cast
      ring)) l
  simp only [period_lattice_vector_add, smul_add, real_pairing_add_left, ofReal_add, mul_add, complex_phase_add,
    ← Finset.sum_mul,
    ← residue_vector_eq_inv_smul_period] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [real_pairing_smul_left_1, x₁, complex_phase, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def period_translate (l : (n → ℤ) × (n → ℤ)) (F : period_coordinate_space n → ℂ) : period_coordinate_space n → ℂ :=
  complex_phase (l.1 ⬝ᵥ l.2 : ℤ) • stable_of_integral_pairing 1 (period_lattice_vector l) F

theorem period_translate_comp (l l' : (n → ℤ) × (n → ℤ)) (F : period_coordinate_space n → ℂ) :
    stable_of_integral_pairing 1 (period_lattice_vector l) (period_translate l' F) = complex_phase
      (l.1 ⬝ᵥ l.2 : ℤ) • period_translate (l' + l) F := by
  rw [period_translate, period_translate, period_operator_smul, phase_translate_comp,
    smul_smul, smul_smul, ← complex_phase_add, ← complex_phase_add, period_lattice_vector_add, add_comm (period_lattice_vector l),
    real_pairing_period_vectors]
  congr 1
  refine complex_phase_eq_of_even_shift_1 (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem period_translate_add_multiple (hm : Even m) (hl : ∀ l,
    stable_of_integral_pairing 1 ((m : ℝ) • period_lattice_vector l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : period_translate (l + (m : ℤ) • l') F = period_translate l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [period_translate, ← hl l', phase_translate_comp, smul_smul, ← complex_phase_add]
  rw [period_translate, period_lattice_vector_add, period_lattice_vector_zsmul, Int.cast_natCast,
    real_pairing_smul_left_1, real_pairing_period_vectors]
  congr 1
  refine complex_phase_eq_of_even_shift_1 (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def residue_action_on_period_function (b : paired_residue_indices n m) (F : period_coordinate_space n → ℂ) : period_coordinate_space n → ℂ :=
  ∑ c : paired_residue_indices n m,
    complex_phase (-2 * real_pairing (residue_period_coordinates b)
    (period_lattice_vector (integer_series_to_laurent c))) • period_translate (integer_series_to_laurent c) F

theorem sum_residue_action [NeZero m] :
    ∑ b : paired_residue_indices n m, residue_action_on_period_function b F = (Fintype.card (paired_residue_indices n m) : ℂ) • F := by
  simp only [residue_action_on_period_function]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, period_lattice_pairing_eq_zero hc, zero_smul]) (by simp)]
  have : integer_series_to_laurent (0 : paired_residue_indices n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, period_translate, period_lattice_vector_zero, pairing_action_one_zero, real_pairing,
    complex_phase_zero]

theorem period_function_eq_smul_theta [NeZero m] (h : is_period_matrix Ω) (hm : Even m)
    (hF : period_transformation_law Ω 1 F)
    (hl : ∀ l, stable_of_integral_pairing 1 ((m : ℝ) • period_lattice_vector l) F = F) (b : paired_residue_indices n m) :
    ∃ c : ℂ, residue_action_on_period_function b F = c • stable_of_integral_pairing 1 (residue_period_coordinates b) (theta_value_1 Ω) := by
  have h₁ : period_transformation_law Ω 1 (residue_action_on_period_function b F) :=
    Finset.sum_induction _ _ (fun _ _ => period_transformation_law.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.stable_of_integral_pairing h _).smul _).smul _
  obtain ⟨u, hu⟩ := smul_residue_coordinates_mem_lattice b
  have h₂ : ∀ l, stable_of_integral_pairing 1 (period_lattice_vector l) (residue_action_on_period_function b F) = complex_phase
    (l.1 ⬝ᵥ l.2 : ℤ) • complex_phase (2 * real_pairing (residue_period_coordinates b)
    (period_lattice_vector l)) • residue_action_on_period_function b F := by
    intro l
    rw [residue_action_on_period_function, integral_pairing_sum, ← sum_residue_translate (fun c =>
      complex_phase (-2 * real_pairing (residue_period_coordinates b) (period_lattice_vector c)) • period_translate c F)
        (fun c c' => by
      rw [period_translate_add_multiple hm hl]
      congr 1
      refine complex_phase_eq_of_even_shift_1 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [period_lattice_vector_add, period_lattice_vector_zsmul, real_pairing_add_right_1, real_pairing_smul_right_2,
        ← real_pairing_smul_left_1, Int.cast_natCast, hu,
        real_pairing_period_vectors]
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

end

theorem is_period_matrix.exists_theta_expansion (h : is_period_matrix Ω) (hm : Even m)
    (h0 : m ≠ 0) (hF : period_transformation_law Ω 1 F)
    (hl : ∀ l, stable_of_integral_pairing 1 ((m : ℝ) • period_lattice_vector l) F = F) :
    ∃ c : paired_residue_indices n m → ℂ, F = ∑ b, c b • stable_of_integral_pairing 1 (residue_period_coordinates b)
      (theta_value_1 Ω) := by
  have := NeZero.mk h0
  choose c hc using period_function_eq_smul_theta h hm hF hl
  have k : (Fintype.card (paired_residue_indices n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (paired_residue_indices n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, sum_residue_action, inv_smul_smul₀ k]

theorem is_period_matrix.theta_period_proportional_iff (h : is_period_matrix Ω)
    (h' : is_period_matrix Ω') (h0 : m ≠ 0) (c : ℂ) :
    theta_period_value m Ω 0 = c • theta_period_value m Ω' 0 ↔
    ∀ l, theta_value_1 Ω ((m : ℝ)⁻¹ • period_lattice_vector l) = c * theta_value_1 Ω'
      ((m : ℝ)⁻¹ • period_lattice_vector l) := by
  have := NeZero.mk h0
  have e : ∀ W b, theta_period_value m W 0 b = theta_value_1 W (residue_period_coordinates (n := n) b) :=
    fun W b => by simp [theta_period_value, stable_of_integral_pairing, real_pairing, complex_phase_zero]
  refine ⟨fun k l => ?_, fun k => funext fun b => by
    rw [Pi.smul_apply, e, e, residue_vector_eq_inv_smul_period, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := exists_laurent_congruence (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show integer_series_to_laurent (0 : paired_residue_indices n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.theta_parity_transformation l') (residue_period_coordinates r)
  have k₃ := congrFun (h'.theta_parity_transformation l') (residue_period_coordinates r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, period_lattice_vector_add, period_lattice_vector_zsmul, smul_add, Int.cast_natCast,
    inv_smul_smul₀ (NeZero.ne _), ← residue_vector_eq_inv_smul_period]
  simp only [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (complex_phase_ne_zero _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end ExplicitBounds_1.ArithmeticLinearAlgebra

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex
section
open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : period_coordinate_space n → ℂ} {m : ℕ}

noncomputable def period_function_action (m : ℕ) (β : period_coordinate_space n) (F : period_coordinate_space n → ℂ) :
    period_coordinate_space n → ℂ :=
  ∑ c : paired_residue_indices n m,
    complex_phase (-2 * real_pairing β (period_lattice_vector (integer_series_to_laurent c))) • period_translate
    (integer_series_to_laurent c) F

theorem lattice_phase_add_multiple (hm : Even m) (hl : ∀ l,
    stable_of_integral_pairing 1 ((m : ℝ) • period_lattice_vector l) F = F) {β : period_coordinate_space n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = period_lattice_vector u) (c c' : (n → ℤ) × (n → ℤ)) :
    complex_phase (-2 * real_pairing β (period_lattice_vector (c + (m : ℤ) • c'))) • period_translate
      (c + (m : ℤ) • c') F =
      complex_phase (-2 * real_pairing β (period_lattice_vector c)) • period_translate c F := by
  rw [period_translate_add_multiple hm hl]
  congr 1
  refine complex_phase_eq_of_even_shift_1 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [period_lattice_vector_add, period_lattice_vector_zsmul, real_pairing_add_right_1, real_pairing_smul_right_2,
    ← real_pairing_smul_left_1, Int.cast_natCast, hu,
    real_pairing_period_vectors]
  push_cast
  ring

theorem torsion_period_lattice_condition [NeZero m] (h : is_period_matrix Ω) (hm : Even m)
    (hF : period_transformation_law Ω 1 F)
    (hl : ∀ l, stable_of_integral_pairing 1 ((m : ℝ) • period_lattice_vector l) F = F) {β : period_coordinate_space n} {u : (n →
      ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = period_lattice_vector u) :
      ∃ c : ℂ, period_function_action m β F = c • stable_of_integral_pairing 1 β (theta_value_1 Ω) := by
  have h₁ : period_transformation_law Ω 1 (period_function_action m β F) :=
    Finset.sum_induction _ _ (fun _ _ => period_transformation_law.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.stable_of_integral_pairing h _).smul _).smul _
  have h₂ : ∀ l, stable_of_integral_pairing 1 (period_lattice_vector l) (period_function_action m β F) =
      complex_phase (l.1 ⬝ᵥ l.2 : ℤ) • complex_phase (2 * real_pairing β (period_lattice_vector l)) • period_function_action m β
        F := by
    intro l
    rw [period_function_action, integral_pairing_sum, ← sum_residue_translate (fun c =>
      complex_phase (-2 * real_pairing β (period_lattice_vector c)) • period_translate c F)
        (lattice_phase_add_multiple hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [period_operator_smul, period_translate_comp, smul_comm,
      smul_smul (complex_phase (2 * _)), ← complex_phase_add, period_lattice_vector_add, real_pairing_add_right_1]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.exists_smul_theta_of_periods (h₁.stable_of_integral_pairing h (-β)) fun l => by
    have e := congrArg (stable_of_integral_pairing 1 (-β)) (h₂ l)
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

omit [Fintype n] [DecidableEq n] in
theorem period_lattice_vector_injective : Function.Injective (period_lattice_vector (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem residue_representative_unique_1 {c c' : paired_residue_indices n m} {l : (n → ℤ) × (n →
    ℤ)} (e : integer_series_to_laurent c = integer_series_to_laurent c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end

end ExplicitBounds_1.ArithmeticLinearAlgebra
