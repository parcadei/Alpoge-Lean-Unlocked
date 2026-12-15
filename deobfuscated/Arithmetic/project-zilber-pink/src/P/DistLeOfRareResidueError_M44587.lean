import P.PlaneInterpolationBound_M64908

namespace ComplexArithmetic.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

namespace AdjointGeneratingTriple

theorem determinant_product_equations_add (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, exp_add]

theorem ex_zero_2 : ex 0 = 1 := by simp [ex]

theorem ex_pow_succ_ne_zero (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem quadratic_exp_invariant_int_shift (k : ℤ) : ex k = (-1) ^ k := by rw [ex, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem ex_eq_of_sub_even {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : ex s = ex t := by
  rw [h, determinant_product_equations_add, show (2 * k : ℂ) = (2 * k : ℤ) by push_cast; rfl, quadratic_exp_invariant_int_shift, _root_.zpow_mul]
  simp

theorem algebraic_ex_rational (r : ℚ) : IsAlgebraic ℚ (ex r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [ex, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num * (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ), ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : V n) (l l' : (n → ℤ) × (n → ℤ))

theorem sym_add_left_2 : sym (a + b) c = sym a c + sym b c := by simp [sym]; ring
theorem sym_add_right_1 : sym a (b + c) = sym a b + sym a c := by simp [sym]; ring
theorem sym_smul_left (t : ℝ) : sym (t • a) b = t * sym a b := by simp [sym]; ring
theorem sym_smul_right_2 (t : ℝ) : sym a (t • b) = t * sym a b := by simp [sym]; ring
theorem sym_neg_left : sym (-a) b = -sym a b := by simp [sym]; ring
theorem sym_skew : sym a b = -sym b a := by simp [sym, dotProduct_comm]
theorem sym_self_eq_zero : sym a a = 0 := by simp [sym, dotProduct_comm]

theorem sym_lattice_embedding : sym (exists_kernel_vector_or_bounded_multiplier l) (exists_kernel_vector_or_bounded_multiplier l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [sym, exists_kernel_vector_or_bounded_multiplier, dotProduct]

omit [Fintype n] in
theorem weierstrass_p_add : exists_kernel_vector_or_bounded_multiplier (l + l') = exists_kernel_vector_or_bounded_multiplier l + exists_kernel_vector_or_bounded_multiplier l' := by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]

omit [Fintype n] in
theorem period_pair_smul_1 (k : ℤ) : exists_kernel_vector_or_bounded_multiplier (k • l) = (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]

omit [Fintype n] in
theorem lattice_embedding_zero : exists_kernel_vector_or_bounded_multiplier (0 : (n → ℤ) × (n → ℤ)) = 0 := by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]

theorem period_action_zero (F : V n → ℂ) : trdeg_of_independent_coordinate_polynomials 1 0 F = F := by funext a; simp [trdeg_of_independent_coordinate_polynomials, sym, ex]

theorem valuation_polynomial_smul (z : ℂ) (F : V n → ℂ) : trdeg_of_independent_coordinate_polynomials 1 a (z • F) = z • trdeg_of_independent_coordinate_polynomials 1 a F := by
  funext a; simp [trdeg_of_independent_coordinate_polynomials]; ring

theorem theta_series_translation {ι : Type} (s : Finset ι) (F : ι → V n → ℂ) :
    trdeg_of_independent_coordinate_polynomials 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, trdeg_of_independent_coordinate_polynomials 1 a (F i) := by
  funext a; simp [trdeg_of_independent_coordinate_polynomials, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : V n}

theorem is_rat_lattice_embedding (l : (n → ℤ) × (n → ℤ)) : IsRat (exists_kernel_vector_or_bounded_multiplier l) := ⟨1, l, one_ne_zero, by simp⟩

theorem is_rat_add (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [weierstrass_p_add, period_pair_smul_1, period_pair_smul_1, ← h₂, ← h₄]
  push_cast
  module

theorem cartier_image_smul (ha : IsRat a) (k : ℤ) : IsRat ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [period_pair_smul_1, ← h₂, smul_comm]⟩

def up (b : FiniteRelationWitnesses n m) : (n → ℤ) × (n → ℤ) := (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

theorem integral_generator_mod_prime (b : FiniteRelationWitnesses n m) : field_range_le_of_ratios_generate b = (m : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (up b) := by
  ext <;> simp [field_range_le_of_ratios_generate, exists_kernel_vector_or_bounded_multiplier, up, div_eq_inv_mul]

theorem invariant_siegel_family_comparison_2 (b : FiniteRelationWitnesses n m) : ∃ l, (m : ℝ) • field_range_le_of_ratios_generate b = exists_kernel_vector_or_bounded_multiplier l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, lattice_embedding_zero]⟩
  · exact ⟨up b, by rw [integral_generator_mod_prime, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem exists_equivariant_coordinate_algebra_1 (b : FiniteRelationWitnesses n m) : IsRat (field_range_le_of_ratios_generate b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by rw [integral_generator_mod_prime]; simp [h, lattice_embedding_zero]⟩
  · exact (invariant_siegel_family_comparison_2 b).elim fun l hl => ⟨m, l, h, hl⟩

theorem dist_le_of_rare_residue_error [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : FiniteRelationWitnesses n m, ∀ c, ∃ l', up c + l = up (c + r) + (m : ℤ) • l' := by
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

theorem infinite_place_log_sum [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : FiniteRelationWitnesses n m, φ (up c + l) = ∑ c : FiniteRelationWitnesses n m, φ (up c) := by
  obtain ⟨r, hr⟩ := dist_le_of_rare_residue_error (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : FiniteRelationWitnesses n m => φ (up c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem is_algebraic_ex_sym_of_rat {a b : V n} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsAlgebraic ℚ (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := sym_lattice_embedding l l'
  rw [← h₂, ← h₄, sym_smul_left, sym_smul_right_2] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have eventually_eq_of_equal_invariants : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert algebraic_ex_rational (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem ske_100 [NeZero m] {c : FiniteRelationWitnesses n m} (hc : c ≠ 0) :
    ∑ b : FiniteRelationWitnesses n m, ex (-2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier (up c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      sym (exists_kernel_vector_or_bounded_multiplier l) (exists_kernel_vector_or_bounded_multiplier (up c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by rw [sym_lattice_embedding]; simp [up]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by rw [sym_lattice_embedding]; simp [up]⟩
  have k := infinite_place_log_sum (m := m) (fun l => ex (-2 * sym ((m : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) (exists_kernel_vector_or_bounded_multiplier (up c))))
    (fun l l' => ex_eq_of_sub_even (-(l'.1 ⬝ᵥ (up c).2 - l'.2 ⬝ᵥ (up c).1)) (by
      rw [weierstrass_p_add, period_pair_smul_1, smul_add, Int.cast_natCast, inv_smul_smul₀ m0, sym_add_left_2, sym_lattice_embedding]
      push_cast
      ring)) l
  simp only [weierstrass_p_add, smul_add, sym_add_left_2, ofReal_add, mul_add, determinant_product_equations_add, ← Finset.sum_mul,
    ← integral_generator_mod_prime] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [sym_smul_left, x₁, ex, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def S (l : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) : V n → ℂ :=
  ex (l.1 ⬝ᵥ l.2 : ℤ) • trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) F

theorem lattice_translation_formula (l l' : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) :
    trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) (S l' F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • S (l' + l) F := by
  rw [S, S, valuation_polynomial_smul, period_uniformization_comp, smul_smul, smul_smul, ← determinant_product_equations_add, ← determinant_product_equations_add, weierstrass_p_add, add_comm (exists_kernel_vector_or_bounded_multiplier l),
    sym_lattice_embedding]
  congr 1
  refine ex_eq_of_sub_even (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem lattice_action_add_multiple (hm : Even m) (hl : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : S (l + (m : ℤ) • l') F = S l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [S, ← hl l', period_uniformization_comp, smul_smul, ← determinant_product_equations_add]
  rw [S, weierstrass_p_add, period_pair_smul_1, Int.cast_natCast, sym_smul_left, sym_lattice_embedding]
  congr 1
  refine ex_eq_of_sub_even (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def P (b : FiniteRelationWitnesses n m) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : FiniteRelationWitnesses n m, ex (-2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier (up c))) • S (up c) F

theorem sum_relation_operators [NeZero m] : ∑ b : FiniteRelationWitnesses n m, P b F = (Fintype.card (FiniteRelationWitnesses n m) : ℂ) • F := by
  simp only [P]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, ske_100 hc, zero_smul]) (by simp)]
  have : up (0 : FiniteRelationWitnesses n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, S, lattice_embedding_zero, period_action_zero, sym, ex_zero_2]

theorem exists_smul_translate_of_periodic [NeZero m] (h : Adj_101 Ω) (hm : Even m) (hF : DifferentiablePointGerm Ω 1 F)
    (hl : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F = F) (b : FiniteRelationWitnesses n m) :
    ∃ c : ℂ, P b F = c • trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) := by
  have h₁ : DifferentiablePointGerm Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => DifferentiablePointGerm.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.trdeg_of_independent_coordinate_polynomials h _).smul _).smul _
  obtain ⟨u, hu⟩ := invariant_siegel_family_comparison_2 b
  have h₂ : ∀ l, trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l)) • P b F := by
    intro l
    rw [P, theta_series_translation, ← infinite_place_log_sum (fun c => ex (-2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier c)) • S c F) (fun c c' => by
      rw [lattice_action_add_multiple hm hl]
      congr 1
      refine ex_eq_of_sub_even (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [weierstrass_p_add, period_pair_smul_1, sym_add_right_1, sym_smul_right_2, ← sym_smul_left, Int.cast_natCast, hu,
        sym_lattice_embedding]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [valuation_polynomial_smul, lattice_translation_formula, smul_comm, smul_smul (ex (2 * _)), ← determinant_product_equations_add, weierstrass_p_add, sym_add_right_1]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.plane_interpolation_bound (h₁.trdeg_of_independent_coordinate_polynomials h (-field_range_le_of_ratios_generate b)) fun l => by
    have e := congrArg (trdeg_of_independent_coordinate_polynomials 1 (-field_range_le_of_ratios_generate b)) (h₂ l)
    rw [period_uniformization_comp, valuation_polynomial_smul, valuation_polynomial_smul, quadratic_exp_invariant_int_shift, smul_comm, ← inv_smul_eq_iff₀ (ex_pow_succ_ne_zero _)] at e
    rw [← e, period_uniformization_comp, add_comm, smul_smul, sym_skew (exists_kernel_vector_or_bounded_multiplier l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_pow_succ_ne_zero _), ← determinant_product_equations_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← valuation_polynomial_smul, ← hc, period_uniformization_comp, sym_neg_left, sym_self_eq_zero, add_neg_cancel, period_action_zero]
  simp [ex_zero_2]

section
variable (h : Adj_101 Ω) (h' : Adj_101 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
  (hM : ∀ a, eve_101 Ω' (T a) = M *ᵥ eve_101 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)

include h h' hM hs in
theorem differentiable_automorphic_norm_germ : DifferentiablePointGerm Ω 1 fun a => EvenAutomorphicFunctionConditions Ω' (T a) := by
  simpa using DifferentiablePointGerm.witt_filtration_finset_prod h (α := Unit) (k := 1) (l := fun _ => 1) (fun _ => h') (fun _ => h'.integral_of_derivation_valuation_bounds)
    (fun _ => T) (fun _ => M) (fun _ => hM) (by simpa using hs)

include h' hs in
theorem int_cast_matrix_mul_1 : (fun a => EvenAutomorphicFunctionConditions Ω' (T a)) ≠ 0 := fun e => h'.automorphic_norm_ne_zero (funext fun y => by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.1 this y
  exact congrFun e a)

include h' hs in
theorem automorphic_translation_sign {u : V n} {l l' : (n → ℤ) × (n → ℤ)} (e : T u = exists_kernel_vector_or_bounded_multiplier l + (2 : ℝ) • exists_kernel_vector_or_bounded_multiplier l') :
    (trdeg_of_independent_coordinate_polynomials 1 u fun a => EvenAutomorphicFunctionConditions Ω' (T a)) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • fun a => EvenAutomorphicFunctionConditions Ω' (T a) := by
  funext a
  have k := congrFun (h'.lattice_action_eq_sign_smul (l + (2 : ℤ) • l')) (T a)
  rw [weierstrass_p_add, period_pair_smul_1, Int.cast_ofNat, ← e, trdeg_of_independent_coordinate_polynomials, hs, ← map_add, ← quadratic_exp_invariant_int_shift,
    ex_eq_of_sub_even (s := ((l + (2 : ℤ) • l').1 ⬝ᵥ _ : ℤ)) (t := (l.1 ⬝ᵥ l.2 : ℤ))
      (l.1 ⬝ᵥ l'.2 + l'.1 ⬝ᵥ l.2 + 2 * (l'.1 ⬝ᵥ l'.2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
        Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring), quadratic_exp_invariant_int_shift] at k
  exact k

end

end AdjointGeneratingTriple

open AdjointGeneratingTriple

theorem Adj_101.is_unit_of_specialized_block_matrix (h : Adj_101 Ω) (hm : Even m) (h0 : m ≠ 0) (hF : DifferentiablePointGerm Ω 1 F)
    (hl : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F = F) :
    ∃ c : FiniteRelationWitnesses n m → ℂ, F = ∑ b, c b • trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) := by
  have := NeZero.mk h0
  choose c hc using exists_smul_translate_of_periodic h hm hF hl
  have k : (Fintype.card (FiniteRelationWitnesses n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (FiniteRelationWitnesses n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, sum_relation_operators, inv_smul_smul₀ k]

theorem Adj_101.automorphic_norm_preserves_rationality (h : Adj_101 Ω) (h0 : m ≠ 0) (hF : DifferentiablePointGerm Ω 1 F) (hn : F ≠ 0)
    (hl : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F = F) (ha : complex_function_condition F) : complex_function_condition (EvenAutomorphicFunctionConditions Ω) := by
  have := NeZero.mk (mul_ne_zero two_ne_zero h0)
  have k : (Fintype.card (FiniteRelationWitnesses n (2 * m)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_relation_operators (m := 2 * m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c, hc⟩ := exists_smul_translate_of_periodic h (even_two_mul m) hF (fun l => by
    convert hl ((2 : ℤ) • l) using 2
    rw [period_pair_smul_1, smul_smul, mul_comm]
    simp) b
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  obtain ⟨d, hd⟩ := ha
  refine ⟨d / c, fun a r => ?_⟩
  have r₁ : IsRat (a - field_range_le_of_ratios_generate b) := by
    simpa [sub_eq_add_neg] using is_rat_add r (cartier_image_smul (exists_equivariant_coordinate_algebra_1 b) (-1))
  choose x x₁ x₂ using fun l : FiniteRelationWitnesses n (2 * m) => hd _ (is_rat_add r₁ (is_rat_lattice_embedding (up l)))
  have e := congrFun hc (a - field_range_le_of_ratios_generate b)
  simp only [P, S, trdeg_of_independent_coordinate_polynomials, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x₂, sub_add_cancel] at e
  refine ⟨(∑ l : FiniteRelationWitnesses n (2 * m), ex (-2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier (up l))) * (ex ((up l).1 ⬝ᵥ (up l).2 : ℤ) *
    (ex ((1 : ℝ) * sym (exists_kernel_vector_or_bounded_multiplier (up l)) (a - field_range_le_of_ratios_generate b)) * x l))) / ex ((1 : ℝ) * sym (field_range_le_of_ratios_generate b) (a - field_range_le_of_ratios_generate b)), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine IsAlgebraic.mul (Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      fun l _ => IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (x₁ l)))) (IsAlgebraic.inv ?_)
    · simpa using is_algebraic_ex_sym_of_rat (exists_equivariant_coordinate_algebra_1 b) (is_rat_lattice_embedding _) (-2)
    · simpa only [Rat.cast_intCast] using algebraic_ex_rational ((up l).1 ⬝ᵥ (up l).2 : ℤ)
    · simpa using is_algebraic_ex_sym_of_rat (is_rat_lattice_embedding _) r₁ 1
    · simpa using is_algebraic_ex_sym_of_rat (exists_equivariant_coordinate_algebra_1 b) r₁ 1
  · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c0 (ex_pow_succ_ne_zero _)), mul_comm, mul_assoc, ← e,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem Adj_101.rational_map_automorphic_compatibility (h : Adj_101 Ω) (h' : Adj_101 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, eve_101 Ω' (T a) = M *ᵥ eve_101 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ a, IsRat a → IsRat (T a)) (ha : complex_function_condition (EvenAutomorphicFunctionConditions Ω')) : complex_function_condition (EvenAutomorphicFunctionConditions Ω) := by
  obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := ℤ) (M := (n → ℤ) × (n → ℤ))
  choose D u D₀ hD using fun l => hT _ (is_rat_lattice_embedding l)
  have key : ∀ l, ∃ l', ((∏ i ∈ s, D i : ℕ) : ℝ) • T (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l' := fun l => by
    have : l ∈ Submodule.span ℤ (s : Set _) := hs' ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D hx
      exact ⟨(k : ℤ) • u x, by rw [hk, period_pair_smul_1, ← hD, smul_smul, mul_comm]; simp⟩
    | zero => exact ⟨0, by simp [lattice_embedding_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [weierstrass_p_add, weierstrass_p_add, map_add, smul_add, hx, hy]⟩
    | smul k x _ hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨k • x', by rw [period_pair_smul_1, period_pair_smul_1, map_smul, smul_comm, hx]⟩
  refine h.automorphic_norm_preserves_rationality (m := 2 * ∏ i ∈ s, D i)
    (mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D₀ i)) (differentiable_automorphic_norm_germ h h' T M hM hs)
    (int_cast_matrix_mul_1 h' T hs) (fun l => ?_) (ha.imp fun c hc a r => hc _ (hT a r))
  obtain ⟨l', e⟩ := key l
  rw [automorphic_translation_sign h' T hs (l := 0) (l' := l') (by
    rw [lattice_embedding_zero, zero_add, ← e, map_smul, smul_smul, Nat.cast_mul, Nat.cast_ofNat])]
  simp

theorem Adj_101.sym_101 (h : Adj_101 Ω) (h' : Adj_101 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, eve_101 Ω' (T a) = M *ᵥ eve_101 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ l, ∃ l', T (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l + (2 : ℝ) • exists_kernel_vector_or_bounded_multiplier l') :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ a, EvenAutomorphicFunctionConditions Ω' (T a) = c * EvenAutomorphicFunctionConditions Ω a) ∧ ∀ m : ℕ,
      (∀ l, ∃ l', T (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l + (2 * m ^ 2 : ℝ) • exists_kernel_vector_or_bounded_multiplier l') →
        ∀ a, exi_110 m Ω' (T a) = c • exi_110 m Ω a := by
  obtain ⟨c, hc⟩ := h.plane_interpolation_bound (differentiable_automorphic_norm_germ h h' T M hM hs) fun l => (hT l).elim fun _ => automorphic_translation_sign h' T hs
  have k : ∀ a, EvenAutomorphicFunctionConditions Ω' (T a) = c * EvenAutomorphicFunctionConditions Ω a := congrFun hc
  refine ⟨c, fun e => int_cast_matrix_mul_1 h' T hs (by rw [hc, e, zero_smul]), k, fun m hm a => funext fun b => ?_⟩
  obtain ⟨l, hl⟩ := hm (up b)
  obtain ⟨u, hu⟩ := invariant_siegel_family_comparison_2 b
  have e₁ : T (field_range_le_of_ratios_generate b) = field_range_le_of_ratios_generate b + (2 * m : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by
    rw [integral_generator_mod_prime, map_smul, hl, smul_add, smul_smul]
    congr 2
    by_cases h : (m : ℝ) = 0
    · simp [h]
    · field_simp
  have e₂ := congrFun (h'.lattice_action_eq_sign_smul ((2 * m : ℤ) • l)) (T ((m : ℝ) • a) + field_range_le_of_ratios_generate b)
  rw [← quadratic_exp_invariant_int_shift, ex_eq_of_sub_even (t := 0) (2 * m ^ 2 * (l.1 ⬝ᵥ l.2)) (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring), ex_zero_2, one_smul, period_pair_smul_1, trdeg_of_independent_coordinate_polynomials] at e₂
  push_cast at e₂
  have e₃ := k ((m : ℝ) • a + field_range_le_of_ratios_generate b)
  have e₄ := hs (field_range_le_of_ratios_generate b) ((m : ℝ) • a)
  rw [map_add, e₁, ← add_assoc] at e₃
  rw [e₁, sym_add_left_2] at e₄
  rw [Pi.smul_apply, exi_110, exi_110, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, smul_eq_mul, ← map_smul, ← e₂, e₃, ← mul_assoc, ← determinant_product_equations_add,
    mul_left_comm]
  congr 2
  refine ex_eq_of_sub_even (l.1 ⬝ᵥ u.2 - l.2 ⬝ᵥ u.1) ?_
  rw [← e₄, sym_add_right_1, sym_smul_left _ (field_range_le_of_ratios_generate b), mul_assoc 2, ← sym_smul_right_2, hu, sym_lattice_embedding]
  push_cast
  ring

omit [DecidableEq n] in
theorem complex_function_condition.exi_110 (ha : complex_function_condition (EvenAutomorphicFunctionConditions Ω)) : ∃ c : ℂ, ∀ (m : ℕ) a, IsRat a → ∀ b,
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ exi_110 m Ω a b = c * x := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun m a r b => ?_⟩
  have r₁ : IsRat ((m : ℝ) • a) := by simpa using cartier_image_smul r m
  obtain ⟨x, x₁, x₂⟩ := hc _ (is_rat_add r₁ (exists_equivariant_coordinate_algebra_1 b))
  refine ⟨_, (is_algebraic_ex_sym_of_rat (exists_equivariant_coordinate_algebra_1 b) r₁ 1).mul x₁, ?_⟩
  rw [K.exi_110, trdeg_of_independent_coordinate_polynomials, x₂, mul_left_comm]
  simp

theorem Adj_101.aut_100 (h : Adj_101 Ω) (h' : Adj_101 Ω') (h0 : m ≠ 0) (c : ℂ) : exi_110 m Ω 0 = c • exi_110 m Ω' 0 ↔
    ∀ l, EvenAutomorphicFunctionConditions Ω ((m : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) = c * EvenAutomorphicFunctionConditions Ω' ((m : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) := by
  have := NeZero.mk h0
  have e : ∀ W b, exi_110 m W 0 b = EvenAutomorphicFunctionConditions W (field_range_le_of_ratios_generate (n := n) b) := fun W b => by simp [exi_110, trdeg_of_independent_coordinate_polynomials, sym, ex_zero_2]
  refine ⟨fun k l => ?_, fun k => funext fun b => by rw [Pi.smul_apply, e, e, integral_generator_mod_prime, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := dist_le_of_rare_residue_error (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show up (0 : FiniteRelationWitnesses n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.lattice_action_eq_sign_smul l') (field_range_le_of_ratios_generate r)
  have k₃ := congrFun (h'.lattice_action_eq_sign_smul l') (field_range_le_of_ratios_generate r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, weierstrass_p_add, period_pair_smul_1, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← integral_generator_mod_prime]
  simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (ex_pow_succ_ne_zero _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end ComplexArithmetic.K
