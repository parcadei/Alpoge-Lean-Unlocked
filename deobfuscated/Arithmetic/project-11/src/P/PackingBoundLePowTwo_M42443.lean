import P.SharpAbcAllDegrees_M33178
import P.RationalShadowEstimate_M08536

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open w_arith NumberField

theorem arithmetic_polynomial_condition_holds_5 : s_integer_polynomial_condition := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₁, h₂, h₃⟩
  refine ⟨S, o, o', h₁, hG.trans h₂, fun C hC =>
      ⟨fun q h => (h₃ C hC).1 q fun a => ?_, fun h => (h₃ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, h⟩ := h a
  exact ⟨c, hc, fun l => h (f l)⟩

theorem polynomial_complexity_lower_bounds (d n L : ℕ) : L + 1 ≤ adjusted_degree_complexity_bound d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem integral_extension_bound_le_pow {b : ℕ} (hb : 16 ≤ b) : IntegralPolynomialModel.is_number_ring_bound.integral_extension_bound_5 b ≤ b ^ 16 := by
  have p : ∀ {i j : ℕ}, i ≤ j → b ^ i ≤ b ^ j := Nat.pow_le_pow_right (by omega)
  have h : IntegralPolynomialModel.is_number_ring_bound.integral_extension_bound_5 b = b ^ 8 + 3 * b ^ 7 + 5 * b ^ 6 + 10 * b ^ 5 + 5 *
      b ^ 4 + 6 *
      b ^ 3 + 2 * b ^ 2 + 4 * b ^ 1 := by
    simp only [IntegralPolynomialModel.is_number_ring_bound.integral_extension_bound_5, IntegralPolynomialModel.is_number_ring_bound.valuation_complexity_bound_1,
        IntegralPolynomialModel.is_number_ring_bound.embedding_bound, IntegralPolynomialModel.is_number_ring_bound.monic_completion_degree_bound,
        IntegralPolynomialModel.is_number_ring_bound.extension_degree_bound_3]
    ring
  have h_loc_9582 : 16 ^ 8 * b ^ 8 ≤ b ^ 16 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 8)).trans_eq
      (by ring)
  have := p (by norm_num : 7 ≤ 8)
  have := p (by norm_num : 6 ≤ 8)
  have := p (by norm_num : 5 ≤ 8)
  have := p (by norm_num : 4 ≤ 8)
  have := p (by norm_num : 3 ≤ 8)
  have := p (by norm_num : 2 ≤ 8)
  have := p (by norm_num : 1 ≤ 8)
  omega

theorem polynomial_relation_of_witt_and_dedekind : number_field_height_bound_condition := by
  intro hD int_109 hM hS d n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have pos : ∀ s L, 0 < recursive_complexity_bound d n s L := by
    rintro (_ | s) L
    exacts [Nat.succ_pos _, Nat.pow_pos (Nat.succ_pos _)]
  have exists_ring_maps_with_nilpotent_images : ∀ {L L' : ℕ}, L ≤ L' → 2 ^ 2 ^ L ≤ 2 ^ 2 ^ L' := fun h =>
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
  have exi_138 : ∀ L : ℕ, L < 2 ^ 2 ^ L := fun L => Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have pol_105 : 0 ≤ AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (logarithmic_radical_nonneg x₀) (div_nonneg
        (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
      (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ sharp_abc_all_degrees d n := Nat.cast_nonneg _
  have hC : (sharp_abc_all_degrees d n : ℝ) ≤ AbcStatement_1.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d) := by
      positivity
    linarith
  have hY : AbcStatement_1.ht x₀ / (n + 2) ≤ AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1
      x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d) ≤ AbcStatement_1.ht x₀ := by
      rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have exists_residue_derivation_bounds : ∀ s r L X : ℕ, s + r = d → d + n + 2 ≤ L → 2 ≤ X →
      IntegralPolynomialModel.RationalShadowApproximation X (2 ^ 2 ^ L) s r (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) → recursive_complexity_bound d n s L * Real.log X
          ≤ AbcStatement_1.ht x₀ →
          False := by
    intro s
    induction s with
    | zero =>
      intro r L X hr hL hX S blo_104
      obtain rfl : r = d := by omega
      exact (int_109 X _ r F x₀ hd hX (by have := exi_138 L; omega) S).not_ge blo_104
    | succ s ih =>
      intro r L X hr hL hX S blo_104
      rw [recursive_complexity_bound] at blo_104
      have entry_condition := pos s (adjusted_degree_complexity_bound d n L + 6)
      have hL' := polynomial_complexity_lower_bounds d n L
      have step := hS d n L (2 * recursive_complexity_bound d n s (adjusted_degree_complexity_bound d n L + 6)) X
          (s + 1) r F x₀ S hd h0 h1 hr s.succ_pos hX hL hY
      have next := ih (r + 1) (adjusted_degree_complexity_bound d n L + 6)
      generalize recursive_complexity_bound d n s (adjusted_degree_complexity_bound d n L + 6) = Q at blo_104 entry_condition step next
      generalize adjusted_degree_complexity_bound d n L = L' at blo_104 hL' step next
      have analytic_at_of_local_condition : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have low : ∀ {a : ℕ}, a ≤ (4 * Q + 2) ^ 2 ^ 2 ^ L' → a * Real.log X ≤ AbcStatement_1.ht x₀ := fun h =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) analytic_at_of_local_condition).trans blo_104
      obtain ⟨X', h_loc_12064, hX1, hX2⟩ := IntegralPolynomialModel.uniform_growth_estimate.algebraic_dependence_over_adjoin (J := AbcStatement_1.ht x₀) entry_condition hX
          (by
        exact_mod_cast low (a := 4 * Q) ((Nat.le_add_right _ 2).trans
            (Nat.le_self_pow (by positivity) _)))
      have hX' := hX.trans h_loc_12064
      have e1 : 2 ^ 2 ^ (L' + 1) = 2 ^ 2 ^ L' * 2 ^ 2 ^ L' := by rw [pow_succ, pow_mul, sq]
      have shifted_commutator_sandwich_eq_zero := exi_138 L'
      have hrel : IntegralPolynomialModel.bounded_field_coordinates X' (2 ^ 2 ^ (L' + 1)) S.exists_embedding_tensor_retraction :=
        hM.2 _ _ _ _ _ _ hX' le_rfl (by
          rw [e1]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
          (IntegralPolynomialModel.uniform_growth_estimate.tuple_height_implies_bounded_coordinates s.succ_pos (by omega) hX' hX2
              (step (low (Nat.pow_le_pow_left (by omega) _))))
      obtain ⟨S', hS'⟩ := hM.1 _ _ _ _ _ _ _ _ S hX h_loc_12064 (exists_ring_maps_with_nilpotent_images (by omega : L ≤ L' + 1))
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr hX' (by have := exi_138 (L' + 1); omega) (hS' ▸ hrel)
      obtain ⟨S₃, -⟩ := hM.1 _ _ _ (2 ^ 2 ^ (L' + 6)) _ _ _ _ S'' hX' le_rfl
        ((integral_extension_bound_le_pow (exists_ring_maps_with_nilpotent_images (by omega : 2 ≤ L' + 1))).trans (by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right two_pos
              (by rw [show L' + 6 = L' + 1 + 5 by ring, pow_add _ _ 5]; omega)))
      exact next X' (by omega) (by omega) hX' S₃ hX1
  refine exists_residue_derivation_bounds d 0 _ 2 rfl le_rfl le_rfl (IntegralPolynomialModel.uniform_growth_estimate.exists_nonzero_generators_with_one _ _) (le_trans ?_ hC)
  exact mul_le_of_le_one_right C0 (by push_cast; linarith [Real.log_two_lt_d9])

theorem complexity_add_six_le_factorial_mul {d n L : ℕ} (hL : d + 2 ≤ L) : adjusted_degree_complexity_bound d n L + 6 ≤
    (d + 3).factorial ^ 75 * (n + 2) * L := by
  have bracket_map_of_fixed_vector : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  rw [adjusted_degree_complexity_bound, polynomial_degree_bound_3, degree_cutoff]
  generalize (d + 3).factorial = f at bracket_map_of_fixed_vector
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) bracket_map_of_fixed_vector]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left bracket_map_of_fixed_vector 18)
  have h3 : 0 < (f ^ 19) ^ 3 * (n + 2) * L := Nat.mul_pos (by positivity) (by omega)
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + 6 := by gcongr; omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) := by linarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

theorem packing_bound_le_pow_two (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    recursive_complexity_bound d n s L ≤ 2 ^ 2 ^ 2 ^ (((d + 3).factorial ^ 75 * (n + 2)) ^ s * L + s + 1) := by
  have exists_preimage_of_mem_degree_zero : 0 < (d + 3).factorial ^ 75 * (n + 2) := by positivity
  have step := fun L => complexity_add_six_le_factorial_mul (d := d) (n := n) (L := L)
  generalize (d + 3).factorial ^ 75 * (n + 2) = A at exists_preimage_of_mem_degree_zero step
  induction s with
  | zero =>
    intro L hL
    have h : 16 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (n := 2) two_pos
        (Nat.pow_le_pow_right (n := 2) two_pos (by omega : 2 ≤ L))
    have h' : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
    rw [recursive_complexity_bound, IntegralPolynomialModel.number_field_integrality_bound, pow_zero, one_mul]
    calc _ ≤ (2 ^ 2 ^ L) ^ 3 := by nlinarith [Nat.mul_le_mul_left (2 ^ 2 ^ L * 2 ^ 2 ^ L) h]
      _ ≤ 2 ^ 2 ^ (L + 2) := by
        rw [← pow_mul, pow_add 2 L]
        exact Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h')
  | succ s ih =>
    intro L hL
    have h₁ := polynomial_complexity_lower_bounds d n L
    have h₂ := ih (adjusted_degree_complexity_bound d n L + 6) (by omega)
    have h₃ : A ^ s * (adjusted_degree_complexity_bound d n L + 6) ≤ A ^ (s + 1) * L := by
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (step L hL)
    have h₄ : adjusted_degree_complexity_bound d n L + 6 ≤ A ^ s * (adjusted_degree_complexity_bound d n L + 6) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    rw [recursive_complexity_bound]
    generalize recursive_complexity_bound d n s (adjusted_degree_complexity_bound d n L + 6) = Q at h₂
    generalize A ^ s * (adjusted_degree_complexity_bound d n L + 6) = E at h₂ h₃ h₄
    generalize adjusted_degree_complexity_bound d n L = L' at h₄
    have h₅ : 4 ≤ 2 ^ 2 ^ (E + s + 1) :=
      Nat.pow_le_pow_right (n := 2) two_pos
          (Nat.pow_le_pow_right (n := 2) two_pos (by omega : 1 ≤ E + s + 1))
    have h₆ : 2 ^ L' < 2 ^ (E + s + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
    have h₇ : 0 < 2 ^ 2 ^ 2 ^ (E + s + 1) := by positivity
    calc _ ≤ (2 ^ (2 ^ 2 ^ (E + s + 1) + 3)) ^ 2 ^ 2 ^ L' :=
          Nat.pow_le_pow_left (by rw [pow_add _ _ 3]; omega) _
      _ ≤ (2 ^ 2 ^ (2 ^ (E + s + 1) + 1)) ^ 2 ^ 2 ^ L' :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (by rw [pow_succ 2 (2 ^ _)]; omega)) _
      _ ≤ 2 ^ 2 ^ 2 ^ (E + s + 1 + 1) := by
        rw [← pow_mul, ← pow_add, pow_succ 2 (E + s + 1)]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
      _ ≤ _ := Nat.pow_le_pow_right two_pos
          (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))

theorem logarithmic_polynomial_criterion : sharp_abc_number_field_polynomial_condition := fun d n => by
  refine (packing_bound_le_pow_two d n d _ (by omega)).trans
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)))
  have f : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  change _ ≤ (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)
  generalize (d + 3).factorial = g at f
  have symmetric_shear_conjugation : 0 < g := by omega
  have exists_preimage_of_mem_degree_zero : 0 < (g ^ 75 * (n + 2)) ^ d := by positivity
  calc _ ≤ (g ^ 75 * (n + 2)) ^ d * (d + n + 2 + d + 1) := by nlinarith
    _ ≤ (g ^ 75 * (n + 2)) ^ d * (g * (n + 2)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = g ^ (75 * d + 1) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right symmetric_shear_conjugation (by omega))

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
