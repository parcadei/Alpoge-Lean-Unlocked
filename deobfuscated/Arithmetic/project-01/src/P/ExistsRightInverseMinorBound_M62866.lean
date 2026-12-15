import P.FiniteRelationWitnesses_M99403

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

namespace ProjectiveVarieties_1.E.binary_polynomial_absolute_value_condition

theorem local_growth_of_touching_minorant {L : Type} [Field L] {x : L} {H H' : ℝ} (l : H ≤ H') (h : Pol_100 H x) : Pol_100 H' x :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩

variable {d : ℕ} {K : Type} [Field K] [NumberField K]

theorem up (block_diagonal_adjoint : dedekind_domain_arithmetic_condition_2) {r M u : ℕ} {Δ : ℝ} (c : ℕ) (r1 : 1 ≤ r) (M0 : 0 < M) (D1 : 1 ≤ Δ) (du : d ≤ u) :
    Real.exp ((2 * r) ^ c * (1 + Real.log (M * d.factorial : ℕ) + Real.log Δ)) ≤ norm_sq_mul_pow_le_sum_of_squares ((c + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) r (M * Δ) := by
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ M := Nat.one_le_cast.2 M0
  have d1 : (1 : ℝ) ≤ d.factorial := Nat.one_le_cast.2 d.factorial_pos
  have H0 : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le exists_symplectic_action_with_shift D1
  rw [Nat.cast_mul, add_assoc, ← Real.log_mul (by positivity) (by positivity), mul_right_comm, mul_comm (M * Δ)]
  generalize (M : ℝ) * Δ = H at H0
  have s1 : d.factorial * H ≤ norm_sq_mul_pow_le_sum_of_squares (u.factorial + 0 + 1) r H := by
    have a := (block_diagonal_adjoint 0 0 _ 0 u.factorial H H r1 H0).2.1
    exact (mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le du)).trans a) (block_diagonal_adjoint 0 0 _ 0 0 H H r1 H0).1 (by linarith) ((Nat.cast_nonneg _).trans a)).trans
      (block_diagonal_adjoint u.factorial 0 _ 0 0 H H r1 H0).2.2.2.1
  have h_diff_67 := one_le_mul_of_one_le_of_one_le d1 H0
  exact (block_diagonal_adjoint c 0 _ 0 0 _ H r1 h_diff_67).2.2.2.2.2.2.2.1.trans (((block_diagonal_adjoint (c + 1) _ _ _ 0 _ _ r1 h_diff_67).2.2.1 le_rfl le_rfl s1).trans
    ((block_diagonal_adjoint (c + 1) (u.factorial + 0 + 1) _ _ 1 H H r1 H0).2.2.2.2.2.2.1 (one_mul _).ge).1)

theorem log_height_le_of_size_bound (sh : polynomial_size_dedekind_prime_condition) {x : K} {S : ℝ} (h : Pol_100 S x) : Height.logHeight₁ x ≤ 3 * (finrank ℚ K * Real.log S) := by
  obtain ⟨⟨t, t0, residue_parameter_endomorphism, i⟩, h⟩ := h
  have S1 : 1 ≤ S := (Nat.one_le_cast.2 t0).trans residue_parameter_endomorphism
  have a1 := (sh K (t * x)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul residue_parameter_endomorphism (h ι) (norm_nonneg _) (by linarith)⟩
  have a2 := (sh K t).2.1 S S1 ⟨by exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := K) (x := t), fun ι => by rwa [map_natCast, Complex.norm_natCast]⟩
  have a3 := Height.logHeight₁_mul_le (t : K)⁻¹ (t * x)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 t0.ne'), Height.logHeight₁_inv] at a3
  rw [Real.log_mul (by positivity) (by positivity)] at a1
  linarith

theorem exists_exponential_counting_parameters {h S L L' t A J q Q w c c' : ℝ} (h1 : h ≤ c * L + S / (w + A * J * Q + A + 1)) (h2 : S ≤ A * (L' + J * t)) (analytic_at_of_local_condition : 0 ≤ L') (l : L' ≤ L) (t0 : 0 ≤ t) (exists_preimage_of_mem_degree_zero : 0 ≤ A)
    (complex_block_matrix : 0 ≤ J) (wei_121 : 0 ≤ w) (q0 : 0 < q) (h_loc_22139 : q ≤ Q) (cc : c + 1 ≤ c') : h ≤ c' * L + t / q := by
  have entry_condition : 0 < Q := q0.trans_le h_loc_22139
  have p : 0 ≤ A * J * Q := by positivity
  have a1 : t / Q ≤ t / q := div_le_div_of_nonneg_left t0 q0 h_loc_22139
  have a0 : 0 ≤ t / Q := by positivity
  have a2 : S / (w + A * J * Q + A + 1) ≤ L' + t / Q := by
    rw [div_le_iff₀ (by positivity)]
    have : A * (J * t) = t / Q * (A * J * Q) := by field_simp
    nlinarith [mul_nonneg analytic_at_of_local_condition p, mul_nonneg analytic_at_of_local_condition wei_121, mul_nonneg a0 wei_121, mul_nonneg a0 exists_preimage_of_mem_degree_zero]
  nlinarith

theorem exi_138 (sh : polynomial_size_dedekind_prime_condition) {σ : Type} (F : MvPolynomial σ K) : ∃ H : ℝ, 1 ≤ H ∧ ∀ α, Pol_100 H (F.coeff α) := by
  have p : 0 ≤ ∑ α ∈ F.support, Real.exp (Height.logHeight₁ (F.coeff α)) := by positivity
  refine ⟨∑ α ∈ F.support, Real.exp (Height.logHeight₁ (F.coeff α)) + 1, by linarith, fun α => local_growth_of_touching_minorant ?_ (sh K _).1⟩
  by_cases m : α ∈ F.support
  · linarith [Finset.single_le_sum (f := fun α => Real.exp (Height.logHeight₁ (F.coeff α))) (fun _ _ => (Real.exp_pos _).le) m]
  · rw [notMem_support_iff.1 m, Height.logHeight₁_zero, Real.exp_zero]
    linarith

theorem fin {r u T m J c M : ℕ} {H H' Δ B h : ℝ} {hy : Fin T → ℝ} (r1 : 1 ≤ r) (exists_uniform_power_eq : r ≤ u) (coordinate_comparison : T ≤ u) (H0 : 1 ≤ H) (H1 : 1 ≤ H') (D1 : 1 ≤ Δ) (blo_104 : H ≤ H' ^ J)
    (auxiliary_polynomial_substitution_1 : ∀ i, hy i ≤ 3 * (r * Real.log (norm_sq_mul_pow_le_sum_of_squares T r (H * Δ)))) (U : Real.exp ((2 * r) ^ (c + 1) * (1 + Real.log M + Real.log Δ)) ≤ B)
    (ht : h ≤ c * (1 + Real.log M + Real.log Δ) + (∑ i, hy i) / ((u + u * (3 * (u * (2 * u) ^ u)) * J * (2 * u) ^ m + u * (3 * (u * (2 * u) ^ u)) : ℕ) + 1)) :
    Real.exp h ≤ B * Real.exp (Real.log H' / ((2 * r) ^ m : ℕ)) := by
  have t0 := Real.log_nonneg H1
  have analytic_at_of_local_condition := Real.log_nonneg D1
  have cont_diff_at_smul_fderiv_apply : ∑ i, hy i ≤ (u * (3 * (u * (2 * u) ^ u)) : ℕ) * (1 + Real.log Δ + J * Real.log H') := by
    have a1 : Real.log (2 * (H * Δ)) ≤ 1 + Real.log Δ + J * Real.log H' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), ← Real.log_pow]
      linarith [Real.log_le_log (by positivity) blo_104, Real.log_two_lt_d9]
    have a2 : 0 ≤ Real.log (2 * (H * Δ)) := Real.log_nonneg (by nlinarith)
    have a3 : (2 * r) ^ T ≤ (2 * u) ^ u := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) coordinate_comparison)
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => auxiliary_polynomial_substitution_1 i).trans ?_
    rw [Finset.card_fin, nsmul_eq_mul, norm_sq_mul_pow_le_sum_of_squares, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul u, mul_assoc, mul_assoc, mul_assoc, Nat.cast_ofNat]
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right U (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at ht
  refine exists_exponential_counting_parameters ht cont_diff_at_smul_fderiv_apply (by linarith) (by linarith [Real.log_natCast_nonneg M]) t0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (Nat.cast_le.2 (Nat.pow_le_pow_left (by omega) _)) ?_
  exact_mod_cast (Nat.lt_pow_self (by omega)).le

theorem coordinate_derivative_of_simple_root {r m : ℕ} {B H' : ℝ} (r1 : 1 ≤ r) (H1 : 1 ≤ H') : norm_sq_mul_pow_le_sum_of_squares m r (B * Real.exp (Real.log H' / ((2 * r) ^ m : ℕ))) = norm_sq_mul_pow_le_sum_of_squares m r B * H' ∧
    1 ≤ Real.exp (Real.log H' / ((2 * r) ^ m : ℕ)) := by
  have t0 := Real.log_nonneg H1
  refine ⟨?_, Real.one_le_exp (by positivity)⟩
  rw [norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, ← mul_assoc, mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)]

end ProjectiveVarieties_1.E.binary_polynomial_absolute_value_condition
