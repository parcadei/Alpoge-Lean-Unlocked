import P.ExistsBoundedCounterexampleCondition_M32672
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {T T' B d : ℕ} {a π ψ e e' : Matrix n n ℚ} {Q j : Matrix n n ℝ}
theorem exists_idempotent_of_prime_components {p p' : Matrix n n ℝ} (h : BoundedMatrixComparison Q) (s : matrix_pair_compatibility_1 Q p p) (s' : matrix_pair_compatibility_1 Q p' p') (i : p * p = p) (i' : p' * p' = p') :
    (p * p').trace ≤ Fintype.card n ∧ ((1 - p + p') * (1 - p + p')).trace ≤ 4 * Fintype.card n := by
  have a := (h.power_series_lift_of_generators (matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis s)).1
  have b := (h.power_series_lift_of_generators (matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis s')).1
  have c := (h.power_series_lift_of_generators (s.fg_adjoin_and_is_transcendence_basis s')).1
  have d := (h.power_series_lift_of_generators ((matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis s).fg_adjoin_and_is_transcendence_basis s')).1
  have f := (h.power_series_lift_of_generators s).1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, i, i', trace_sub, trace_add, trace_one, trace_mul_comm p' p] at *
  constructor <;> linarith
structure OrthogonalIdempotentDecomposition (ψ a : Matrix n n ℚ) (Q j : Matrix n n ℝ) (B : ℕ) (e : Matrix n n ℚ) : Prop where
  i : e * e = e
  s : matrix_pair_compatibility_1 ψ e e
  c : a * e = e * a
  d : auxiliary_matrix_minor B e
  exists_alg_equiv_of_fixed_values : j * R e = R e * j
  sec_103 : j ^ 2 * R e = -R e
  twisted_power_sum_condition : Q * R e = R ψ * j * R e
theorem OrthogonalIdempotentDecomposition.sq_le_sum_norm_pow_sq (x : OrthogonalIdempotentDecomposition ψ a Q j B e) (h : BoundedMatrixComparison Q) (k : ψᵀ = -ψ) (s : matrix_pair_compatibility_1 (R ψ) j (-j)) : matrix_pair_compatibility_1 Q (R e) (R e) := by
  have := congrArg transpose x.twisted_power_sum_condition
  rw [transpose_mul, h.1, transpose_mul, transpose_mul, ← lift_transpose (A := ψ), k, realize_neg_1, mul_neg, s, mul_neg (R ψ), neg_neg, ← mul_assoc, x.s.R,
    mul_assoc, ← x.exists_alg_equiv_of_fixed_values, ← mul_assoc, ← x.twisted_power_sum_condition] at this
  exact this
theorem thi_100 (h : BoundedMatrixComparison Q) (k : ψᵀ = -ψ) (u : IsUnit ψ) (s : matrix_pair_compatibility_1 (R ψ) j (-j)) (x : OrthogonalIdempotentDecomposition ψ a Q j B e) (x' : OrthogonalIdempotentDecomposition ψ a Q j B e') (T1 : 1 ≤ T)
    (l : 4 * Fintype.card n ≤ T) (l' : B * B ≤ T) : ∃ π s, OrthogonalIdempotentDecomposition ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π ∧ e * π = π ∧ π * e = π ∧ e' * π = 0 ∧
      π * e' = 0 ∧ s * (e' * e) = e - π ∧ e * e' * s = e - π ∧ π.rank + (e' * e).rank = e.rank ∧ π.rank + (e * e').rank = e.rank := by
  obtain ⟨q, q0, augmented_variable, d⟩ := ((identity_auxiliary_minor.add x.d.exi_106).add x'.d).scalar_of_preserves_annihilator
  rw [← sub_eq_add_neg] at d
  have i : R e * R e = R e := relation_mul.symm.trans (congrArg R x.i)
  have i' : R e' * R e' = R e' := relation_mul.symm.trans (congrArg R x'.i)
  have t := x.sq_le_sum_norm_pow_sq h k s
  have t' := x'.sq_le_sum_norm_pow_sq h k s
  obtain ⟨p, p1, p2⟩ := exi_148 (T := T ^ 2) h (by simpa using ((matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis t).add t').smul (q : ℝ)) d (one_le_pow₀ T1) (by
    have a : (q : ℝ) ≤ T := by exact_mod_cast augmented_variable.trans (by rwa [one_mul])
    have b : (4 * Fintype.card n : ℝ) ≤ T * T := by exact_mod_cast l.trans (Nat.le_mul_self T)
    simp only [realize_rat_smul, lift_add_1, lift_sub, matrix_value_one, smul_mul_smul_comm, trace_smul, smul_eq_mul, Rat.cast_natCast]
    calc _ ≤ (q * q : ℝ) * (T * T) := by gcongr; exact (exists_idempotent_of_prime_components h t t' i i').2.trans b
      _ ≤ T * T * (T * T) := by gcongr
      _ = _ := by push_cast; ring)
  have H1 := ((matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis x.s).add x'.s).smul (q : ℚ)
  have H2 : Commute a ((q : ℚ) • (1 - e + e')) := (((Commute.one_right a).sub_right x.c).add_right x'.c).smul_right _
  have binary_cubic_covariant : Commute j (R ((q : ℚ) • (1 - e + e'))) := by
    simpa using (((Commute.one_right j).sub_right x.exists_alg_equiv_of_fixed_values).add_right x'.exists_alg_equiv_of_fixed_values).smul_right (q : ℝ)
  have valuation_absolute_value_bound_2 : (q : ℚ) • (1 - e + e') * e = (q : ℚ) • (e' * e) := by simp [add_mul, sub_mul, x.i]
  have polynomial_descent_property : e * (q : ℚ) • (1 - e + e') = (q : ℚ) • (e * e') := by simp [mul_add, mul_sub, x.i]
  have z : (1 - R e + R e') * R (1 - aeval ((q : ℚ) • (1 - e + e')) p * (q : ℚ) • (1 - e + e')) = 0 := by
    rw [smul_mul_assoc, smul_eq_zero_iff_right (by positivity)] at p1
    simpa only [lift_add_1, lift_sub, matrix_value_one, eq_zero_iff_of_rel, relation_mul] using congrArg R p1
  generalize (q : ℚ) • (1 - e + e') = H at *
  have c : aeval H p * H = H * aeval H p := map_aeval_eq_aeval_map_of_compatible rfl p
  have c2 : Commute a (aeval H p) := (map_aeval_eq_aeval_map_of_compatible H2.symm p).symm
  have curve_point_vanishing_of_fiber_hypotheses : Commute j (R (aeval H p)) := by rw [map_rational_polynomial_aeval]; exact (map_aeval_eq_aeval_map_of_compatible binary_cubic_covariant.symm _).symm
  have s1 := matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis ((H1.cont_diff_and_polynomial_of_linear_generators p).mul H1)
  rw [← c] at s1
  have integer_ring_criterion_of_saturation := (Commute.one_right a).sub_right (c2.mul_right H2)
  have curve_point_bound_of_auxiliary_bounds : Commute j (R (1 - aeval H p * H)) := by simpa using (Commute.one_right j).sub_right (curve_point_vanishing_of_fiber_hypotheses.mul_right binary_cubic_covariant)
  have f1 : (q : ℚ) • aeval H p * (e' * e) = e - (1 - aeval H p * H) * e := by simp [sub_mul, mul_assoc, valuation_absolute_value_bound_2]
  have f2 : e * e' * (q : ℚ) • aeval H p = e - e * (1 - aeval H p * H) := by simp [mul_sub, c, ← mul_assoc, polynomial_descent_property]
  have ii : (1 - aeval H p * H) * (1 - aeval H p * H) = 1 - aeval H p * H := by rw [sub_mul, mul_assoc, p1]; simp
  generalize 1 - aeval H p * H = π, (q : ℚ) • aeval H p = σ at *
  have i0 : (1 - R e) * (1 - R e) = 1 - R e := by simp [mul_sub, sub_mul, i]
  have e1 : e * π = π := fst_eq_of_pair_image_eq (Eq.symm (by simpa [sub_mul, sub_eq_zero] using h.exists_rescaled_parameter_bounds (matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis t) t' i0 i' z))
  have e2 : e' * π = 0 := fst_eq_of_pair_image_eq (by simpa using h.exists_rescaled_parameter_bounds t' (matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis t) i' i0 (add_comm _ (R e') ▸ z))
  have spe_100 : π * e = π := u.mul_left_cancel ((Eq.symm (x.s.mul s1)).trans (e1.symm ▸ s1))
  have finite_prime_condition_of_max_valuation_diff : π * e' = 0 := u.mul_left_cancel ((Eq.symm (x'.s.mul s1)).trans (by simp [e2]))
  have r1 : R e * R π = R π := relation_mul.symm.trans (congrArg R e1)
  rw [spe_100] at f1
  rw [e1] at f2
  have r : π.rank + (e - π).rank = e.rank := by
    have := exi_111 (π := e - π) (by simp [mul_sub, sub_mul, x.i, e1, spe_100, ii])
    rw [trace_sub, exi_111 ii, exi_111 x.i, sub_eq_iff_eq_add'] at this
    exact_mod_cast this.symm
  refine ⟨π, σ, ⟨ii, s1, integer_ring_criterion_of_saturation, p2, curve_point_bound_of_auxiliary_bounds, by rw [← r1, ← mul_assoc, x.sec_103, neg_mul], by rw [← r1, ← mul_assoc, x.twisted_power_sum_condition, mul_assoc]⟩, e1, spe_100, e2, finite_prime_condition_of_max_valuation_diff,
    f1, f2, r ▸ congrArg _ (le_antisymm ?_ (f1 ▸ rank_mul_le_right _ _)), r ▸ congrArg _ (le_antisymm ?_ (f2 ▸ rank_mul_le_left _ _))⟩
  · simpa [mul_sub, e2] using rank_mul_le_right e' (e - π)
  · simpa [sub_mul, finite_prime_condition_of_max_valuation_diff] using rank_mul_le_left (e - π) e'

structure BranchedFiberData (T : ℕ) (ψ π : Matrix n n ℚ) (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ) : Prop where
  matrix_exponent_weight : Y * K = 1
  eventually_residue_span_bound : K * Y = π
  scaled_product_le : auxiliary_matrix_minor T K
  exists_gl_of_dyadic_inverse : auxiliary_matrix_minor T Y
  g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T
  g' : ∀ i j, |(Y * ψ⁻¹ * Yᵀ) i j| ≤ T
variable {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ}
theorem BranchedFiberData.mono (x : BranchedFiberData T ψ π K Y) (l : T ≤ T') : BranchedFiberData T' ψ π K Y :=
  ⟨x.matrix_exponent_weight, x.eventually_residue_span_bound, x.scaled_product_le.mono l, x.exists_gl_of_dyadic_inverse.mono l, fun i j => (x.g i j).trans (Nat.cast_le.2 l), fun i j => (x.g' i j).trans (Nat.cast_le.2 l)⟩
theorem branched_fiber_of_entry_bounds (u : IsUnit ψ) (s : matrix_pair_compatibility_1 ψ π π) (matrix_exponent_weight : Y * K = 1) (eventually_residue_span_bound : K * Y = π) (h_loc_16586 : auxiliary_matrix_minor T ψ) (scaled_product_le : auxiliary_matrix_minor T K) (g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T)
    (f : d.factorial ≤ T) : BranchedFiberData (T ^ (6 * d + 8)) ψ π K Y := by
  have T1 : 1 ≤ T := d.factorial_pos.trans_le f
  have l : T ≤ T * T * T := (Nat.le_mul_self T).trans (Nat.le_mul_of_pos_right _ T1)
  have a : Kᵀ * ψ * K * Y = Kᵀ * ψ := by
    rw [Matrix.mul_assoc, eventually_residue_span_bound, Matrix.mul_assoc, ← s, ← Matrix.mul_assoc, ← transpose_mul, ← eventually_residue_span_bound, Matrix.mul_assoc K, matrix_exponent_weight, Matrix.mul_one]
  have b : Kᵀ * ψ * K * (Y * ψ⁻¹ * Yᵀ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det ψ).1 u), ← transpose_mul, matrix_exponent_weight, transpose_one]
  obtain ⟨c, c'⟩ := ((scaled_product_le.sum_vanishes_iff_on_uniqueness_sets.mul h_loc_16586).mul scaled_product_le).exi_104 b (fun i j => (g i j).trans (Nat.cast_le.2 l)) (by simpa using f.trans l)
  have e : (T * T * T) ^ (2 * Fintype.card (Fin d) + 2) * (T * T) = T ^ (6 * d + 8) := by rw [Fintype.card_fin]; ring
  have l' : T ≤ T ^ (6 * d + 8) := Nat.le_self_pow (by omega) T
  refine ⟨matrix_exponent_weight, eventually_residue_span_bound, scaled_product_le.mono l', ?_, fun i j => (g i j).trans (Nat.cast_le.2 l'), fun i j => (c' i j).trans (Nat.cast_le.2
    (e ▸ Nat.le_mul_of_pos_right _ (mul_pos T1 T1)))⟩
  have := c.mul (scaled_product_le.sum_vanishes_iff_on_uniqueness_sets.mul h_loc_16586)
  rwa [← a, ← Matrix.mul_assoc, mul_eq_one_comm.1 b, Matrix.one_mul, e] at this
theorem BranchedFiberData.eval_ratio_field_descent {ψ' π' : Matrix n' n' ℚ} {K' : Matrix n' (Fin d) ℚ} {Y'} (x : BranchedFiberData T ψ π K Y) (x' : BranchedFiberData T ψ' π' K' Y') :
    (ψ⁻¹ * (K' * Y)ᵀ * ψ' * (K' * Y)).trace ≤ d * (d * (T * T)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, show Y * (ψ⁻¹ * (K' * Y)ᵀ * ψ' * K') = Y * ψ⁻¹ * Yᵀ * (K'ᵀ * ψ' * K') by
    simp only [transpose_mul, Matrix.mul_assoc]]
  simp only [trace, diag_apply, mul_apply (M := Y * ψ⁻¹ * Yᵀ)]
  refine le_trans (sum_le_card_nsmul _ _ (d * (T * T) : ℚ) fun i _ => le_trans (sum_le_card_nsmul _ _ (T * T : ℚ) fun l _ =>
    (le_abs_self _).trans ?_) (by simp)) (by simp)
  rw [abs_mul]
  exact mul_le_mul (x.g' _ _) (x'.g _ _) (abs_nonneg _) T.cast_nonneg
theorem OrthogonalIdempotentDecomposition.exists_residue_specialization (x : OrthogonalIdempotentDecomposition ψ a Q j B π) {K : Matrix n n' ℚ} {Y : Matrix n' n ℚ} (matrix_exponent_weight : Y * K = 1) (eventually_residue_span_bound : K * Y = π) :
    ∃ t : Matrix n' n' ℝ, t * t = -1 ∧ (R K)ᵀ * Q * R K = R (Kᵀ * ψ * K) * t ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  obtain ⟨-, -, -, -, a, b, c⟩ := x
  replace matrix_exponent_weight := congrArg R matrix_exponent_weight
  simp only [← eventually_residue_span_bound, relation_mul, matrix_value_one, lift_transpose] at *
  generalize R K = K, R Y = Y at *
  have k : K * Y * K = K := by rw [Matrix.mul_assoc, matrix_exponent_weight, Matrix.mul_one]
  have e : j * K = K * (Y * j * K) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc j, k]
  refine ⟨Y * j * K, ?_, ?_, e, ?_⟩
  · rw [Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc j, ← _root_.sq, ← k, ← Matrix.mul_assoc (j ^ 2), b, Matrix.neg_mul, k,
      Matrix.mul_neg, matrix_exponent_weight]
  · rw [Matrix.mul_assoc _ K, ← e, Matrix.mul_assoc, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc Q, c, k, Matrix.mul_assoc, k, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_exponent_weight, Matrix.one_mul]
end finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
