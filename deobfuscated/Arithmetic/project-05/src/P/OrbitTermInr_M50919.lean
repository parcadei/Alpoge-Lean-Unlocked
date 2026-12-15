import P.ExistsBoundedCounterexampleCondition_M12411
import P.Value_M51227

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

private theorem theta_summand_uniform_bound (h : (Ω.map im).PosDef) (b : period_coordinate_space (Fin g))
    (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g →
      ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (exists_uniform_model_threshold b l)).prod * (complex_phase (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp
        (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := exists_exponential_term_bound h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := norm_theta_summand_le b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖exists_uniform_model_threshold b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by
      simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖complex_phase (2 * (exists_uniform_model_threshold b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i,
        |(l i : ℝ)|) := by
    rw [← Real.exp_add, norm_complex_phase_eq_exp, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by
    positivity)).trans_eq
    (by ring)

private theorem eval_endomorphism_mod (z : Fin g → ℂ) (b : paired_residue_indices (Fin g) M) :
    the_102 M Ω z b =
    complex_relation_coefficient b * ∑' l, complex_phase (2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ z)) * term Ω
      (residue_period_coordinates b) l := by
  rw [the_102, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = exists_uniform_model_threshold (residue_period_coordinates b) l := by
    funext j; simp [exists_uniform_model_threshold, residue_period_coordinates]
  have e' : 2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ fun j =>
    z j + ((b.2 j : ℕ) : ℂ) / M) = complexify_vector_1 (residue_period_coordinates b).1 ⬝ᵥ complexify_vector_1
      (residue_period_coordinates b).2 +
      2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ z) + (fun i =>
        2 * (l i : ℂ) + (residue_period_coordinates b).1 i) ⬝ᵥ complexify_vector_1 (residue_period_coordinates b).2 := by
    simp only [dotProduct, exists_uniform_model_threshold, complexify_vector_1, residue_period_coordinates, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [complex_relation_coefficient, term, ← complex_phase_add, ← complex_phase_add, complex_phase]
  congr 1
  linear_combination Real.pi * I * e'

private theorem theta_directional_series_formula (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ)
    (z w : Fin g → ℂ)
    (b : paired_residue_indices (Fin g) M) : HasDerivAt (fun s : ℂ => the_102 M (Ω + s • D) (z + s • w) b)
      (complex_relation_coefficient b * (Real.pi * I * ∑' l,
        (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ D *ᵥ exists_uniform_model_threshold (residue_period_coordinates b) l + 2 *
        (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ w)) *
        (complex_phase (2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ z)) * term Ω (residue_period_coordinates b) l)))
          0 := by
  obtain ⟨ε, hε, K, hK⟩ := theta_summand_uniform_bound h (residue_period_coordinates b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) :
    complex_phase (2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D)
    (residue_period_coordinates b) l =
      complex_phase (s * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ D *ᵥ exists_uniform_model_threshold (residue_period_coordinates b) l + 2 *
        (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ w))) *
        (complex_phase (2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ z)) * term Ω
          (residue_period_coordinates b) l) := by
    simp only [term, ← complex_phase_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [eval_endomorphism_mod, e]
  refine (has_deriv_at_phase_sum (lt_min one_pos (div_pos hε h0))
    (summable_exp_neg_sum_abs_1.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem theta_summand_shift (h : (Ω.map im).PosDef) (z : Fin g →
    ℂ) (b : paired_residue_indices (Fin g) M) (e : Bool)
    (p : upper_triangular_indices g) :
      deriv (fun s : ℂ => the_102 M (Ω + s • upper_triangular_basis_matrix p) z b) 0 / (2 * Real.pi * I) =
      complex_relation_coefficient b * theta_summand_1 e Ω z (residue_period_coordinates b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ upper_triangular_basis_matrix p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [upper_triangular_basis_matrix, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (theta_directional_series_formula h (upper_triangular_basis_matrix p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, theta_summand_1, quadratic_feature_vector]
  field_simp

theorem norm_theta_term_formula (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g →
    ℂ) (b : period_coordinate_space (Fin g)) (t : genus_indexed_polynomial_family g) :
    Summable fun l =>
      ‖quadratic_feature_vector e (exists_uniform_model_threshold b l) t * (complex_phase (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l =>
        ‖(m.map (exists_uniform_model_threshold b l)).prod * (complex_phase (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := theta_summand_uniform_bound h b m ‖z‖
    exact (summable_exp_neg_sum_abs_1.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [quadratic_feature_vector, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [quadratic_feature_vector, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [quadratic_feature_vector]
    · simpa [quadratic_feature_vector] using key [j]
  · simpa [quadratic_feature_vector] using key [p.1.1, p.1.2]

theorem theta_summand_period_shift (e : Bool) (z : Fin g → ℂ) (b : period_coordinate_space (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_summand_1 e Ω z (b + period_lattice_vector l) = complex_phase ((l.1 ⬝ᵥ l.2 : ℤ) + real_pairing b
      (period_lattice_vector l)) • theta_summand_1 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, theta_summand_1, theta_summand_1, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    quadratic_feature_vector e (exists_uniform_model_threshold b n) t * (complex_phase (2 * (exists_uniform_model_threshold b n ⬝ᵥ z)) * term Ω b n)),
      ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : exists_uniform_model_threshold (b + period_lattice_vector l) n = exists_uniform_model_threshold b (n + l.1) := by
    funext i; simp [exists_uniform_model_threshold, period_lattice_vector]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + period_lattice_vector l).1 i) ⬝ᵥ complexify_vector_1
    (b + period_lattice_vector l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + real_pairing b (period_lattice_vector l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ complexify_vector_1 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, real_pairing, complexify_vector_1, period_lattice_vector, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, complex_phase_add _ (2 * _),
    complex_phase_even, mul_one,
    add_left_comm, complex_phase_add]
  ring

theorem theta_relation_eq_smul (h : is_period_matrix P.1) (b : paired_residue_indices (Fin g) M) :
    theta_value_derivative_vector M P (.inl b) = complex_relation_coefficient b • theta_summand_1 false P.1 0 (residue_period_coordinates b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [theta_value_derivative_vector, matrix_polynomial_eval, theta_summand_1, quadratic_feature_vector, theta_value_at_level, eval_endomorphism_mod]
  · simp [theta_value_derivative_vector, matrix_polynomial_eval, theta_summand_1, quadratic_feature_vector]
  · exact theta_summand_shift h.2 0 b false p

theorem orbit_term_inr (h : is_period_matrix P.1) (b : paired_residue_indices (Fin g) M) :
    theta_value_derivative_vector M P (.inr b) = complex_relation_coefficient b • theta_summand_1 true P.1 P.2 (residue_period_coordinates b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [theta_value_derivative_vector, matrix_polynomial_eval, theta_summand_1, quadratic_feature_vector, eval_endomorphism_mod]
  · have h1 := (theta_directional_series_formula h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single,
      mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [theta_value_derivative_vector, matrix_polynomial_eval, Sum.elim_inr, h1, theta_summand_1, quadratic_feature_vector, ite_true]
    field_simp
  · exact theta_summand_shift h.2 P.2 b true p

theorem theta_directional_derivative_1 (h : is_period_matrix P.1) (b : paired_residue_indices (Fin g) M) (w : Fin g →
    ℂ) :
    HasDerivAt (fun t : ℂ => the_102 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, theta_value_derivative_vector M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := theta_directional_series_formula h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (norm_theta_term_formula h.2 true P.2 (residue_period_coordinates b)
      (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l,
    exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ w *
    (complex_phase (2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ P.2)) * term P.1 (residue_period_coordinates b) l) =
      ∑ j, theta_summand_1 true P.1 P.2 (residue_period_coordinates b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [quadratic_feature_vector, ite_true]; ring
  simp only [h3, orbit_term_inr h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

variable {g M : ℕ}

private noncomputable def quadratic_exponent (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (place_degree_bound v) fun i => (v i + k).natAbs ^ 2)

private theorem nat_abs_le_monomial_degree (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (quadratic_exponent k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem theta_phase_factorization (e : Bool) (b : paired_residue_indices (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * exists_uniform_model_threshold (residue_period_coordinates b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
      (complex_phase (2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ if e then (symmetric_coordinate_matrix M ξ).2 else 0)) *
        term (symmetric_coordinate_matrix M ξ).1 (residue_period_coordinates b) l) =
      complex_phase ((fun i => 2 * (l i : ℂ) + (residue_period_coordinates b).1 i) ⬝ᵥ complexify_vector_1
        (residue_period_coordinates b).2) *
        prod_units_zpow (quadratic_exponent (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, quadratic_exponent k v s * ξ s =
      exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ exists_pos_period_on M (ξ ∘ .inl) *ᵥ exists_uniform_model_threshold
        (residue_period_coordinates b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, quadratic_form_eq_weighted_sum h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ (symmetric_coordinate_matrix M ξ).1 *ᵥ exists_uniform_model_threshold
    (residue_period_coordinates b) l =
      exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ exists_pos_period_on M (ξ ∘ .inl) *ᵥ exists_uniform_model_threshold
        (residue_period_coordinates b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [symmetric_coordinate_matrix, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, prod_units_zpow, prod_units_zpow, h1]
  cases e with
  | false =>
    simp only [complex_phase, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero,
      one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ (symmetric_coordinate_matrix M ξ).2) + ∑ s,
          symmetric_exponent_vector g M s * ξ s := by
      simp only [Fintype.sum_sum_type, symmetric_exponent_vector, symmetric_coordinate_matrix, dotProduct, ← h,
        Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero,
          zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [complex_phase, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem polynomial_growth_lattice_bound (e : Bool) (b : paired_residue_indices (Fin g) M) (t : genus_indexed_polynomial_family g)
    {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * quadratic_feature_vector e x t = p v) :
    has_bounded_polynomial_representation_1 {ξ | is_period_matrix (symmetric_coordinate_matrix M ξ).1} (A + 2 * g) fun ξ =>
      (if e then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
        (c * theta_summand_1 e (symmetric_coordinate_matrix M ξ).1 (if e then (symmetric_coordinate_matrix M ξ).2 else 0)
          (residue_period_coordinates b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have wed_100 : ∀ l i, (M : ℂ) * exists_uniform_model_threshold (residue_period_coordinates b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [exists_uniform_model_threshold, residue_period_coordinates, v]
    push_cast
    field_simp
  have h_loc_5629 : ∀ ξ l,
    p (v l) * complex_phase ((fun i => 2 * (l i : ℂ) + (residue_period_coordinates b).1 i) ⬝ᵥ complexify_vector_1
    (residue_period_coordinates b).2) *
      prod_units_zpow (quadratic_exponent (if e then M else 0) (v l)) ξ =
      (if e then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
        (c * (quadratic_feature_vector e (exists_uniform_model_threshold (residue_period_coordinates b) l) t *
        (complex_phase (2 * (exists_uniform_model_threshold (residue_period_coordinates b) l ⬝ᵥ if e then (symmetric_coordinate_matrix M ξ).2 else 0)) *
          term (symmetric_coordinate_matrix M ξ).1 (residue_period_coordinates b) l))) := fun ξ l => by
    rw [mul_assoc, ← theta_phase_factorization e b (wed_100 l), ← hw _ _ (wed_100 l)]
    ring
  simp only [theta_summand_1, ← tsum_mul_left, ← h_loc_5629]
  refine bounded_degree_series_estimate (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((ele_100.power_series_condition_map (p (v l))).mul (.degree_one_of_finite_order (period_coordinate_pairing_formula b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (nat_abs_le_monomial_degree _ (v l)))
  · obtain ⟨s, hs, hl⟩ := exists_finset_lattice_box b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ nat_abs_le_monomial_degree _ (v l) i⟩
  · simp only [h_loc_5629]
    exact ((norm_theta_term_formula hξ.2 e _ (residue_period_coordinates b) t).of_norm.mul_left _).mul_left
      _

private theorem TwoSidedPhaseData.bounded_polynomial_repr_of_growth (hM : M ≠ 0) (s : TwoSidedPhaseData g M)
    (r : theta_coordinate_index g M)
    (t : genus_indexed_polynomial_family g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) →
      c * quadratic_feature_vector r.isRight x t = p v) :
    has_bounded_polynomial_representation_1 {ξ | is_period_matrix (symmetric_coordinate_matrix M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
        (c * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.phase_pow_eq_one r⟩
  have h2 (b : paired_residue_indices (Fin g) M) : IsOfFinOrder (complex_relation_coefficient b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, relation_factor_pow_eq_one b⟩
  cases r with
  | inl b =>
    refine (((polynomial_growth_lattice_bound false (s.left b) t hp hw).mul_mem_add_filtration (h2 (s.left b))).mul_mem_add_filtration
      h1).congr
      fun ξ hξ => ?_
    simp only [exists_complementary_rank_minor, Sum.map_inl, theta_relation_eq_smul hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl,
      Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((polynomial_growth_lattice_bound true (s.right b) t hp hw).mul_mem_add_filtration (h2 (s.right b))).mul_mem_add_filtration
      h1).congr
      fun ξ hξ => ?_
    simp only [exists_complementary_rank_minor, Sum.map_inr, orbit_term_inr hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr,
      ite_true]
    ring

theorem TwoSidedPhaseData.symmetric_minor_inl (hM : M ≠ 0) (s : TwoSidedPhaseData g M)
    (r : theta_coordinate_index g M) (e : Bool) :
    has_bounded_polynomial_representation_1 {ξ | is_period_matrix (symmetric_coordinate_matrix M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r
        (.inl (.inl e)) := by
  have key := s.bounded_polynomial_repr_of_growth hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ =>
    if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [quadratic_feature_vector]
  simpa only [one_mul, zero_add] using key

private theorem TwoSidedPhaseData.theta_phase_coordinate_identity (hM : M ≠ 0) (s : TwoSidedPhaseData g M)
    (r : theta_coordinate_index g M)
    (t : genus_indexed_polynomial_family g) :
      has_bounded_polynomial_representation_1 {ξ | is_period_matrix (symmetric_coordinate_matrix M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
        (M ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.bounded_polynomial_repr_of_growth hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [quadratic_feature_vector]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.bounded_polynomial_repr_of_growth hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [quadratic_feature_vector]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.bounded_polynomial_repr_of_growth hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [quadratic_feature_vector, Int.cast_mul, ← h]
      ring

theorem TwoSidedPhaseData.symmetric_coordinate_card_bound (hM : M ≠ 0) (s : TwoSidedPhaseData g M) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] (f : ι → theta_coordinate_index g M) (u : ι → genus_indexed_polynomial_family g) :
    has_bounded_polynomial_representation_1 {ξ | is_period_matrix (symmetric_coordinate_matrix M ξ).1}
      (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card
        (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      prod_units_zpow (symmetric_exponent_vector g M) ξ ^ (4 * (Finset.univ.filter fun i =>
        (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j =>
          s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)).det ^ 4) := by
  have dif_105 := has_bounded_polynomial_representation_1.det (F := fun ξ => of fun i j =>
    (if (f i).isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ
    else 1) * (M ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j))) fun i j =>
      s.theta_phase_coordinate_identity hM (f i) (u j)
  refine (dif_105.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j =>
    (M : ℂ) ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end NumberFieldEmbeddings_1

end
