import P.ExistsComplementaryRankMinor_M34914
import P.ThetaTermTranslate_M75496

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

private theorem theta_summand_uniform_bound (h : (Ω.map im).PosDef) (b : V (Fin g)) (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g → ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (exists_uniform_model_threshold b l)).prod * (ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := exists_exponential_term_bound h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := norm_theta_summand_le b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖exists_uniform_model_threshold b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i, |(l i : ℝ)|) := by
    rw [← Real.exp_add, norm_ex_2, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
    (by ring)

private theorem eval_endomorphism_mod (z : Fin g → ℂ) (b : FiniteRelationWitnesses (Fin g) M) : the_102 M Ω z b =
    complex_relation_coefficient b * ∑' l, ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ z)) * term Ω (field_range_le_of_ratios_generate b) l := by
  rw [the_102, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l := by
    funext j; simp [exists_uniform_model_threshold, field_range_le_of_ratios_generate]
  have e' : 2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) = complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2 +
      2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ z) + (fun i => 2 * (l i : ℂ) + (field_range_le_of_ratios_generate b).1 i) ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2 := by
    simp only [dotProduct, exists_uniform_model_threshold, complex_of_rooted_direction_system, field_range_le_of_ratios_generate, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [complex_relation_coefficient, term, ← ex_add, ← ex_add, ex]
  congr 1
  linear_combination Real.pi * I * e'

private theorem theta_directional_series_formula (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ)
    (b : FiniteRelationWitnesses (Fin g) M) : HasDerivAt (fun s : ℂ => the_102 M (Ω + s • D) (z + s • w) b)
      (complex_relation_coefficient b * (Real.pi * I * ∑' l, (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ D *ᵥ exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l + 2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ w)) *
        (ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ z)) * term Ω (field_range_le_of_ratios_generate b) l))) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := theta_summand_uniform_bound h (field_range_le_of_ratios_generate b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) : ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D) (field_range_le_of_ratios_generate b) l =
      ex (s * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ D *ᵥ exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l + 2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ w))) *
        (ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ z)) * term Ω (field_range_le_of_ratios_generate b) l) := by
    simp only [term, ← ex_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [eval_endomorphism_mod, e]
  refine (has_deriv_at_exponential_series (lt_min one_pos (div_pos hε h0)) (summable_lattice_exp_neg.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem theta_summand_shift (h : (Ω.map im).PosDef) (z : Fin g → ℂ) (b : FiniteRelationWitnesses (Fin g) M) (e : Bool)
    (p : upper_triangular_indices g) : deriv (fun s : ℂ => the_102 M (Ω + s • upper_triangular_basis_matrix p) z b) 0 / (2 * Real.pi * I) =
      complex_relation_coefficient b * theta_summand_1 e Ω z (field_range_le_of_ratios_generate b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ upper_triangular_basis_matrix p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [upper_triangular_basis_matrix, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (theta_directional_series_formula h (upper_triangular_basis_matrix p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, theta_summand_1, quadratic_feature_vector]
  field_simp

theorem norm_theta_term_formula (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (t : genus_indexed_polynomial_family g) :
    Summable fun l => ‖quadratic_feature_vector e (exists_uniform_model_threshold b l) t * (ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l => ‖(m.map (exists_uniform_model_threshold b l)).prod * (ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := theta_summand_uniform_bound h b m ‖z‖
    exact (summable_lattice_exp_neg.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [quadratic_feature_vector, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [quadratic_feature_vector, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [quadratic_feature_vector]
    · simpa [quadratic_feature_vector] using key [j]
  · simpa [quadratic_feature_vector] using key [p.1.1, p.1.2]

theorem theta_summand_lattice_translate (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_summand_1 e Ω z (b + exists_kernel_vector_or_bounded_multiplier l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (exists_kernel_vector_or_bounded_multiplier l)) • theta_summand_1 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, theta_summand_1, theta_summand_1, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    quadratic_feature_vector e (exists_uniform_model_threshold b n) t * (ex (2 * (exists_uniform_model_threshold b n ⬝ᵥ z)) * term Ω b n)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : exists_uniform_model_threshold (b + exists_kernel_vector_or_bounded_multiplier l) n = exists_uniform_model_threshold b (n + l.1) := by
    funext i; simp [exists_uniform_model_threshold, exists_kernel_vector_or_bounded_multiplier]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + exists_kernel_vector_or_bounded_multiplier l).1 i) ⬝ᵥ complex_of_rooted_direction_system (b + exists_kernel_vector_or_bounded_multiplier l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (exists_kernel_vector_or_bounded_multiplier l)) + (fun i => 2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ complex_of_rooted_direction_system b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, complex_of_rooted_direction_system, exists_kernel_vector_or_bounded_multiplier, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, ex_add _ (2 * _), ex_even_int, mul_one,
    add_left_comm, ex_add]
  ring

theorem theta_relation_eq_smul (h : Adj_101 P.1) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_value_derivative_vector M P (.inl b) = complex_relation_coefficient b • theta_summand_1 false P.1 0 (field_range_le_of_ratios_generate b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [theta_value_derivative_vector, matrix_polynomial_eval, theta_summand_1, quadratic_feature_vector, theta_value_at_level, eval_endomorphism_mod]
  · simp [theta_value_derivative_vector, matrix_polynomial_eval, theta_summand_1, quadratic_feature_vector]
  · exact theta_summand_shift h.2 0 b false p

theorem orbit_term_inr (h : Adj_101 P.1) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_value_derivative_vector M P (.inr b) = complex_relation_coefficient b • theta_summand_1 true P.1 P.2 (field_range_le_of_ratios_generate b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [theta_value_derivative_vector, matrix_polynomial_eval, theta_summand_1, quadratic_feature_vector, eval_endomorphism_mod]
  · have h1 := (theta_directional_series_formula h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single, mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [theta_value_derivative_vector, matrix_polynomial_eval, Sum.elim_inr, h1, theta_summand_1, quadratic_feature_vector, ite_true]
    field_simp
  · exact theta_summand_shift h.2 P.2 b true p

theorem theta_directional_derivative_1 (h : Adj_101 P.1) (b : FiniteRelationWitnesses (Fin g) M) (w : Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => the_102 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, theta_value_derivative_vector M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := theta_directional_series_formula h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (norm_theta_term_formula h.2 true P.2 (field_range_le_of_ratios_generate b) (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l, exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ w * (ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ P.2)) * term P.1 (field_range_le_of_ratios_generate b) l) =
      ∑ j, theta_summand_1 true P.1 P.2 (field_range_le_of_ratios_generate b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [quadratic_feature_vector, ite_true]; ring
  simp only [h3, orbit_term_inr h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end NumberFieldEmbeddings_1
