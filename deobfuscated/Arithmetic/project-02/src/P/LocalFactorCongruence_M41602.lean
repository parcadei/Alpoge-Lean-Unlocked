module
public import P.ExistsBivariateRemainderOfDegreeLt_M43091
public import P.LocalFactorCongruence_M41472

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]
variable {A : Isr_100 k L} {s : Fin 3 → L} {G : k[X][Y]}

omit [IsAlgClosed k] [Mie_100 k L] in
theorem AnalyticGroupCoordinatesAtOne.local_factor_congruence (h : AnalyticGroupCoordinatesAtOne A s) : s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  have ht := h.transcendental
  refine ⟨fun e => ht ?_, fun e => ht ?_⟩ <;> simp [triple_invariant, e, isAlgebraic_zero]

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem neg_part_apply (D : Isr_100 k L) (P : PadicComplexValuation k L) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem order_eq_neg_of_regular {D : Isr_100 k L} {s₀ : L} {P : PadicComplexValuation k L} (h : derivation_regular_at D s₀ P) :
    P.valuation_pow_degree_le_of_total_degree_le s₀ = -D P := by
  rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, h, WithZero.log_exp]

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem regular_at_of_order_eq_neg {D : Isr_100 k L} {s₀ : L} {P : PadicComplexValuation k L} (hs : s₀ ≠ 0)
    (h : P.valuation_pow_degree_le_of_total_degree_le s₀ = -D P) : derivation_regular_at D s₀ P := by
  rw [derivation_regular_at, P.valuation_eq_exp_neg_valuation_exponent hs, h, neg_neg]

private theorem theta_divisor_sub_multiple {s₀ s₁ : L} (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) (m : ℕ) :
    exists_monic_division_degree_bound k (s₁ / s₀ ^ m) = exists_monic_division_degree_bound k s₁ - (m : ℤ) • exists_monic_division_degree_bound k s₀ := by
  rw [div_eq_mul_inv, deriv_mul_eventually h₁ (inv_ne_zero (pow_ne_zero _ h₀)), ← zpow_natCast, ← zpow_neg,
    divisor_pow_1, neg_smul, sub_eq_add_neg]

theorem negative_divisor_of_section_ratio {s₀ s₁ : L} (h₀ : s₀ ∈ galois_double_theta_translate A) (h₁ : s₁ ∈ galois_double_theta_translate A) (h_ne_188 : s₀ ≠ 0) (h_loc_15711 : s₁ ≠ 0)
    (hme_109 : ∀ P, derivation_regular_at A s₀ P ∨ derivation_regular_at A s₁ P) : (exists_monic_division_degree_bound k (s₁ / s₀))⁻ = exists_monic_division_degree_bound k s₀ + A := by
  ext P
  have e := theta_divisor_sub_multiple (k := k) h_ne_188 h_loc_15711 1
  rw [pow_one] at e
  have a := (mem_divisor_space_iff_2 h_ne_188).1 h₀ P
  have b := (mem_divisor_space_iff_2 h_loc_15711).1 h₁ P
  rw [neg_part_apply, e, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, local_order_eq_valuation_exponent,
    local_order_eq_valuation_exponent]
  rcases hme_109 P with c | c <;> have := order_eq_neg_of_regular c <;> simp <;> omega

theorem AnalyticGroupCoordinatesAtOne.negative_part_eq_add_four_smul (h : AnalyticGroupCoordinatesAtOne A s) : (exists_monic_division_degree_bound k (triple_invariant s))⁻ = exists_monic_division_degree_bound k (s 0) + A :=
  negative_divisor_of_section_ratio (h.mem 0) (h.mem 1) h.local_factor_congruence.1 h.local_factor_congruence.2 h.free

theorem AnalyticGroupCoordinatesAtOne.linear_independent_smul_generator (h : AnalyticGroupCoordinatesAtOne A s) : (finrank k⟮triple_invariant s⟯ L : ℤ) = A.degree := by
  rw [← degree_eq_finrank h.transcendental, h.negative_part_eq_add_four_smul, map_add, total_degree_pderiv_le_4, zero_add]

theorem AnalyticGroupCoordinatesAtOne.invariant_integral_iff_regular (h : AnalyticGroupCoordinatesAtOne A s) (P : PadicComplexValuation k L) :
    P.1 (triple_invariant s) ≤ 1 ↔ derivation_regular_at A (s 0) P := by
  have e := congrArg (· P) h.negative_part_eq_add_four_smul
  simp only [neg_part_apply, Finsupp.add_apply, local_order_eq_valuation_exponent] at e
  rw [← PadicComplexValuation.valuation_exponent_nonneg]
  constructor
  · intro hx
    exact regular_at_of_order_eq_neg h.local_factor_congruence.1 (by omega)
  · intro hx
    have := order_eq_neg_of_regular hx
    omega

theorem AnalyticGroupCoordinatesAtOne.mem_translate_iff_constant_section (h : AnalyticGroupCoordinatesAtOne A s) (m : ℕ) (w : L) :
    w ∈ galois_double_theta_translate ((m : ℤ) • A) ↔ w / s 0 ^ m ∈ galois_double_theta_translate ((m : ℤ) • (exists_monic_division_degree_bound k (triple_invariant s))⁻) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_div, Submodule.zero_mem]
  rw [mem_divisor_space_iff_1 hw, mem_divisor_space_iff_1 (div_ne_zero hw (pow_ne_zero _ h.local_factor_congruence.1)),
    theta_divisor_sub_multiple h.local_factor_congruence.1 hw, h.negative_part_eq_add_four_smul, smul_add]
  abel_nf

theorem AnalyticGroupCoordinatesAtOne.triple_invariant_theta_translate (h : AnalyticGroupCoordinatesAtOne A s) : ternary_expression s ∈ galois_double_theta_translate (exists_monic_division_degree_bound k (triple_invariant s))⁻ := by
  simpa [ternary_expression] using (h.mem_translate_iff_constant_section 1 (s 2)).1 (by simpa using h.mem 2)

theorem AnalyticGroupCoordinatesAtOne.exists_smooth_plane_presentation_1 (h : AnalyticGroupCoordinatesAtOne A s) (hn : (A.degree : k) ≠ 0) :
    ∃ G, SmoothPlanePresentation A s G := by
  have hsep : valuation_tuple_condition k (triple_invariant s) := valuation_tuple_of_transcendental_generator h.transcendental
    h.adjoin_eq_top_of_consecutive_orders (by rwa [← Int.cast_natCast, h.linear_independent_smul_generator])
  obtain ⟨G, hG, hd⟩ := exists_plane_function_field_presentation_1 hsep h.adjoin_eq_top_of_consecutive_orders h.triple_invariant_theta_translate
  exact ⟨G, h, hG, hd, hsep⟩

theorem SmoothPlanePresentation.nat_degree_eq (h : SmoothPlanePresentation A s G) : (G.natDegree : ℤ) = A.degree := by
  rw [h.energy_gap_le_perturbed_norm_sq.natDegree_eq, h.linear_independent_smul_generator]

omit [IsAlgClosed k] [Mie_100 k L] in
theorem SmoothPlanePresentation.eval_triple_ne_zero_of_smooth (h : SmoothPlanePresentation A s G) : eval_bivariate_triple s G ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.local_factor_congruence.1) (h.energy_gap_le_perturbed_norm_sq.derivative_ne_zero_iff.2 h.valuation_growth_of_transcendental)

omit [IsAlgClosed k] [Mie_100 k L] in
theorem SmoothPlanePresentation.ternary_derivative_formula (h : SmoothPlanePresentation A s G) :
    eval_bivariate_triple s G = s 0 * polynomial_map_of_coefficients (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) := by
  rw [h.degree_condition_2.derivative_coeff_bound.subset_polynomial_expansion h.local_factor_congruence.1, eval_bivariate_triple, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel h.energy_gap_le_perturbed_norm_sq.nat_degree_pos_of_irreducible_dvd_monic]
  rfl

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem pow_mem_theta_translate {u : L} (hu : u ∈ galois_double_theta_translate A) (i : ℕ) : u ^ i ∈ galois_double_theta_translate ((i : ℤ) • A) := by
  induction i with
  | zero => simpa using mem_divisor_space_iff.2 fun P => by simp
  | succ i ih => simpa [pow_succ, add_smul] using mul_mem_divisor_space_add ih hu

omit [IsAlgClosed k] [Mie_100 k L] in
theorem mem_double_theta_translate {w u v : L} (hw : w ∈ galois_double_theta_translate A) (hu : u ∈ galois_double_theta_translate A) (wed_100 : v ∈ galois_double_theta_translate A) (d : ℕ)
    (q : k[X][Y]) : polynomial_map_of_coefficients d q w u v ∈ galois_double_theta_translate ((d : ℤ) • A) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def, ← mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have e : (i : ℤ) • A + (j : ℤ) • A + ((d - i - j : ℕ) : ℤ) • A = (d : ℤ) • A := by
    rw [← add_smul, ← add_smul]
    congr 1
    omega
  exact e ▸ mul_mem_divisor_space_add (mul_mem_divisor_space_add (pow_mem_theta_translate hu i) (pow_mem_theta_translate wed_100 j)) (pow_mem_theta_translate hw _)

omit [IsAlgClosed k] [Mie_100 k L] in
theorem SmoothPlanePresentation.eval_triple_mem_associated_space (h : SmoothPlanePresentation A s G) :
    eval_bivariate_triple s G ∈ galois_double_theta_translate ((G.natDegree : ℤ) • A) := by
  have e : A + ((G.natDegree - 1 : ℕ) : ℤ) • A = (G.natDegree : ℤ) • A := by
    have := h.energy_gap_le_perturbed_norm_sq.nat_degree_pos_of_irreducible_dvd_monic
    rw [show ((G.natDegree : ℕ) : ℤ) = 1 + ((G.natDegree - 1 : ℕ) : ℤ) by omega, add_smul, one_smul]
  rw [h.ternary_derivative_formula, ← e]
  exact mul_mem_divisor_space_add (h.mem 0) (mem_double_theta_translate (h.mem 0) (h.mem 1) (h.mem 2) _ _)

theorem SmoothPlanePresentation.triple_derivative_iff (h : SmoothPlanePresentation A s G) (P : PadicComplexValuation k L) :
    derivation_regular_at ((G.natDegree : ℤ) • A) (eval_bivariate_triple s G) P ↔ iterated_derivative_bound (triple_invariant s) (ternary_expression s) G P := by
  set n := G.natDegree
  set gy := aevalAeval (triple_invariant s) (ternary_expression s) (derivative G)
  have hn := h.energy_gap_le_perturbed_norm_sq.nat_degree_pos_of_irreducible_dvd_monic
  have h0 := h.local_factor_congruence.1
  have hg : gy ≠ 0 := h.energy_gap_le_perturbed_norm_sq.derivative_ne_zero_iff.2 h.valuation_growth_of_transcendental
  have h_loc_23757 : s 0 ^ (n - 1) * gy ∈ galois_double_theta_translate (((n - 1 : ℕ) : ℤ) • A) := by
    have := mem_double_theta_translate (h.mem 0) (h.mem 1) (h.mem 2) (n - 1) (derivative G)
    rwa [h.degree_condition_2.derivative_coeff_bound.subset_polynomial_expansion h0] at this
  have b₀ := (mem_divisor_space_iff_2 h0).1 (h.mem 0) P
  have b₁ := (mem_divisor_space_iff_2 (mul_ne_zero (pow_ne_zero _ h0) hg)).1 h_loc_23757 P
  have o₁ : P.valuation_pow_degree_le_of_total_degree_le (s 0 ^ (n - 1) * gy) = ((n - 1 : ℕ) : ℤ) * P.valuation_pow_degree_le_of_total_degree_le (s 0) + P.valuation_pow_degree_le_of_total_degree_le gy := by
    rw [P.valuation_exponent_mul (pow_ne_zero _ h0) hg, ← zpow_natCast, P.valuation_exponent_zpow_1]
  have o : P.valuation_pow_degree_le_of_total_degree_le (eval_bivariate_triple s G) = (n : ℤ) * P.valuation_pow_degree_le_of_total_degree_le (s 0) + P.valuation_pow_degree_le_of_total_degree_le gy := by
    rw [eval_bivariate_triple, P.valuation_exponent_mul (pow_ne_zero _ h0) hg, ← zpow_natCast, P.valuation_exponent_zpow_1]
  have hgy : P.1 gy = 1 ↔ P.valuation_pow_degree_le_of_total_degree_le gy = 0 := by
    rw [P.valuation_eq_exp_neg_valuation_exponent hg, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]
  rw [iterated_derivative_bound, h.invariant_integral_iff_regular, hgy]
  simp only [Finsupp.smul_apply, smul_eq_mul] at b₁ ⊢
  have cn : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [cn] at o₁ b₁
  constructor
  · intro hx
    have e := order_eq_neg_of_regular hx
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have a₀ : P.valuation_pow_degree_le_of_total_degree_le (s 0) = -A P := by nlinarith
    refine ⟨regular_at_of_order_eq_neg h0 a₀, ?_⟩
    rw [a₀] at o o₁
    linarith
  · rintro ⟨hx, hy⟩
    refine regular_at_of_order_eq_neg (h.eval_triple_ne_zero_of_smooth) ?_
    rw [o, order_eq_neg_of_regular hx, hy]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

theorem SmoothPlanePresentation.derivative_coefficient_map_eq (h : SmoothPlanePresentation A s G) {m : ℕ} {w : L}
    (hw : w ∈ galois_double_theta_translate ((m : ℤ) • A)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ bivariate_total_degree_le_1 (m + G.natDegree - 1) q ∧
      w * polynomial_map_of_coefficients (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) =
        polynomial_map_of_coefficients (m + G.natDegree - 1) q (s 0) (s 1) (s 2) := by
  have h0 := h.local_factor_congruence.1
  obtain ⟨q, hq, hd, e⟩ := h.energy_gap_le_perturbed_norm_sq.exists_bivariate_remainder_of_degree_lt h.degree_condition_2 h.valuation_growth_of_transcendental
    ((h.mem_translate_iff_constant_section m w).1 hw)
  refine ⟨q, hq, hd, ?_⟩
  rw [h.degree_condition_2.derivative_coeff_bound.subset_polynomial_expansion h0, hd.subset_polynomial_expansion h0, ← triple_invariant, ← ternary_expression, ← e,
    Nat.add_sub_assoc h.energy_gap_le_perturbed_norm_sq.nat_degree_pos_of_irreducible_dvd_monic, pow_add]
  field_simp

end w_arith.scalar_extension_condition_1
