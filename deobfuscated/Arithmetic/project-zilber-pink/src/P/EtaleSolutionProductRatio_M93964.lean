import P.NumberFieldAbsoluteValueBound_M81817

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.Y
open MvPolynomial W K Filter
open PolynomialDifferentials_4 (AnalyticActionHypotheses)

theorem exists_homogenization_prod_le_sum {ι : Type} (s : Finset ι) {d : ι → ℂ} {X : ℝ} (h : ∀ i ∈ s, BoundedAlgebraicInteger X (d i)) : BoundedAlgebraicInteger (s.card * X) (∏ i ∈ s, d i) :=
  ⟨IsIntegral.prod _ fun i m => (h i m).1, fun σ => by
    rw [map_prod, norm_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => (h i m).2 σ⟩
theorem bounded_algebraic_integer_mem_valuation_subring {d : ℂ} {X : ℝ} (h : BoundedAlgebraicInteger X d) (O : ValuationSubring ℂ) : d ∈ O :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.1.tower_top (A := O)); e ▸ w.2
variable {e : ℕ} {q : Fin e → MvPolynomial (Fin e) AnalyticActionHypotheses} {x : Fin e → ℂ}
abbrev sum_vanishes_iff_on_uniqueness_sets (q : Fin e → MvPolynomial (Fin e) AnalyticActionHypotheses) (x : Fin e → ℂ) (i : Fin e) : Polynomial ℂ := (valuation_of_directional_difference i (q i)).map (specialize_integer_variables x)
theorem valuation_bound_of_dehomogenization {i} (h : specialize_integer_variables x (q i) ≠ 0) : (sum_vanishes_iff_on_uniqueness_sets q x i).coeff 0 ≠ 0 := (directional_coeff_zero _ x).trans_ne h
theorem coordinate_product_ne_zero {i} (h : specialize_integer_variables x (q i) ≠ 0) : sum_vanishes_iff_on_uniqueness_sets q x i ≠ 0 := fun z => valuation_bound_of_dehomogenization h (by rw [z, Polynomial.coeff_zero])
theorem pair_mem_span_image {i} (h : specialize_integer_variables x (q i) ≠ 0) {r : ℂ} : r ∈ (sum_vanishes_iff_on_uniqueness_sets q x i).roots ↔ specialize_integer_variables (x + Pi.single i r) (q i) = 0 := by
  rw [Polynomial.mem_roots (coordinate_product_ne_zero h), Polynomial.IsRoot, eval_directional_shift]
theorem nat_degree_substitution_le_total_degree (i : Fin e) : (sum_vanishes_iff_on_uniqueness_sets q x i).natDegree ≤ (q i).totalDegree := Polynomial.natDegree_map_le.trans vector_covector_operator_mem.1
theorem card_roots_le_total_degree (i : Fin e) : (sum_vanishes_iff_on_uniqueness_sets q x i).roots.toFinset.card ≤ (q i).totalDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nat_degree_substitution_le_total_degree i))
theorem eta_100 (fr : valuation_extension_neighborhood_hypothesis) : number_field_absolute_value_bound_1 := fun e n => by
  obtain ⟨c, h1⟩ := weighted_unitary_estimate fr e n
  have p := (((PadicComplexValuation.const (e + 1)).mul (PadicComplexValuation.analytic_at_matrix_of.add (PadicComplexValuation.const 2))).mul PadicComplexValuation.analytic_at_matrix_of)
  replace p := ((p.add p).add (PadicComplexValuation.const 2)).pow c
  obtain ⟨c', h2⟩ := ((((PadicComplexValuation.analytic_at_matrix_of.pow e).mul p).add p).add ((((PadicComplexValuation.const e).mul PadicComplexValuation.analytic_at_matrix_of).add (PadicComplexValuation.const 1)).mul PadicComplexValuation.analytic_at_matrix_of)).exists
  refine ⟨c', fun κ _ ω j o o' q Q w B hn h => ?_⟩
  obtain ⟨entry_condition, h_loc_11832, constantZero_1⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have first_variable_not_mem_ideal : 0 ≤ X := hX ▸ by positivity
  have norm_sq_mul_pow_le_sum_of_squares : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right constantZero_1
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 h_loc_11832).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.cont_diff_and_polynomial_of_linear_generators i).2.1
  have n1 := fun i => (h.cont_diff_and_polynomial_of_linear_generators i).1.1
  have power_growth_estimate_of_le_pow := fun i => (h.cont_diff_and_polynomial_of_linear_generators i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have polynomial_bound_by_sixth_power : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (sum_vanishes_iff_on_uniqueness_sets q x i).roots := fun i c => (pair_mem_span_image (n0 i)).2 (power_growth_estimate_of_le_pow i _ c (by simp))
  let F := Fintype.piFinset fun i => (sum_vanishes_iff_on_uniqueness_sets q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ WeightedUnitaryPair q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (pair_mem_span_image (n0 i)))
  have hz : ∀ s ⊆ F, BoundedAlgebraicInteger ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (exists_homogenization_prod_le_sum s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (card_roots_le_total_degree i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have polynomial_family_relation_of_det_bound : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) norm_sq_mul_pow_le_sum_of_squares)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (sum_vanishes_iff_on_uniqueness_sets q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (polynomial_bound_by_sixth_power i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (sum_vanishes_iff_on_uniqueness_sets q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (bounded_algebraic_integer_mem_valuation_subring (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, normalized_coeff_mem_of_roots (O := O.toSubring) (valuation_bound_of_dehomogenization (n0 i)) (k i) _, (congrArg (· ∈ O) (polynomial_family_relation_of_det_bound _ i l)).mpr (neg_mem (k i _ (polynomial_bound_by_sixth_power i l)))]
  · choose f m k using fun i => (sum_vanishes_iff_on_uniqueness_sets q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (polynomial_bound_by_sixth_power i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (sum_vanishes_iff_on_uniqueness_sets q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 norm_sq_mul_pow_le_sum_of_squares)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (logarithmic_parameter_estimate_2 (valuation_bound_of_dehomogenization (n0 i)) ((nat_degree_substitution_le_total_degree i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (polynomial_family_relation_of_det_bound _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (polynomial_bound_by_sixth_power i l)).trans t')]

end finite_scale_index.polynomial_differential_condition_15.H.Y
