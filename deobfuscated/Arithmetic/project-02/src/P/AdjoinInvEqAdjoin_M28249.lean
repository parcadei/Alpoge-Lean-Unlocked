import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuedPolynomialExtensions_3
open has_bounded_polynomial_representation.V Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem valuation_aeval_eq_pow_nat_degree_1 (Q : PadicComplexValuation K L) {f : L} (hf : 1 < Q.1 f) {p : K[X]} (hp : p ≠ 0) :
    Q.1 (aeval f p) = Q.1 f ^ p.natDegree := by
  have hc : ∀ a : K, a ≠ 0 → Q.1 (algebraMap K L a) = 1 := fun a ha => Q.2.2 a ha
  rw [aeval_eq_sum_range, Finset.sum_range_succ]
  have hlead : Q.1 (p.coeff p.natDegree • f ^ p.natDegree) = Q.1 f ^ p.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow, hc _ (by simpa using hp), one_mul]
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hlead]
  rw [hlead]
  by_cases h0 : p.natDegree = 0
  · simp [h0]
  refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))) fun i hi => ?_
  have hi' : i < p.natDegree := Finset.mem_range.1 hi
  rw [Algebra.smul_def, map_mul, map_pow]
  by_cases hci : p.coeff i = 0
  · simp only [hci, map_zero, zero_mul]; exact pow_pos (lt_trans zero_lt_one hf) _
  · rw [hc _ hci, one_mul]; exact pow_lt_pow_right₀ hf hi'

theorem trace_congr_intermediate_field_1 {E E' : IntermediateField K L} (h : E = E') (y : L) :
    (Algebra.trace E L y : L) = (Algebra.trace E' L y : L) := by subst h; rfl

theorem adjoin_inv_eq_adjoin_1 (f : L) : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
  (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
  (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))

theorem twice_fourth_power_le_degree_bound {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) (P : X) : D P ≤ D.degree := by
  classical
  by_cases hP : P ∈ D.support
  · rw [Finsupp.degree]; exact Finset.single_le_sum (fun i _ => h i) hP
  · rw [Finsupp.notMem_support_iff.1 hP]; exact has_bounded_polynomial_representation.V.ValuationExtension_1.degree_nonneg_of_effective h

variable [IsAlgClosed K] [Mie_100 K L]

theorem exp_pole_order_eq_max {f : L} (hf : f ≠ 0) (Q : PadicComplexValuation K L) : WithZero.exp ((exists_monic_division_degree_bound K f)⁻ Q) = max 1 (Q.1 f) :=
  inverse_degree_bound_condition hf Q

theorem exists_pole_divisor_bound {f : L} (hf : f ≠ 0) {x : L} (hx : ∀ Q : PadicComplexValuation K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) :
    ∃ n : ℕ, x ∈ galois_double_theta_translate (n • (exists_monic_division_degree_bound K f)⁻) := by
  by_cases x0 : x = 0
  · exact ⟨0, x0 ▸ Submodule.zero_mem _⟩
  refine ⟨((exists_monic_division_degree_bound K x)⁻).degree.toNat, mem_divisor_space_iff.2 fun P => ?_⟩
  have form_nonneg_of_mem : 0 ≤ (exists_monic_division_degree_bound K f)⁻ := (inverse_degree_bound_condition hf).nonneg_of_invariant_approximation
  have hx0 : 0 ≤ (exists_monic_division_degree_bound K x)⁻ := (inverse_degree_bound_condition x0).nonneg_of_invariant_approximation
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hP0 : 0 ≤ (exists_monic_division_degree_bound K f)⁻ P := form_nonneg_of_mem P
  rcases hP0.lt_or_eq with hP | hP
  · calc P.1 x ≤ max 1 (P.1 x) := le_max_right _ _
      _ = WithZero.exp ((exists_monic_division_degree_bound K x)⁻ P) := (exp_pole_order_eq_max x0 P).symm
      _ ≤ WithZero.exp (((exists_monic_division_degree_bound K x)⁻).degree.toNat * (exists_monic_division_degree_bound K f)⁻ P) := by
        refine WithZero.exp_le_exp.2 ((twice_fourth_power_le_degree_bound hx0 P).trans ?_)
        have h1 := has_bounded_polynomial_representation.V.ValuationExtension_1.degree_nonneg_of_effective hx0
        have h2 : (1 : ℤ) ≤ (exists_monic_division_degree_bound K f)⁻ P := hP
        have h3 := Int.self_le_toNat ((exists_monic_division_degree_bound K x)⁻).degree
        have h4 : (((exists_monic_division_degree_bound K x)⁻).degree.toNat : ℤ) * 1 ≤ ((exists_monic_division_degree_bound K x)⁻).degree.toNat * (exists_monic_division_degree_bound K f)⁻ P :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
  · rw [← hP, mul_zero]
    refine hx P ?_
    have := exp_pole_order_eq_max hf P
    rw [← hP, WithZero.exp_zero] at this
    exact (le_max_right _ _).trans this.ge

theorem inverse_generator_polynomial_bound {f : L} (hf : Transcendental K f)
    (nonvanishing_on_closed_ball_of_frequently : ∀ x, x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f⁻¹ ↔ ∀ Q : PadicComplexValuation K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (trace_bound_of_entry_bounds : ∀ x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f⁻¹, ∃ q : K[X], polynomial_valuation_condition_at_pair f⁻¹ x q)
    {m : ℕ} {x : L} (hx : x ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound K f)⁻)) {p : K[X]} (hp : polynomial_valuation_condition_at_pair f x p) : p.natDegree ≤ m := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have p0 : p ≠ 0 := by rintro rfl; simp at hlt
  have pair_eq_code_of_equality : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨Q, hQ⟩ := (has_bounded_polynomial_representation.V.ValuationExtension_1.TranscendentalParameter.mk hf).exi_104.specialization_comparison 0
  rw [map_zero, sub_zero] at hQ
  have hQf : 1 < Q.1 f := by rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 pair_eq_code_of_equality)] at hQ
  set y := (f ^ m)⁻¹ * x with hy
  have hyc : y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f⁻¹ := by
    refine (nonvanishing_on_closed_ball_of_frequently y).2 fun Q' hQ' => ?_
    have h1 : 1 ≤ Q'.1 f := by
      rw [map_inv₀] at hQ'
      exact (inv_le_one₀ ((Valuation.pos_iff _).2 pair_eq_code_of_equality)).1 hQ'
    have h2 : Q'.1 x ≤ Q'.1 f ^ m := by
      have := (mem_divisor_space_iff.1 hx) Q'
      rwa [Finsupp.smul_apply, WithZero.exp_nsmul, exp_pole_order_eq_max pair_eq_code_of_equality, max_eq_right h1] at this
    rw [hy, map_mul, map_inv₀, map_pow]
    exact inv_mul_le_one_of_le₀ h2 zero_le'
  obtain ⟨q, hq⟩ := trace_bound_of_entry_bounds y hyc
  have e1 : (Algebra.trace K⟮f⟯ L y : L) = (f ^ m)⁻¹ * aeval f p := by
    have : y = ((AdjoinSimple.gen K f) ^ m)⁻¹ • x := by
      rw [hy, Algebra.smul_def]; simp
    rw [this, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp]
    simp
  rw [polynomial_valuation_condition_at_pair, trace_congr_intermediate_field_1 (adjoin_inv_eq_adjoin_1 f), e1] at hq
  have wed_100 := congrArg Q.1 hq
  rw [map_mul, map_inv₀, map_pow, valuation_aeval_eq_pow_nat_degree_1 Q hQf p0] at wed_100
  have hle : Q.1 (aeval f⁻¹ q) ≤ 1 := has_bounded_polynomial_representation.V.ValuationExtension_1.valuation_aeval_eq_log_weight Q hQ.le q
  rw [← wed_100] at hle
  have : Q.1 f ^ m < Q.1 f ^ p.natDegree := pow_lt_pow_right₀ hQf hlt
  rw [inv_mul_le_one₀ (pow_pos (lt_trans zero_lt_one hQf) _)] at hle
  exact absurd this (not_lt.2 hle)

end w_arith.UniformTestBounds.ValuedPolynomialExtensions_3
