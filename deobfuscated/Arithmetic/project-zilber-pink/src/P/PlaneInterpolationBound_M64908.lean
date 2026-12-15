import P.TrdegOfIndependentCoordinatePolynomial_M73764
import P.MemOfCoordinateExtension_M12673

namespace ComplexArithmetic.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

namespace AnalyticDifferentials

open MeasureTheory Filter Topology

variable {k : ℝ} {F : V n → ℂ}

noncomputable def co (k : ℝ) (F : V n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in mem_of_coordinate_extension 0, ex (-(k * (complex_of_rooted_direction_system a ⬝ᵥ complex_of_rooted_direction_system x) + 2 * (exists_bounded_integer_scaling l ⬝ᵥ complex_of_rooted_direction_system x))) * F (a, x)

structure PositiveTraceInvolution (k : ℝ) (F : V n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + partial_derivative_relations m) = ex (k * (complex_of_rooted_direction_system a ⬝ᵥ exists_bounded_integer_scaling m)) * F (a, x)
  p₂ : ∀ x m, F (partial_derivative_relations m, x) = ex (-(k * (exists_bounded_integer_scaling m ⬝ᵥ complex_of_rooted_direction_system x))) * F (0, x)

omit [DecidableEq n] in
theorem dot_singleton_coordinate (a b : n → ℝ) : ((a ⬝ᵥ b : ℝ) : ℂ) = complex_of_rooted_direction_system a ⬝ᵥ complex_of_rooted_direction_system b := by simp [dotProduct, complex_of_rooted_direction_system]

omit [DecidableEq n] in
theorem exists_inverse_with_denominator_1 {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 → e l = 0)
    (h : ∀ l, trdeg_of_independent_coordinate_polynomials k (exists_kernel_vector_or_bounded_multiplier l) F = (-1 : ℂ) ^ e l • F) : PositiveTraceInvolution k F := by
  have l1 (m : n → ℤ) : exists_kernel_vector_or_bounded_multiplier (0, m) = (0, partial_derivative_relations m) := by ext i <;> simp [exists_kernel_vector_or_bounded_multiplier, partial_derivative_relations]
  have exists_square_decomposition_of_quartic (m : n → ℤ) : exists_kernel_vector_or_bounded_multiplier (m, 0) = (partial_derivative_relations m, 0) := by ext i <;> simp [exists_kernel_vector_or_bounded_multiplier, partial_derivative_relations]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, trdeg_of_independent_coordinate_polynomials, l1, sym] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, dot_singleton_coordinate, derivative_relations_eq_scaling, Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← determinant_product_equations_add, dotProduct_comm]
    simp [ex_zero_2]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, trdeg_of_independent_coordinate_polynomials, exists_square_decomposition_of_quartic, sym] at this
    simp only [zero_dotProduct, sub_zero, dot_singleton_coordinate, derivative_relations_eq_scaling, Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← determinant_product_equations_add]
    simp [ex_zero_2]

theorem coefficient_eq_mul_exp (h : Adj_101 Ω) (hF : DifferentiablePointGerm Ω k F) (hi : PositiveTraceInvolution k F) (a : n → ℝ) (l : n → ℤ) :
    co k F a l = ex (k * (complex_of_rooted_direction_system a ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system a) + 2 * (exists_bounded_integer_scaling l ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system a)) * co k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have p (z : n → ℂ) (m : n → ℤ) : f (z + exists_bounded_integer_scaling m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, eve_101, valuation_estimate_add_1, derivative_relations_eq_scaling, ← add_assoc] at this
    rw [dotProduct_add _ _ (exists_bounded_integer_scaling m), mul_add, determinant_product_equations_add, mul_comm (ex _), mul_assoc] at this
    simpa only [hP, eve_101] using mul_left_cancel₀ (ex_pow_succ_ne_zero _) (mul_left_cancel₀ (ex_pow_succ_ne_zero _) this)
  have c := const (h := fun z => ex (-(2 * (exists_bounded_integer_scaling l ⬝ᵥ z))) * f z)
    (analytic_on_nhd_of_differentiable_on_1 isOpen_univ (Differentiable.differentiableOn (by
      refine (differentiable_ex_1.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, determinant_product_equations_add, ← mul_neg _ (_ ⬝ᵥ exists_bounded_integer_scaling m),
        ← dotProduct_neg, show -exists_bounded_integer_scaling m = exists_bounded_integer_scaling (-m) from funext fun i => by simp [exists_bounded_integer_scaling], ex_double_scaled_dot_eq_one, mul_one])
    (Ω *ᵥ complex_of_rooted_direction_system a)
  simp only [co, e, eve_101, valuation_estimate_zero, mulVec_zero, zero_dotProduct, mul_zero, zero_add, ex_zero_2, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add]
  simp only [dotProduct_add]
  ring_nf

theorem jacobian_power_relation_specialization {k : ℕ} (hk : k ≠ 0) (h : Adj_101 Ω) (hF : DifferentiablePointGerm Ω k F) (hi : PositiveTraceInvolution k F)
    (h0 : ∀ r : n → Fin k, co k F 0 (fun i => r i) = 0) : F = 0 := by
  have com_109 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : co k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) com_109
      have := Int.emod_nonneg (l i) com_109.ne'
      omega⟩
    have e : exists_bounded_integer_scaling l = exists_bounded_integer_scaling (fun i => r i) + (k : ℂ) • exists_bounded_integer_scaling fun i => l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) com_109.ne'), Int.emod_add_mul_ediv]
      simp only [exists_bounded_integer_scaling, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := coefficient_eq_mul_exp h hF hi (partial_derivative_relations fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, co, co]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← determinant_product_equations_add, e, derivative_relations_eq_scaling, valuation_estimate_zero]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous_of_power_perturbation_bound
  have := integral_frame_root_estimate (g := fun x => ex (-(k * (complex_of_rooted_direction_system a ⬝ᵥ complex_of_rooted_direction_system x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, valuation_estimate_add_1, derivative_relations_eq_scaling, dotProduct_add, ← mul_assoc, ← determinant_product_equations_add, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := coefficient_eq_mul_exp h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [co, ← mul_assoc, ← determinant_product_equations_add, neg_add, add_comm, ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (ex_pow_succ_ne_zero _)

omit [DecidableEq n] in
theorem fourier_coeff_sum_smul {α : Type} [Fintype α] {F : α → V n → ℂ} (c : ∀ i, Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) : co k (∑ i, g i • F i) a l = ∑ i, g i * co k (F i) a l := by
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => int (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem PositiveTraceInvolution.pol_100 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, PositiveTraceInvolution k (F i)) (g : α → ℂ) :
    PositiveTraceInvolution k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem differentiable_germ_linear_combination_3 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, DifferentiablePointGerm Ω k (F i)) (g : α → ℂ) :
    DifferentiablePointGerm Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (DifferentiablePointGerm Ω k) (fun _ _ => DifferentiablePointGerm.add) ⟨0, differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem positive_trace_of_orbit_approximation (h : Adj_101 Ω) : PositiveTraceInvolution 1 (EvenAutomorphicFunctionConditions Ω) := exists_inverse_with_denominator_1 (fun _ => id) h.lattice_action_eq_sign_smul

theorem period_quadratic_form_identity (h : Adj_101 Ω) (a : n → ℝ) : co 1 (EvenAutomorphicFunctionConditions Ω) a 0 = ex (complex_of_rooted_direction_system a ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system a) := by
  have z : exists_bounded_integer_scaling (0 : n → ℤ) = 0 := funext fun i => by simp [exists_bounded_integer_scaling]
  have e (l : n → ℤ) (x : n → ℝ) : ex (exists_bounded_integer_scaling l ⬝ᵥ (Ω *ᵥ exists_bounded_integer_scaling l + 2 • complex_of_rooted_direction_system x)) =
      ex (exists_bounded_integer_scaling l ⬝ᵥ Ω *ᵥ exists_bounded_integer_scaling l) * ex (2 * (exists_bounded_integer_scaling l ⬝ᵥ complex_of_rooted_direction_system x)) := by
    rw [dotProduct_add, determinant_product_equations_add, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖ex (2 * (exists_bounded_integer_scaling l ⬝ᵥ complex_of_rooted_direction_system x))‖ = 1 := by
    rw [← derivative_relations_eq_scaling, ← dot_singleton_coordinate, ex, norm_exp]
    simp
  have power_growth_estimate_of_le_pow (l : n → ℤ) : ‖ex (exists_bounded_integer_scaling l ⬝ᵥ Ω *ᵥ exists_bounded_integer_scaling l)‖ =
      Real.exp (-(Real.pi * (partial_derivative_relations l ⬝ᵥ Ω.map im *ᵥ partial_derivative_relations l))) := by
    rw [ex, norm_exp]
    simp [exists_bounded_integer_scaling, partial_derivative_relations, dotProduct, mulVec]
  have h1 : co 1 (EvenAutomorphicFunctionConditions Ω) 0 0 = 1 := by
    simp only [co, EvenAutomorphicFunctionConditions, exists_aeval_compatible_specialization, eve_101, valuation_estimate_zero, z, zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, ex_zero_2, one_mul]
    change ∫ x in mem_of_coordinate_extension 0, ∑' l : n → ℤ, ex (exists_bounded_integer_scaling l ⬝ᵥ (Ω *ᵥ exists_bounded_integer_scaling l + 2 • complex_of_rooted_direction_system x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => int (by fun_prop)) (by
      simpa [n1, power_growth_estimate_of_le_pow, measureReal_def, compact_chart_density_gluing] using norm_complex_linear_map_bound h.2)]
    simp only [integral_const_mul, ske_100]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, ex_zero_2]
  rw [coefficient_eq_mul_exp h h.integral_of_derivation_valuation_bounds (positive_trace_of_orbit_approximation h), h1]
  simp [z]

theorem has_deriv_at_phase_comp {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => ex (q u)) (Real.pi * I * q' * ex (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end AnalyticDifferentials

open AnalyticDifferentials

theorem Adj_101.automorphic_norm_ne_zero (h : Adj_101 Ω) : EvenAutomorphicFunctionConditions Ω ≠ 0 := by
  intro e
  have := period_quadratic_form_identity h 0
  rw [e] at this
  exact ex_pow_succ_ne_zero _ (this.symm.trans (by simp [co]))

theorem Adj_101.independent_germ_family_bound (h : Adj_101 Ω) {k : ℕ} (hk : k ≠ 0) {α : Type} [Fintype α] {F : α → V n → ℂ}
    (hF : ∀ i, DifferentiablePointGerm Ω k (F i))
    (hl : ∀ i l, trdeg_of_independent_coordinate_polynomials k (exists_kernel_vector_or_bounded_multiplier l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have ist_101 := fun i => exists_inverse_with_denominator_1 (k := k) (e := fun l => k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => co k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (jacobian_power_relation_specialization hk h (differentiable_germ_linear_combination_3 hF g) (PositiveTraceInvolution.pol_100 ist_101 g) fun r => by
        rw [fourier_coeff_sum_smul fun i => (hF i).continuous_of_power_perturbation_bound]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem Adj_101.plane_interpolation_bound (h : Adj_101 Ω) {F : V n → ℂ} (hF : DifferentiablePointGerm Ω 1 F)
    (hl : ∀ l, trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) : ∃ c : ℂ, F = c • EvenAutomorphicFunctionConditions Ω := by
  have h1 : ∀ i : Fin 2, DifferentiablePointGerm Ω 1 (![F, EvenAutomorphicFunctionConditions Ω] i) := Fin.forall_fin_two.2 ⟨hF, h.integral_of_derivation_valuation_bounds⟩
  have h2 : ∀ i : Fin 2, PositiveTraceInvolution 1 (![F, EvenAutomorphicFunctionConditions Ω] i) :=
    Fin.forall_fin_two.2 ⟨exists_inverse_with_denominator_1 (fun _ => id) hl, positive_trace_of_orbit_approximation h⟩
  have := jacobian_power_relation_specialization (k := 1) one_ne_zero h (F := ∑ i, ![1, -co 1 F 0 0] i • ![F, EvenAutomorphicFunctionConditions Ω] i)
    (by rw [Nat.cast_one]; exact differentiable_germ_linear_combination_3 h1 _) (by rw [Nat.cast_one]; exact PositiveTraceInvolution.pol_100 h2 _) fun r => by
      rw [Nat.cast_one, fourier_coeff_sum_smul fun i => (h1 i).continuous_of_power_perturbation_bound,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [period_quadratic_form_identity h, valuation_estimate_zero, ex_zero_2]
  exact ⟨co 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem Adj_101.eq_of_automorphic_norm_proportional (h : Adj_101 Ω) (h' : Adj_101 Ω') {c : ℂ} (k : EvenAutomorphicFunctionConditions Ω = c • EvenAutomorphicFunctionConditions Ω') : Ω = Ω' := by
  have e (a : n → ℝ) : ex (complex_of_rooted_direction_system a ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system a) = c * ex (complex_of_rooted_direction_system a ⬝ᵥ Ω' *ᵥ complex_of_rooted_direction_system a) := by
    rw [← period_quadratic_form_identity h, ← period_quadratic_form_identity h', k, co, co, ← MeasureTheory.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have c1 : c = 1 := by simpa [valuation_estimate_zero, ex_zero_2] using (e 0).symm
  refine sub_eq_zero.1 (exists_hermitian_quadratic_potential (h.1.sub h'.1) fun a => ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = complex_of_rooted_direction_system a ⬝ᵥ (Ω - Ω') *ᵥ complex_of_rooted_direction_system a := ⟨_, rfl⟩
  have e1 (t : ℝ) : ex (t ^ 2 * q) = 1 := by
    have := e (t • a)
    rw [c1, one_mul, show complex_of_rooted_direction_system (t • a) = (t : ℂ) • complex_of_rooted_direction_system a from funext fun i => by simp [complex_of_rooted_direction_system]] at this
    refine mul_right_cancel₀ (ex_pow_succ_ne_zero (((t : ℂ) • complex_of_rooted_direction_system a) ⬝ᵥ Ω' *ᵥ ((t : ℂ) • complex_of_rooted_direction_system a))) ?_
    rw [one_mul, ← determinant_product_equations_add, ← this, hq]
    simp only [sub_mulVec, dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  have d := (has_deriv_at_phase_comp (((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow 2).mul_const q)).comp_ofReal
  simp only [id, e1] at d
  rw [← hq]
  simpa using d.unique (hasDerivAt_const _ _)

theorem automorphic_derivative_of_rational_data {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U, Adj_101 (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRat a → deriv (fun u => EvenAutomorphicFunctionConditions (W u) a) τ = c * EvenAutomorphicFunctionConditions (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * exists_aeval_compatible_specialization (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have map_zeta_ratio_inv_action : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have ana_103 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_on_nhd_of_differentiable_on_1 o (differentiable_ex_1.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 map_zeta_ratio_inv_action j)))).mul (differentiable_matrix_family o w map_zeta_ratio_inv_action fun z hz => h _ hz.1)
  have e1 : (fun a : V n => fderiv ℂ Φ (τ, complex_of_rooted_direction_system a.1, complex_of_rooted_direction_system a.2) (1, 0)) = fun a => c * EvenAutomorphicFunctionConditions (W τ) a :=
    Continuous.ext_on dense_rat ((continuous_on_first_partial ana_103).comp_continuous
      (f := fun a : V n => (τ, complex_of_rooted_direction_system a.1, complex_of_rooted_direction_system a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound)
      fun a ha => (has_deriv_at_first_coordinate ana_103 hτ (complex_of_rooted_direction_system a.1, complex_of_rooted_direction_system a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (complex_of_rooted_direction_system a ⬝ᵥ D *ᵥ complex_of_rooted_direction_system a) = c := by
    have d1 := has_deriv_at_weighted_integral hU ana_103 (p := fun x => (complex_of_rooted_direction_system a, complex_of_rooted_direction_system x)) (by fun_prop)
      (w := fun x => ex (-((1 : ℝ) * (complex_of_rooted_direction_system a ⬝ᵥ complex_of_rooted_direction_system x) + 2 * (exists_bounded_integer_scaling 0 ⬝ᵥ complex_of_rooted_direction_system x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => complex_of_rooted_direction_system a ⬝ᵥ W u *ᵥ complex_of_rooted_direction_system a) (complex_of_rooted_direction_system a ⬝ᵥ D *ᵥ complex_of_rooted_direction_system a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((has_deriv_at_phase_comp d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => period_quadratic_form_identity (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * co 1 (EvenAutomorphicFunctionConditions (W τ)) a 0 = _ at d3
    rw [period_quadratic_form_identity (h τ hτ)] at d3
    exact (mul_right_cancel₀ (ex_pow_succ_ne_zero _) d3).symm
  have c0 : c = 0 := by simpa [valuation_estimate_zero] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (exists_hermitian_quadratic_potential s fun a => by simpa [c0] using e2 a) i) j

end ComplexArithmetic.K
