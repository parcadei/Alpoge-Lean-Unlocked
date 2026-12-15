import P.ExistsNormalizedGenericPoint_M58505
import P.ReductionNeZeroOfEven_M89814

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure Wei_100 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : DifferentiablePointGerm Ω k F
  period : ∀ l, trdeg_of_independent_coordinate_polynomials k ((N : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F = F

omit [DecidableEq ν] in
theorem period_quadratic_expansion (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ complex_of_rooted_direction_system a.2 =
      complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • eve_101 Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + complex_of_rooted_direction_system a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + complex_of_rooted_direction_system a.1 := by funext i; simp [complex_of_rooted_direction_system, two_mul]
  rw [e₁, e₂, eve_101]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, dot_mulvec_comm_of_symmetric h (complex_of_rooted_direction_system a.1) L]
  ring

omit [DecidableEq ν] in
theorem generic_point_eq_orbit_eval (h : Adj_101 Ω) (a : V ν) (b : FiniteRelationWitnesses ν N) : exi_109 N Ω a b = trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) a := by
  simp only [exi_109, valuation_comparison_of_linear_forms, of_apply, trdeg_of_independent_coordinate_polynomials, exists_glued_residue_data, EvenAutomorphicFunctionConditions, exists_aeval_compatible_specialization, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← ex_add]
  exact tsum_congr fun l => by rw [period_quadratic_expansion h.1 (a + field_range_le_of_ratios_generate b) fun i => l i]

theorem normalized_point_ne_zero (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : exi_109 N Ω a ≠ 0 := by
  have e : exi_109 N Ω a = exi_110 N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [generic_point_eq_orbit_eval h, ComplexArithmetic.K.exi_110, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.reduction_ne_zero_of_even hN N₀ _

theorem weighted_frame_generic_point (h : Adj_101 Ω) (hN : Even N) (b : FiniteRelationWitnesses ν N) : Wei_100 N Ω 1 fun a => exi_109 N Ω a b := by
  simp only [generic_point_eq_orbit_eval h]
  refine ⟨by simpa using h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h (field_range_le_of_ratios_generate b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := invariant_siegel_family_comparison_2 b
  obtain ⟨j, hj⟩ := hN
  have e := automorphic_lattice_translate h (field_range_le_of_ratios_generate b) a ((N : ℤ) • l)
  rw [period_pair_smul_1, Int.cast_natCast, sym_smul_right_2, ← sym_smul_left (field_range_le_of_ratios_generate b), hu, sym_lattice_embedding, ← quadratic_exp_invariant_int_shift] at e
  rw [trdeg_of_independent_coordinate_polynomials, e, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add, ← determinant_product_equations_add, ex_eq_of_sub_even (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), ex_zero_2, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace Wei_100

section
omit [DecidableEq ν]

theorem const (c : ℂ) : Wei_100 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [ex_zero_2]⟩, fun l => funext fun a => by simp [trdeg_of_independent_coordinate_polynomials, ex_zero_2]⟩

theorem exists_bounded_local_ideal_expansion : Wei_100 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [trdeg_of_independent_coordinate_polynomials]⟩

theorem mul (hF : Wei_100 N Ω k F) (hG : Wei_100 N Ω k' G) : Wei_100 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.integral_of_derivation_valuation_bounds
  obtain ⟨g, g₁, g₂⟩ := hG.integral_of_derivation_valuation_bounds
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, determinant_product_equations_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, determinant_product_equations_add]
    ring

theorem witt_filtration_finset_prod {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, Wei_100 N Ω (d i) (F i)) :
    Wei_100 N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : Wei_100 N Ω k F) (n : ℕ) : Wei_100 N Ω (n * k) (F ^ n) := by
  simpa using witt_filtration_finset_prod (Finset.range n) fun _ _ => hF

end

theorem add (hF : Wei_100 N Ω k F) (hG : Wei_100 N Ω k G) : Wei_100 N Ω k (F + G) :=
  ⟨hF.integral_of_derivation_valuation_bounds.add hG.integral_of_derivation_valuation_bounds, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, Wei_100 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : Wei_100 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) exists_bounded_local_ideal_expansion fun d hd => ?_
  have := (const (Q.coeff d)).mul (witt_filtration_finset_prod d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem product_ne_zero (h : Adj_101 Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, Wei_100 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).integral_of_derivation_valuation_bounds.mul_ne_zero_of_regular h (witt_filtration_finset_prod s fun j hj => hF j (by simp [hj])).integral_of_derivation_valuation_bounds (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem elliptic_relation_descent (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, Wei_100 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.independent_germ_family_bound (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).integral_of_derivation_valuation_bounds
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, scale_estimate_real_smul, Prod.smul_fst, valuation_estimate_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [trdeg_of_independent_coordinate_polynomials, smul_add, sym_smul_left, sym_smul_right_2]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end Wei_100

theorem weighted_frame_of_homogeneous (h : Adj_101 Ω) (hN : Even N) {σ : Type} (f : σ → FiniteRelationWitnesses ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : Wei_100 N Ω k fun a => eval (exi_109 N Ω a ∘ f) Q :=
  Wei_100.eval (w := 1) (fun v => weighted_frame_generic_point h hN (f v)) hQ

theorem exists_integral_polynomial_relation (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → FiniteRelationWitnesses ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (exi_109 N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (Wei_100.elliptic_relation_descent h hN N₀ k₀ (fun i => weighted_frame_of_homogeneous h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem generic_point_eval_ne_zero (h : Adj_101 Ω) (hN : Even N) {σ : Type} (f : σ → FiniteRelationWitnesses ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (exi_109 N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (exi_109 N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (exi_109 N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (weighted_frame_of_homogeneous h hN f hQ).integral_of_derivation_valuation_bounds.mul_ne_zero_of_regular h (weighted_frame_of_homogeneous h hN f hQ').integral_of_derivation_valuation_bounds
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end NumberFieldEmbeddings_1
