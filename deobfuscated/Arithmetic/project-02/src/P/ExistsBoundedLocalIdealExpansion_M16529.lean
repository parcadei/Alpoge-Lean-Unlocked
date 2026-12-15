import P.ThetaPeriodValueNeZero_M94179
import P.ExistsNormalizedGenericPoint_M31616

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ}
    {F G : period_coordinate_space ν → ℂ}

structure Wei_100 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : period_coordinate_space ν → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : period_transformation_law Ω k F
  period : ∀ l, stable_of_integral_pairing k ((N : ℝ) • period_lattice_vector l) F = F

omit [DecidableEq ν] in
theorem period_quadratic_expansion (h : Ω.IsSymm) (a : period_coordinate_space ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i =>
      2 * L i + a.1 i) ⬝ᵥ complexify_vector_1 a.2 =
      complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • period_vector Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + complexify_vector_1 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + complexify_vector_1 a.1 := by
    funext i; simp [complexify_vector_1, two_mul]
  rw [e₁, e₂, period_vector]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul,
    dot_mul_vec_comm_of_symm h (complexify_vector_1 a.1) L]
  ring

omit [DecidableEq ν] in
theorem period_coordinate_eval_eq (h : is_period_matrix Ω) (a : period_coordinate_space ν) (b : paired_residue_indices ν N) :
    exi_109 N Ω a b = stable_of_integral_pairing 1 (residue_period_coordinates b) (theta_value_1 Ω) a := by
  simp only [exi_109, valuation_comparison_of_linear_forms, of_apply, stable_of_integral_pairing, period_coordinate_2, theta_value_1, riemann_theta, Option.elim,
    one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← complex_phase_add]
  exact tsum_congr fun l => by rw [period_quadratic_expansion h.1 (a + residue_period_coordinates b) fun i => l i]

theorem normalized_point_ne_zero (h : is_period_matrix Ω) (hN : Even N) (N₀ : N ≠ 0) (a : period_coordinate_space ν) :
    exi_109 N Ω a ≠ 0 := by
  have e : exi_109 N Ω a = theta_period_value N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [period_coordinate_eval_eq h, theta_period_value, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.theta_period_value_ne_zero hN N₀ _

theorem weighted_frame_generic_point (h : is_period_matrix Ω) (hN : Even N) (b : paired_residue_indices ν N) :
    Wei_100 N Ω 1 fun a => exi_109 N Ω a b := by
  simp only [period_coordinate_eval_eq h]
  refine ⟨by simpa using h.period_matrix_level_one.stable_of_integral_pairing h (residue_period_coordinates
    b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := smul_residue_coordinates_mem_lattice b
  obtain ⟨j, hj⟩ := hN
  have e := theta_translate_lattice_shift h (residue_period_coordinates b) a ((N : ℤ) • l)
  rw [period_lattice_vector_zsmul, Int.cast_natCast, real_pairing_smul_right_2,
    ← real_pairing_smul_left_1 (residue_period_coordinates b), hu, real_pairing_period_vectors,
    ← complex_phase_eq_neg_one_pow] at e
  rw [stable_of_integral_pairing, e, ← mul_assoc, ← complex_phase_add, ← complex_phase_add, ← complex_phase_add,
    complex_phase_eq_of_even_shift_1 (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), complex_phase_zero, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace Wei_100

section
omit [DecidableEq ν]

theorem const (c : ℂ) : Wei_100 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [complex_phase_zero]⟩, fun l => funext fun a => by
    simp [stable_of_integral_pairing, complex_phase_zero]⟩

theorem exists_bounded_local_ideal_expansion : Wei_100 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [stable_of_integral_pairing]⟩

theorem mul (hF : Wei_100 N Ω k F) (hG : Wei_100 N Ω k' G) :
    Wei_100 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.integral_of_derivation_valuation_bounds
  obtain ⟨g, g₁, g₂⟩ := hG.integral_of_derivation_valuation_bounds
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, complex_phase_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [stable_of_integral_pairing, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, complex_phase_add]
    ring

theorem witt_filtration_finset_prod {α : Type} (s : Finset α) {d : α → ℕ} {F : α → period_coordinate_space ν → ℂ} (hF : ∀ i ∈ s,
    Wei_100 N Ω (d i) (F i)) :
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
    simp only [stable_of_integral_pairing, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : period_coordinate_space ν → σ → ℂ} (hx : ∀ v,
    Wei_100 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) :
      Wei_100 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) exists_bounded_local_ideal_expansion fun d hd => ?_
  have := (const (Q.coeff d)).mul (witt_filtration_finset_prod d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem product_ne_zero (h : is_period_matrix Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α →
    period_coordinate_space ν → ℂ}
    (hF : ∀ i ∈ s, Wei_100 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).integral_of_derivation_valuation_bounds.mul_ne_zero_of_regular h (witt_filtration_finset_prod s fun j hj => hF j (by simp [hj])).integral_of_derivation_valuation_bounds (F₀ i (by
      simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem elliptic_relation_descent (h : is_period_matrix Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type}
    [Fintype α] {F : α → period_coordinate_space ν → ℂ}
    (hF : ∀ i, Wei_100 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.independent_theta_translates (F := fun i a => F i ((N : ℝ) • a)) (by
    positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).integral_of_derivation_valuation_bounds
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, period_map_real_smul, Prod.smul_fst, complexify_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _),
        one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [stable_of_integral_pairing, smul_add, real_pairing_smul_left_1, real_pairing_smul_right_2]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end Wei_100

theorem weighted_frame_of_homogeneous (h : is_period_matrix Ω) (hN : Even N) {σ : Type} (f : σ →
    paired_residue_indices ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : Wei_100 N Ω k fun a => eval (exi_109 N Ω a ∘ f) Q :=
  Wei_100.eval (w := 1) (fun v => weighted_frame_generic_point h hN (f v)) hQ

theorem generic_point_eval_ne_zero (h : is_period_matrix Ω) (hN : Even N) {σ : Type} (f : σ →
    paired_residue_indices ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (exi_109 N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (exi_109 N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (exi_109 N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (weighted_frame_of_homogeneous h hN f hQ).integral_of_derivation_valuation_bounds.mul_ne_zero_of_regular h
    (weighted_frame_of_homogeneous h hN f hQ').integral_of_derivation_valuation_bounds
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ}
    {F G G' : period_coordinate_space ν → ℂ}

structure PeriodFunctionConditions (m : ℕ) (Ω : Matrix ν ν ℂ) (G : period_coordinate_space ν → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : period_transformation_law Ω 1 G
  period : ∀ l, stable_of_integral_pairing 1 ((m : ℝ) • period_lattice_vector l) G = G
  zero_component_fixes : ∀ u, stable_of_integral_pairing 1 (period_lattice_vector (u, 0)) G = G

theorem period_translate_comp_1 (l l' : (ν → ℤ) × (ν → ℤ)) (G : period_coordinate_space ν → ℂ) :
    stable_of_integral_pairing 1 (period_lattice_vector l) (stable_of_integral_pairing 1 (period_lattice_vector l') G) = stable_of_integral_pairing 1
      (period_lattice_vector l') (stable_of_integral_pairing 1 (period_lattice_vector l) G) := by
  rw [phase_translate_comp, phase_translate_comp, add_comm,
    real_pairing_skew_2 (period_lattice_vector l), real_pairing_period_vectors,
    complex_phase_eq_of_even_shift_1 (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem PeriodFunctionConditions.residue_snd_eq_zero [NeZero m] (hG : PeriodFunctionConditions m Ω G) (h : is_period_matrix Ω)
    (hm : Even m) {b : paired_residue_indices ν m}
    (hb : residue_action_on_period_function b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := period_function_eq_smul_theta h hm hG.integral_of_derivation_valuation_bounds hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : stable_of_integral_pairing 1 (period_lattice_vector (Pi.single i 1, 0)) (residue_action_on_period_function b G) = residue_action_on_period_function b G := by
    rw [residue_action_on_period_function, integral_pairing_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [period_translate, period_operator_smul, period_operator_smul,
        period_translate_comp_1, hG.zero_component_fixes]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [stable_of_integral_pairing, Pi.smul_apply, theta_translate_lattice_shift h, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul] at e₁
  have e₂ : complex_phase ((1 : ℝ) * real_pairing (period_lattice_vector (Pi.single i 1, 0)) w) * complex_phase
    (-(real_pairing (period_lattice_vector (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← complex_phase_add, Complex.ofReal_one, one_mul, add_neg_cancel, complex_phase_zero]
  obtain ⟨z, hz⟩ :=
    integer_of_phase_two_mul_eq_one (r := real_pairing (residue_period_coordinates b)
    (period_lattice_vector (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - complex_phase ((2 * real_pairing (residue_period_coordinates b)
      (period_lattice_vector (Pi.single i 1, 0)) : ℝ) :
      ℂ) * c * stable_of_integral_pairing 1 (residue_period_coordinates b) (theta_value_1 Ω) w * e₂))
  rw [period_lattice_vector_single] at hz
  simp only [real_pairing, dotProduct_zero, dotProduct_single, mul_one, zero_sub,
    residue_period_coordinates] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem PeriodFunctionConditions.period_derivative_zero (hG : PeriodFunctionConditions m Ω G) (hG' : PeriodFunctionConditions m Ω G')
    (h : is_period_matrix Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) :
      G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (paired_residue_indices ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_residue_action (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := period_function_eq_smul_theta h hm hG.integral_of_derivation_valuation_bounds hG.period b
  have hP : ∀ u : ν → ℤ, residue_action_on_period_function b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [residue_action_on_period_function, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : period_coordinate_space ν) + period_lattice_vector (integer_series_to_laurent d) =
        (fun i => (((u + (m : ℤ) • (integer_series_to_laurent d).1) i : ℤ) : ℝ) / m, fun i =>
          ((integer_series_to_laurent d).2 i : ℝ)) := by
      ext i
      · simp only [period_lattice_vector, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [period_lattice_vector]
    simp only [period_translate, stable_of_integral_pairing, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (sum_residue_action (m := m) (F := G')) 0).symm.trans
    ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := period_function_eq_smul_theta h hm hG'.integral_of_derivation_valuation_bounds hG'.period b'
  have e : ((fun i => ((integer_series_to_laurent b').1 - (integer_series_to_laurent b).1) i / m,
    0) : period_coordinate_space ν) + residue_period_coordinates b = 0 + residue_period_coordinates b' := by
    ext i
    · simp [residue_period_coordinates, integer_series_to_laurent, sub_div]
    · simp [residue_period_coordinates, hG.residue_snd_eq_zero h hm hb, hG'.residue_snd_eq_zero h hm (Function.ne_iff.2 ⟨0,
        hb'⟩)]
  have e' := hP ((integer_series_to_laurent b').1 - (integer_series_to_laurent b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, stable_of_integral_pairing, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb),
    mul_eq_zero_iff_left (complex_phase_ne_zero _)] at e'
  rw [hc', Pi.smul_apply, stable_of_integral_pairing, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem Wei_100.period_conditions_rescale (hF : Wei_100 N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    PeriodFunctionConditions (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a =>
      F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : period_coordinate_space ν) l,
    ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • period_lattice_vector l →
      (stable_of_integral_pairing 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a =>
        F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [stable_of_integral_pairing, real_pairing, Prod.fst_add, Prod.snd_add, smul_add,
        Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.integral_of_derivation_valuation_bounds
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : period_vector Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • period_vector
      ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [period_vector, complexify_smul, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [period_lattice_vector]
    · simp only [period_lattice_vector, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [period_lattice_vector]

theorem Wei_100.adjoint_orbit_denominator_bound (hF : Wei_100 N Ω k F) (h : is_period_matrix Ω) (hN : Even N)
    (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (torsion_card_le_degree_pow M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : is_period_matrix ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero h hN N₀ 0)
  have hF' := (weighted_frame_generic_point h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.period_conditions_rescale N₀ k₀).period_derivative_zero (hF'.period_conditions_rescale N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [torsion_card_le_degree_pow, period_lattice_vector, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem Wei_100.exists_nonzero_torsion_evaluation (hF : Wei_100 N Ω k F) (h : is_period_matrix Ω) (hN : Even N)
    (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (torsion_card_le_degree_pow M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (normalized_point_ne_zero h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := weighted_frame_generic_point h hN b
    exact ((hF.mul hb').adjoint_orbit_denominator_bound h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.integral_of_derivation_valuation_bounds.mul_ne_zero_of_regular h hb'.integral_of_derivation_valuation_bounds F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l =>
        left_ne_zero_of_mul
  · exact hF.adjoint_orbit_denominator_bound h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem weighted_frame_eval (h : is_period_matrix Ω) (hN : Even N)
    {H : MvPolynomial (ρ × paired_residue_indices ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → period_coordinate_space ν) (i : ρ) :
    Wei_100 N Ω (d i) fun t => eval (fun v => exi_109 N Ω (Function.update a i t v.1) v.2) H := by
  refine Wei_100.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases wed_100 : v.1 = i
    · simpa [wed_100] using weighted_frame_generic_point h hN v.2
    · simpa [wed_100, Ne.symm wed_100] using Wei_100.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem weight_coordinate_le_total_degree {H : MvPolynomial (ρ × paired_residue_indices ν N) ℂ} {d : ρ →
    ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) :
      d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem arithmetic_height_condition_holds : simultaneous_nonvanishing_at_generic_points := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → period_coordinate_space (Fin g),
      (∀ i ∈ s, a i = torsion_card_le_degree_pow M (l i)) ∧ eval (fun v => exi_109 N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => weighted_frame_eval h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (Wei_100.witt_filtration_finset_prod S sec).exists_nonzero_torsion_evaluation h hN M₀ hM
        ((Finset.sum_le_sum fun H m => weight_coordinate_le_total_degree (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (Wei_100.product_ne_zero h S sec fun H m => Function.ne_iff.2 ⟨a H i, by
          simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end NumberFieldEmbeddings_1

end
