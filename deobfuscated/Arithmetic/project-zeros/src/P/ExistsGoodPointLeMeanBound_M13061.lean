module

public import P.TensorGrowthSum_M00329
public import P.ExistsRingModelOfGaloisRatFunc_M46488

@[expose] public section

open Finset Filter Topology

namespace Ari_102.FiniteIntegralSum

theorem exists_good_point_le_mean_bound {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (f : Ω → ℝ) :
    ∃ ω, f ω ≤ ∑ ω, w ω * f ω := by
  obtain ⟨ω, hω⟩ := @Finite.exists_min _ _ _ (by by_contra!; simp at hw1) _ f
  refine ⟨ω, ?_⟩
  simpa [← sum_mul, hw1] using
    sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hω i) (hw i)

theorem le_floor_two_mul_pow {k n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (h : (k : ℝ) ≤ x ^ n) :
    k ≤ ⌊2 * x⌋₊ ^ n := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · simp [Nat.cast_lt_one.1 (h.trans_lt (pow_lt_one₀ hx hx1 hn.ne'))]
  · exact_mod_cast h.trans
      (pow_le_pow_left₀ hx (by linarith [Nat.lt_floor_add_one (2 * x)] : x ≤ ⌊2 * x⌋₊) n)

theorem le_of_log_error {x y a d : ℝ} (h : ∀ L : ℕ, L * x ≤ L * y + a + d * Real.log (L + 1)) :
    x ≤ y := by
  have hlim : Tendsto (fun L : ℕ => y + a / L + d * (Real.log (L + 1) / L)) atTop (𝓝 y) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat a).const_add y).add
      (((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul d)
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun L hL => ?_⟩)
  have : (0 : ℝ) < L := by exact_mod_cast hL
  field_simp
  linarith [h L]

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω]
  {F : MonotoneTensorFunctional P} {O : GrowthScale} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Y : P ⊕ Z → Type} [∀ v, Fintype (Y v)]

omit [Nonempty P] in
theorem balanced_indices_weight_bound (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, S j ≠ 0)
    {L : ℕ} (b : ι → Fin (L + 1)) : ∃ ω, F.val (is_term_eval_section (push (Sum.elim id (σ ω)) (bal_100 S b)) id) ≤
      ∑ j, ((b j : ℕ) + 1) * ∑ ω, w ω * F.val (is_term_eval_section (S j) (Sum.elim id (σ ω))) := by
  obtain ⟨ω, hω⟩ := exists_good_point_le_mean_bound hw hw1
    fun ω => ∑ j, ((b j : ℕ) + 1) * F.val (is_term_eval_section (S j) (Sum.elim id (σ ω)))
  refine ⟨ω, le_of_eq_of_le ?_ (hω.trans_eq ?_)⟩
  · rw [F.push', Function.id_comp, bal_100, exists_eventual_affine_exponent,
      F.family_comparison_of_pointwise (fun k : (Σ j, Fin (b j + 1)) => S k.1) fun k => hS k.1, Fintype.sum_sigma]
    simp
  simp only [mul_sum, mul_left_comm (w _)]
  exact sum_comm

omit [DecidableEq ι] in
theorem evaluation_section_bound {D : P → Type} [∀ p, Fintype (D p)] {U : (∀ p, D p) → ℚ} {m : ι → ℝ}
    (hm : ∀ j, 0 ≤ m j)
    {G Λ : ℝ} (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) (hΛ : 1 ≤ Λ) {L : ℕ} {b : ι → ℕ}
    (hU : F.val (is_term_eval_section U id) ≤ ∑ j, (b j + 1) * m j) :
    F.val (is_term_eval_section (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊) univ) U) id) ≤
      L * (G * Real.log Λ) + (G * Real.log 2 + ∑ j, m j) := by
  have hq : 0 < Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j := by
    have := zero_lt_one.trans_le hΛ
    positivity
  have hle := Nat.floor_le (mul_pos two_pos hq).le
  generalize ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊ = N at hle ⊢
  have := mul_nonneg h0.le (Real.log_nonneg one_le_two)
  have := Real.log_nonneg hΛ
  rcases N with _ | N
  · rw [show exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin 0) (univ : Finset P)) U = 0 from
      funext fun z => isEmptyElim (z (Classical.arbitrary P)).1, F.zero]
    linarith [sum_nonneg fun j (_ : j ∈ univ) => hm j,
      mul_nonneg L.cast_nonneg (mul_nonneg h0.le this)]
  have exh_100 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 2 + L * Real.log Λ - ∑ j, b j * (m j / G) := by
    refine (Real.log_le_log (by positivity) hle).trans_eq ?_
    rw [Real.log_mul two_ne_zero hq.ne', Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_prod fun j _ => by positivity]
    simp [Real.log_exp, add_sub_assoc]
  have h_le_3296 := F.mat_101 (finite_product_integrality (A := Fin (N + 1)) (univ : Finset P)) U id
  rw [F.exists_adjoin_coeffs_of_valuation_cover, Fintype.card_fin] at h_le_3296
  have := mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)))
  have := mul_le_mul_of_nonneg_left exh_100 h0.le
  simp only [mul_sub, mul_add, mul_sum, mul_div_cancel₀ _ h0.ne', mul_left_comm G] at this
  simp only [add_mul, sum_add_distrib, one_mul] at hU
  linarith

theorem tensor_growth_functional_bound (hF : F.dist_le_of_observable_family_close O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {B : (∀ p, X p) → ℚ}
    (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j) ∧ S j ≠ 0)
    (h : tensor_growth_comparison O (push Sum.inl B) (∑ j, S j)) {G : ℝ}
    (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) : Real.exp (F.val (is_term_eval_section B id) / G) ≤
      ∑ j, Real.exp ((∑ ω, w ω * F.val (is_term_eval_section (S j) (Sum.elim id (σ ω)))) / G) := by
  set m : ι → ℝ := fun j => ∑ ω, w ω * F.val (is_term_eval_section (S j) (Sum.elim id (σ ω)))
  have hm j : 0 ≤ m j := sum_nonneg fun ω _ => mul_nonneg (hw ω) (F.nonneg_of_invariant_approximation _)
  have hι : Nonempty ι := by
    by_contra!
    rw [univ_eq_empty, sum_empty] at h
    exact hB (funext fun x => by simpa [push] using congrFun (eq_zero_of_tensor_growth h) fun _ => x)
  set Λ := ∑ j, Real.exp (m j / G)
  have hc j : 1 ≤ Real.exp (m j / G) := Real.one_le_exp (div_nonneg (hm j) h0.le)
  have hΛ : 1 ≤ Λ :=
    (hc (Classical.arbitrary ι)).trans
      (single_le_sum (fun j _ => zero_le_one.trans (hc j)) (mem_univ _))
  refine (Real.exp_le_exp.2 ((div_le_iff₀ h0).2 ?_)).trans_eq
    (Real.exp_log (zero_lt_one.trans_le hΛ))
  refine le_of_log_error (a := G * Real.log 2 + ∑ j, m j) (d := F.g id * Fintype.card ι)
    fun L => ?_
  choose ω hω using balanced_indices_weight_bound (F := F) (σ := σ) (L := L) hw hw1 fun j => (hS j).2
  let N (b : ι → Fin (L + 1)) := ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ (b j : ℕ))⌋₊
  have lie_103 : 0 < N 0 := Nat.floor_pos.2 (by simp; nlinarith [one_le_pow₀ (n := L) hΛ])
  have : Nonempty (Fin (N 0)) := ⟨⟨0, lie_103⟩⟩
  have wed_100 b := evaluation_section_bound (L := L) hm hG h0 hΛ (hω b)
  have := (hF.le' (integral_ring_model (fun j => (hS j).1) N fun b => σ (ω b))
    ((tensor_comparison.tensor_comparison_component_sum _ 0).exists_residue_specialization.local_factor_congruence (siegel_product_ne_zero (finite_assignment_bound _) (push_ne_zero (product_form_ne_zero
      fun k : (Σ j, Fin ((0 : ι → Fin (L + 1)) j + 1)) => (hS k.1).2) _)))
    (tensor_growth_count_bound hB hS h L (fun n hn b => le_floor_two_mul_pow hn (by positivity) (card_label_fibre_le hc n L b))
      fun b => σ (ω b)) id).trans
    (F.evaluation_sum_bound _ id ((F.nonneg_of_invariant_approximation _).trans (wed_100 0)) wed_100)
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  linarith

end Ari_102.FiniteIntegralSum
