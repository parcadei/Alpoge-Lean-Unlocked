module

public import P.TensorGrowthSum_M00329
public import P.ExistsRingModelOfGaloisRatFunc_M46488

@[expose] public section

open Finset Filter Topology

namespace Ari_102.FiniteIntegralSum

theorem exists_good_point_le_mean_bound {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (f : Ω → ℝ) :
    ∃ ω, f ω ≤ ∑ ω, w ω * f ω := by
  rcases isEmpty_or_nonempty Ω with h_mem_2487 | h_mem_2487
  · simp at hw1
  obtain ⟨h_loc_16306, h⟩ := Finite.exists_min f
  exact ⟨h_loc_16306, calc f h_loc_16306 = ∑ ω, w ω * f h_loc_16306 := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left   (h ω) (hw ω)⟩

theorem le_floor_two_mul_pow {k n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (h : (k : ℝ) ≤ x ^ n) : k ≤ ⌊2 * x⌋₊ ^ n := by
  rcases lt_or_ge x 1 with h1 | h1
  · have : k < 1 := by exact_mod_cast h.trans_lt (pow_lt_one₀ hx h1 hn.ne')
    omega
  · have : x ≤ ⌊2 * x⌋₊ := by linarith [Nat.lt_floor_add_one (2 * x)]
    exact_mod_cast h.trans (pow_le_pow_left₀ hx this n)

theorem le_of_log_error {x y a d : ℝ} (h : ∀ L : ℕ, L * x ≤ L * y + a + d * Real.log (L + 1)) : x ≤ y := by
  have hl : Tendsto (fun L : ℕ => Real.log (L + 1) / L) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun L : ℕ => y + a / L + d * (Real.log (L + 1) / L)) atTop (𝓝 (y + 0 + d * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat a)).add (hl.const_mul d)
  rw [add_zero, mul_zero, add_zero] at ht
  refine ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun L hL => ?_)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine le_of_mul_le_mul_left ((h L).trans_eq ?_) hL'
  field_simp

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : MonotoneTensorFunctional P} {O : GrowthScale} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Y : P ⊕ Z → Type} [∀ v, Fintype (Y v)]

omit [Nonempty P] in
theorem balanced_indices_weight_bound (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, S j ≠ 0)
    {L : ℕ} (b : ι → Fin (L + 1)) : ∃ ω, F.val (is_term_eval_section (push (Sum.elim id (σ ω)) (bal_100 S b)) id) ≤
      ∑ j, ((b j : ℕ) + 1) * ∑ ω, w ω * F.val (is_term_eval_section (S j) (Sum.elim id (σ ω))) := by
  obtain ⟨ω, hω⟩ := exists_good_point_le_mean_bound hw hw1 fun ω => ∑ j, ((b j : ℕ) + 1) * F.val (is_term_eval_section (S j) (Sum.elim id (σ ω)))
  refine ⟨ω, le_trans (le_of_eq ?_) (hω.trans_eq ?_)⟩
  · rw [F.push', bal_100, exists_eventual_affine_exponent, F.family_comparison_of_pointwise _ fun m : Σ j, Fin (b j + 1) => hS m.1, Fintype.sum_sigma]
    simp
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]

omit [DecidableEq ι] in
theorem evaluation_section_bound {D : P → Type} [∀ p, Fintype (D p)] {U : (∀ p, D p) → ℚ} {m : ι → ℝ} (hm : ∀ j, 0 ≤ m j)
    {G Λ : ℝ} (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) (hΛ : 1 ≤ Λ) {L : ℕ} {b : ι → ℕ}
    (hU : F.val (is_term_eval_section U id) ≤ ∑ j, (b j + 1) * m j) :
    F.val (is_term_eval_section (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊) univ) U) id) ≤
      L * (G * Real.log Λ) + (G * Real.log 2 + ∑ j, m j) := by
  generalize hN : ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊ = N
  rcases N.eq_zero_or_pos with rfl | hpos
  · have : exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin 0) univ) U = 0 := funext fun z => (z (Classical.arbitrary P)).1.elim0
    rw [this, F.zero]
    have := Real.log_nonneg hΛ
    have := Real.log_nonneg one_le_two
    have := sum_nonneg fun j (_ : j ∈ univ) => hm j
    positivity
  have exh_100 : Real.log N ≤ Real.log 2 + (L * Real.log Λ - (∑ j, b j * m j) / G) := by
    refine (Real.log_le_log (by exact_mod_cast hpos) (hN ▸ Nat.floor_le (by positivity))).trans_eq ?_
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_prod fun j _ => by positivity, sum_div]
    simp only [Real.log_pow, Real.log_exp, mul_div_assoc]
  have hG' := (mul_le_mul_of_nonneg_right hG (Real.log_natCast_nonneg N)).trans
    (mul_le_mul_of_nonneg_left exh_100 h0.le)
  rw [mul_add, mul_sub, mul_div_cancel₀ _ h0.ne'] at hG'
  refine (F.mat_101 _ _ _).trans ?_
  rw [F.exists_adjoin_coeffs_of_valuation_cover, Fintype.card_fin]
  simp only [add_mul, one_mul, sum_add_distrib] at hU
  linarith

theorem tensor_growth_functional_bound (hF : F.dist_le_of_observable_family_close O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {B : (∀ p, X p) → ℚ} (hB : B ≠ 0)
    {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : tensor_growth_comparison O (push Sum.inl B) (∑ j, S j)) {G : ℝ}
    (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) : Real.exp (F.val (is_term_eval_section B id) / G) ≤
      ∑ j, Real.exp ((∑ ω, w ω * F.val (is_term_eval_section (S j) (Sum.elim id (σ ω)))) / G) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · rw [Fintype.sum_empty] at h
    exact absurd (eq_zero_of_tensor_growth h) (push_ne_zero hB _)
  set m : ι → ℝ := fun j => ∑ ω, w ω * F.val (is_term_eval_section (S j) (Sum.elim id (σ ω))) with h_arg_5314
  have hm : ∀ j, 0 ≤ m j := fun j => sum_nonneg fun ω _ => mul_nonneg (hw ω) (F.nonneg_of_invariant_approximation _)
  have hc : ∀ j, 1 ≤ Real.exp (m j / G) := fun j => Real.one_le_exp (div_nonneg (hm j) h0.le)
  set Λ := ∑ j, Real.exp (m j / G) with h_arg_9361
  have hΛ : 1 ≤ Λ := (hc j₀).trans (single_le_sum (f := fun j => Real.exp (m j / G)) (fun j _ => (Real.exp_pos _).le)
    (mem_univ j₀))
  rw [← Real.le_log_iff_exp_le (one_pos.trans_le hΛ), div_le_iff₀' h0]
  refine le_of_log_error (a := G * Real.log 2 + ∑ j, m j) (d := F.g (id : P → P) * Fintype.card ι) fun L => ?_
  choose ω hω using fun b : ι → Fin (L + 1) => balanced_indices_weight_bound (F := F) (σ := σ) hw hw1 (fun j => (hS j).2) b
  let N : (ι → Fin (L + 1)) → ℕ := fun b => ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ (b j : ℕ))⌋₊
  have hcov := tensor_growth_count_bound hB hS h L (N := N)
    (fun n hn b => le_floor_two_mul_pow hn (by positivity) (card_label_fibre_le hc n L b)) fun b => σ (ω b)
  have eva_108 : exists_ring_model_of_galois_rat_func S N (fun b => σ (ω b)) ≠ 0 := by
    have : Nonempty (Fin (N 0)) := by
      refine ⟨⟨0, Nat.floor_pos.2 ?_⟩⟩
      simp only [Pi.zero_apply, Fin.val_zero, pow_zero, prod_const_one, div_one]
      linarith [one_le_pow₀ (n := L) hΛ]
    exact (tensor_comparison.tensor_comparison_component_sum _ 0).exists_residue_specialization.local_factor_congruence
      (siegel_product_ne_zero (finite_assignment_bound _) (push_ne_zero (product_form_ne_zero fun _ => (hS _).2) _))
  have com_102 := (MonotoneTensorFunctional.dist_le_of_observable_family_close.le' hF (integral_ring_model (fun j => (hS j).1) N _) eva_108 hcov id).trans
    (F.evaluation_sum_bound _ id (le_trans (F.nonneg_of_invariant_approximation _) (evaluation_section_bound hm hG h0 hΛ (L := L) (hω 0)))
      fun b => evaluation_section_bound hm hG h0 hΛ (hω b))
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at com_102
  exact com_102.trans_eq (by ring)

end Ari_102.FiniteIntegralSum
