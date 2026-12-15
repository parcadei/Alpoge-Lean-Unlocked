module
public import P.GeneratingPointSpecialization_M91613
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_lift
open NumberField Height Module w_arith.V.EffectiveForm_1

variable {G : ℕ → ℕ}

theorem maj_100 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (polynomial_presentation_property G hG).2.2.2.1 i j b b' hij hb

theorem iterate_le_majorant {G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h1 := (polynomial_presentation_property G blo_104.1).2.2.2.2.2.2.2.2.1 1 (by norm_num) b
  rw [pow_one] at h1
  have h2 : jump_1 G b ≤ G' b := by simpa using blo_104.2 b
  exact ((maj_100 blo_104.1 hi le_rfl).trans h1).trans h2

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {m m' : ℕ} (h : Alg_102 m y x)
    (hm : m ≤ m') : Alg_102 m' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hm, hb.2.trans (Nat.pow_le_pow_right two_pos hm)⟩, he⟩

private theorem app_100 (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ 2 ^ x ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (polynomial_presentation_property G hG).2.2.2.2.1 i b x y hx hy
  exact ⟨h1, h2, h3, h4⟩

private theorem lift (hG : Num_100 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (maj_100 hG hij le_rfl)

private theorem small (hG : Num_100 G) {b x : ℕ} (hx : x ≤ b ∨ x ≤ 10 ^ 9) : x ≤ G^[3] b := by
  rcases hx with hx | hx
  · exact hx.trans (maj_100 hG (i := 0) (by norm_num) le_rfl)
  · have := (polynomial_presentation_property G hG).2.2.2.2.2.1 b
    omega

theorem card_add_le_growth (hG : Num_100 G) {g r n P : ℕ} (hr : r + 1 ≤ g) (hn : n ≤ g) (hP : P ≤ G^[3] g) :
    (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[20] g := by
  have a1 : r + 1 ≤ G^[3] g := small hG (Or.inl hr)
  have one : 1 ≤ G^[3] g := small hG (Or.inr (by norm_num))
  have a2 : r + 2 ≤ G^[4] g := (app_100 hG a1 one).1
  have a3 : 2 ^ (r + 1) ≤ G^[4] g := (app_100 hG a1 one).2.2.2
  have le_one_sub_inv_mul : n ≤ G^[4] g := lift hG (small hG (Or.inl hn)) (by norm_num)
  have iterate_two_pow_le_ack : P + 1 ≤ G^[4] g := (app_100 hG hP one).1
  have evr_100 : (r + 2) ^ n ≤ G^[5] g := (app_100 hG a2 le_one_sub_inv_mul).2.2.1
  have blm_100 : (r + 1) * 2 ^ (r + 1) ≤ G^[5] g := (app_100 hG (lift hG a1 (by norm_num)) a3).2.1
  have def_100 : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n ≤ G^[6] g := (app_100 hG blm_100 evr_100).2.1
  have par_102 : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[7] g :=
    (app_100 hG def_100 (lift hG iterate_two_pow_le_ack (by norm_num))).2.1
  exact lift hG par_102 (by norm_num)

theorem mul_four_le_mul_of_zero_or_le (hG : Num_100 G) {g n : ℕ} (hn : n ≤ g) : 4 * (n * g) ≤ G^[5] g := by
  have a : n * g ≤ G^[4] g := (app_100 hG (small hG (Or.inl hn)) (small hG (Or.inl le_rfl))).2.1
  exact (app_100 hG (lift hG (small hG (Or.inr (by norm_num))) (by norm_num)) a).2.1

theorem degree_product_le_iterate (hG : Num_100 G) {g n d : ℕ} (hn : n ≤ g) :
    2 * (d * (n * (g + 1 + g))) ≤ G^[8] (g + d) := by
  have hg : g ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hd : d ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hn' : n ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have one : 1 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have two : 2 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have c1 : g + 1 ≤ G^[4] (g + d) := (app_100 hG hg one).1
  have c2 : g + 1 + g ≤ G^[5] (g + d) := (app_100 hG c1 (lift hG hg (by norm_num))).1
  have curve_point_vanishing_of_fiber_hypotheses : n * (g + 1 + g) ≤ G^[6] (g + d) := (app_100 hG (lift hG hn' (by norm_num)) c2).2.1
  have integer_ring_criterion_of_saturation : d * (n * (g + 1 + g)) ≤ G^[7] (g + d) := (app_100 hG (lift hG hd (by norm_num)) curve_point_vanishing_of_fiber_hypotheses).2.1
  exact (app_100 hG (lift hG two (by norm_num)) integer_ring_criterion_of_saturation).2.1

theorem log_local_product_eq_sum_pos_log {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    Real.log (prod_max_one_abs_coeff w c) = ∑ j, Real.posLog (w (c j)) := by
  unfold prod_max_one_abs_coeff
  rw [Real.log_prod fun j _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  exact Finset.sum_congr rfl fun j _ => (Real.posLog_eq_log_max_one (apply_nonneg w _)).symm

theorem sum_local_logs_eq_sum_heights {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (prod_max_one_abs_coeff v.1 c) +
      ∑ᶠ w : FinitePlace F, Real.log (prod_max_one_abs_coeff w.1 c) = ∑ j, logHeight₁ (c j) := by
  simp_rw [log_local_product_eq_sum_pos_log, Finset.mul_sum]
  have hfin : ∀ j ∈ (Finset.univ : Finset γ),
      (Function.support fun w : FinitePlace F => Real.posLog (w.1 (c j))).Finite := by
    intro j _
    by_cases hc : c j = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      simp [hc]
    · refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw h1 => hw ?_
      have h_loc_21736 : w (c j) = 1 := h1
      simp [FinitePlace.coe_apply] at h_loc_21736 ⊢
      simp [h_loc_21736]
  rw [finsum_sum_comm _ _ hfin, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [NumberField.logHeight₁_eq]
  rfl

end Corollaries_1.LogCotangent_1.growth_duality_lift
