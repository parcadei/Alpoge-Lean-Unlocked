module

public import P.ExpBoundOfBasedComparison_M02418
public import P.ExistsIntegralPolynomialSimpleRoot_M74479

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1

def bound (h s L p : ℝ) (n : ℕ) (R G bs valuation_div_two_le : ℝ) : ℝ :=
  (WeightedIrreducibilityBounds.weighted_product_le_of_bounds R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (valuation_div_two_le ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem local_matrix_family_estimate (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty A]
    [Nonempty ρ] (a : ι → Moc_101 A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R)
    (ha : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p) (hc : c = 0) (hc' : c' = 0)
    {a' : ι ⊕ ρ → Moc_101 A} (ha' : ∀ j, (extend_valuation_family ρ a j).labelled_configuration_relation (a' j))
    (hY : (homogeneous_zero_of_linear_tests h (subset_index_embedding ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤ (homogeneous_zero_of_linear_tests h (subset_index_embedding ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c') a v).ex F s)
        ((homogeneous_zero_of_linear_tests h (subset_index_embedding ρ A c) a v).ex F h) := by
  have hne_106 : 0 < G := by nlinarith [Real.pi_pos]
  set Λ := Real.log (Fintype.card A) with hΛ
  set L := Real.log (Fintype.card ρ) with hL
  have hK : Real.log (Fintype.card (ρ × A)) = L + Λ := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul] <;> exact_mod_cast Fintype.card_ne_zero
  have hg : (product_valuation_bounds a v).ex F h h h ≤ (exists_integral_polynomial_simple_root a v).ex F h h h + Real.exp (h * (Real.log p + Λ) / h) := by
    have h1 := ((matrix_configuration_congr (fun _ => Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _) ha' _).ex_le_exp_mul F hh).trans hY
    rw [exponential_card_factor _ _ _ F hc hh, exponential_card_factor _ _ _ F hc hh, ← hΛ, neg_div, mul_div_cancel_left₀ _ hh.ne'] at h1
    rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_add, Real.exp_log hp]
    refine ((augmented_matrix_family_finite h a v h).ex_le_exp_mul F hh).trans (le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.exp_pos (-Λ)))
    rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have key := WeightedIrreducibilityBounds.exp_bound_of_based_comparison (Y := product_valuation_bounds a v) (J := Sum.inl) (based_comparison_family_product_valuation_bounds a v) hg hh hs hR
    (fun l => ((a l.1).norm_component_le_bound l.2).trans (ha l.1)) hG n
  rw [left_component_eq_simple_root, hK] at key
  have e1 := exponential_card_factor s a v F hc' hne_106
  have e2 := exponential_card_factor h a v F hc hne_106
  rw [FiniteVariableFamily.exponent_change_divisor F (hh.trans_le hs) hne_106, ← hΛ] at e1
  rw [FiniteVariableFamily.exponent_change_divisor F hh hne_106, ← hΛ] at e2
  have spe_100 := WeightedIrreducibilityBounds.ex_le_of_subsingleton F (exists_integral_polynomial_simple_root a v) h s s hne_106
  rw [bound, e1, e2]
  have f1 : Real.exp (s * (L + Λ) / G) * Real.exp (-(s * Λ) / G) = Real.exp (s * L / G) := by
    rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp ((s - h) * (L + Λ) / G) * Real.exp (-(s * Λ) / G) =
      Real.exp (-(h * Λ) / G) * Real.exp ((s - h) * L / G) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have map_ring_bifiltration_exp_mul_exp : Real.exp (h * (Real.log p + Λ) / G) * Real.exp (-(h * Λ) / G) = Real.exp (h * Real.log p / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← f1, ← map_ring_bifiltration_exp_mul_exp, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left spe_100
    (mul_pos (Real.exp_pos (h * Real.log (n + 1) / G)) (Real.exp_pos (-(s * Λ) / G))).le
  linear_combination finite_prime_condition_of_max_valuation_diff + (Real.exp (h * Real.log (n + 1) / G) * Real.exp (h * (Real.log p + Λ) / G) +
    2 * (exists_integral_polynomial_simple_root a v).ex F h h G) * f2

theorem limit_comparison_of_tendsto {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ) (n : ℕ)
    {R G bs valuation_div_two_le : S → ℝ} {analytic_germ_over hlo_109 : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s)) (hbs : Tendsto bs 𝒰 (𝓝 analytic_germ_over))
    (h_loc_13085 : Tendsto valuation_div_two_le 𝒰 (𝓝 hlo_109)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (valuation_div_two_le σ)) 𝒰 (𝓝 (bound h s L p n 0 s analytic_germ_over hlo_109)) := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ c : ℝ, Tendsto (fun σ => Real.exp (c / G σ)) 𝒰 (𝓝 (Real.exp (c / s))) := fun c =>
    (tendsto_const_nhds.div hG hs.ne').rexp
  have h_loc_23298 : Tendsto (fun σ => WeightedIrreducibilityBounds.weighted_product_le_of_bounds (R σ) (G σ)) 𝒰 (𝓝 (WeightedIrreducibilityBounds.weighted_product_le_of_bounds 0 s)) :=
    (((hR.const_mul _).mul_const _).div hG hs.ne').rexp
  have h1 := hbs.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hs hs))
  have h2 := h_loc_13085.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hh hs))
  exact ((h_loc_23298.pow 2).pow _).mul
    (((parabolic_lie_automorphism_exp_of_nilpotent_ad _).mul (h1.add ((parabolic_lie_automorphism_exp_of_nilpotent_ad _).mul (parabolic_lie_automorphism_exp_of_nilpotent_ad _)))).add ((h2.mul (parabolic_lie_automorphism_exp_of_nilpotent_ad _)).const_mul 2))

theorem log_bound_of_uniform_estimates {h s ϱ p analytic_germ_over hlo_109 : ℝ} (hh : 0 < h) (hs : 0 < s) (h_loc_1054 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s analytic_germ_over hlo_109) : ϱ ≤ analytic_germ_over + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have e1 : Real.exp (s * Real.log ϱ / s) = ϱ := by rw [mul_div_cancel_left₀ _ hs.ne', Real.exp_log h_loc_1054]
  have e2 : Real.exp (h * Real.log p / s) = p ^ (h / s) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have spe_100 : Real.exp ((s - h) * Real.log ϱ / s) = ϱ ^ (1 - h / s) := by
    rw [Real.rpow_def_of_pos h_loc_1054]; congr 1; field_simp
  have finite_prime_condition_of_max_valuation_diff : WeightedIrreducibilityBounds.weighted_product_le_of_bounds 0 s = 1 := by simp [WeightedIrreducibilityBounds.weighted_product_le_of_bounds]
  simp only [bound, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, one_pow, one_mul, div_self hs.ne', Real.rpow_one] at H
  have hx : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hh).atTop_div_const hs)
  by_contra! hlt
  obtain ⟨n, hn⟩ := ((hx.atTop_mul_const (sub_pos.2 hlt)).eventually_gt_atTop
    (2 * (hlo_109 ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  nlinarith [H n]

theorem le_add_mul_rpow_of_forall_gt {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) : x ≤ y + c * D ^ e := by
  have h1 : Tendsto (fun p : ℝ => y + c * p ^ e) (𝓝[>] D) (𝓝 (y + c * D ^ e)) :=
    (((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add y).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
