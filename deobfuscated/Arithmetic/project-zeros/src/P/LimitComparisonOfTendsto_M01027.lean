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

theorem local_matrix_family_estimate (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    [Nonempty A] [Nonempty ρ] (a : ι → Moc_101 A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h)
    (hs : h ≤ s) (hR : 0 ≤ R) (ha : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p)
    (hc : c = 0) (hc' : c' = 0) {a' : ι ⊕ ρ → Moc_101 A} (ha' : ∀ j, (extend_valuation_family ρ a j).labelled_configuration_relation (a' j))
    (hY : (homogeneous_zero_of_linear_tests h (subset_index_embedding ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤
      (homogeneous_zero_of_linear_tests h (subset_index_embedding ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c') a v).ex F s)
        ((homogeneous_zero_of_linear_tests h (subset_index_embedding ρ A c) a v).ex F h) := by
  subst hc hc'
  have hs0 : 0 < s := hh.trans_le hs
  have hne_106 : 0 < G := by nlinarith [Real.pi_pos]
  have wed_100 : ∀ t, 0 < t → (exists_integral_polynomial_simple_root a v).ex F h t G = Real.exp (t * Real.log (Fintype.card A) / G) *
      (homogeneous_zero_of_linear_tests t (subset_index_embedding ρ A 0) a v).ex F t ^ (t / G) := fun t ht => by
    rw [exponential_card_factor t a v F rfl ht, le_antisymm (WeightedIrreducibilityBounds.ex_le_of_subsingleton F _ h t t hne_106)
      (WeightedIrreducibilityBounds.ex_le_of_subsingleton F _ t h t hne_106)]
    simp only [WeightedIrreducibilityBounds.ex]
    rw [FiniteVariableFamily.exponent_change_divisor F ht hne_106, Real.mul_rpow (Real.exp_pos _).le (FiniteVariableFamily.ex_nonneg _ _ _),
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    have : t * Real.log (Fintype.card A) / G + -(t * Real.log (Fintype.card A)) / t * (t / G) = 0 :=
      by field_simp; ring
    rw [this, Real.exp_zero, one_mul]
  have hg : (product_valuation_bounds a v).ex F h h h ≤ ((product_valuation_bounds a v).fg_adjoin_and_is_transcendence_basis .inl).ex F h h h +
      Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) := by
    have ite_101 := (matrix_configuration_congr (s := h) (b := subset_index_embedding ρ A 0) (fun k => Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _) ha'
      (Matrix.fromCols v 1)).ex_le_exp_mul F hh
    rw [exponential_card_factor h _ _ F rfl hh, exponential_card_factor h _ _ F rfl hh] at ite_101 hY
    have e1 : Real.exp (-(h * Real.log (Fintype.card A)) / h) *
        Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) = p := by
      rw [← Real.exp_add, neg_div, mul_div_cancel_left₀ _ hh.ne', mul_div_cancel_left₀ _ hh.ne',
        add_comm (Real.log p), neg_add_cancel_left, Real.exp_log hp]
    refine ((augmented_matrix_family_finite h a v h).ex_le_exp_mul F hh).trans (le_of_mul_le_mul_left ?_
      (Real.exp_pos (-(h * Real.log (Fintype.card A)) / h)))
    rw [mul_add, e1]
    exact ite_101.trans hY
  have st := WeightedIrreducibilityBounds.exp_bound_of_based_comparison (based_comparison_family_product_valuation_bounds a v) hg hh hs hR
    (fun l => ((a l.1).norm_component_le_bound l.2).trans (ha l.1)) hG n
  rw [left_component_eq_simple_root, Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    wed_100 s hs0, wed_100 h hh] at st
  unfold bound
  generalize Real.log (Fintype.card ρ : ℝ) = L at st ⊢
  generalize Real.log (Fintype.card A : ℝ) = Λ at st
  have e : ∀ x y, Real.exp ((x + y) / G) = Real.exp (x / G) * Real.exp (y / G) := fun x y => by
    rw [add_div, Real.exp_add]
  have h4 : Real.exp (s * Λ / G) = Real.exp (h * Λ / G) * Real.exp ((s - h) * Λ / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add s, mul_add h, mul_add (s - h), e, e, e, h4] at st
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.exp (h * Λ / G) *
    Real.exp ((s - h) * Λ / G))
  convert st using 1 <;> ring

theorem limit_comparison_of_tendsto {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ)
    (n : ℕ) {R G bs valuation_div_two_le : S → ℝ} {analytic_germ_over hlo_109 : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s))
    (hbs : Tendsto bs 𝒰 (𝓝 analytic_germ_over)) (h_loc_13085 : Tendsto valuation_div_two_le 𝒰 (𝓝 hlo_109)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (valuation_div_two_le σ)) 𝒰
      (𝓝 (bound h s L p n 0 s analytic_germ_over hlo_109)) := by
  have e : ∀ x : ℝ, Tendsto (fun σ => x / G σ) 𝒰 (𝓝 (x / s)) := fun x =>
    tendsto_const_nhds.div hG hs.ne'
  exact ((((hR.const_mul Real.pi).mul_const (Real.log 2)).div hG hs.ne').rexp.pow 2 |>.pow _).mul
    (((e _).rexp.mul ((hbs.rpow (e s) (.inr (div_pos hs hs))).add ((e _).rexp.mul (e _).rexp))).add
      (((h_loc_13085.rpow (e h) (.inr (div_pos hh hs))).mul (e _).rexp).const_mul 2))

theorem log_bound_of_uniform_estimates {h s ϱ p analytic_germ_over hlo_109 : ℝ} (hh : 0 < h) (hs : 0 < s) (h_loc_1054 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s analytic_germ_over hlo_109) : ϱ ≤ analytic_germ_over + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have k : ∀ {y : ℝ}, 0 < y → ∀ x, Real.exp (x * Real.log y / s) = y ^ (x / s) := fun hy x => by
    rw [Real.rpow_def_of_pos hy]; congr 1; ring
  have q : (s - h) / s = 1 - h / s := by field_simp
  by_contra hlt
  have X : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <| ((Real.tendsto_log_atTop.comp <|
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hh
      |>.atTop_div_const hs)
  obtain ⟨n, hn⟩ := ((X.atTop_mul_const (sub_pos.2 (not_le.1 hlt))).eventually_gt_atTop
    (2 * (hlo_109 ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  have := H n
  simp only [bound, WeightedIrreducibilityBounds.weighted_product_le_of_bounds, mul_zero, zero_mul, zero_div, Real.exp_zero, one_pow, one_mul, k h_loc_1054,
    k hp, div_self hs.ne', Real.rpow_one, q] at this
  linarith

theorem le_add_mul_rpow_of_forall_gt {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) :
    x ≤ y + c * D ^ e :=
  ge_of_tendsto ((((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add
    y).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] D) _)
    (eventually_nhdsWithin_of_forall fun p hp => H p hp)

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
