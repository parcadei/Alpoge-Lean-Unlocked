module

public import P.LogCardFinFun_M03078
public import P.AffineRelationBifiltrationTransfer_M27731
public import P.TensorGrowthSum_M00329
public import P.ExistsRationalShiftDiagonal_M80313
import P.ExistsDiscriminantLogBound_M83770
import P.ExponentLeSumExponentOfInjective_M35160

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2 IndexedSum

private theorem monotone_tensor_functional_comparison {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : MonotoneTensorFunctional Λ} (hF : F.integral_growth_condition_1) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding S (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic a T₁) (exists_uniform_valuation_bound_of_is_algebraic β T₂))) :
    F.val (is_term_eval_section S id) ≤ a * F.val (is_term_eval_section T₁ id) + β * F.val (is_term_eval_section T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (MonotoneTensorFunctional.dist_le_of_observable_family_close.le' hF ((h₁.1.exists_uniform_valuation_bound_of_is_algebraic _).exists_bounded_integer_kernel_generators (h₂.1.exists_uniform_valuation_bound_of_is_algebraic _)) (siegel_product_ne_zero (siegel_pow_ne_zero h₁.2 _) (siegel_pow_ne_zero h₂.2 _)) h id).trans
    (F.mat_101 ..)

private theorem log_comparison_bound {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (MarkedLabel → Q) → ℚ} (hL : MatrixSplittingConditions L e b) (hlo_101 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : finite_ball_tensor_functional_bound ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : comparison_value ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.integral_growth_condition_1)
    (hc₁ : ∀ D : (MarkedLabel → Q) → ℚ, (F.exi_108 ball_block_equiv).val (is_term_eval_section (eli_100 m D) id) ≤ F.val (is_term_eval_section D marked_block_equiv) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.exi_108 ball_block_equiv).val (is_term_eval_section (affine_relation_bifiltration_transfer (finite_ball_pairs_1 m) ball_pair_distance u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (is_term_eval_section (L 0) marked_block_equiv) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := exists_integral_of_interval_pairing (L 0)
  have h₁ : Integral (eli_100 m D) ∧ eli_100 m D ≠ 0 := ⟨integral_elimination_iterate hint, elimination_iterate_ne_zero hm hD0⟩
  have h₂ := And.intro (integral_affine_transfer (E := finite_ball_pairs_1 m) (len := ball_pair_distance) (ρ := Real.log (Fintype.card Q)))
    (affine_transfer_ne_zero (len := ball_pair_distance) (ρ := Real.log (Fintype.card Q)) (finite_ball_pairs_nonempty hm))
  have hle := comparison_value_of_integral_tensors hL hlo_101 (fun h k hh => geodesic_tensor_case_analysis hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have com_102 := monotone_tensor_functional_comparison (F := F.exi_108 ball_block_equiv) (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 hF ball_block_equiv) h₁ h₂ hle
  have hei_109 := common_source_section_eval (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hei_109
  push_cast at *
  linarith

theorem exists_marked_weight_approximation (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.integral_growth_condition_1 → ∀ (D : (MarkedLabel → Q) → ℚ) (Z : (MarkedLabel → Q) → ℤ),
      (∀ z, |(marked_label_weight_1 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (is_term_eval_section D marked_block_equiv) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, h_arg_3298⟩ := ((eventually_residue_multiplicity_bound hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := exists_uniform_flat_bound hm
  set β := ⌈comparison_value ε' m q (ρ + 2) + 1⌉₊
  have exh_100 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((exh_100.eventually_ge_atTop (Real.log 2 / ε')).and (exh_100.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, h_loc_19636, hconst⟩ := hq₀ _ hQ
  have h_le_3344 : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans h_le_3344) (Nat.le_ceil K)
  have key := log_comparison_bound (marked_weight_approximation_bound h_le_3344 hE hD') (exponent_le_sum_exponent_of_injective (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 h_loc_19636) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have analytic_norm_bound_eq : F.val (is_term_eval_section (derivation_minor_term D Z 0) marked_block_equiv) = F.val (is_term_eval_section D marked_block_equiv) := F.smul two_ne_zero D marked_block_equiv
  have h_loc_16958 : comparison_value ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [comparison_value, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ comparison_value ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (comparison_value_nonneg hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [analytic_norm_bound_eq, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 h_arg_3298) hu
  rw [h_loc_16958] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end Ari_102
