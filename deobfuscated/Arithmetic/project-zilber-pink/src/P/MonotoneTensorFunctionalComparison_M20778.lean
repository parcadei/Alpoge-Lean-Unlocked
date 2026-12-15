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

private theorem monotone_tensor_functional_comparison {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y₁ Y₂ : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ} {F : MonotoneTensorFunctional Λ} (hF : F.integral_growth_condition_1)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) {a β : ℕ}
    (h : tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding S (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic a T₁) (exists_uniform_valuation_bound_of_is_algebraic β T₂))) :
    F.val (is_term_eval_section S id) ≤ a * F.val (is_term_eval_section T₁ id) + β * F.val (is_term_eval_section T₂ id) := by
  refine (MonotoneTensorFunctional.dist_le_of_observable_family_close.le' hF ((h₁.1.exists_uniform_valuation_bound_of_is_algebraic a).exists_bounded_integer_kernel_generators (h₂.1.exists_uniform_valuation_bound_of_is_algebraic β))
    (siegel_product_ne_zero (siegel_pow_ne_zero h₁.2 a) (siegel_pow_ne_zero h₂.2 β)) h id).trans ?_
  exact (F.mat_101 _ _ id).trans_eq (by rw [F.pow, F.pow])

private theorem log_comparison_bound {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ}
    {ε e b c : ℝ} {L : Fin 3 → (MarkedLabel → Q) → ℚ} (hL : MatrixSplittingConditions L e b)
    (hlo_101 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hb : finite_ball_tensor_functional_bound ε m q) (hm : 0 < m) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (hβ : comparison_value ε m q (ρ + 2) + 1 ≤ β) (F : Flat)
    (hF : F.integral_growth_condition_1)
    (hc₁ : ∀ D : (MarkedLabel → Q) → ℚ,
      (F.exi_108 ball_block_equiv).val (is_term_eval_section (eli_100 m D) id) ≤ F.val (is_term_eval_section D marked_block_equiv) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u →
      (F.exi_108 ball_block_equiv).val (is_term_eval_section (affine_relation_bifiltration_transfer (finite_ball_pairs_1 m) ball_pair_distance u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (is_term_eval_section (L 0) marked_block_equiv) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, h_loc_20039, hD0, h_loc_17076⟩ := exists_integral_of_interval_pairing (L 0)
  have h₁ : Integral (eli_100 m D) ∧ eli_100 m D ≠ 0 := ⟨integral_elimination_iterate h_loc_20039, elimination_iterate_ne_zero hm hD0⟩
  have h := monotone_tensor_functional_comparison (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 hF ball_block_equiv) h₁
    ⟨integral_affine_transfer, affine_transfer_ne_zero (finite_ball_pairs_nonempty hm)⟩ (comparison_value_of_integral_tensors hL hlo_101
      (fun _ _ hh p G => geodesic_tensor_case_analysis hb hm hh hε hu L (fun G y => (h_loc_17076 _ G y).ge) p G) h₁
      ⟨integral_affine_transfer, affine_transfer_ne_zero (finite_ball_pairs_nonempty hm)⟩ hε hm hβ)
  have h0 := common_source_section_eval (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h0
  have h3 :=
    mul_le_mul_of_nonneg_left ((hc₁ D).trans_eq (by rw [h_loc_17076])) (Nat.cast_nonneg (2 * m + 1))
  have h4 :=
    mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) (Nat.cast_nonneg β)
  push_cast at h h0 h3 ⊢
  linarith

theorem exists_marked_weight_approximation (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ,
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.integral_growth_condition_1 →
      ∀ (D : (MarkedLabel → Q) → ℚ) (Z : (MarkedLabel → Q) → ℤ),
      (∀ z, |(marked_label_weight_1 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (is_term_eval_section D marked_block_equiv) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set ε' := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, h_le_2842⟩ := ((eventually_residue_multiplicity_bound hε'0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := exists_uniform_flat_bound hm
  have hr := comparison_value_nonneg (m := m) (q := q) hε'0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈comparison_value ε' m q (ρ + 2) + 1⌉₊
  have h_loc_2926 : (β : ℝ) ≤ comparison_value ε' m q (ρ + 2) + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ comparison_value ε' m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / ε') ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  have h_le_3344 : 2 ≤ Fintype.card Q :=
    le_trans (by have := Nat.one_le_pow (ρ + 2) 3 (by norm_num); omega) (le_of_max_le_left hQ)
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have h_loc_16318 : (1 : ℝ) ≤ Fintype.card Q := Nat.one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le h_loc_16318)).2
    ((Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hε'0).1 ((le_max_left _ _).trans hML)
  have hS := marked_weight_approximation_bound h_le_3344 hE fun z => (hD z).trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h_loc_16318 (Nat.le_ceil K))
  have hV := log_comparison_bound (ρ := ρ) (β := β) hS (exponent_le_sum_exponent_of_injective (by exact_mod_cast le_of_max_le_left hQ))
    hb hm hε'0.le hu (Nat.le_ceil _) F hF (fun D => (hc F).1 Q D) (hc F).2
  rw [derivation_minor_term, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  have h7 := (div_le_iff₀ hε).1 (Nat.ceil_le.1 h_le_2842)
  set L := Real.log (Fintype.card Q)
  have h_lt_325 : 0 ≤ L := Real.log_natCast_nonneg _
  have hlo_156 : 10 * ε' * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by rw [hε']; field_simp
  have h_loc_21710 := mul_le_mul_of_nonneg_right h_loc_2926 h_lt_325
  unfold comparison_value at h_loc_21710
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 h7) h_lt_325, mul_nonneg hε.le h_lt_325]

end Ari_102
