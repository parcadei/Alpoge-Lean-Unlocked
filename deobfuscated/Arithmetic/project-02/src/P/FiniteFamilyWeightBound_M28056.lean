import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem prime_test_weight_bound (hR : scaled_rounding_of_valuative_rank_one_bounds) (hG : finite_prime_family_condition_3) (hK' : prime_distribution_condition_13) (h_le_4187 : finite_prime_condition_6)
    (hB : separated_scale_invariance_and_permutation) (hD : lie_representation_approximation_bounds) {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ) (hK : K.Std)
    (hS : ValuativeRankOneBounds K dep τ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.type_a_weight_parity_condition y ∧ K.is_scale_bounded_sequence y ∧ K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep s t) y (K.eval_append_rename_right 60) 100 1 ∧
      A.D y ≤ K.affineHeight_1 a.irreducibility_scalar (G.wt dep s t) + K.eval_append_rename_right 60 * K.lam * K.J ∧ isi_100 y.exists_maximal_ideal_of_valuation ≤ K.Q * K.lam ∧
      A.prime_local_weight_1 a.q a.Λ y ≤ 2 * K.eval_append_rename_right 9 * K.lam * K.J := by
  have hN := hK.num
  have h_loc_8440 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).bounded_weight_comparison_1 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.re_quadratic_form_pos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.mul_pow_le_of_mul_le (by norm_num)
  obtain ⟨y, h_loc_4630, hrp, h_le_1509⟩ := hK' K hK a.F a.irreducibility_scalar (G.wt dep s t) a.finite_index_condition_3
    (fun α => (a.size α).1) h_loc_8440.card.2.2 hsum
  have extended_function_family : K.S.Inv_100 a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.irreducibility_scalar a.finite_index_condition_3 h_loc_8440.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have h_loc_6445 := (hD K hN a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep s t) (G.wt dep s t) y y (K.eval_append_rename_right 60) (K.eval_append_rename_right 60)
    100 100 1 1 extended_function_family hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.mul_pow_le_geometric_moment (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have h_loc_14881 : K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.eval_append_rename_right 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (h_le_4187 K hN a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))).mono _ y _ _ _ _ _ _ hrp (hN.weighted_valuation_bound (by norm_num))
      (by norm_num) (hN.one_le_q_pow 10)
  have h_loc_4271 := a.local_exponent_sum_sub_correction 1 s t y one_pos hst h_loc_14881
  simp only [Nat.cast_one, one_mul] at h_loc_4271
  have h_le_2297 : K.eval_append_rename_right 60 ≤ K.lam := (hN.weighted_valuation_bound (Nat.zero_le 60)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have homogeneous_pred : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.hundred_le_scale_1, hN.eventually_lambda_pos]
  have h_le_2450 : K.eval_append_rename_right 60 * K.lam * K.J ≤ K.eval_append_rename_right 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.weighted_valuation_bound (by norm_num)) hN.eventually_lambda_pos.le) hN.scale_j_pos.le
  refine ⟨y, hrp.1.1, h_loc_4630, hrp, h_le_1509, ?_, ?_⟩
  · have := (abs_le.1 h_loc_6445).2
    linarith
  · unfold MaskedCoefficientBounds.prime_local_weight_1
    linarith

theorem finite_family_weight_bound : core_reduction_3 := by
  intro hR hG hK' h_le_4187 hB hD h_arg_7523 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : FilteredNilpotentGenerators dep → ℝ≥0, ∃ y : A.M.F, A.type_a_weight_parity_condition y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.is_scale_bounded_sequence y ∧ K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep s t) y (K.eval_append_rename_right 60) 100 1 ∧
      A.D y ≤ K.affineHeight_1 a.irreducibility_scalar (G.wt dep s t) + K.eval_append_rename_right 60 * K.lam * K.J ∧ isi_100 y.exists_maximal_ideal_of_valuation ≤ K.Q * K.lam ∧
      A.prime_local_weight_1 a.q a.Λ y ≤ 2 * K.eval_append_rename_right 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := prime_test_weight_bound hR hG hK' h_le_4187 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (h_arg_7523 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : FilteredNilpotentGenerators dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.eval_append_rename_right 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.eval_append_rename_right 4 * K.J) ≤ A.projective_residue_value a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.one_le_eval_append_rename_right_of_le_sixty (i := 4) (by norm_num)
      linarith
  choose norm_kronecker_eq_mul h_le_3453 h_arg_89 h_arg_6442 using hl
  exact ⟨⟨x, norm_kronecker_eq_mul, hxf, hxr, fun s t b => ⟨h_le_3453 s t b, h_arg_89 s t b⟩, h_arg_6442⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
