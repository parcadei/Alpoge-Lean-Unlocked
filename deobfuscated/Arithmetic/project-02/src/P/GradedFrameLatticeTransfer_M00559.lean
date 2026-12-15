module
public import P.ExistsLtwoCoordinate_M27442
public import P.WeightedBasisMem_M18073

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

def WeightedBasisData.graded_frame_lattice_transfer (s : WeightedBasisData) (Q : ℝ) : ℝ :=
  Q * (((s.σ.eight_times_genus_sub_one * s.β.d : ℕ) : ℝ) ^ 2 * 2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) *
    ((((s.σ.eight_times_genus_sub_one * s.β.d : ℕ) : ℝ) * ((4 * s.j_invariant_height_bound : ℕ) : ℝ) + 1) *
      (2 * ((two_mul_sub_one_mul_pred s.σ.g 4 : ℕ) + 1) * Q) ^ (s.σ.eight_times_genus_sub_one * s.β.d - 1)))

theorem WeightedBasisData.lattice_transfer_exp_bound (s : WeightedBasisData) (c : ℝ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (c * x) → s.graded_frame_lattice_transfer Q ≤ Real.exp (c' * x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.eight_times_genus_sub_one * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n : ℝ) ^ 2 * 2 ^ n * (((n : ℝ) * ((4 * s.j_invariant_height_bound : ℕ) : ℝ) + 1) *
      (2 * ((two_mul_sub_one_mul_pred s.σ.g 4 : ℕ) + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + |c| * ((n - 1 + 1 : ℕ) : ℝ), add_nonneg hK0 (mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)), fun Q x hQ hx hQx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hQ' : Q ≤ Real.exp (|c| * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) hx0))
  have heq : s.graded_frame_lattice_transfer Q = K * Q ^ (n - 1 + 1) := by
    rw [WeightedBasisData.graded_frame_lattice_transfer, ← hn, hK, mul_pow]
    ring
  have h1 : K ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp K] : K ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (|c| * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc K * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((K + |c| * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) {f : chart_finite_index s.σ.g → X.K}

theorem weighted_lattice_basis_of_blocks (hT : FramePoleHypotheses) {Q : ℝ} {lam : chart_finite_index s.σ.g → ℝ}
    (hf : ∀ k : ValuationUnitChart s.σ.g, WeightedLatticeBasis (X.exists_etale_factorization_1 k.1) ((C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 k.1) k.1)
      ((C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {v : InfinitePlace X.F} {t : chart_finite_index s.σ.g → X.F} (exc_101 : ∀ i, t i ≠ 0) (ht : ∀ i, lam i ≤ v (t i))
    (ht' : ∀ i, v (t i) ≤ 2 * lam i) {A : ℕ} {computable_inv : X.F} (hq : ∀ i, v (computable_inv ^ A) * lam i ≤ 1) {z : X.F} {B : ℝ}
    {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} (hpos : 0 < lam ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩)
    (hB : v z * s.graded_frame_lattice_transfer Q ≤ B * lam ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩) :
    ∃ T : MarkedLineFamily s, C.InfinitePlaceLineBounds f T (T.eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) computable_inv) z pivot v B := by
  classical
  have h_mem_2149 : ∀ i, f i ∈ X.exists_etale_factorization_1 i.1.1 := fun i => by
    rw [← (hf i.1).span_eq]
    exact Submodule.subset_span ⟨i.2, rfl⟩
  obtain ⟨c, γ, i, M, hc, hM, hMb⟩ := LocalFrameFamily.exists_matrix_with_exponents (C.genus_height_bound_3 hT 4)
    (hf (ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le)) (v := v) (t := fun a => t ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩)
    (fun a => exc_101 _) (fun a => ht' _)
  obtain ⟨T, hTi, h_le_1198, h_mem_1944, hme_102, h_arg_6255, h_loc_17865⟩ := MarkedLineFamily.weighted_index_sum_bound (s := s) true false
    (L := support_index_locus (C.infinite_place_support v)) (c := c) (fun l => (hc l).1) (fun l => (hc l).2.1)
    (i := i) (fun l => (hc l).2.2.trans s.pair_weight_lower_bound.1)
  refine ⟨T, ⟨hTi, fun η hη c' => ?_, ?_⟩⟩
  · rw [h_mem_1944] at hη
    have hr : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(Nat.cast_nonneg s.β.r : (0 : ℝ) ≤ s.β.r)])
    rcases c' with j | b
    · have aev_102 : v (T.eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) computable_inv (.inl j)) * lam j ≤ 1 := by
        simp only [MarkedLineFamily.eval_weighted_homogeneous_scale, hTi, ite_true]
        split_ifs
        · rw [map_inv₀, inv_mul_le_iff₀ (v.pos_iff.2 (exc_101 j)), mul_one]
          exact ht j
        · exact hq j
      have hnorm : (C.valuation_comparison_of_linear_forms η).valued_linear_size v s.unimodular_tuple_pair_height_weight (C.transformed_coordinate_bound f η (.inl j)) ≤ lam j :=
        ((C.presentation_relation hT).frame_size_le_norm (k := j.1.1) hη (f j)).trans ((hf j.1).norm_le v j.2)
      rw [Frame.valued_linear_size_smul]
      calc _ ≤ v (T.eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) computable_inv (.inl j)) * lam j :=
            mul_le_mul_of_nonneg_left hnorm (AbsoluteValue.nonneg _ _)
        _ ≤ 1 := aev_102
        _ ≤ _ := hr
    cases b
    · have h0 : T.eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) computable_inv (.inr false) = 0 := by simp [MarkedLineFamily.eval_weighted_homogeneous_scale, h_le_1198]
      rw [h0, Frame.valued_linear_size_smul, map_zero, zero_mul]
      positivity
    · simp only [MarkedLineFamily.eval_weighted_homogeneous_scale, one_smul]
      exact C.frame_pole_linear_size_le hη _
  · have aev_102 : ∀ a, T.eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) computable_inv (s.weighted_basis_entry a) =
        (t ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩)⁻¹ := fun a => by
      simp [MarkedLineFamily.eval_weighted_homogeneous_scale, hTi, ValuationUnitChart.exists_admissible_scale_index]
    have h_loc_21243 : (Matrix.of fun l a => ((C.valuation_comparison_of_linear_forms (T.line l)).polynomial_of_adjoin_element
        ((C.valuation_comparison_of_linear_forms (T.line l)).triv 4 (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) *
          ∏ c', (T.eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) computable_inv c' • C.transformed_coordinate_bound f (T.line l) c') ^ (T.exists_polynomial_gl_curve_of_nilpotent l c' : ℕ))).coeff
            (T.index l)) =
        Matrix.of fun l a => (C.valuation_comparison_of_linear_forms (c l)).frame_monomial_coefficient 4
          (fun a => (t ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩)⁻¹ • f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) (γ l) (i l)
          (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) := by
      ext l a
      simp only [Matrix.of_apply]
      rw [h_loc_17865 X.K (fun c' => T.eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) computable_inv c' • C.transformed_coordinate_bound f (T.line l) c') l, h_arg_6255 l, hme_102]
      simp only [aev_102, Frame.frame_monomial_coefficient, LocalPolynomialData.transformed_coordinate_bound, map_smul]
      rfl
    obtain ⟨N, hN, hNM⟩ := C.marked_line_matrix_relation h_mem_2149 T
      (fun a => by rw [aev_102]; exact inv_ne_zero (exc_101 _)) (h_loc_21243 ▸ hM)
    refine ⟨N, hN, fun j => ?_⟩
    rw [mul_assoc, hNM, map_mul]
    have hd : v (M pivot j) * lam ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩ ≤ s.graded_frame_lattice_transfer Q := hMb pivot j
    refine le_of_mul_le_mul_right ?_ hpos
    calc v z * v (M pivot j) * lam ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩
        = v z * (v (M pivot j) * lam ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩) := mul_assoc _ _ _
      _ ≤ v z * s.graded_frame_lattice_transfer Q := mul_le_mul_of_nonneg_left hd (apply_nonneg v z)
      _ ≤ _ := hB

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
