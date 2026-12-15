module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.SubmoduleLeOfPrimeScale_M71765
public import P.GaloisPowerSeriesBound_M56326
public import P.BoundedGaloisParameterEstimate_M31280
public import P.ExistsDensityGluingExponent_M69556
public import P.ResidueSpecializationMatrixCondition_M51252
public import P.RealSliceIndicatorApply_M49258
public import P.CardAutMulDegreeLeSq_M22941

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticMeasureComparison

open Classical in
def galois_prime_sum_parameters (τ : L ≃ₐ[ℚ] L) (i F : ℕ) : PrimeSumParameters_1 L :=
  fun τ' j k => if τ' = τ ∧ j = i ∧ k < F then 1 else 0

theorem coordinate_indicator_apply (τ : L ≃ₐ[ℚ] L) (i F k : ℕ) :
    ((galois_prime_sum_parameters τ i F τ i k : ℝ≥0) : ℝ) = if k < F then 1 else 0 := by
  unfold galois_prime_sum_parameters
  by_cases hk : k < F <;> simp [hk]

theorem eigenvalue_multiple_eq (E : BlowupSequenceOpenCover L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) :
    E.frame_vanishing_and_independence (galois_prime_sum_parameters τ i F) = E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i F) := by
  funext τ' k μ
  simp only [frame_vanishing_and_independence, exists_multiple_of_eigenvalue_mem, galois_prime_sum_parameters, galois_polynomial_bounds]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hk : k < F <;> simp [hk]
  · have h' : ¬ (τ' = τ ∧ j = i ∧ k < F) := fun h'' => h ⟨h''.1, h''.2.1⟩
    simp [h, h']

theorem sum_conjugate_indices_le {ι : Type*} (S : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ x ∈ S, g x ≤ n)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, g x ≠ 0 → g y ≠ 0 → x = y) : ∑ x ∈ S, g x ≤ n := by
  by_cases h : ∃ x ∈ S, g x ≠ 0
  · obtain ⟨x, hx, hgx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
      by_contra hgy
      exact hyx (h1 y hy x hx hgy hgx)]
    exact hg x hx
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem sum_range_sub_index (r : ℝ) (F : ℕ) :
    ∑ i ∈ Finset.range F, (r - i) = r * F - (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem relative_differential_of_arithmetic_condition (E : BlowupSequenceOpenCover L) {m r q : ℕ} (h : E.arithmetic_parameter_condition_1 m r q) : E.RelativeDifferentialPointData m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_468 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h_loc_19922 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_468
  refine ⟨?_, ?_, h3⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · calc E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_19922 (by norm_num)) hY
        _ ≤ q := h1
    · have h0 : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) 2)
      exact h0.trans (Nat.cast_nonneg q)
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ r * E.Υ ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_468 (by norm_num))
      _ ≤ q := h2

end ArithmeticMeasureComparison

open ArithmeticMeasureComparison NumberFieldDensity

theorem bounded_index_family_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (n r q : ℕ) [NeZero q] (f : PolynomialListBounds L) (t : ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      1 ≤ n → n ≤ r → (r : ℝ) ≤ E.Z → (∀ τ j, f τ j ≤ n) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.preserves_product_and_polynomial → y.2 < E.preserves_product_and_polynomial → f x.1 x.2 ≠ 0 → f y.1 y.2 ≠ 0 →
        E.galois_index_step x = E.galois_index_step y → x = y) →
      (∀ τ j, j < E.preserves_product_and_polynomial → f τ j ≠ 0 → (r : ℝ) * E.measure_scale_2 j ≤ t) → t ≤ E.g.β * E.Z →
      E.EncodingSizeBounds n (E.exists_multiple_of_eigenvalue_mem f) q → E.arithmetic_parameter_condition_1 n r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
          E.arithmetic_measure_constant * E.measure_scale_2 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem f) q X) (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))) := by
  intro k
  obtain ⟨k', c1, hc1⟩ := submodule_le_of_prime_scale hH (k + 3)
  obtain ⟨c2, nor_101⟩ := galois_power_series_bound hH k'
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3⟩ := bounded_galois_parameter_estimate hH (k + 1)
  obtain ⟨integer_ring_criterion_of_saturation, hlo_110⟩ := exists_density_gluing_exponent (L := L)
  refine ⟨max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation), ?_⟩
  intro E hE n r q _ f t X hn hnr h_linIndep_34 pairing_neg_left bounded_field_representation_one hei_109 ht h_loc_15316 h_le_8100 h_loc_1951 hX
  classical
  have number_field_polynomial_4 : E.AffineRelationSystem c1 := hE.mono (by omega)
  have double_block_equiv_1 : E.AffineRelationSystem c2 := hE.mono (by omega)
  have specialize_rename_eq_aeval : E.AffineRelationSystem curve_point_vanishing_of_fiber_hypotheses := hE.mono (by omega)
  have submodule_criterion_eq : E.AffineRelationSystem integer_ring_criterion_of_saturation := hE.mono (by omega)
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.beta_condition
  have h_loc_1851 : 0 ≤ E.g.β * E.Z := mul_nonneg hβ.le h_diff.le
  have h_le_4457 : r ≤ E.sc.n := by
    have := E.scale_identity
    exact_mod_cast h_linIndep_34.trans this
  have h_loc_6305 : (n : ℝ) ≤ E.Z := (Nat.cast_le.mpr hnr).trans h_linIndep_34
  have h_le_3635 : n ≤ E.sc.n := hnr.trans h_le_4457
  have hr1 : 1 ≤ r := hn.trans hnr
  have h_loc_19593 : (r : ℝ) ≤ E.Z ^ 3 := h_linIndep_34.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_loc_6083 := relative_differential_of_arithmetic_condition E h_le_8100
  have hmax : (max t 0).toNNReal = t.toNNReal := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
  obtain ⟨hvol, hdist⟩ := hlo_110 E submodule_criterion_eq n r q (max t 0) X hn h_linIndep_34 (le_max_right _ _) (max_le ht h_loc_1851) h_le_8100 hX
  rw [hmax] at hvol hdist
  obtain ⟨f', hf'⟩ : ∃ f' : PolynomialListBounds L, f' = fun τ j => if j < E.preserves_product_and_polynomial then f τ j else 0 := ⟨_, rfl⟩
  have h_mem_1036 : E.exists_multiple_of_eigenvalue_mem f' = E.exists_multiple_of_eigenvalue_mem f := by
    funext τ k μ
    simp only [exists_multiple_of_eigenvalue_mem, hf']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
  have h_le_7593 : ∀ τ j, f' τ j ≤ n := by
    intro τ j
    rw [hf']
    simp only
    split_ifs
    exacts [pairing_neg_left τ j, Nat.zero_le _]
  have h_ne_zero_519 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → x.2 < E.preserves_product_and_polynomial ∧ f x.1 x.2 ≠ 0 := by
    intro x hx
    rw [hf'] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · exact absurd rfl hx
  have h_loc_5636 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 →
      E.galois_index_step x = E.galois_index_step y → x = y := by
    intro x y hx hy hxy
    obtain ⟨hx1, hx2⟩ := h_ne_zero_519 x hx
    obtain ⟨hy1, hy2⟩ := h_ne_zero_519 y hy
    exact bounded_field_representation_one x y hx1 hy1 hx2 hy2 hxy
  have h_loc_18428 : ∀ V, E.conjugate_index_1 f' V ≤ r := by
    intro V
    unfold conjugate_index_1
    refine (sum_conjugate_indices_le _ _ n (fun x _ => h_le_7593 _ _) fun x hx y hy hfx hfy => ?_).trans hnr
    exact h_loc_5636 x y hfx hfy (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have h_loc_4263 : E.EncodingSizeBounds n (E.exists_multiple_of_eigenvalue_mem f') q := by
    rw [h_mem_1036]
    exact h_loc_15316
  have hsum := hc3 E specialize_rename_eq_aeval n r q f' X (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))) hn h_loc_19593 h_le_7593 h_loc_5636
    h_loc_18428 h_loc_4263 h_loc_6083 hX hvol hdist
  rw [h_mem_1036] at hsum
  have he : ∀ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
      E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f' τ j))) q X) (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))) =
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
      E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f τ j))) q X) (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))) := by
    intro τ
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf']
    simp only [if_pos (Finset.mem_range.mp hj)]
  simp only [he] at hsum
  have h_loc_8839 : ∀ τ, ∀ j ∈ Finset.range E.preserves_product_and_polynomial,
      E.arithmetic_measure_constant * E.measure_scale_2 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ (k + 3))⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f τ j))) q X)
          (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))) := by
    intro τ j hj
    have h_loc_17870 := Finset.mem_range.mp hj
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) E.g.inv_sq_pos.le)
    have h_lt_325 : 0 ≤ E.measure_scale_2 j := mul_nonneg hβ.le (Real.exp_pos _).le
    have h_le_1027 : E.g.β / E.sc.T ≤ E.measure_scale_2 j := by
      have h1 : E.g.β / E.sc.T ≤ E.g.β := div_le_self hβ.le (by linarith [E.sc.hundred_le_thirtieth_power])
      have h2 : E.g.β * 1 ≤ E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
        mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad hβ.le
      unfold measure_scale_2
      linarith
    have first_period_eq : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    have h_loc_6215 : t ≤ max t 0 := le_max_left _ _
    have h_le_6692 : max t 0 ≤ E.g.β * E.Z := max_le ht h_loc_1851
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => if i < r then max t 0 else 0 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i =>
        if f τ j = 0 then 0 else if i < r then ((r : ℝ) - i) * E.measure_scale_2 j else 0 := ⟨_, rfl⟩
    have hanti : Antitone σ := by
      intro a b hab
      rw [hσ]
      simp only
      split_ifs <;> first | exact le_rfl | exact first_period_eq | omega
    have h_iff_5 : ∀ i, σ i ≤ E.g.β * E.Z := by
      intro i
      rw [hσ]
      simp only
      split_ifs
      exacts [h_le_6692, h_loc_1851]
    have h_le_6533 : ∀ i, r ≤ i → σ i = 0 := by
      intro i hi
      rw [hσ]
      simp only
      rw [if_neg (by omega)]
    have hα0 : ∀ i, r ≤ i → α i = 0 := by
      intro i hi
      rw [hα]
      simp only
      split_ifs <;> first | rfl | omega
    have h_le_7214 : ∀ i, α i ≤ σ i := by
      intro i
      rw [hα, hσ]
      simp only
      by_cases h0 : f τ j = 0
      · simp only [h0, ↓reduceIte]
        split_ifs
        exacts [first_period_eq, le_rfl]
      · by_cases hi : i < r
        · simp only [h0, hi, ↓reduceIte]
          have hl := hei_109 τ j h_loc_17870 h0
          have h3 : ((r : ℝ) - i) * E.measure_scale_2 j ≤ r * E.measure_scale_2 j :=
            mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) h_lt_325
          linarith
        · simp [h0, hi]
    have h_loc_371 : ∀ i, α i - α (i + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ α i - α (i + 1) ∧ α i - α (i + 1) ≤ E.measure_scale_2 j) := by
      intro i
      rw [hα]
      simp only
      by_cases h0 : f τ j = 0
      · left
        simp [h0]
      · by_cases hi1 : i + 1 < r
        · have hi : i < r := by omega
          simp only [h0, hi, hi1, ↓reduceIte]
          right
          have h4 : ((r : ℝ) - i) * E.measure_scale_2 j - ((r : ℝ) - ((i + 1 : ℕ) : ℝ)) * E.measure_scale_2 j =
              E.measure_scale_2 j := by
            push_cast
            ring
          rw [h4]
          exact ⟨h_le_1027, le_rfl⟩
        · by_cases hi : i < r
          · have hri : (r : ℝ) - i = 1 := by
              have h5 : r = i + 1 := by omega
              rw [h5]
              push_cast
              ring
            simp only [h0, hi, hi1, ↓reduceIte]
            right
            rw [hri, one_mul, sub_zero]
            exact ⟨h_le_1027, le_rfl⟩
          · have h_le_6694 : ¬ i + 1 < r := by omega
            simp only [h0, hi, h_le_6694, ↓reduceIte]
            left
            ring
    have pri_108 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, galois_polynomial_bounds τ j (f τ j) x.1 x.2 ≠ 0 → x = (τ, j) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [galois_polynomial_bounds]
      rw [if_neg]
      intro h
      exact hc (Prod.ext h.1 h.2)
    have h_loc_1069 : E.EncodingSizeBounds n (E.frame_vanishing_and_independence (galois_prime_sum_parameters τ j (f τ j))) q := by
      rw [eigenvalue_multiple_eq]
      obtain ⟨h1, h2, h3, h4, h5⟩ := h_loc_15316
      exact ⟨h1, h2, h3, galois_polynomial_coordinate_bound E h4 τ j, h5⟩
    have h_loc_2931 : E.galois_weight_bound_1 n r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence (galois_prime_sum_parameters τ j (f τ j))) := by
      refine nor_101 E double_block_equiv_1 n r (galois_prime_sum_parameters τ j (f τ j)) (galois_polynomial_bounds τ j (f τ j)) hn h_loc_6305 h_le_3635 h_loc_19593 ?_ ?_ ?_ ?_
      · intro τ' j'
        simp only [galois_polynomial_bounds]
        split_ifs
        exacts [pairing_neg_left τ j, Nat.zero_le _]
      · rw [eigenvalue_multiple_eq]
        exact galois_polynomial_coordinate_bound E h_loc_15316.2.2.2.1 τ j
      · intro τ' j' μ
        exact (congrFun (congrFun (congrFun (eigenvalue_multiple_eq E τ j (f τ j)) τ') j') μ).le
      · intro V
        unfold conjugate_index_1
        refine sum_conjugate_indices_le _ _ r (fun x _ => ?_) fun x _ y _ hx hy => (pri_108 x hx).trans (pri_108 y hy).symm
        simp only [galois_polynomial_bounds]
        split_ifs
        exacts [(pairing_neg_left τ j).trans hnr, Nat.zero_le _]
    have key := hc1 E number_field_polynomial_4 n r r q σ α τ j (galois_prime_sum_parameters τ j (f τ j)) X hn hnr le_rfl h_linIndep_34 h_le_4457 h_loc_17870 hanti
      h_iff_5 h_le_6533 hα0 h_le_7214 h_loc_371 h_loc_1069 h_loc_2931 h_loc_6083 h_loc_1951 hX
    rw [eigenvalue_multiple_eq, hσ, residue_specialization_matrix_condition E hr1 t X] at key
    have com_102 : ∑ i ∈ Finset.range r, α i * ((galois_prime_sum_parameters τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
        E.measure_scale_2 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) := by
      by_cases h0 : f τ j = 0
      · rw [hα]
        simp [h0]
      · have hfr : f τ j ≤ r := (pairing_neg_left τ j).trans hnr
        rw [← Finset.sum_range_add_sum_Ico _ hfr]
        have h1 : ∑ i ∈ Finset.range (f τ j), α i * ((galois_prime_sum_parameters τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
            ∑ i ∈ Finset.range (f τ j), ((r : ℝ) - i) * E.measure_scale_2 j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          rw [hα, coordinate_indicator_apply]
          simp [h0, hi', show i < r by omega]
        have h2 : ∑ i ∈ Finset.Ico (f τ j) r, α i * ((galois_prime_sum_parameters τ j (f τ j) τ j i : ℝ≥0) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := (Finset.mem_Ico.mp hi).1
          rw [coordinate_indicator_apply]
          simp [show ¬ i < f τ j by omega]
        rw [h1, h2, add_zero, ← Finset.sum_mul, sum_range_sub_index]
        ring
    rw [com_102] at key
    linarith
  have h_loc_11782 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (hj : j ∈ Finset.range E.preserves_product_and_polynomial) => h_loc_8839 τ j hj
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    nsmul_eq_mul] at h_loc_11782
  have hcard := card_aut_mul_degree_le_sq E
  have hw : 0 ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg h_diff.le _))
  have hw1 : 0 ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg h_diff.le _))
  have e1 : (E.Z ^ (k + 3))⁻¹ * E.Z ^ 2 = (E.Z ^ (k + 1))⁻¹ := by
    field_simp
    ring
  have e2 : (E.Z ^ (k + 1))⁻¹ * E.Z = (E.Z ^ k)⁻¹ := by
    field_simp
    ring
  have h_le_335 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.preserves_product_and_polynomial * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.preserves_product_and_polynomial * (E.g.β * (E.Z ^ (k + 3))⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.preserves_product_and_polynomial) * (E.g.β * (E.Z ^ (k + 3))⁻¹) := by ring
      _ ≤ E.Z ^ 2 * (E.g.β * (E.Z ^ (k + 3))⁻¹) := mul_le_mul_of_nonneg_right hcard hw
      _ = E.g.β * ((E.Z ^ (k + 3))⁻¹ * E.Z ^ 2) := by ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [e1]
  have h_lt_179 : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.Z by linarith) hw1]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

