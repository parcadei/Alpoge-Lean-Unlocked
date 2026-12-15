module

public import P.PolynomialListSizeBounds_M65761
public import P.GaloisFieldMeasureCondition_M09036
public import P.GaloisIndexStepSpec_M77663
public import P.WeightBoundOfPointwiseLe_M11702
public import P.DistPairedCoordinates_M98918
public import P.ExistsDerivationOverAlgebraicExtension_M42796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : BlowupSequenceOpenCover L)

theorem sum_over_polynomial_slices {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → PolynomialListBounds L} {n m F : ℕ} {Λ : ℝ}
    (h : E.PolynomialListSizeBounds f n m F Λ) (g : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℕ → ℝ) :
    ∑ a, ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, ∑ l ∈ Finset.range (f a τ j), g (E.galois_index_step (τ, j)) (E.measure_index j) l =
      ∑ V ∈ E.configuration_weight_sum, ∑ k ∈ Finset.range (E.conjugate_index V), ∑ l ∈ Finset.range (E.galois_polynomial_bound (combine_polynomial_list_bounds f) V k), g V k l := by
  classical
  have h_le_2714 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ,
      ∑ a, ∑ l ∈ Finset.range (f a x.1 x.2), g (E.galois_index_step x) (E.measure_index x.2) l =
        ∑ l ∈ Finset.range (combine_polynomial_list_bounds f x.1 x.2), g (E.galois_index_step x) (E.measure_index x.2) l := by
    intro x
    by_cases h0 : ∀ a, f a x.1 x.2 = 0
    · simp [combine_polynomial_list_bounds, h0]
    · push_neg at h0
      obtain ⟨a₀, ha₀⟩ := h0
      have hz : ∀ b, b ≠ a₀ → f b x.1 x.2 = 0 := fun b hb => (h.disjoint b a₀ hb x.1 x.2).resolve_right ha₀
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [hz b hb]; simp) (by simp)]
      have hs : combine_polynomial_list_bounds f x.1 x.2 = f a₀ x.1 x.2 :=
        Finset.sum_eq_single a₀ (fun b _ hb => hz b hb) (by simp)
      rw [hs]
  have e1 : ∑ a, ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, ∑ l ∈ Finset.range (f a τ j), g (E.galois_index_step (τ, j)) (E.measure_index j) l =
      ∑ x ∈ Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial,
        ∑ l ∈ Finset.range (combine_polynomial_list_bounds f x.1 x.2), g (E.galois_index_step x) (E.measure_index x.2) l := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => h_le_2714 (τ, j)
  rw [e1]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (L ≃ₐ[ℚ] L) × ℕ => (⟨E.galois_index_step x, E.measure_index x.2⟩ : Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ))
    (fun p : (Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ) => E.base_change_coordinate_map p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx2 : x.2 < E.preserves_product_and_polynomial := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    exact ⟨Finset.mem_image_of_mem _ hx, (E.galois_index_step_spec x hx2).2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact (E.base_change_coordinate_spec hp.1 hp.2).2
  · intro x hx
    have hx2 : x.2 < E.preserves_product_and_polynomial := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    exact (E.galois_index_step_spec x hx2).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨V, k⟩ := p
    obtain ⟨hT, hlt⟩ := E.base_change_coordinate_spec hp.1 hp.2
    have h2 := E.galois_index_step_spec (E.base_change_coordinate_map V k) hlt
    rw [hT] at h2
    obtain ⟨h_loc_13632, h2b⟩ := h2
    have val_151 : k * E.m₁ ≤ V.2 := (Nat.le_div_iff_mul_le (by linarith [E.one_le_initial_index])).1
      (Nat.lt_succ_iff.1 hp.2)
    have valuation_condition_of_analytic_hypotheses : E.measure_index (E.base_change_coordinate_map V k).2 * E.m₁ ≤ V.2 :=
      (Nat.le_div_iff_mul_le (by linarith [E.one_le_initial_index])).1 (Nat.lt_succ_iff.1 h2b)
    have hsnd := congrArg Prod.snd h_loc_13632
    simp only [base_change_coordinate_map] at hsnd valuation_condition_of_analytic_hypotheses
    have hmul : E.measure_index (V.2 - k * E.m₁) * E.m₁ = k * E.m₁ := by omega
    have hk : E.measure_index (V.2 - k * E.m₁) = k :=
      Nat.eq_of_mul_eq_mul_right (by linarith [E.one_le_initial_index]) hmul
    simp only [base_change_coordinate_map, Sigma.mk.injEq, heq_eq_eq]
    exact ⟨hT, hk⟩
  · intro x hx
    have hx2 : x.2 < E.preserves_product_and_polynomial := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    obtain ⟨h1, h2⟩ := E.galois_index_step_spec x hx2
    simp only [galois_polynomial_bound, if_pos h2, h1]

theorem encoding_bounds_of_small_range (g : PolynomialListBounds L) {m q : ℕ} (hg : ∀ τ j, g τ j ≤ m) (h1 : 1 ≤ m) (h2 : m ≤ E.sc.n)
    (h3 : (m : ℝ) ≤ E.Z) (hq : SmallRangeSequence E.w E.sc m q) : E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem g) q := ⟨h1, h2, h3, NumberFieldMeasure_10.weight_bound_of_pointwise_le E hg, hq⟩

theorem relative_differential_of_arithmetic {m F q : ℕ} (h : E.arithmetic_parameter_condition_1 m (2 * F) q) : E.RelativeDifferentialPointData m F q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_468 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_loc_19922 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_468
  have hP : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨?_, ?_, h3⟩
  · have hu : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := pow_le_pow_right₀ h_loc_19922 (by norm_num)
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hu hy) h1
    · have : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hy (by positivity)
      linarith
  · calc E.P ^ F * E.Υ ^ 2 ≤ E.P ^ (2 * F) * E.Υ ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hP (by omega)) (Nat.pow_le_pow_right h_le_468 (by norm_num))
      _ ≤ q := h2

theorem conjugate_mono {g g' : PolynomialListBounds L} (h : ∀ τ j, g τ j ≤ g' τ j) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.conjugate_index_1 g V ≤ E.conjugate_index_1 g' V := by
  unfold conjugate_index_1
  exact Finset.sum_le_sum fun x _ => h x.1 x.2

theorem different_bound_zero_order (τ : L ≃ₐ[ℚ] L) (j q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) :
    E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j 0)) q X = 0 := by
  have h0 : E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j 0) = 0 := by
    funext τ' k μ
    simp [exists_multiple_of_eigenvalue_mem, galois_polynomial_bounds]
  rw [h0]
  exact E.ℛ.zero q X

theorem local_height_zero_2 : isi_100 (0 : E.w.W.M.F) = 0 := dist_self _

theorem pairing_zero_left_2 (x : E.S.X) : E.S.b 0 x = 0 := by
  simp only [EquivariantResidueModel.b, EquivariantResidueModel.exists_alg_closed_valuation_extension, Place_1.b, MetricCone.smul_zero_1]
  exact Ari_102.Had_100.constant_matrix_entry_zero _ _

theorem arithmetic_measure_bounds {ι : Type} [Fintype ι] (κ : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.preserves_product_and_polynomial ≤ E.Z ^ (κ + 2) ∧
      (E.configuration_weight_sum.card : ℝ) ≤ E.Z ^ 2 ∧ 0 ≤ E.arithmetic_measure_constant ∧ E.arithmetic_measure_constant ≤ 1 := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_loc_19729 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    have hc : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
      rw [E.w.card_eq_finrank_1, ← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [hc]
    have hP2 : (2 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (le_trans (by norm_num) E.five_le_of_matrix_bound)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    calc ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := h2
      _ ≤ (E.P : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have h_loc_8746 : (E.preserves_product_and_polynomial : ℝ) ≤ E.Z := by
    have hK : (E.preserves_product_and_polynomial : ℝ) ≤ E.g.K := by
      rw [E.canonical_order_change_frame]
      push_cast
      have : (1 : ℝ) ≤ E.N₁ := by exact_mod_cast (le_trans (by norm_num) E.two_le_threshold)
      nlinarith [(Nat.cast_nonneg E.preserves_product_and_polynomial : (0 : ℝ) ≤ E.preserves_product_and_polynomial)]
    exact hK.trans E.filtration_mono
  have hη := E.g.inv_sq_pos
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Fintype.card ι : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * E.preserves_product_and_polynomial ≤ E.Z ^ κ * E.Z * E.Z := by
          gcongr
      _ = E.Z ^ (κ + 2) := by ring
  · classical
    calc (E.configuration_weight_sum.card : ℝ) ≤ ((Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial : Finset ((L ≃ₐ[ℚ] L) × ℕ)).card : ℝ) := by
          unfold configuration_weight_sum
          exact_mod_cast Finset.card_image_le
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.preserves_product_and_polynomial := by
          rw [Finset.card_product, Finset.card_univ, Finset.card_range]; push_cast; ring
      _ ≤ E.Z * E.Z := by gcongr
      _ = E.Z ^ 2 := by ring
  · unfold arithmetic_measure_constant
    nlinarith
  · unfold arithmetic_measure_constant
    nlinarith [E.mul_eta_le]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
