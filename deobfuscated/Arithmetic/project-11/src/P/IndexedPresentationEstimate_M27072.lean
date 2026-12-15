import P.HeightZero_M64744

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module w_arith.D

private def ProjectiveImageCriterion.indexed_presentation_estimate {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (M : ProjectiveImageCriterion K δ Λ)
    (h : Λ ≤ Λ') :
    ProjectiveImageCriterion K δ Λ' where
  __ := M
  sized := by
    have w : ∀ {P : (𝓞 K)[X][X]} {n : ℕ}, Sized_1 P n Λ → Sized_1 P n Λ' :=
      fun hP => ⟨hP.1, fun k => ⟨(hP.2 k).1, fun j => ((hP.2 k).2 j).trans h⟩⟩
    exact ⟨w M.sized.1, w M.sized.2.1, w M.sized.2.2.1, w M.sized.2.2.2⟩

private theorem auxiliary_index_card_le (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    5 * ((δ : ℝ) + 2) ^ 9 * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1) ≤
        ((δ : ℝ) * d + 2) ^ 14 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 1 ≤ H + 1 := by linarith
  have ha : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
  have hL : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1 ≤ 3 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h1 : 1 ≤ (d : ℝ) * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
      have : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ d * ((δ : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    have h2 : (d : ℝ) * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by gcongr
    nlinarith
  have hb : (δ : ℝ) + 2 ≤ (δ : ℝ) * d + 2 := by nlinarith
  have h_mem_2364 : 15 * (d : ℝ) ≤ ((δ : ℝ) * d + 2) ^ 3 := by
    have h1 : (d : ℝ) + 2 ≤ (δ : ℝ) * d + 2 := by nlinarith
    have h2 : ((d : ℝ) + 2) ^ 3 ≤ ((δ : ℝ) * d + 2) ^ 3 := by gcongr
    nlinarith [sq_nonneg (d : ℝ)]
  have h_loc_5274 : ((δ : ℝ) + 2) ^ 11 ≤ ((δ : ℝ) * d + 2) ^ 11 := by gcongr
  calc 5 * ((δ : ℝ) + 2) ^ 9 * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1)
      ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1)) := by gcongr
    _ = (15 * d) * ((δ : ℝ) + 2) ^ 11 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * d + 2) ^ 3 * ((δ : ℝ) * d + 2) ^ 11 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * d + 2) ^ 14 * (H + 1) := by ring

theorem exponent_growth : exponent_growth_condition := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, G₀, hm, hG₀, -, h_loc_2879⟩ := exists_integral_multiple_log_bound G δ H hδ hH
  have h_ne_zero_173 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show AbcStatement_1.ht (0 : K) = 0 by simp [AbcStatement_1.ht, Height.logHeight₁_zero]] at h
  have hδ1 : 1 ≤ δ := (nat_degree_pos_of_large_height hG).trans_le ((iterated_nat_degree_le_total_degree_1 G).trans hδ)
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hL : 0 ≤ 2 * (finrank ℚ K : ℝ) * ((δ : ℝ) + 1) ^ 2 * (H + 1) :=
    mul_nonneg (by positivity) (by linarith)
  obtain ⟨M, Ω, _, _, C, y, g, hgen, commuting_matrix_polynomial_relation, hg2, h_loc_17065, h_mem_1423⟩ :=
    integral_multiple_height_bound δ K i G H hδ hG hH G₀ (m : K) (by exact_mod_cast hm.ne') hG₀ _ hL h_loc_2879
  exact ⟨M.indexed_presentation_estimate (auxiliary_index_card_le δ (finrank ℚ K) hδ1 hd H h_ne_zero_173), Ω, inferInstance, inferInstance, C, y, g,
      hgen, commuting_matrix_polynomial_relation, hg2,
    h_loc_17065, h_mem_1423⟩

end ExplicitBounds_1.NumberFieldPlaces_1
