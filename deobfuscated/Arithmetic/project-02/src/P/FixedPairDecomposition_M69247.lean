import P.TranslatedThresholdFamily_M97857
import P.ExistsSimultaneousValuationWitness_M89388

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

structure FixedPairDecomposition (g n : ℕ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : NumberField F]
  [i₃ : Algebra F base_field]
  [i₄ : Field K]
  [i₅ : Algebra base_field K]
  [i₆ : IsCurveFunctionField base_field K]
  C : GaloisEquivariantPlaneData F K n
  prime_matrix_condition_of_siegel_geometry : prime_matrix_condition_of_siegel_geometry base_field K = g

attribute [instance] FixedPairDecomposition.i₁ FixedPairDecomposition.i₂ FixedPairDecomposition.i₃ FixedPairDecomposition.i₄ FixedPairDecomposition.i₅ FixedPairDecomposition.i₆

theorem factorial_abs_eq_one_of_le {v : AbsoluteValue base_field ℝ} (wed_100 : IsNonarchimedean v) {L N : ℕ} (h : L ≤ N)
    (h1 : v (N.factorial : base_field) = 1) : v (L.factorial : base_field) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have le (n : ℕ) : v (n : base_field) ≤ 1 := wed_100.apply_natCast_le_one_of_isNonarchimedean (by simp) (by simp)
  rw [hc, Nat.cast_mul, map_mul] at h1
  nlinarith [le L.factorial, le c, v.nonneg (L.factorial : base_field), v.nonneg (c : base_field)]

theorem integer_submodule_bound : residue_set_of_interpolation_and_comparison := by
  intro hp tendsto_coeff_sum_smul sp group_action_of_lie_data exi_145 bounded_relation_complexity_of_section_coordinate cl g n n₀ n₁ hg h₀ h₁
  suffices h : ∃ N : ℕ, ∀ c : FixedPairDecomposition g n, ∃ (L : ℕ) (X : Frame base_field c.K) (s : ℕ) (b : Fin s → base_field)
      (e : ∀ w, Fin (dim g w) → c.K), FunctionFieldFrameBounds g n₀ n₁ N L c.C.z X b e ∧ projective_point_field_condition c.C g n₀ n₁ N X b e N by
    obtain ⟨N, h⟩ := h
    exact ⟨N, N, N.cast_nonneg, fun F K _ _ _ _ _ _ C hC => h ⟨F, K, C, hC⟩⟩
  by_contra hc
  rw [not_exists] at hc
  choose c hc using fun N => not_forall.mp (hc N)
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, hz₀, hz, halg⟩ := sp.exists_of_small_exception ℕ (hyperfilter ℕ) base_field (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (Fin (n + 1) × Fin (n + 1)) (fun t i => (c i).C.G.coeff (box t))
    (fun i => (c i).C.energy_gap_le_perturbed_norm_sq) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := exists_box_index μ h0 h1
      exact ⟨t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IsCurveFunctionField.is_alg_closed F₀
  obtain ⟨σ, hσ⟩ := sp.exists_finsupp_finite_place_exponents ℕ _ k₀ F₀ base_field _ φ Φ hl
  obtain ⟨N, L, X₀, s, b, e, hex, hf⟩ := group_action_of_lie_data k₀ F₀ z₀ g n₀ n₁ hz₀ (fun X₀ => by
    obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ base_field _ φ Φ hl X₀
    obtain ⟨i, hi⟩ := (sp.canon ℕ _ k₀ F₀ base_field _ φ Φ hl X₀ X σ hX hσ).2.2.exists
    exact hi.symm.trans (c i).prime_matrix_condition_of_siegel_geometry) hg h₀ h₁
  obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ base_field _ φ Φ hl X₀
  obtain ⟨C₁, hC₁⟩ := cl ℕ _ k₀ φ _ a₀ hl.const halg _ F₀ _ Φ X₀ X g n₀ n₁ N L z₀ s b e rfl hl hX hf
  obtain ⟨C₂, hC₂⟩ := tendsto_coeff_sum_smul.archimedean_weight ℕ _ k₀ φ _ a₀ hl.const halg _ b
  obtain ⟨i, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := (hz.and <| hC₁.and <| hC₂.and <|
    (exi_145 ℕ _ k₀ F₀ base_field _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z₀ s b e hf).and <|
    ((sp.intermediate_field_differential_condition ℕ _ k₀ F₀ base_field _ φ Φ hl X₀ X σ hX hσ s b).2 hex).and <|
    (uniform_threshold_of_eventually C₁).and <| (uniform_threshold_of_eventually C₂).and (uniform_threshold_of_eventually N)).exists
  rw [funext h1.1] at h4
  rw [funext h1.2] at h2 h3
  have hN : N ≤ i := by exact_mod_cast h_loc_9582
  have h_loc_2751 := h4.mono hN
  obtain ⟨r1, r2⟩ := bounded_relation_complexity_of_section_coordinate n _ _ (c i).C g n₀ n₁ N L _ s _ _ h4 h5
  obtain ⟨t1, t2⟩ := coefficient_height_bounds hp (c i).C (box (n := n))
  have le (C : ℝ) (hC : C ≤ i) : C * (ht (fun t => (c i).C.G.coeff (box (n := n) t)) + 1) ≤ i * ((c i).C.H + 1) :=
    mul_le_mul hC (by linarith) (by linarith) (by positivity)
  obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h2 (c i).F fun t => (h1.2 t).symm ▸ (c i).C.rat _
  exact hc i ⟨L, _, s, _, _, h_loc_2751, h4.branch, h_loc_2751.card, h4.ne, r1, r2, h3.trans (le _ h7), M, m1,
    dot_product_singleton_words.trans (mul_le_mul_of_nonneg_left (le _ abv_100) (by positivity)),
    fun v wed_100 h => ad_cube_apply_eq_ad_apply v wed_100 (factorial_abs_eq_one_of_le wed_100 h_loc_2751.exists_integral_tuple_of_valuation_bound.2 h)⟩

end w_arith.ValuedFieldExtensions_5.Data_1
