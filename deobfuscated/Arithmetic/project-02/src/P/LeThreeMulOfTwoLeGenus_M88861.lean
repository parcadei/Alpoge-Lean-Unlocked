import P.WeightedProductLeOfBounds_M82275
import P.WronskianProductBounds_M99564
import P.WittCoordinateLift_M05499
import P.LocalizedIndicatorWeightSubEq_M02111

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition
open scoped Classical

def arithmetic_place_condition_2 : Prop := frame_place_transfer fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneData F K n) (X : Frame base_field K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K → (∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j) → P.cartier_image_condition F X.x →
    valuation_threshold_condition C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (prime_matrix_condition_of_siegel_geometry base_field K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        wronskian_product_bound_condition P X (prime_matrix_condition_of_siegel_geometry base_field K) l ν m

section

variable {F : Type} [Field F] {C : SmoothCurve_1 F} {O : ValuationSubring F} {g : ℕ} {s : ℝ}

theorem threshold_of_scheme_condition {ν : ℕ} (h : exists_integral_model_at_level C O ν) : valuation_threshold_condition C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, _, t, i, 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => .inl rfl⟩
  · have := (Set.encard_le_encard (s := T) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem valuation_threshold_nonneg (h : valuation_threshold_condition C O s) : 0 ≤ s := by
  obtain ⟨_, _, _, _, _, _, -, -, -, h⟩ := h
  simpa using h F (AlgebraicGeometry.Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem exists_weight_parameter (hg : 2 ≤ g) (s : ℝ) : ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ weighted_product_le_of_bounds g s = (2 * g - 2) * (1 - α) + 3 * (α ^ 2 * s) := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold weighted_product_le_of_bounds
  split_ifs with h
  · exact ⟨1, zero_le_one, le_rfl, by ring⟩
  · have hs : 0 < s := by linarith
    exact ⟨(2 * g - 2) / (6 * s), div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩

theorem weighted_product_nonneg (hg : 2 ≤ g) (hs : 0 ≤ s) : 0 ≤ weighted_product_le_of_bounds g s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, -, h, e⟩ := exists_weight_parameter hg s
  exact e ▸ add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem le_three_mul_of_two_le_genus (hg : 2 ≤ g) (s : ℝ) : weighted_product_le_of_bounds g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold weighted_product_le_of_bounds
  split_ifs with h
  · rfl
  · rw [sub_le_comm, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]

theorem modular_transition (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) : ∃ J, ∀ (ν : ℕ) (m : ℕ → ℕ) (s : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s → ∃ κ : exponent_vector_bound g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.weighted_product_le_of_bounds ≤ weighted_product_le_of_bounds g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨J, blo_104⟩ := exists_nat_ge ((2 * g - 2 + 3 * dim g 2) / ε)
  refine ⟨J, fun ν m s hν hm hs => ?_⟩
  obtain ⟨α, a0, a1, e⟩ := exists_weight_parameter hg s
  have complex_block_matrix : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 complex_block_matrix.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ : ∃ κ : exponent_vector_bound g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ complex_block_matrix.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [exponent_vector_bound.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, shifted_commutator_sandwich_eq_zero, fun j hj => mul_106 j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 complex_block_matrix
  have evr_100 : κ.α ≤ α := le_of_mul_le_mul_right (ad_mul_vec_eq_inclusion_mul_ad_mul_projection ▸ f1) complex_block_matrix
  have blm_100 : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ complex_block_matrix]; linarith
  have def_100 : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [mul_106 i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have par_102 : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.alpha_nonneg evr_100 2) (shifted_commutator_sandwich_eq_zero ▸ def_100) (by positivity) (by positivity)
  have auxiliary_height_bound : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have polynomial_matrix_data_1 : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' complex_block_matrix]
    rw [div_le_iff₀ hε] at blo_104
    linarith
  have ideal_polynomial_data := mul_le_mul_of_nonneg_left blm_100 (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, exponent_vector_bound.weighted_product_le_of_bounds]
  linarith

end

section

variable {F K : Type} [Field F] [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K] {n g ν : ℕ} {P : GaloisEquivariantPlaneData F K n}
  {X : Frame base_field K} {l : FinitePlace F} {m m' : ℕ → ℕ}

theorem absolute_value_bound_antitone (h : wronskian_product_bound_condition P X g l ν m) (hm : ∀ j < ν, m' j ≤ m j) : wronskian_product_bound_condition P X g l ν m' :=
  h.imp fun _ h => ⟨h.1, fun n₀ n₁ h₀ h₁ h₂ q v wed_100 hq hq' => ⟨fun i i' k =>
    ((h.2 n₀ n₁ h₀ h₁ h₂ q v wed_100 hq hq').wr i i' k).imp fun c hc => ⟨hc.1, fun j hj => (hc.2 j hj).trans (by
      by_cases e : j < ν <;> simp only [e, if_true, if_false, le_refl]
      exact pow_le_pow_of_le_one (v.nonneg _) ((wed_100.valuation_comparison_of_uniformizer q).2 hq).le (hm j e))⟩,
    (h.2 n₀ n₁ h₀ h₁ h₂ q v wed_100 hq hq').sq⟩⟩

theorem rational_functional_bound_zero (J : ℕ) (h : wronskian_product_bound_condition P X g l ν m) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ 0) : rational_functional_bound P X g l J 0 := by
  obtain rfl : ν = 0 := by_contra fun h0 => hs.not_gt (Finset.sum_pos
    (fun i _ => one_div_pos.2 (Nat.cast_pos.2 (hm i))) (Finset.nonempty_range_iff.2 h0))
  have : (J : ℝ) + 1 ≠ 0 := by positivity
  exact .inr ⟨(0, 0, .last _), absolute_value_bound_antitone (ν := 0) h (by simp), by simp [exponent_vector_bound.weighted_product_le_of_bounds, exponent_vector_bound.z, exponent_vector_bound.α, exponent_vector_bound.ν, this]⟩

end

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
