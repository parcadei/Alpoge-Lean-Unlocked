module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.AevalDerivativeMinpolyNeZero_M10884

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module WeightedCoefficientTable

open w_arith.AbelianHeights_1.IntegralHeights

private lemma finsum_places_above_eq_sum {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (f : FinitePlace K → ℝ) :
    ∑ᶠ (w : FinitePlace K) (_ : w ∈ finite_places_above K S), f w =
      ∑ w ∈ (finite_places_above_finite_1 (K := K) hS).toFinset, f w :=
  finsum_mem_eq_finite_toFinset_sum f (finite_places_above_finite_1 hS)

private lemma finite_height_eq_neg_log_norm {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l : K} {x : ι → K} (hl : l ≠ 0)
    (hprim : ∀ q ∈ S, vector_degree_condition q (fun i => l * x i)) :
    finite_set_height S l = -finite_prime_height S x := by
  have key : ∀ w ∈ (finite_places_above_finite_1 (K := K) hS).toFinset,
      Real.log (w l) = -Real.log (⨆ i, w (x i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := valuation_sup_eq_one (hprim q hq) w hqw
    simp only [map_mul] at h1
    rw [← Real.mul_iSup_of_nonneg (apply_nonneg w l)] at h1
    have hpos : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h2 : (⨆ i, w (x i)) = (w l)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, Real.log_inv, neg_neg]
  unfold finite_set_height finite_prime_height
  rw [finsum_places_above_eq_sum hS, finsum_places_above_eq_sum hS, Finset.sum_congr rfl key,
    Finset.sum_neg_distrib]

private lemma finite_height_of_normalized_quotient {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l G : K} {W : ι → K} (hl : l ≠ 0)
    (hG : G ≠ 0) (k : ℕ) (hprim : ∀ q ∈ S, vector_degree_condition q (fun i => l ^ k * W i / G)) :
    finite_set_height S G = k * finite_set_height S l + finite_prime_height S W := by
  have key : ∀ w ∈ (finite_places_above_finite_1 (K := K) hS).toFinset,
      Real.log (w G) = k * Real.log (w l) + Real.log (⨆ i, w (W i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := valuation_sup_eq_one (hprim q hq) w hqw
    have hlo_121 : 0 < w G := FinitePlace.pos_iff.mpr hG
    have mul_map_div_of_fixed : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h3 : ∀ i, w (l ^ k * W i / G) = (w l ^ k * (w G)⁻¹) * w (W i) := by
      intro i
      rw [map_div₀, map_mul, map_pow]
      ring
    simp only [h3] at h1
    rw [← Real.mul_iSup_of_nonneg (by positivity)] at h1
    have h4 : (⨆ i, w (W i)) = w G / w l ^ k := by
      field_simp at h1 ⊢
      linarith
    rw [h4, Real.log_div hlo_121.ne' (by positivity), Real.log_pow]
    ring
  unfold finite_set_height finite_prime_height
  rw [finsum_places_above_eq_sum hS, finsum_places_above_eq_sum hS, finsum_places_above_eq_sum hS,
    Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.mul_sum]

private lemma archimedean_log_bound_of_div {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {G : K}
    {W : ι → K} {B : ℝ} (hG : G ≠ 0) (hb : ∀ v : InfinitePlace K, ∀ i, v (W i / G) ≤ Real.exp B)
    (hpos : ∀ v : InfinitePlace K, ∃ i, 0 < v (W i)) :
    archimedean_log_height W ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v G) + B * finrank ℚ K := by
  have key : ∀ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log (⨆ i, v (W i)) ≤ (v.mult : ℝ) * Real.log (v G) + v.mult * B := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hpos v
    have hlo_121 : 0 < v G := v.pos_iff.mpr hG
    have hbdd : BddAbove (Set.range fun i => v (W i)) := (Set.finite_range _).bddAbove
    have hsup : 0 < ⨆ i, v (W i) := lt_of_lt_of_le hi₀ (le_ciSup hbdd i₀)
    have hle : (⨆ i, v (W i)) ≤ v G * Real.exp B := by
      have : Nonempty ι := ⟨i₀⟩
      refine ciSup_le fun i => ?_
      have := hb v i
      rw [map_div₀, div_le_iff₀ hlo_121] at this
      linarith
    have := Real.log_le_log hsup hle
    rw [Real.log_mul hlo_121.ne' (Real.exp_pos B).ne', Real.log_exp] at this
    have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
    nlinarith
  unfold archimedean_log_height
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (W i))
      ≤ ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v G) + v.mult * B) :=
        Finset.sum_le_sum fun v _ => key v
    _ = _ := by
      have eval2_smul_of_is_homogeneous : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, eval2_smul_of_is_homogeneous]
      ring

private lemma archimedean_log_lower_bound {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι]
    {x : ι → K} {B : ℝ} (hei_109 : ∀ v : InfinitePlace K, ∃ i, Real.exp (-B) ≤ v (x i)) :
    -B * finrank ℚ K ≤ archimedean_log_height x := by
  have key : ∀ v : InfinitePlace K, (v.mult : ℝ) * -B ≤ (v.mult : ℝ) * Real.log (⨆ i, v (x i)) := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hei_109 v
    have hbdd : BddAbove (Set.range fun i => v (x i)) := (Set.finite_range _).bddAbove
    have h1 : Real.exp (-B) ≤ ⨆ i, v (x i) := hi₀.trans (le_ciSup hbdd i₀)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  unfold archimedean_log_height
  have eval2_smul_of_is_homogeneous : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc -B * finrank ℚ K = ∑ v : InfinitePlace K, (v.mult : ℝ) * -B := by
        rw [← Finset.sum_mul, eval2_smul_of_is_homogeneous]
        ring
    _ ≤ _ := Finset.sum_le_sum fun v _ => key v

private lemma rational_local_height_pow_quotient {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {A A' P Q P' Q' R : ℚ}
    (hA : A ≠ 0) (hA' : A' ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : P' ≠ 0) (hQ' : Q' ≠ 0)
    (hR : R ≠ 0) (a' k m₁ m₂ : ℕ) :
    rational_local_height S (A ^ a' * (P * Q) ^ k * R ^ m₁ / (A' ^ a' * (P' * Q') ^ k * R ^ m₂)) =
      a' * rational_local_height S A + k * (rational_local_height S P + rational_local_height S Q) + m₁ * rational_local_height S R -
        (a' * rational_local_height S A' + k * (rational_local_height S P' + rational_local_height S Q') + m₂ * rational_local_height S R) := by
  have hPQ := mul_ne_zero hP hQ
  have hPQ' := mul_ne_zero hP' hQ'
  rw [rational_local_height_div hS (by positivity) (by positivity), local_height_mul hS (by positivity) (by positivity),
    local_height_mul hS (by positivity) (by positivity), local_height_mul hS (by positivity) (by positivity),
    local_height_mul hS (by positivity) (by positivity), rational_local_height_pow hS hA, rational_local_height_pow hS hA',
    rational_local_height_pow hS hPQ, rational_local_height_pow hS hPQ', rational_local_height_pow hS hR, rational_local_height_pow hS hR, local_height_mul hS hP hQ,
    local_height_mul hS hP' hQ']

private lemma height_parameter_inequality_1
    {a a' g e k m B ℓ d d₀ d' r ln hW hT δ scalar_extension_condition_1 ProjectiveVarieties_1 h_loc_16890 SubmoduleExpr ApproximateDerivation_1 ThetaLevelHypotheses h_arg_13016 h_arg_14699 X : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hg : 0 ≤ g) (he : 0 ≤ e) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ)
    (hd₀ : 0 < d₀) (hr : 1 ≤ r) (hdr : d' = d₀ * r) (h_loc_6739 : d' ≤ d) (h_loc_5631 : d₀ ≤ d) (hrd : r ≤ d)
    (hX : X = a' * ln + g * a * (scalar_extension_condition_1 + ProjectiveVarieties_1) + (m - (a * (e - g * k) + 1)) * -(-ThetaLevelHypotheses) -
      (a' * h_arg_13016 + g * a * (h_arg_14699 + -(k * -ThetaLevelHypotheses + SubmoduleExpr)) + m * -(-ThetaLevelHypotheses)))
    (hSC : -d₀ * B * d' ≤ scalar_extension_condition_1) (h_le_4083 : h_loc_16890 ≤ ProjectiveVarieties_1 + B * d') (h_loc_8927 : hW = h_loc_16890 + SubmoduleExpr)
    (h_loc_3629 : r * hT = ApproximateDerivation_1 + ThetaLevelHypotheses) (hAx : -B * d' ≤ ApproximateDerivation_1) (h_arg_1243 : h_arg_13016 ≤ ℓ)
    (h_arg_6892 : h_arg_14699 ≤ r * (δ + 2 * ℓ)) :
    a' * ln + a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) -
      ((g * d * (d + 1) + e * d + d) * B + (2 * g * d + 1) * ℓ) * (a + a' + 1) ≤ X := by
  have hd' : 0 < d' := by
    rw [hdr]
    exact mul_pos hd₀ (by linarith)
  have has_matrix_derivative_at_ratio : 0 ≤ d := by linarith
  have h_le_8656 : 0 ≤ d₀ := hd₀.le
  have hr0 : 0 ≤ r := by linarith
  have h_le_4058 : 0 ≤ d' := hd'.le
  have hga : 0 ≤ g * a := by positivity
  have hae : 0 ≤ a * e + 1 := by positivity
  have scaled_corrections_mem_valuation_subring := mul_le_mul_of_nonneg_left hSC hga
  have BinaryPolynomial_1 : g * a * (hW - B * d') ≤ g * a * (ProjectiveVarieties_1 + SubmoduleExpr) := mul_le_mul_of_nonneg_left (by linarith) hga
  have finite_place_chordal_distance_properties : (a * e + 1) * ThetaLevelHypotheses ≤ (a * e + 1) * (r * hT + B * d') :=
    mul_le_mul_of_nonneg_left (by linarith) hae
  have height_condition_finitely_generated_subfield := mul_le_mul_of_nonneg_left h_arg_1243 ha'
  have exists_embedding_of_dvd_discr := mul_le_mul_of_nonneg_left h_arg_6892 hga
  have hL : a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) =
      a * g * hW - a * e * r * hT - a * g * r * δ - r * hT := by
    rw [hdr]
    field_simp
  have has_maximal_galois_displacement : g * a * (d₀ * B * d') ≤ g * a * (d * B * d) := by gcongr
  have h_le_4258 : g * a * (B * d') ≤ g * a * (B * d) := by gcongr
  have weighted_value_condition : (a * e + 1) * (B * d') ≤ (a * e + 1) * (B * d) := by gcongr
  have galois_extension_condition_3 : g * a * (r * (2 * ℓ)) ≤ g * a * (d * (2 * ℓ)) := by gcongr
  have exists_symplectic_action_with_shift : 0 ≤ g * d * (d + 1) * B * (a' + 1) := by positivity
  have N2 : 0 ≤ e * d * B * (a' + 1) := by positivity
  have integral_block_form : 0 ≤ d * B * (a + a') := by positivity
  have dedekind_model_condition_3 : 0 ≤ 2 * g * d * ℓ * (a' + 1) := by positivity
  have exists_local_siegel_curve_relations : 0 ≤ ℓ * (a + 1) := by positivity
  rw [hX]
  linarith [scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties, height_condition_finitely_generated_subfield, exists_embedding_of_dvd_discr, has_maximal_galois_displacement, h_le_4258, weighted_value_condition, galois_extension_condition_3, exists_symplectic_action_with_shift, N2, integral_block_form, dedekind_model_condition_3, exists_local_siegel_curve_relations, hL]

private theorem weighted_coefficient_table_comparison (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ)
    (α : 𝒞.A) (a a' : ℕ)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (n scale_cutoff_1 : ℤ) (S : Finset ℕ)
    (hlo_168 : 𝒞.cone_height_condition d K a₀ α t y) (hD : D.parameter_pair_specialization_condition g t y)
    (h_loc_20842 : D.coordinate_height_condition C₀ t y) (hS : ∀ q ∈ S, q.Prime) (hout : D.uniform_mordell_bound_1 S n t y)
    (hn : 0 < n) (h_mem_2232 : bounded_power_series_subring.parameter_pair_specialization_condition g t y) (hprim : bounded_power_series_subring.specialization_index_and_degree_conditions S c₀ t y) (hnS : 0 < scale_cutoff_1)
    (com_102 : ∀ q ∈ S, padicValInt q scale_cutoff_1 ≤ padicValNat q c₀) :
    (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
        (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L') - e * number_field_family_height t -
        g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * number_field_family_height t -
        (((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |C₀| +
          ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1)) * (a + a' + 1) ≤
      Real.log (arithmetic_support_bound S (weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a').num) := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨h_diff_20, -, -, -, exc_101, ⟨f₀, hf₀⟩, -⟩ := hlo_168
  obtain ⟨-, h_arg_6924, hDs, h_le_4780, -⟩ := hD
  obtain ⟨-, h_arg_10432, h_mem_2445, h_loc_22808, -⟩ := h_mem_2232
  obtain ⟨-, -, -, h_arg_159, hne_103, h_loc_23689, -⟩ := h_loc_20842
  obtain ⟨h_le_73, -, h_loc_94⟩ := hprim
  have hB : 0 ≤ |C₀| := abs_nonneg C₀
  have h_le_6686 : Real.exp (-|C₀|) ≤ Real.exp (-C₀) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self C₀))
  have h_le_4306 : Real.exp C₀ ≤ Real.exp |C₀| := Real.exp_le_exp.mpr (le_abs_self C₀)
  have hℓ : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hd₀ : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_loc_21103 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hdr : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have h_loc_6739 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast h_diff_20
  have h_loc_5631 : (finrank ℚ L : ℝ) ≤ d := by nlinarith
  have hrd : (finrank L L' : ℝ) ≤ d := by nlinarith
  have eval2_smul_of_is_homogeneous : (∑ v : InfinitePlace L', (v.mult : ℝ)) = finrank ℚ L' := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_ne_zero_221 :
      algebraMap L L' (Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing))) ≠ 0 :=
    (map_ne_zero _).mpr (aeval_derivative_minpoly_ne_zero _)
  have h_ne_zero_896 :
      algebraMap L L' (Polynomial.aeval bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing))) ≠ 0 :=
    (map_ne_zero _).mpr (aeval_derivative_minpoly_ne_zero _)
  have h_le_3902 : algebraMap L L' (bounded_power_series_subring.s / D.s) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero h_mem_2445 hDs)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (E : WeightedCoefficientTable 𝒞 L L') (i : 𝒞.θ),
      E.exi_109 t y (Sum.inl i) = algebraMap L L' (E.s * t i) := fun _ _ => rfl
  have hW : ∀ (E : WeightedCoefficientTable 𝒞 L L') (f : 𝒞.Φ), aeval (E.exi_109 t y) (𝒞.W f) =
      algebraMap L L' E.s ^ 𝒞.k₁ * aeval (𝒞.extend_coordinates t y) (𝒞.W f) :=
    fun E f => eval_scaled_coordinates 𝒞 E.s t y f
  have hsS : algebraMap L L' bounded_power_series_subring.s = algebraMap L L' (bounded_power_series_subring.s / D.s) * algebraMap L L' D.s := by
    rw [← map_mul, div_mul_cancel₀ _ hDs]
  have hxS : (fun i => bounded_power_series_subring.exi_109 t y (Sum.inl i)) =
      fun i => algebraMap L L' (bounded_power_series_subring.s / D.s) * D.exi_109 t y (Sum.inl i) := by
    funext i
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, exists_ad_nilpotent_eigenvector_of_row_pairings, map_mul, map_mul, hsS, mul_assoc]
  have h_loc_854 : bounded_power_series_subring.omega t y = fun f =>
      algebraMap L L' (bounded_power_series_subring.s / D.s) ^ 𝒞.k₁ * aeval (D.exi_109 t y) (𝒞.W f) / bounded_power_series_subring.G := by
    funext f
    simp only [WeightedCoefficientTable.omega]
    rw [hW, hW, hsS, mul_pow, mul_assoc]
  have homogeneous_pred : finite_set_height S (algebraMap L L' (bounded_power_series_subring.s / D.s)) =
      -finite_prime_height S (fun i => D.exi_109 t y (Sum.inl i)) :=
    finite_height_eq_neg_log_norm hS h_le_3902 fun q hq => by
      have := (h_loc_94 q hq).1
      rw [hxS] at this
      exact this
  have h_le_6322 : finite_set_height S bounded_power_series_subring.G = 𝒞.k₁ * finite_set_height S (algebraMap L L' (bounded_power_series_subring.s / D.s)) +
      finite_prime_height S (fun f => aeval (D.exi_109 t y) (𝒞.W f)) :=
    finite_height_of_normalized_quotient hS h_le_3902 h_loc_22808 𝒞.k₁ fun q hq => by
      have := (h_loc_94 q hq).2.2.2
      rw [h_loc_854] at this
      exact this
  have h_loc_25197 : ∀ w : FinitePlace L', w ∉ finite_places_above L' S →
      ∃ q, q.Prime ∧ q ∉ S ∧ (q : 𝓞 L') ∈ w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := exists_prime_mem_maximal_ideal w
    exact ⟨q, hq, fun h_mem_1460 => hw ⟨q, h_mem_1460, hqw⟩, hqw⟩
  have h_loc_5502 : ∀ w : FinitePlace L', w ∉ finite_places_above L' S →
      w (algebraMap L L' (Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing)))) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_mem_1460, hqw⟩ := h_loc_25197 w hw
    exact (finite_place_eq_one_iff_not_mem_2 w _).mpr ((hout.2 q hq h_mem_1460).1 w.maximalIdeal hqw).1
  have h_loc_22956 : ∀ w : FinitePlace L', w ∉ finite_places_above L' S → w D.G = 1 := by
    intro w hw
    obtain ⟨q, hq, h_mem_1460, hqw⟩ := h_loc_25197 w hw
    exact (finite_place_eq_one_iff_not_mem_2 w _).mpr ((hout.2 q hq h_mem_1460).1 w.maximalIdeal hqw).2
  have h_loc_16715 : ∀ w : FinitePlace L', w ∉ finite_places_above L' S →
      ⨆ i, w (D.exi_109 t y (Sum.inl i)) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_mem_1460, hqw⟩ := h_loc_25197 w hw
    exact valuation_sup_eq_one (hout.2 q hq h_mem_1460).2.1 w hqw
  have h_loc_17937 : ∀ w : FinitePlace L', w ∉ finite_places_above L' S →
      ⨆ f, w (aeval (D.exi_109 t y) (𝒞.W f)) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_mem_1460, hqw⟩ := h_loc_25197 w hw
    exact valuation_sup_eq_one (hout.2 q hq h_mem_1460).2.2.2 w hqw
  have h_loc_21146 : (fun i => D.exi_109 t y (Sum.inl i)) ≠ 0 := by
    intro h
    have := congrFun h a₀
    simp [exists_ad_nilpotent_eigenvector_of_row_pairings, hDs, exc_101] at this
  have h_loc_18240 : (fun f => aeval (D.exi_109 t y) (𝒞.W f)) ≠ 0 := by
    intro h
    have := congrFun h f₀
    simp [hW, hDs, hf₀] at this
  have hhx : logHeight (fun i => D.exi_109 t y (Sum.inl i)) = finrank L L' * logHeight t := by
    simp only [exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact log_height_scaled_base_change hDs t
  have h_loc_4783 : logHeight (fun f => aeval (D.exi_109 t y) (𝒞.W f)) =
      logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) := by
    have : (fun f => aeval (D.exi_109 t y) (𝒞.W f)) =
        (algebraMap L L' D.s ^ 𝒞.k₁) • (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) := by
      funext f
      rw [hW]
      rfl
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ((map_ne_zero _).mpr hDs))]
  have h_loc_3629 := log_height_eq_sum_of_local_parts hS h_loc_21146 h_loc_16715
  have h_loc_8927 := log_height_eq_sum_of_local_parts hS h_loc_18240 h_loc_17937
  have h_loc_6245 : ∀ (v : InfinitePlace L') (z : L'), v z = ‖v.embedding z‖ :=
    fun v z => (InfinitePlace.norm_embedding_eq v z).symm
  have h_le_3241 : -|C₀| * finrank ℚ L' ≤ archimedean_log_height (fun i => D.exi_109 t y (Sum.inl i)) :=
    archimedean_log_lower_bound fun v => by
      obtain ⟨i, hi⟩ := (hne_103 v.embedding).1
      exact ⟨i, by rw [h_loc_6245]; exact h_le_6686.trans hi⟩
  have h_loc_10011 : archimedean_log_height (fun f => aeval (D.exi_109 t y) (𝒞.W f)) ≤
      ∑ v : InfinitePlace L', (v.mult : ℝ) * Real.log (v D.G) + |C₀| * finrank ℚ L' := by
    refine archimedean_log_bound_of_div h_le_4780 (fun v f => ?_) (fun v => ?_)
    · rw [h_loc_6245]
      exact ((h_loc_23689 v.embedding).2 f).trans h_le_4306
    · obtain ⟨f, hf⟩ := (h_loc_23689 v.embedding).1
      refine ⟨f, ?_⟩
      have h1 : 0 < v (D.omega t y f) := by
        rw [h_loc_6245]
        exact lt_of_lt_of_le (Real.exp_pos _) hf
      simp only [WeightedCoefficientTable.omega, map_div₀] at h1
      by_contra hle
      have h0 : v (aeval (D.exi_109 t y) (𝒞.W f)) = 0 :=
        le_antisymm (not_lt.mp hle) (apply_nonneg _ _)
      rw [h0, zero_div] at h1
      exact lt_irrefl _ h1
  have h_loc_6602 : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-|C₀|) ≤ ‖φ D.exists_rational_intertwiner_of_weight_vanishing - ψ D.exists_rational_intertwiner_of_weight_vanishing‖ :=
    fun φ ψ h => h_le_6686.trans (h_arg_159 φ ψ h)
  have h_loc_9984 : -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' ≤ ∑ v : InfinitePlace L', (v.mult : ℝ) *
      Real.log (v (algebraMap L L'
        (Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing))))) := by
    calc -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' =
          ∑ v : InfinitePlace L', (v.mult : ℝ) * (-(finrank ℚ L : ℝ) * |C₀|) := by
          rw [← Finset.sum_mul, eval2_smul_of_is_homogeneous]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (log_place_lower_bound hB h_arg_6924 h_loc_6602 v) (Nat.cast_nonneg _)
  have h_loc_14367 := local_height_norm_eq_neg hS h_ne_zero_221
  rw [finite_height_eq_neg_infinite_sum hS h_ne_zero_221 h_loc_5502, neg_neg] at h_loc_14367
  have h_loc_22739 := local_height_norm_eq_neg hS h_le_4780
  rw [finite_height_eq_neg_infinite_sum hS h_le_4780 h_loc_22956, neg_neg] at h_loc_22739
  have h_loc_9166 := exists_generator_with_controlled_index (L' := L') hS h_arg_10432 h_le_73
  have h_loc_17245 := local_height_norm_eq_neg hS h_loc_22808
  have h_loc_5564 := local_height_norm_eq_neg hS h_le_3902
  have hon := local_height_eq_log_of_supported hS hn hout.1
  have h_loc_14513 := rational_local_height_le hS hnS com_102
  have h_loc_21577 := rational_local_height_pow_quotient hS (A := (n : ℚ)) (A' := (scale_cutoff_1 : ℚ)) (by exact_mod_cast hn.ne')
    (by exact_mod_cast hnS.ne') (Algebra.norm_ne_zero_iff.mpr h_ne_zero_221)
    (Algebra.norm_ne_zero_iff.mpr h_le_4780) (Algebra.norm_ne_zero_iff.mpr h_ne_zero_896)
    (Algebra.norm_ne_zero_iff.mpr h_loc_22808) (Algebra.norm_ne_zero_iff.mpr h_le_3902) a' (g * a)
    (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat (degree_index_weight (𝒞 := 𝒞) g e a).toNat
  have hX : weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a' = (n : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing)))) *
      Algebra.norm ℚ D.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (bounded_power_series_subring.s / D.s)) ^
      (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat / ((scale_cutoff_1 : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing)))) *
      Algebra.norm ℚ bounded_power_series_subring.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (bounded_power_series_subring.s / D.s)) ^
      (degree_index_weight (𝒞 := 𝒞) g e a).toNat) := by
    simp only [weighted_coefficient_pairing, WeightedCoefficientTable.weighted_coefficient_entry, map_mul]
  rw [← hX] at h_loc_21577
  have h_loc_24386 : weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a' ≠ 0 := by
    rw [hX]
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_ne_zero_221
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_le_4780
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_ne_zero_896
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_loc_22808
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_le_3902
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (scale_cutoff_1 : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
    positivity
  have hu := local_height_le_log_numerator_part hS h_loc_24386
  have hm : (((-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat : ℕ) : ℝ) =
      (((degree_index_weight (𝒞 := 𝒞) g e a).toNat : ℕ) : ℝ) - (a * ((e : ℝ) - g * 𝒞.k₁) + 1) := by
    generalize hw : degree_index_weight (𝒞 := 𝒞) g e a = w
    have h_loc_11357 : (w : ℝ) = a * ((e : ℝ) - g * 𝒞.k₁) + 1 := by
      rw [← hw, degree_index_weight]
      push_cast
      ring
    have h := Int.toNat_sub_toNat_neg (-w)
    rw [neg_neg] at h
    have h' : (((-w).toNat : ℕ) : ℝ) - ((w.toNat : ℕ) : ℝ) = -(w : ℝ) := by exact_mod_cast h
    linarith
  rw [hm, Nat.cast_mul, hon, h_loc_17245, h_le_6322, h_loc_5564, homogeneous_pred, h_loc_14367, h_loc_22739] at h_loc_21577
  refine le_trans ?_ hu
  push_cast
  exact height_parameter_inequality_1 (Nat.cast_nonneg a) (Nat.cast_nonneg a') (Nat.cast_nonneg g)
    (Nat.cast_nonneg e) hB hℓ hd₀ hr1 hdr h_loc_6739 h_loc_5631 hrd h_loc_21577 h_loc_9984 h_loc_10011 (h_loc_4783.symm.trans h_loc_8927)
    (hhx.symm.trans h_loc_3629) h_le_3241 h_loc_14513 h_loc_9166


def complexity_threshold (N c₀ : ℕ) : ℕ := (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

theorem primrec_height_bound : Primrec₂ complexity_threshold := by
  have hN : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hNN : Primrec fun x : ℕ × ℕ => x.1 * x.1 := Primrec.nat_mul.comp hN hN
  have h1 : Primrec fun x : ℕ × ℕ => x.1 * x.1 * (x.1 + 1) :=
    Primrec.nat_mul.comp hNN (Primrec.nat_add.comp hN (Primrec.const 1))
  have h2 : Primrec fun x : ℕ × ℕ => (x.1 * x.1 * (x.1 + 1) + x.1 * x.1 + x.1) * x.1 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 hNN) hN) hN
  have h3 : Primrec fun x : ℕ × ℕ => (2 * x.1 * x.1 + 1) * x.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) hN) (Primrec.const 1)) hc
  exact Primrec.nat_add.comp h2 h3

private lemma log_estimate_le_height_bound {N g e d C₀ c₀ : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hC₀ : C₀ ≤ N) :
    ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |(C₀ : ℝ)| +
        ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1) ≤ complexity_threshold N c₀ := by
  have exh_100 : Real.log ((c₀ : ℝ) + 1) ≤ c₀ := by
    have := Real.log_le_sub_one_of_pos (x := (c₀ : ℝ) + 1) (by positivity)
    linarith
  have hle_124 : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hA : g * d * (d + 1) + e * d + d ≤ N * N * (N + 1) + N * N + N := by gcongr
  have hB : 2 * g * d + 1 ≤ 2 * N * N + 1 := by gcongr
  have hA' : ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) ≤ ((N * N * (N + 1) + N * N + N : ℕ) : ℝ) := by
    exact_mod_cast hA
  have hB' : ((2 * g * d + 1 : ℕ) : ℝ) ≤ ((2 * N * N + 1 : ℕ) : ℝ) := by exact_mod_cast hB
  have hC' : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  rw [abs_of_nonneg (Nat.cast_nonneg C₀)]
  unfold complexity_threshold
  push_cast at hA' hB' ⊢
  have h1 := mul_le_mul hA' hC' (Nat.cast_nonneg _) (by positivity)
  have h2 := mul_le_mul hB' exh_100 hle_124 (by positivity)
  linarith

theorem computable_polynomial_height : skolem_positivity_criterion_2 := by
  refine ⟨complexity_threshold, primrec_height_bound.to_comp, ?_⟩
  intro 𝒞 N g e d K C₀ c₀ a₀ α _ hg he hd _ hC₀ a a' _ L L' _ _ _ _ _ t y D bounded_power_series_subring n scale_cutoff_1 S hlo_168 hD
    h_loc_20842 hS hout hn h_mem_2232 hprim hnS com_102
  refine le_trans ?_ (weighted_coefficient_table_comparison 𝒞 g e d K C₀ c₀ a₀ α a a' L L' t y D bounded_power_series_subring n scale_cutoff_1 S hlo_168
    hD h_loc_20842 hS hout hn h_mem_2232 hprim hnS com_102)
  have hle := log_estimate_le_height_bound (c₀ := c₀) hg he hd hC₀
  have hpos : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have := mul_le_mul_of_nonneg_right hle hpos
  linarith

end w_arith.AbelianHeights_1
