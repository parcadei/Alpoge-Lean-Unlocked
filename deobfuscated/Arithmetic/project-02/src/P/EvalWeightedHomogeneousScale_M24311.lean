import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace dedekind_scheme_property

theorem app_100 {c ε L D pri_104 d a a0 H denominator_mul_height_le_prod V h MultiplicativeBifiltration h_arg_6590 h_arg_11416 valuation_filtration_piece T κ e1 e2 : ℝ}
    (hc : 1 ≤ c) (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 ≤ D) (h_loc_10630 : 0 < pri_104) (h_loc_21383 : pri_104 ≤ d)
    (ha : 0 ≤ a) (ha0 : 0 ≤ a0)
    (he1 : e1 * (a + 1) = ε / 4) (intertwine_transformed_operator : e2 * ((a0 + 1) * (a + 1)) = ε / 4)
    (h_lt_66 : 0 ≤ e1) (h_lt_71 : 0 ≤ e2)
    (hQ : pri_104 * H ≤ a * (L + D + 1)) (hb : denominator_mul_height_le_prod ≤ a0 * (H + 1))
    (hV : pri_104 * V ≤ h + pri_104 * (e2 * denominator_mul_height_le_prod + MultiplicativeBifiltration)) (hR : h_arg_11416 ≤ valuation_filtration_piece) (hT : T = valuation_filtration_piece + ε * L) :
    pri_104 * (V + c * ((h_arg_11416 + (κ + e1) * D) / pri_104 + e1 * H) + h_arg_6590) ≤
      h + (c * (T + (κ + ε) * D) + (c * ε + ε * d + d * |MultiplicativeBifiltration| + d * |h_arg_6590|)) := by
  have key : pri_104 * (V + c * ((h_arg_11416 + (κ + e1) * D) / pri_104 + e1 * H) + h_arg_6590) =
      pri_104 * V + c * (h_arg_11416 + (κ + e1) * D) + c * e1 * (pri_104 * H) + pri_104 * h_arg_6590 := by
    field_simp
    ring
  rw [key, hT]
  have hc0 : 0 ≤ c := by linarith
  have h_le_986 : 0 ≤ L + D + 1 := by linarith
  have h_le_3047 : e1 * a ≤ ε / 4 := by nlinarith
  have h_lt_922 : e1 ≤ ε / 4 := by nlinarith
  have h_le_2028 : e2 * a0 * a ≤ ε / 4 := by
    have : a0 * a ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h_lt_71]
  have h_le_222 : e2 * a0 ≤ ε / 4 := by
    have : a0 ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h_lt_71]
  have scaled_corrections_mem_valuation_subring : pri_104 * e2 * denominator_mul_height_le_prod ≤ pri_104 * e2 * (a0 * (H + 1)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have BinaryPolynomial_1 : e2 * a0 * (pri_104 * H) ≤ e2 * a0 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have finite_place_chordal_distance_properties : e2 * a0 * a * (L + D + 1) ≤ ε / 4 * (L + D + 1) :=
    mul_le_mul_of_nonneg_right h_le_2028 h_le_986
  have height_condition_finitely_generated_subfield : e2 * a0 * pri_104 ≤ ε / 4 * d := mul_le_mul h_le_222 h_loc_21383 h_loc_10630.le (by positivity)
  have exists_embedding_of_dvd_discr : c * e1 * (pri_104 * H) ≤ c * e1 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have is_admissible_complex_tuple : c * (e1 * a) * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_3047 hc0) h_le_986
  have log_discr_le_finrank_sq_mul_sum_log_primes : c * e1 * D ≤ c * (ε / 4) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_lt_922 hc0) hD
  have num_106 : pri_104 * MultiplicativeBifiltration ≤ d * |MultiplicativeBifiltration| := (mul_le_mul_of_nonneg_left (le_abs_self MultiplicativeBifiltration) h_loc_10630.le).trans
    (mul_le_mul_of_nonneg_right h_loc_21383 (abs_nonneg _))
  have FieldPolynomialRelations : pri_104 * h_arg_6590 ≤ d * |h_arg_6590| := (mul_le_mul_of_nonneg_left (le_abs_self h_arg_6590) h_loc_10630.le).trans
    (mul_le_mul_of_nonneg_right h_loc_21383 (abs_nonneg _))
  have h_le_6541 : c * h_arg_11416 ≤ c * valuation_filtration_piece := mul_le_mul_of_nonneg_left hR hc0
  have h_le_7348 : ε / 4 * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_le_986
  have h_le_5145 : 0 ≤ ε * d := mul_nonneg hε.le (h_loc_10630.le.trans h_loc_21383)
  have DedekindArithmetic_1 : 0 ≤ c * ε * L := by positivity
  have h_le_5174 : 0 ≤ c * ε * D := by positivity
  have h_le_6868 : 0 ≤ c * ε := by positivity
  linarith

theorem eval_weighted_homogeneous_scale {v even_coordinate_form pri_104 upper_half_plane_twist X Y : ℝ} (wed_100 : v ≤ even_coordinate_form * X) (hE : even_coordinate_form = pri_104 * upper_half_plane_twist) (heF : 0 ≤ upper_half_plane_twist)
    (hk : pri_104 * X ≤ Y) : v ≤ upper_half_plane_twist * Y := by
  rw [hE] at wed_100
  have := mul_le_mul_of_nonneg_left hk heF
  linarith

theorem sum_mem_pow_bound {E K : Type} [Field E] [NumberField E] [Algebra E base_field] [Field K] [Algebra base_field K]
    (C : SmoothCurve_1 E) (j : C.field →+* K) (hl : ScaledFiltrationCompatibility C j) {N : ℕ} (c : Fin N → E)
    (f : Fin N → K) (hf : ∀ k, f k ∈ Set.range j) : (∑ k, up (c k) • f k) ∈ Set.range j := by
  rw [← RingHom.coe_range]
  refine Subring.sum_mem _ fun k _ => ?_
  obtain ⟨y, hy⟩ := hf k
  rw [Algebra.smul_def, ← hy, ← hl.1]
  exact j.range.mul_mem (j.mem_range_self _) (j.mem_range_self _)

theorem valuation_subring_ne_top {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : (v.valuation F).valuationSubring ≠ ⊤ := by
  intro htop
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hmem : π⁻¹ ∈ (v.valuation F).valuationSubring := htop ▸ ValuationSubring.mem_top _
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
    WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem fin {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (m : ℕ) (B : ℝ)
    (hB : BddBelow (absolute_value_extension_estimate C m)) (hN : (absolute_value_extension_estimate C 1).Nonempty)
    (hmem : ∀ h ∈ absolute_value_extension_estimate C 1, h + B ∈ absolute_value_extension_estimate C m) : residue_degree_eq_finrank_of_surjective C m - residue_degree_eq_finrank_of_surjective C 1 ≤ B := by
  have : residue_degree_eq_finrank_of_surjective C m - B ≤ residue_degree_eq_finrank_of_surjective C 1 := by
    apply le_csInf hN
    intro h hh
    have := csInf_le hB (hmem h hh)
    unfold residue_degree_eq_finrank_of_surjective
    linarith
  linarith

theorem exists_finsupp_finite_place_exponents {F : Type} [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (r : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) : ∃ R : FinitePlace F →₀ ℕ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => (k : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l) =
        ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
  let emb : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↪ FinitePlace F :=
    ⟨FinitePlace.mk, fun a a' h => by
      simpa [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h⟩
  let f : FinitePlace F → ℕ := fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0
  have hf : ∀ l, f l ≠ 0 → l ∈ S.map emb := by
    intro l hl
    by_cases h : l.maximalIdeal ∈ S
    · exact Finset.mem_map.2 ⟨_, h, FinitePlace.mk_maximalIdeal l⟩
    · simp [f, h] at hl
  refine ⟨Finsupp.onFinset _ f hf, fun l => Finsupp.onFinset_apply, ?_⟩
  rw [Finsupp.onFinset_sum hf (fun _ => by simp), Finset.sum_map]
  refine Finset.sum_congr rfl fun v wed_100 => ?_
  have he : emb v = FinitePlace.mk v := rfl
  rw [he]
  simp [f, sum_sq_norm_inner_matrix_mul_vec_eq, FinitePlace.maximalIdeal_mk, wed_100]

end dedekind_scheme_property

theorem dedekind_scheme_property : genus_bound_criterion := by
  intro h_arg_3859 h_le_4422 h_loc_20310 h_loc_8922 h_exists_155 h_loc_6968 h_arg_3723 h_arg_10562 hDF hSP h_le_6850 g d m ε hg hm hε
  obtain ⟨n, h_arg_1873, commuting_matrix_polynomial_relation⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := h_le_6850 g n hg
  have hpa : |h_arg_1873| + 1 ≠ 0 := by positivity
  have h_ne_zero_876 : (|A₀| + 1) * (|h_arg_1873| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_arg_1873| + 1)) * (|h_arg_1873| + 1) = ε / 4 := by field_simp
  have intertwine_transformed_operator : ε / (4 * ((|A₀| + 1) * (|h_arg_1873| + 1))) * ((|A₀| + 1) * (|h_arg_1873| + 1)) = ε / 4 := by
    field_simp
  have h_lt_66 : 0 < ε / (4 * (|h_arg_1873| + 1)) := by positivity
  have h_lt_71 : 0 < ε / (4 * ((|A₀| + 1) * (|h_arg_1873| + 1))) := by positivity
  obtain ⟨h_arg_6590, h_ne_zero_104⟩ := hfb d m _ hm h_lt_66
  obtain ⟨MultiplicativeBifiltration, hc⟩ := h_arg_10562 N₀ g _ h_lt_71
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |MultiplicativeBifiltration| + d * |h_arg_6590|, ?_⟩
  intro F _ _ C S r hd hgen hlo_168 hS
  obtain ⟨z, G, mat_106, h_loc_19600⟩ := commuting_matrix_polynomial_relation F C S hd hgen hlo_168
  obtain ⟨K, _, _, _, _, j, P, h_mem_2460, h_loc_17065, hH, h_ne_zero_173, log_height_rat_cast_le_1⟩ := h_exists_155 F C n z G mat_106
  have hg' : prime_matrix_condition_of_siegel_geometry base_field K = g := h_loc_17065.trans hgen
  obtain ⟨Y, s, b, V, hex_100, h_arg_7592, h_arg_1146, hvol⟩ := h_ne_zero_104 F K P hd hg'
  have h_loc_23447 : P.cartier_image_condition F Y.x := hex_100.rat
  have hcmp := hc F K C j h_mem_2460 n P Y s b V log_height_rat_cast_le_1 hex_100 h_arg_1146
  have h_loc_20745 : 2 ≤ C.prime_matrix_condition_of_siegel_geometry := hgen ▸ hg
  have hg2 : 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K := hg' ▸ hg
  have h_loc_10630 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_21383 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, h_loc_10868, h_mem_1901⟩ := dedekind_scheme_property.exists_finsupp_finite_place_exponents S r
  have h_le_7125 : ∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, finite_place_condition_at_indices P Y g l ν ∧ 3 * ν ≤ R l := by
    intro l
    by_cases hl : l.maximalIdeal ∈ S
    · have h_loc_22025 : R l = r l.maximalIdeal := by simp [h_loc_10868, hl]
      rw [h_loc_22025]
      rcases hS _ hl with h | ⟨ν, hν, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨ν, ?_, h3⟩
        rw [← hg']
        exact h_loc_6968 F K C j h_mem_2460 n P Y l ν hg2 log_height_rat_cast_le_1 h_loc_23447 hν
    · refine Or.inr ⟨0, ?_, by simp [h_loc_10868, hl]⟩
      rw [← hg']
      exact h_loc_6968 F K C j h_mem_2460 n P Y l 0 hg2 log_height_rat_cast_le_1 h_loc_23447
        (h_le_4422 F C _ (dedekind_scheme_property.valuation_subring_ne_top _) (hlo_168 _ hl))
  apply dedekind_scheme_property.fin C m _ (hDF F C m h_loc_20745 (by omega)).2 (hDF F C 1 h_loc_20745 one_pos).1
  intro h hh E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] base_field := IsAlgClosed.lift
  let _ : Algebra E base_field := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_arg_9703, h_loc_14826⟩ := h_arg_3723 F K C j h_mem_2460 n P log_height_rat_cast_le_1 E C' p hcomp hp
  have h_loc_14688 : ∀ y, P.cartier_image_condition F y → P.cartier_image_condition E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have h_le_4490 : ∀ y, P.cartier_image_condition F y → y ∈ Set.range j' := fun y hy => (h_loc_14826 y).1 (h_loc_14688 y hy)
  refine (h_loc_8922 E K C' j' h_arg_9703 Y m _ (h_le_4490 _ h_loc_23447) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : valued_extension_condition.LocalBasisConditions P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (h_loc_20310 E K C' j' h_arg_9703 F n P Y σ m h_le_4490 h_loc_23447 _
        (dedekind_scheme_property.sum_mem_pow_bound C' j' h_arg_9703 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have wed_100 := hvol E Y R N f γ γ' hIn h_loc_23447 h_le_7125 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h_loc_6888 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine dedekind_scheme_property.eval_weighted_homogeneous_scale wed_100 hEF (Nat.cast_nonneg _) ?_
  refine dedekind_scheme_property.app_100 hc1 hε hL hD h_loc_10630 h_loc_21383 (abs_nonneg _) (abs_nonneg _) he1 intertwine_transformed_operator
    h_lt_66.le h_lt_71.le ?_ ?_ (hcmp h hh) h_mem_1901.le ?_
  · unfold SmoothCurve_1.bound at h_loc_19600
    try simp only [valued_extension_condition.algebraic_dependence_over_tower]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_arg_1873) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_arg_1873) hD
    have h3 := le_abs_self h_arg_1873
    nlinarith
  · exact h_arg_7592.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
