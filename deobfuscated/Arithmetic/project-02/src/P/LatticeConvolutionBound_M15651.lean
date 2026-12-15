import P.IsDedekindOrder_M64888
import P.ExistsFinsuppFinitePlaceExponents_M72071
import P.IntermediateFieldDegreeConditionHolds_M89519
import P.IsUnitOfSpecializedBlockMatrix_M06890
import P.SchemeCriterion_M54204
import P.SchemePropertyOfIntermediateField_M10930
import P.AevalMapSubring_M76735

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.NumberFieldDegree
open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition IsDedekindDomain EffectiveForm_1
open scoped Classical

theorem modular_transition {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) {J : ℕ} (blo_104 : (2 * g - 2 + 3 * dim g 2) / ε ≤ J)
    (ν : ℕ) (m : ℕ → ℕ) (s : ℝ) (hν : ν ≤ dim g 2) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s) : ∃ κ : exponent_vector_bound g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.weighted_product_le_of_bounds ≤ weighted_product_le_of_bounds g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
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

def lattice_convolution_dedekind_norm_condition : Prop := ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧ ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε →
  ∃ A : ℝ, A = c (g, d, m, exi_112 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve_1 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, valuation_threshold_condition C (l.valuation F).valuationSubring s ∧ weighted_product_le_of_bounds g s ≤ r l) → ∃ V : ℝ,
    (∀ h ∈ absolute_value_extension_estimate C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ absolute_value_extension_estimate C m

theorem lattice_convolution_bound (h_le_4422 : Scheme.valuation_level_zero_of_frobenius_lift) (h_loc_20310 : embedding_order_of_pair_size) (h_loc_8922 : intermediate_field_valuation_condition_1) (h_exists_155 : Base)
    (h_loc_6968 : arithmetic_place_condition_2) (h_arg_3723 : GermEmbedding) (h_arg_10562 : dedekind_norm_condition_26) (hSP : quadratic_presentation_height_bound) (h_le_6850 : marked_node_frame_height_bounds) : lattice_convolution_dedekind_norm_condition := by
  obtain ⟨cn, coeff_add_2, first_factor_relation_of_product, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cf, is_term_binary_nat, t₀, aeval_mem_span_of_quotient_span, h_le_6850⟩ := h_le_6850
  obtain ⟨cc, scaled_matrix_product_expansion, h_arg_10562⟩ := h_arg_10562
  obtain ⟨relation_idempotent_presentation, symplectic_pairing_from_rows, h_loc_17283⟩ : ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → ℕ, SublatticeShiftAndTailConditions c ∧ ∀ p,
      c p = ⌈(2 * p.1 - 2 + 3 * ((2 * 2 - 1) * (p.1 - 1) : ℕ) : ℝ) / p.2.2.2.val⌉₊ :=
    ⟨_, (SublatticeShiftAndTailConditions.bounded_sum_div (by fun_prop) (by fun_prop)).bounded_sum_nat_ceil, fun _ => rfl⟩
  obtain ⟨c1, t1, e1⟩ : ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → eval_translated_entry, SublatticeShiftAndTailConditions c ∧ ∀ p,
      c p = exi_112 (p.2.2.2.val / (4 * (|coeff_add_2 (p.1, p.2.1)| + 1))) :=
    ⟨_, SublatticeShiftAndTailConditions.bounded_sum_weighted (by fun_prop) (by fun_prop) fun p => by linarith [abs_nonneg (coeff_add_2 (p.1, p.2.1))], fun _ => rfl⟩
  obtain ⟨c2, t2, e2⟩ : ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → eval_translated_entry, SublatticeShiftAndTailConditions c ∧ ∀ p,
      c p = exi_112 (p.2.2.2.val / (4 * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|coeff_add_2 (p.1, p.2.1)| + 1)))) :=
    ⟨_, SublatticeShiftAndTailConditions.bounded_sum_weighted (by fun_prop) (by fun_prop) fun p => by
      nlinarith [abs_nonneg (coeff_add_2 (p.1, p.2.1)), abs_nonneg (c₀ (p.1, cn (p.1, p.2.1)))], fun _ => rfl⟩
  refine ⟨fun p => (p.2.2.1 : ℝ) * ((p.2.2.1 : ℝ) - 1) / 2 * p.2.2.2.val + p.2.2.2.val * p.2.1 +
    p.2.1 * |cc (cN (p.1, cn (p.1, p.2.1)), p.1, c2 p)| +
    p.2.1 * |cf (p.1, cn (p.1, p.2.1), relation_idempotent_presentation p, p.2.1, p.2.2.1, c1 p)|, by fun_prop, fun g d m ε hg hm hε => ?_⟩
  obtain ⟨n, h_arg_1873, en, complex_linear_part_basis, commuting_matrix_polynomial_relation⟩ := hSP g d hg
  obtain ⟨N₀, A₀, lie_adjoint_matrix, e₀, hfb⟩ := h_le_6850 g n hg
  obtain ⟨J, h_arg_5045⟩ : ∃ J, J = relation_idempotent_presentation (g, d, m, exi_112 ε) := ⟨_, rfl⟩
  have blo_104 := modular_transition hg hε (J := J) (by rw [h_arg_5045, h_loc_17283]; exact Nat.le_ceil _)
  have hpa : |h_arg_1873| + 1 ≠ 0 := by positivity
  have h_ne_zero_876 : (|A₀| + 1) * (|h_arg_1873| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_arg_1873| + 1)) * (|h_arg_1873| + 1) = ε / 4 := by field_simp
  have intertwine_transformed_operator : ε / (4 * ((|A₀| + 1) * (|h_arg_1873| + 1))) * ((|A₀| + 1) * (|h_arg_1873| + 1)) = ε / 4 := by
    field_simp
  have h_lt_66 : 0 < ε / (4 * (|h_arg_1873| + 1)) := by positivity
  have h_lt_71 : 0 < ε / (4 * ((|A₀| + 1) * (|h_arg_1873| + 1))) := by positivity
  obtain ⟨h_arg_6590, lie_generators_eq_smul, h_ne_zero_104⟩ := hfb J d m _ hm h_lt_66
  obtain ⟨MultiplicativeBifiltration, aeval_tower_eq_eval_map, hc⟩ := h_arg_10562 N₀ g _ h_lt_71
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |MultiplicativeBifiltration| + d * |h_arg_6590|, by
    simp only [e1, e2, lie_generators_eq_smul, aeval_tower_eq_eval_map, h_arg_5045, lie_adjoint_matrix, e₀, en, complex_linear_part_basis], ?_⟩
  clear lie_generators_eq_smul aeval_tower_eq_eval_map h_arg_5045 lie_adjoint_matrix e₀ en complex_linear_part_basis e1 e2 h_loc_17283
  intro F _ _ C S r hd hgen hlo_168 hS
  obtain ⟨z, G, mat_106, h_loc_19600⟩ := commuting_matrix_polynomial_relation F C S hd hgen hlo_168
  obtain ⟨K, _, _, _, _, j, P, h_mem_2460, h_loc_17065, hH, h_ne_zero_173, log_height_rat_cast_le_1⟩ := h_exists_155 F C n z G mat_106
  have hg' : prime_matrix_condition_of_siegel_geometry base_field K = g := h_loc_17065.trans hgen
  obtain ⟨Y, s, b, V, hex_100, h_arg_7592, h_arg_1146, hvol⟩ := h_ne_zero_104 F K P hd hg'
  have h_loc_23447 : P.cartier_image_condition F Y.x := hex_100.rat
  have hcmp := hc F K C j h_mem_2460 n P Y s b V log_height_rat_cast_le_1 hex_100 h_arg_1146
  have hg2 : 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K := hg' ▸ hg
  have h_loc_10630 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_21383 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, h_loc_10868, h_mem_1901⟩ := exists_finsupp_finite_place_exponents S fun l => r l + ε
  have h_le_7125 : ∀ l, rational_functional_bound P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ h_loc_6968 F K C j h_mem_2460 n P Y l s hg2 log_height_rat_cast_le_1 h_loc_23447 h
    rw [h_loc_10868]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := blo_104 ν m s h1 h2 h3
        exact .inr ⟨κ, absolute_value_bound_antitone h4 mul_106, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (threshold_of_scheme_condition (h_le_4422 F C _ (dedekind_scheme_property.valuation_subring_ne_top _) (hlo_168 _ hl)))
      exact rational_functional_bound_zero J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |h_arg_1873| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold SmoothCurve_1.bound at h_loc_19600
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_arg_1873) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_arg_1873) hD
    have h3 := le_abs_self h_arg_1873
    linarith
  have hb := h_arg_7592.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  refine ⟨_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  intro E _ _ _ C' p hp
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
  have wed_100 := hvol E R N f γ γ' hIn h_le_7125 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h_loc_6888 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine dedekind_scheme_property.eval_weighted_homogeneous_scale wed_100 hEF (Nat.cast_nonneg _) ?_
  refine dedekind_scheme_property.app_100 hc1 hε hL hD h_loc_10630 h_loc_21383 (abs_nonneg _) (abs_nonneg _) he1 intertwine_transformed_operator
    h_lt_66.le h_lt_71.le hQ hb (sub_add_cancel _ _).ge h_mem_1901.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem height_one_of_field_condition (h : lattice_convolution_dedekind_norm_condition) (hF : number_field_ideal_condition_16) : curve_degree_difference_discriminant_bound := by
  obtain ⟨c, scaled_matrix_product_expansion, h⟩ := h
  have t : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × eval_translated_entry => exi_112 (p.2.2.2.val / 2) :=
    SublatticeShiftAndTailConditions.bounded_sum_weighted (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, p.2.2.1, exi_112 (p.2.2.2.val / 2)),
    scaled_matrix_product_expansion.comp (.exi_114 (by fun_prop) (.exi_114 (by fun_prop) (.exi_114 (by fun_prop) t))), fun g d m ε hg hm hε => ?_⟩
  obtain ⟨A, eA, h⟩ := h g d m (ε / 2) hg hm (half_pos hε)
  refine ⟨A, eA, fun F _ _ C S r hd hgen hlo_168 hS => ?_⟩
  obtain ⟨V, h1, h2⟩ := h F C S r hd hgen hlo_168 hS
  have e1 : V ≤ residue_degree_eq_finrank_of_surjective C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : residue_degree_eq_finrank_of_surjective C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have h_loc_6888 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have spe_100 := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (log_abs_discriminant_nonneg_1 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.NumberFieldDegree

namespace w_arith.EffectiveForm_1
open ValuedFieldExtensions_5 ConePolynomialSystem

theorem dedekind_ideal_property_1 : prime_norm_condition_5 := fun g l f c p b =>
  have mul_idempotent_both := scheme_property_of_intermediate_field g.scheme_absolute_value_data
  NumberFieldDegree.height_one_of_field_condition (NumberFieldDegree.lattice_convolution_bound g.scheme_valuation_property_1 (scheme_criterion g.has_100 g.scheme_absolute_value_data g.place_condition_1 g.field_algebra_condition_17 mul_idempotent_both)
    (ring_property_of_valuation g.has_100 g.place g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.number_field_abs_value_condition_3 g.submodule_independence_1 g.finite_submodule_data g.number_field_extension_condition_157 mul_idempotent_both)
    (intermediate_field_degree_condition_holds g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.submodule_independence_1 g.scheme_polynomial_condition g.tower_1) l (scheme_property_of_subfield g.scheme_absolute_value_data g.place) c p b) f

end w_arith.EffectiveForm_1
