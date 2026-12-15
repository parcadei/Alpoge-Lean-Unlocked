import P.ArithmeticFunctionFamilyOfIntertwining_M40825
import P.ExistsMonicDivisionDegreeBound_M09255
set_option autoImplicit false

open ComplexArithmetic.K NumberFieldEmbeddings_1 NumberFieldEmbeddings_1.RelativeForm_1 in
theorem CanonicalHeights_1.P.integrality_of_measure_bound (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (tr : NumberFieldEmbeddings_1.etale_presentation_with_log_height_bound) (add : NumberFieldEmbeddings_1.RelativeForm_1.theta_coordinate_finite_sum_condition) (clear : NumberFieldEmbeddings_1.RelativeForm_1.chart_good_locus)
    (least : NumberFieldEmbeddings_1.RelativeForm_1.arithmetic_scheme_bound_1) (monic : NumberFieldEmbeddings_1.RelativeForm_1.arithmetic_scheme_lifting_condition) : CanonicalHeights_1.intertwining_dedekind_field_condition := by
  intro _ G M L _ z hi M0 hM f fr
  have h0 := Height.logHeight_nonneg z.y
  obtain ⟨x, reindex_sum_matrix, hx⟩ := tr G 4 M L z M0 (Dvd.dvd.trans (dvd_mul_right _ _) hM) 0
  have t0 : torsion_card_le_degree_pow M (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 := by
    unfold torsion_card_le_degree_pow
    rw [show exists_kernel_vector_or_bounded_multiplier (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), smul_zero]
  rw [t0, hi] at reindex_sum_matrix
  obtain ⟨d, d0, hd⟩ := CanonicalHeights_1.P.IntegralPolynomial_6.exists_common_denominator x hx (clear L _ x).1
  obtain ⟨m, m0, hm, mollify_support_and_fderiv⟩ := (clear L _ fun b => d * x b).2 _ (mul_nonneg zero_le_two h0) hd
  obtain ⟨S, T, coefficient_ring_hom_1, h_loc_19458, hA⟩ := add G z.Ω (fun b => ((d * x b : L) : CanonicalHeights_1.Q)) m z.exi_130 (CanonicalHeights_1.P.IntegralPolynomial_6.rep _ d0 reindex_sum_matrix)
    fun b => ⟨(hd b).1.map (algebraMap L CanonicalHeights_1.Q).toIntAlgHom, fun e => mollify_support_and_fderiv b fun e' => e (congrArg Subtype.val e')⟩
  choose v sum_mul_map_sub_sum wed_100 ev using fun i => least G M L z hi M0 hM f i fr
  choose c c0 hc using fun i => CanonicalHeights_1.P.IntegralPolynomial_6.exists_common_denominator (v i) (wed_100 i) (clear L _ (v i)).1
  have e : ∀ i, rational_shadow_estimate (fun w => c i * v i w) = Polynomial.C (MvPolynomial.C (c i : CanonicalHeights_1.Q)) * rational_shadow_estimate (v i) := fun i =>
    CanonicalHeights_1.P.IntegralPolynomial_6.rel (algebraMap L CanonicalHeights_1.Q) (c i) (v i) _
  have s := fun i => CanonicalHeights_1.P.IntegralPolynomial_6.coefficient_property_of_finite_expansion (d := MvPolynomial.C (c i : CanonicalHeights_1.Q)) (MvPolynomial.C_ne_zero.2 fun q => c0 i (Subtype.ext q)) (sum_mul_map_sub_sum i)
  obtain ⟨u, n, n0, hn, hE⟩ := monic L _ G _ _ _ (fun i w => c i * v i w) le_rfl (by positivity) fun i => ⟨(e i).symm ▸ s i, hc i⟩
  have cd : Fintype.card (FiniteRelationWitnesses (Fin G) 4) = 4 ^ G * 4 ^ G := by simp
  have hT := (CanonicalHeights_1.P.IntegralPolynomial_6.linear_differential_operator_identity (G := G) le_rfl).trans (canonical_height_bound.2.2.1 0 G (G + 16) (le_trans (Nat.add_le_add_left (by norm_num) G) (canonical_height_bound.2.1 0 G)))
  rw [← cd, zero_add] at hT
  generalize CanonicalHeights_1.exists_ring_maps_with_nilpotent_images 1 G = τ at hT ⊢
  refine ⟨4 ^ G * m ^ 2 * n, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m0)) n0, CanonicalHeights_1.P.IntegralPolynomial_6.logarithmic_size_estimate Module.finrank_pos h0 m0 n0 hT hm hn,
    ⟨S, fun t a => n * T t a, coefficient_ring_hom_1, fun t a => (isIntegral_natCast n).mul (h_loc_19458 t a), fun b b' => (hA b b').imp fun y hy => ⟨hy.1, fun t => CanonicalHeights_1.P.IntegralPolynomial_6.exists_computable_theta_level n (hy.2 t)⟩⟩,
    u, _, _, fun i => ⟨⟨(hE i).monic, (hE i).degree, (hE i).exists_int_of_linear_tests, CanonicalHeights_1.P.IntegralPolynomial_6.exists_monic_division_degree_bound _ (hE i).leading, ?_⟩, fun b hb => ?_⟩⟩
  · obtain ⟨a, b, r, h1, h2, h3⟩ := (hE i).simple
    exact ⟨a, b, r, h1, h2, CanonicalHeights_1.P.IntegralPolynomial_6.exists_monic_division_degree_bound _ h3⟩
  · have := CanonicalHeights_1.P.IntegralPolynomial_6.coordinate_derivative_of_simple_root (s i).1 _ (ev i b hb)
    rw [← e i] at this
    exact this
