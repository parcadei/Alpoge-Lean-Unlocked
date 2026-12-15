import P.BivariateHeightSumLe_M48713
import P.MonicRelationAtTranscendental_M71643
import P.ExistsIntegralMultipleLogBound_M77500
import P.PolynomialBoundOneLeOne_M18122
import P.ExistsBoundedSeparableRadical_M35472

noncomputable section
namespace w_arith.IntegralPoints_1.intermediate_number_field_condition_2
open NumberField Polynomial IntermediateField Module PlaneModel_1 D

theorem exists_small_nonvanishing_evaluation {R : Type} [CommRing R] [IsDomain R] [CharZero R] (G : MvPolynomial (Fin 2) R)
    (hne_106 : G ≠ 0) : ∃ κ ≤ G.totalDegree, (binary_specialization_1 G G.totalDegree).eval (κ : R) ≠ 0 := by
  classical
  set N := G.totalDegree with hN
  have eva_108 : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hne_106 (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨d, hd, h_le_4383⟩ := Finset.exists_mem_eq_sup G.support eva_108 (fun s ↦ s.sum fun _ e ↦ e)
  have h_loc_21232 : d 0 + d 1 = N := by
    have h : N = d.sum fun _ e ↦ e := h_le_4383
    rw [h, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hcoeff : (binary_specialization_1 G N).coeff (d 0) = G.coeff d := by
    rw [binary_specialization_1, finset_sum_coeff, Finset.sum_eq_single d]
    · rw [if_pos h_loc_21232, coeff_monomial, if_pos rfl]
    · intro b _ noe_100
      split_ifs with h
      · rw [coeff_monomial, if_neg]
        intro h0
        apply noe_100
        ext k
        fin_cases k
        · exact h0
        · show b 1 = d 1
          omega
      · rfl
    · intro h
      exact absurd hd h
  have hp0 : binary_specialization_1 G N ≠ 0 := fun h ↦ by
    have h' := hcoeff
    rw [h, coeff_zero] at h'
    exact (MvPolynomial.mem_support_iff.mp hd) h'.symm
  have exists_weighted_homogeneous_monic_relation : (binary_specialization_1 G N).natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun b hb ↦ by
    have := support_degree_le_product le_rfl hb
    split_ifs
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  by_contra szp_100
  push_neg at szp_100
  have hsub : ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : R))).val ⊆ (binary_specialization_1 G N).roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [mem_roots hp0]
    exact szp_100 k (by rw [Finset.mem_range] at hk; omega)
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

theorem cubic_height_bound (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1) ≤
      6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  have h_diff_78 : 1 ≤ (d : ℝ) * (H + 1) := by nlinarith
  have h1 : 2 * (δ : ℝ) + 2 ≤ 2 * ((δ : ℝ) + 2) := by linarith
  have h2 : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ 2 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ 2 * (d : ℝ) * (H + 1) := by positivity
    nlinarith
  have h3 : (δ : ℝ) * (δ + 2) + 1 ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h4 : (δ : ℝ) * (δ + 2) + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have h5 : ((δ : ℝ) + 2) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (d * (H + 1)) := le_mul_of_one_le_right (by positivity) h_diff_78
    nlinarith
  calc (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1)
      ≤ (2 * ((δ : ℝ) + 2)) * (3 * (d * ((δ : ℝ) + 2) ^ 2 * (H + 1))) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by ring

theorem log_height_polynomial_bound (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ ((δ : ℝ) * d + 2) ^ 20 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  set u : ℝ := (δ : ℝ) + 2 with hu
  set D : ℝ := (d : ℝ) with hD
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h_diff_78 : 1 ≤ D * (H + 1) := by nlinarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) = 2 * (δ : ℝ) ^ 3 := by push_cast; ring
  have h_loc_6260 : 2 * (δ : ℝ) ^ 3 ≤ 2 * u ^ 3 := by gcongr; linarith
  have h_le_5906 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have h_loc_23024 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hP : 1 ≤ D * u ^ 6 * (H + 1) := by
    have : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    nlinarith
  have exh_100 : Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤ 9 * (D * u ^ 6 * (H + 1)) := by
    have h := Real.log_le_sub_one_of_pos (x := 4 * (2 * (δ : ℝ) ^ 3) + 4) (by positivity)
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  have h_le_4055 : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) ≤ 7 * (D * u ^ 6 * (H + 1)) := by
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  rw [hn]
  have hsum : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤
      16 * (D * u ^ 6 * (H + 1)) := by linarith
  have hnn : 0 ≤ u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) := by
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 4 * (2 * (δ : ℝ) ^ 3) + 4 by
      nlinarith [pow_nonneg (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ) 3])
    have h2 : 0 ≤ 6 * D * u ^ 3 * (H + 1) + 1 := by nlinarith
    nlinarith
  have wed_100 : u ≤ (δ : ℝ) * D + 2 := by rw [hu]; nlinarith
  have h_loc_22464 : D ≤ (δ : ℝ) * D + 2 := by nlinarith
  have hv1 : 1 ≤ (δ : ℝ) * D + 2 := by linarith
  calc 2 * (δ : ℝ) ^ 3 * (u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4))
      ≤ 2 * u ^ 3 * (16 * (D * u ^ 6 * (H + 1))) := mul_le_mul h_loc_6260 hsum hnn (by nlinarith)
    _ = 32 * D * u ^ 9 * (H + 1) := by ring
    _ ≤ u ^ 4 * D * u ^ 9 * (H + 1) := by
        have : (32 : ℝ) ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hu3 4]
        gcongr
    _ = D * u ^ 13 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) * ((δ : ℝ) * D + 2) ^ 13 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * D + 2) ^ 14 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) ^ 20 * (H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv1 (by norm_num)) (by linarith)

theorem plane_model_size_mono {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : PlaneModel_1.Sized_1 P n Λ) (hΛ : Λ ≤ Λ') : PlaneModel_1.Sized_1 P n Λ' :=
  ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun j ↦ ((h.2 k).2 j).trans hΛ⟩⟩

set_option maxHeartbeats 800000 in
theorem exists_quartic_duplication_matrix (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (G : MvPolynomial (Fin 2) K)
    (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (x y : Ω) (d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) (Λ : ℝ)
    (hΛ : ((δ : ℝ) * d + 2) ^ 20 * (H + 1) ≤ Λ) (c : 𝓞 K) (hc : c ≠ 0) (G₀ : MvPolynomial (Fin 2) (𝓞 K))
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (c : K) * G)
    (h_loc_2879 : ∀ local_congruence_of_intertwining, Real.log (max 1 (house ((G₀.coeff local_congruence_of_intertwining : 𝓞 K) : K))) ≤ 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1))
    (hδ : G.totalDegree ≤ δ) (hgen : FieldTuple (MvPolynomial.map i G) x y) :
    ∃ (M : ProjectiveImageCriterion K δ Λ) (C : FixedPairDecomposition Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ Λ ∧ C.t = x - κ * y ∧
      M.DifferentialCoordinateSystem i C (algebraMap Alg_100 Ω (i a₀) * y) ∧ conjugate_point_condition M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value_1 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0 := by
  obtain ⟨hirr, hx, hxy, scaled_root_bound⟩ := hgen
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* Alg_100 := i.comp (algebraMap (𝓞 K) K) with h_arg_5757
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h ↦ Polynomial.map_injective f hf h
  have h_le_8713 : (c : K) ≠ 0 := fun h ↦ hc (halg (by simpa using h))
  have h_lt_1145 : MvPolynomial.map f G₀ = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [h_arg_5757, ← MvPolynomial.map_map, hG₀, map_mul, MvPolynomial.map_C]
  have h_irred_44 : Irreducible (MvPolynomial.map f G₀) := by
    rw [h_lt_1145]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero i).mpr h_le_8713)).map MvPolynomial.C)).mpr hirr
  have h_loc_25091 : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) = 0 := by rw [h_lt_1145, map_mul, scaled_root_bound, mul_zero]
  have h_ne_zero_560 : G₀ ≠ 0 := fun h ↦ h_irred_44.ne_zero (by rw [h, map_zero])
  have prime_bound_le : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hδ)
  set N := G₀.totalDegree with h_loc_22791
  have hN1 : 1 ≤ N := by
    by_contra h0
    have lie_103 : N = 0 := by omega
    have hc0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp lie_103
    rw [hc0, MvPolynomial.map_C] at h_irred_44
    by_cases hz : f (G₀.coeff 0) = 0
    · exact h_irred_44.ne_zero (by rw [hz, map_zero])
    · exact h_irred_44.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  have hδ1 : 1 ≤ δ := hN1.trans prime_bound_le
  obtain ⟨κ, h_le_1864, ha0⟩ := exists_small_nonvanishing_evaluation G₀ h_ne_zero_560
  set a₀ : 𝓞 K := (binary_specialization_1 G₀ N).eval (κ : 𝓞 K) with ha₀
  set g := finite_polynomial_system_estimate G₀ N a₀ κ with hg
  obtain ⟨h_monic_17, h_loc_11898⟩ := system_polynomial_monic_and_degree G₀ N a₀ (κ : 𝓞 K) hN1 le_rfl
  have h_le_3987 : conjugate_point_condition g N := conjugate_point_condition_of_degree_le G₀ N a₀ (κ : 𝓞 K) le_rfl
  have hA : f a₀ ≠ 0 := (map_ne_zero_iff f hf).mpr ha0
  have hA' : algebraMap Alg_100 Ω (f a₀) ≠ 0 := (_root_.map_ne_zero _).mpr hA
  have exi_115 : MvPolynomial.eval₂ ((algebraMap Alg_100 Ω).comp f) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) =
        MvPolynomial.eval₂ ((algebraMap Alg_100 Ω).comp f) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rw [← h, h_loc_25091]
  have com_102 : g.eval₂ (eval₂RingHom ((algebraMap Alg_100 Ω).comp f) (x - κ * y)) (algebraMap Alg_100 Ω (f a₀) * y) = 0 := by
    have h := affine_specialization_identity ((algebraMap Alg_100 Ω).comp f) G₀ N (κ : 𝓞 K) hN1 le_rfl (x - κ * y) y
    rw [map_natCast, sub_add_cancel, exi_115, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hA'
    · exact h
  have trace_bound_of_entry_bounds := monic_relation_at_transcendental f g h_monic_17 x y (f a₀) hA κ hx com_102
  have h_loc_6534 := adjoin_shear_scale_eq_top x y (f a₀) hA κ hxy
  have h_irred_29 := irreducible_bivariate_of_linear_change f G₀ N κ hN1 le_rfl hA h_irred_44
  have dimension_eq_1 : MvPolynomial.aeval ![x - κ * y, algebraMap Alg_100 Ω (f a₀) * y] (iterated_polynomial_to_bivariate (g.map (mapRingHom f))) = 0 := by
    rw [eval_mapped_bivariate_polynomial]
    exact com_102
  obtain ⟨C', h_arg_14810, h_arg_752⟩ := exists_eventual_residue_bound _ _ _ 0 trace_bound_of_entry_bounds h_loc_6534 dimension_eq_1 h_irred_29
  have h_le_5521 : C'.residue_degree_eq_finrank_of_surjective = N := by
    rw [h_arg_752, bivariate_to_iterated_roundtrip, natDegree_map_eq_of_injective hfK, h_loc_11898]
  have heq : Alg_100⟮x - κ * y⟯ = Alg_100⟮C'.t⟯ := by
    rw [h_arg_14810, map_zero, sub_zero]
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · have h := inv_mem (mem_adjoin_simple_self Alg_100 (x - κ * y)⁻¹)
      rwa [inv_inv] at h
    · exact inv_mem (mem_adjoin_simple_self Alg_100 _)
  have hfin : FiniteDimensional Alg_100⟮x - κ * y⟯ Ω := by rw [heq]; exact C'.finite
  have : has_bounded_polynomial_representation.V.Mie_100 Alg_100 Ω := ⟨⟨x - κ * y, trace_bound_of_entry_bounds, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Alg_100 Ω).injective
  have hsep : IntermediateFieldArithmetic.valuation_tuple_condition Alg_100 (x - κ * y) := ⟨trace_bound_of_entry_bounds, inferInstance⟩
  let C : FixedPairDecomposition Ω := ⟨x - κ * y, trace_bound_of_entry_bounds, hfin, IntermediateFieldArithmetic.rat_func_derivation Alg_100 (x - κ * y), IntermediateFieldArithmetic.rat_func_derivation_self_1 hsep⟩
  have h_mem_1820 : C.residue_degree_eq_finrank_of_surjective = N := by
    show finrank Alg_100⟮x - κ * y⟯ Ω = N
    rw [heq]
    exact h_le_5521
  have h_loc_11401 : Function.Injective (aeval C.t : Alg_100[X] →ₐ[Alg_100] Ω) := transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) = eval₂RingHom ((algebraMap Alg_100 Ω).comp f) C.t := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_ <;> simp
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (algebraMap Alg_100 Ω (f a₀) * y) = 0 := by
    rw [eval₂_map, hcomp]
    exact com_102
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.residue_degree_eq_finrank_of_surjective := by
    rw [natDegree_map_eq_of_injective hfK, h_loc_11898, h_mem_1820]
  have h_loc_10321 := separable_of_adjoin_eq_top C (g.map (mapRingHom f)) (h_monic_17.map _) _ hp0 hpdeg h_loc_6534
  rw [Polynomial.map_map] at h_loc_10321
  set L₀ : ℝ := 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) with h_lt_952
  have h_lt_325 : 0 ≤ L₀ := by positivity
  have hE : ∀ local_congruence_of_intertwining, house ((G₀.coeff local_congruence_of_intertwining : 𝓞 K) : K) ≤ Real.exp L₀ := fun local_congruence_of_intertwining ↦ by
    have h := h_loc_2879 local_congruence_of_intertwining
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  have h_le_1458 : N ≤ δ := prime_bound_le
  obtain ⟨h_loc_20700, hgs⟩ := house_eval_le_of_coeff_bound G₀ hN1 h_le_1458 le_rfl h_le_1864 (Real.one_le_exp h_lt_325) hE
  set block_fractional_action : ℝ := 2 * Real.exp L₀ * ((δ : ℝ) + 1) ^ (δ + 2) with h_loc_7283
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have h_le_3824 : 1 ≤ block_fractional_action := by
    have h1 : 1 ≤ ((δ : ℝ) + 1) ^ (δ + 2) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L₀ := Real.one_le_exp h_lt_325
    rw [h_loc_7283]; nlinarith
  have h_le_7457 : Real.log block_fractional_action ≤ L₀ + δ * (δ + 2) + 1 := by
    rw [h_loc_7283, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
    have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
      linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
    have h3 : ((δ + 2 : ℕ) : ℝ) * Real.log ((δ : ℝ) + 1) ≤ ((δ : ℝ) + 2) * δ := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  set h_loc_11152 : ℝ := 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) with h_arg_1539
  have h_le_2919 : 0 ≤ h_loc_11152 := by positivity
  have h_loc_11948 : (2 * δ + 2 : ℕ) * Real.log block_fractional_action ≤ h_loc_11152 := by
    have h := cubic_height_bound δ d hδ1 hd H hH
    have h0 : 0 ≤ Real.log block_fractional_action := Real.log_nonneg h_le_3824
    calc ((2 * δ + 2 : ℕ) : ℝ) * Real.log block_fractional_action ≤ (2 * (δ : ℝ) + 2) * (L₀ + δ * (δ + 2) + 1) := by
          push_cast; exact mul_le_mul_of_nonneg_left h_le_7457 (by positivity)
      _ ≤ h_loc_11152 := h
  have hsize : ∀ k j, Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ h_loc_11152 := fun k j ↦ by
    have h1 := (house_coeff_le_height_1 g k j).trans hgs
    calc Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ Real.log (block_fractional_action ^ (2 * δ + 2)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_le_3824) h1)
      _ = (2 * δ + 2 : ℕ) * Real.log block_fractional_action := Real.log_pow _ _
      _ ≤ h_loc_11152 := h_loc_11948
  have h_lt_80 : Real.log (max 1 (house (a₀ : K))) ≤ h_loc_11152 := by
    calc Real.log (max 1 (house (a₀ : K))) ≤ Real.log block_fractional_action := Real.log_le_log (by positivity) (max_le h_le_3824 h_loc_20700)
      _ ≤ (2 * δ + 2 : ℕ) * Real.log block_fractional_action := le_mul_of_one_le_left (Real.log_nonneg h_le_3824) (by
          push_cast; linarith)
      _ ≤ h_loc_11152 := h_loc_11948
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := fun k ↦ by
    rw [h_loc_11898]
    by_cases hk : g.coeff k = 0
    · rw [hk, natDegree_zero]; exact Nat.zero_le _
    · have h := h_le_3987 k hk
      have : N - k ≤ δ * (N - k) := Nat.le_mul_of_pos_left _ hδ1
      omega
  obtain ⟨B, Δ, h_loc_9115, hΔ, h_loc_5852, h_le_869⟩ := multiplicative_zero_locus_criterion g δ h_loc_11152 h_le_2919 h_monic_17 (by rw [h_loc_11898]; exact hN1)
    (by rw [h_loc_11898]; exact h_le_1458) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), h_loc_11401.comp hfK, h_loc_10321⟩
  have h_le_4055 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (h_loc_11152 + 1) := by positivity
  obtain ⟨R, h_arg_4646, h_le_1608, h_arg_2475⟩ := exists_bounded_separable_radical Δ (2 * δ ^ 3) _ h_le_4055 hΔ h_le_869
  have h_le_4222 := log_height_polynomial_bound δ d hδ1 hd H hH
  have h_le_861 : ((δ : ℝ) + 2) ^ 3 * (h_loc_11152 + 1) ≤ Λ := by
    have hle_124 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hn : (1 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * δ ^ 3 := by have := Nat.one_le_pow 3 δ hδ1; omega
      exact_mod_cast this
    have h := le_mul_of_one_le_left (add_nonneg h_le_4055 hle_124) hn
    linarith
  have h_le_3535 : h_loc_11152 ≤ ((δ : ℝ) + 2) ^ 3 * (h_loc_11152 + 1) := by
    have : 1 ≤ ((δ : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_loc_14277 : ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (h_loc_11152 + 1) + Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ Λ :=
    h_le_4222.trans hΛ
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have h_loc_23881 : PlaneModel_1.Sized_1 g (2 * δ ^ 3) Λ := by
    refine ⟨by rw [h_loc_11898]; nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ], fun k ↦ ⟨?_, fun j ↦
      (hsize k j).trans (h_le_3535.trans h_le_861)⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h_loc_11898]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  have h_le_4256 : conjugate_point_condition g g.natDegree := by rw [h_loc_11898]; exact h_le_3987
  refine ⟨⟨g, B, Δ, R, h_monic_17, by rw [h_loc_11898]; exact h_le_1458, hw, h_loc_9115, hΔ, h_arg_4646, h_le_1608,
    ⟨h_loc_23881, plane_model_size_mono h_loc_5852 h_le_861, plane_model_size_mono h_le_869 h_le_861, plane_model_size_mono h_arg_2475 h_loc_14277⟩⟩,
    C, κ, a₀, h_le_1864.trans h_le_1458, ha0, h_lt_80.trans (h_le_3535.trans h_le_861), rfl, ⟨com_102, h_loc_6534, h_mem_1820.trans h_loc_11898.symm⟩,
    h_le_4256, ?_⟩
  intro P hP
  have h := affine_specialization_identity (algebraMap (𝓞 K) K) G₀ N (κ : 𝓞 K) hN1 le_rfl (P 0 - κ * P 1) (P 1)
  rw [map_natCast, sub_add_cancel] at h
  have hP' : (![P 0, P 1] : Fin 2 → K) = P := by
    funext k
    fin_cases k <;> rfl
  have h_loc_5497 : MvPolynomial.eval₂ (algebraMap (𝓞 K) K) ![P 0, P 1] G₀ = 0 := by
    rw [hP', ← MvPolynomial.eval_map, hG₀, map_mul, MvPolynomial.eval_C, hP, mul_zero]
  rw [h_loc_5497, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ((map_ne_zero_iff _ halg).mpr ha0)
  · exact h

theorem _root_.w_arith.IntegralPoints_1.intermediate_number_field_criterion : intermediate_number_field_condition_2 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  obtain ⟨m, G₀, hm, hG₀, -, h_loc_2879⟩ := exists_integral_multiple_log_bound G δ H hδ hH
  have h_ne_zero_173 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show AbcStatement_1.ht (0 : K) = 0 by simp [AbcStatement_1.ht, Height.logHeight₁_zero]] at h
  have hm0 : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have h_loc_137 : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (((m : 𝓞 K) : K)) * G := by
    rw [hG₀, MvPolynomial.smul_eq_C_mul]
    simp
  exact exists_quartic_duplication_matrix δ K i G Ω x y (finrank ℚ K) Module.finrank_pos H h_ne_zero_173 _ (by push_cast; exact le_rfl) (m : 𝓞 K) hm0 G₀
    h_loc_137 h_loc_2879 hδ hgen

end w_arith.IntegralPoints_1.intermediate_number_field_condition_2
