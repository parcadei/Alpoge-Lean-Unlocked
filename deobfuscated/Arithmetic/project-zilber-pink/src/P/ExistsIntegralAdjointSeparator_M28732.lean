import P.SquareCornerBounds_M00159
import P.FgAdjoinAndIsTranscendenceBasis_M97268
import P.IntCastMatrixMul_M51058
import P.MapAevalEqZeroOfKerLe_M14935
import P.ToRealMul_M14486

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B
open Matrix finite_scale_index finite_scale_index.L
open Sym_100 (SeparatingFormFamily)
open Sym_100.B (real_linear_combination residue_subspace_element linear_combination_commutator real_linear_combination_injective real_adjoint_commutator coordinate_operators_commute residue_elements_commute coe_linear_combination to_real_residue_subspace)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal complex_of_rooted_direction_system toR real_matrix_of_int PlaceSpecialization coefficient_norm_estimate exponential_coordinate_list_holds)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings eval_ratio_field_descent)
variable {D : IsHypersurfacePresentation} {g m R : ℕ} (c : SeparatingFormFamily D.L D.y₀ g m) {y v : complex_coordinate_condition D.n ℝ} {σ : WittCoordinateLift g}
section
variable (K : Type) [Field K] [CharZero K]
def aeval_mem_span_of_quotient_span : transform_compatible D.n K := of fun i j => ((c.ρ i * c.ρ j).trace : ℚ)
def exists_integral_adjoint_separator : transform_compatible D.n K := (scaled_mul_mem_filtration D.L K)⁻¹ * aeval_mem_span_of_quotient_span c K
variable {K}
theorem theta_leading_coefficient (x x' : complex_coordinate_condition D.n K) : x ⬝ᵥ aeval_mem_span_of_quotient_span c K *ᵥ x' = (real_linear_combination K c x * real_linear_combination K c x').trace := by
  rw [Sym_100.B.coordinate_map_eq_sum, Sym_100.B.coordinate_map_eq_sum, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, Finset.mul_sum, aeval_mem_span_of_quotient_span,
    of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (c.ρ i).map (Rat.cast : ℚ → K) * (c.ρ j).map Rat.cast = (c.ρ i * c.ρ j).map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom K)).symm, show ((c.ρ i * c.ρ j).map (Rat.cast : ℚ → K)).trace = ((c.ρ i * c.ρ j).trace : ℚ) from
    (AddMonoidHom.map_trace (Rat.castHom K) _).symm]
  ring
theorem transpose_form_eq : (aeval_mem_span_of_quotient_span c K)ᵀ = aeval_mem_span_of_quotient_span c K := Matrix.ext fun i j => congrArg Rat.cast (trace_mul_comm _ _)
theorem adjoint_skew_identity (x : complex_coordinate_condition D.n K) : (ad D.L K x)ᵀ * aeval_mem_span_of_quotient_span c K = -(aeval_mem_span_of_quotient_span c K * ad D.L K x) := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, theta_leading_coefficient, theta_leading_coefficient, linear_combination_commutator, linear_combination_commutator,
    sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (real_linear_combination K c u) (real_linear_combination K c v)]
theorem form_mul_separator : scaled_mul_mem_filtration D.L K * exists_integral_adjoint_separator c K = aeval_mem_span_of_quotient_span c K := mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero D.mem).isUnit
theorem form_mul_left_cancel {A B : transform_compatible D.n K} (h : scaled_mul_mem_filtration D.L K * A = scaled_mul_mem_filtration D.L K * B) : A = B :=
  ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).mul_left_cancel h
theorem separator_commutes_ad (x : complex_coordinate_condition D.n K) : exists_integral_adjoint_separator c K * ad D.L K x = ad D.L K x * exists_integral_adjoint_separator c K := form_mul_left_cancel (by
  linear_combination (norm := noncomm_ring) form_mul_separator (K := K) c * ad D.L K x + adjoint_skew_identity c x - transpose_ad_mul_eq_neg_mul_ad (L := D.L) x * exists_integral_adjoint_separator c K +
    (ad D.L K x)ᵀ * form_mul_separator (K := K) c)
theorem ad_mul_vec_of_commutes_1 {e : transform_compatible D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) (x : complex_coordinate_condition D.n K) : ad D.L K (e *ᵥ x) = e * ad D.L K x :=
  mulVec_injective (funext fun z => by
    change _ *ᵥ z = _ *ᵥ z
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap z, mulVec_neg, neg_neg])
theorem endomorphism_commutes_form {e : transform_compatible D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) : eᵀ * scaled_mul_mem_filtration D.L K = scaled_mul_mem_filtration D.L K * e := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ad_mul_vec_of_commutes_1 h, ad_mul_vec_of_commutes_1 h, h, mul_assoc]
end
theorem realify_adjoint_separator : exists_positive_trace_ratio (exists_integral_adjoint_separator c ℚ) = exists_integral_adjoint_separator c ℝ := form_mul_left_cancel (by
  rw [form_mul_separator, show scaled_mul_mem_filtration D.L ℝ = exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← matrix_transform_mul_1, form_mul_separator]; rfl)
theorem adjoint_separator_commutes (y : complex_coordinate_condition D.n ℝ) : (exists_integral_adjoint_separator c ℝ)ᵀ * finite_type_of_open_fiber_point D.L y = finite_type_of_open_fiber_point D.L y * exists_integral_adjoint_separator c ℝ := by
  rw [finite_type_of_open_fiber_point, affine_map_intertwines]
  linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -endomorphism_commutes_form (separator_commutes_ad (K := ℝ) c) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) -
    (2 : ℝ) • (scaled_mul_mem_filtration D.L ℝ * (separator_commutes_ad c y * ad D.L ℝ y + ad D.L ℝ y * separator_commutes_ad c y))
theorem trace_pairing_linear_combination (h : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : v ⬝ᵥ (finite_type_of_open_fiber_point D.L y * exists_integral_adjoint_separator c ℝ) *ᵥ v = -(real_linear_combination ℝ c (affine_map_intertwines D.L y *ᵥ v) * real_linear_combination ℝ c v).trace := by
  rw [finite_type_of_open_fiber_point, ← transpose_intertwining_identity (mem_homogeneous_system_1 h), neg_mul, mul_assoc, form_mul_separator, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose, theta_leading_coefficient]
open scoped MatrixOrder in
theorem symmetric_transform_components {ι : Type} [Fintype ι] [DecidableEq ι] {P N : Matrix ι ι ℝ} (p : P.PosSemidef) (n : N.PosSemidef) : 0 ≤ (N * P).trace := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [mul_assoc, trace_mul_comm]
  exact (p.mul_mul_conjTranspose_same A).trace_nonneg
theorem left_regular_matrix_eq_zero_of_apply_one (v : complex_coordinate_condition D.n ℝ) : PlaceSpecialization (real_linear_combination ℝ c v) := by simpa using Sym_100.U.map_aeval_eq_zero_of_ker_le (c := c) exponential_coordinate_list_holds v 0
theorem positive_semidefinite_of_local_automorphism (h : y ∈ D.X) (o : c.LocalAutomorphismCompatibility σ y) : (finite_type_of_open_fiber_point D.L y * exists_integral_adjoint_separator c ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, show (finite_type_of_open_fiber_point D.L y)ᵀ = _ from (fiber_matrix_pos_def (mem_homogeneous_system_1 h)).1, adjoint_separator_commutes]
  have p := ((coefficient_norm_estimate g).1 σ o.1.1).2.2.1
  have := symmetric_transform_components p.inv.transpose.posSemidef (p.posSemidef.conjTranspose_mul_mul_same (real_linear_combination ℝ c v))
  rw [mul_assoc _ _ (real_linear_combination ℝ c v), mul_assoc, conjTranspose_eq_transpose_of_trivial, SiegelGeometry.finite_place_chordal_distance_properties.T.exists_spanning_families_of_power_bound coefficient_norm_estimate o.1.1 (left_regular_matrix_eq_zero_of_apply_one c v),
    Sym_100.U.exists_rational_intertwiner_of_weight_vanishing coefficient_norm_estimate o, neg_mul, trace_neg] at this
  rwa [star_trivial, trace_pairing_linear_combination c h]
theorem card_order_index_le (b : ContainsSpecialLinear_1 R) (h : g ≤ R) : Fintype.card (power_series_order_ideal g) ≤ E 1 R := PolynomialMatrix_4.valuation_comparison_of_relations b (by
  simpa using (Le.add (.measure_singleton_eq_zero h) (.measure_singleton_eq_zero h) : Le 99 R _))
theorem rational_matrix_bound.trdeg_of_independent_coordinate_polynomials {ι : Type} [Fintype ι] {j : ℕ} {A : Matrix ι ι ℚ} (b : ContainsSpecialLinear_1 R) (l : Fintype.card ι ≤ R) (h : rational_matrix_bound j R A) :
    residue_subgroup (j + 3) R A.trace := residue_subgroup.pol_100 b (.measure_singleton_eq_zero l) fun i => h i i
variable {c}
theorem rational_adjoint_separator_bound (lin : intermediate_field_elimination_condition_1) (n : SquareCornerBounds D R) (s : invariant_family_height_axioms c R) : rational_matrix_bound 11 (E 2 R) (exists_integral_adjoint_separator c ℚ) := by
  obtain ⟨b, ⟨n1, power_growth_estimate_of_le_pow⟩, -⟩ := n
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  have k : ∀ i, rational_matrix_bound 0 R ((D.L.c i).map (Int.cast : ℤ → ℚ)) := fun i x y => .measure_singleton_eq_zero (height_le_of_embedding_bounds (power_growth_estimate_of_le_pow i x y) (lt_of_lt_of_le (by norm_num) b)) le_rfl
  obtain ⟨G, g1, g2⟩ := lin _ _ (E 1 R) (scaled_mul_mem_filtration D.L ℚ) (b.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 l) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 l) fun i j => by
    convert residue_subgroup.con_101 (k := 0) b (((k i).mul b l (k j)).trdeg_of_independent_coordinate_polynomials b l) using 1
    simp [scaled_mul_mem_filtration, trace, mul_apply]
  have u := (killing_det_ne_zero (R := ℚ) D.mem).isUnit
  rw [PolynomialMatrix_4.exp_iterate_add] at g2
  rw [exists_integral_adjoint_separator, inv_eq_left_inv (B := G) (form_mul_left_cancel (by rw [← mul_assoc, g1, mul_one]))]
  have r : ∀ i, rational_matrix_bound 0 (E 2 R) (c.ρ i) := fun i x y => .measure_singleton_eq_zero (s.2.2.1 i x y) (PolynomialMatrix_4.le_expansion _ _)
  exact rational_matrix_bound.mul (b.E 2) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 l) (fun i j => .measure_singleton_eq_zero (g2 i j) le_rfl) fun i j =>
    ((r i).mul (b.E 2) (PolynomialMatrix_4.up (card_order_index_le b s.1)) (r j)).trdeg_of_independent_coordinate_polynomials (b.E 2) (PolynomialMatrix_4.up (card_order_index_le b s.1))
theorem auxiliary_minor_bound (b : ContainsSpecialLinear_1 R) (h : g ≤ R) {A : upper_half_plane_relation g ℚ} (a : ∀ i j, HeightAxioms R (A i j)) : polynomial_differentiation_condition_1.auxiliary_matrix_minor (E 2 R) A :=
  ⟨∏ p : power_series_order_ideal g × power_series_order_ideal g, (A p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, (Finset.prod_le_pow_card _ _ R fun p _ => (a _ _).2).trans
    (PolynomialMatrix_4.con_101 b (by
      rw [Finset.card_univ, Fintype.card_prod]
      exact Le.pow (.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion _ _)) (.mul (.measure_singleton_eq_zero (card_order_index_le b h)) (.measure_singleton_eq_zero (card_order_index_le b h))))),
    fun i j => Finset.dvd_prod_of_mem (fun p : power_series_order_ideal g × power_series_order_ideal g => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩

theorem maps_ball_of_dense_sphere : multivariate_polynomial_condition_36 := fun lin D g m c R n s q τ q0 bal affine_lie_morphism_of_torsion_fixed => by
  have b := n.1
  have blm_100 := b.E 2
  have exists_square_decomposition_of_quartic := PolynomialMatrix_4.up (k := 2) (card_order_index_le b s.1)
  choose d d0 d1 d2 using fun k => auxiliary_minor_bound b s.1 (s.2.2.2 k)
  choose Z int_109 using fun k => polynomial_differentiation_condition_1.T.clear (d2 k)
  have projective_line_zero_count : ∀ k, real_matrix_of_int (Z k) = residue_subspace_element ℝ c (Pi.single k (d k)) := fun k => by
    rw [← SiegelGeometry.finite_place_chordal_distance_properties.T.to_real_of_int, show SiegelGeometry.exists_derivation_over_algebraic_extension (Z k) = _ from int_109 k, SiegelGeometry.finite_place_chordal_distance_properties.T.to_real_rat_smul, residue_subspace_element, Fintype.linearCombination_apply_single, Rat.cast_natCast]
    rfl
  refine ⟨_, le_rfl, ⟨⟨by simp, rfl, fun x => by simp, fun y hy => by rwa [show Matrix.map _ _ = _ from trace_ratio_one, one_mulVec]⟩, mul_one _,
    ⟨1, one_pos, le_trans (by norm_num) (b.E 3), fun i j => by rw [one_apply]; split_ifs <;> simp⟩,
    fun k => (auxiliary_minor_bound b s.1 (s.2.2.1 k)).imp fun _ h => ⟨h.1, PolynomialMatrix_4.up h.2.1, h.2.2⟩, by exact_mod_cast q0⟩,
    fun x x' _ _ => ⟨left_regular_matrix_eq_zero_of_apply_one c x, (linear_combination_commutator c x x').symm⟩, ⟨residue_subspace_element ℝ c c.t, Set.range Z, ?_, ?_, fun y hy => ⟨(affine_lie_morphism_of_torsion_fixed y hy.1).1.1, (affine_lie_morphism_of_torsion_fixed y hy.1).2⟩⟩,
    fun y hy v _ => ⟨fun p => by rw [polynomial_differentiation_condition_1.R.quadratic_form_eq_dot_product hy.1 p, Rat.cast_natCast]; exact bal y hy.1 v p, fun e => ?_⟩⟩
  · rw [← Finset.univ_sum_single c.t, map_sum]
    refine sum_mem fun k _ => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (c.t k / d k) (Submodule.subset_span ⟨_, ⟨k, rfl⟩, projective_line_zero_count k⟩))
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 k).ne')]
  · rintro _ ⟨k, rfl⟩
    refine ⟨?_, polynomial_differentiation_condition_1.R.specialization_cast_real_iff.1 (by simpa [projective_line_zero_count] using Sym_100.U.map_aeval_eq_zero_of_ker_le (c := c) exponential_coordinate_list_holds 0 _), ?_, fun x _ => by rw [projective_line_zero_count]; exact coordinate_operators_commute c _ x⟩
    · have a : rational_matrix_bound 1 (E 2 R) (SiegelGeometry.exists_derivation_over_algebraic_extension (Z k)) := (show SiegelGeometry.exists_derivation_over_algebraic_extension (Z k) = _ from int_109 k) ▸ rational_matrix_bound.smul (.measure_singleton_eq_zero (B := d k) ⟨by simp, d0 k⟩ (d1 k))
        fun i j => .measure_singleton_eq_zero (s.2.2.2 k i j) (PolynomialMatrix_4.le_expansion _ _)
      have j : rational_matrix_bound 1 (E 2 R) (J (Fin g) ℚ) := by
        rintro (i | i) (j | j)
        exacts [residue_subgroup.computable_ite False .tendsto_of_flat_valuation_transfer, (rational_matrix_bound.tendsto_of_flat_valuation_transfer i j).exi_106, rational_matrix_bound.tendsto_of_flat_valuation_transfer i j, residue_subgroup.computable_ite False .tendsto_of_flat_valuation_transfer]
      have := (neg_le_abs _).trans (height_discrepancy_bounded (residue_subgroup.con_101 b ((((j.mul blm_100 exists_square_decomposition_of_quartic fun x y => a y x).mul blm_100 exists_square_decomposition_of_quartic j.mono).mul blm_100 exists_square_decomposition_of_quartic a.mono).trdeg_of_independent_coordinate_polynomials blm_100 exists_square_decomposition_of_quartic)))
      rw [← Int.cast_le (R := ℚ), eval_ratio_field_descent, Int.cast_neg, ← SiegelGeometry.finite_place_chordal_distance_properties.T.trace_extension, SiegelGeometry.finite_place_chordal_distance_properties.T.germ_value_mul, SiegelGeometry.finite_place_chordal_distance_properties.T.germ_value_mul, SiegelGeometry.finite_place_chordal_distance_properties.T.germ_value_mul,
        SiegelGeometry.finite_place_chordal_distance_properties.T.map_symplectic_form_rat_1, Int.cast_natCast]
      exact this
    · rintro _ ⟨k', rfl⟩
      exact polynomial_differentiation_condition_1.R.real_matrix_of_int_injective (by rw [SiegelGeometry.finite_place_chordal_distance_properties.T.real_matrix_of_int_mul_3, SiegelGeometry.finite_place_chordal_distance_properties.T.real_matrix_of_int_mul_3, projective_line_zero_count, projective_line_zero_count]; exact residue_elements_commute c _ _)
  · have p := fiber_matrix_pos_def (mem_homogeneous_system_1 hy.1)
    have := polynomial_differentiation_condition_1.R.trace_ratio_eq p (positive_semidefinite_of_local_automorphism c hy.1 (affine_lie_morphism_of_torsion_fixed y hy.1)) v
    rw [trace_pairing_linear_combination c hy.1, affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero, ← sq,
      nonsing_inv_mul_cancel_left _ _ p.det_pos.ne'.isUnit, ← realify_adjoint_separator,
      show (exists_positive_trace_ratio (exists_integral_adjoint_separator c ℚ)).trace = ((exists_integral_adjoint_separator c ℚ).trace : ℚ) from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_abs_self _).trans (height_discrepancy_bounded (residue_subgroup.con_101 b
      ((rational_adjoint_separator_bound lin n s).trdeg_of_independent_coordinate_polynomials blm_100 (PolynomialMatrix_4.exists_alg_hom_of_relations 2 (by simpa using n.2.1.1)))))) (polynomial_differentiation_condition_1.R.quadratic_forms_bound hy.1 v))

end PolynomialMethods.B
