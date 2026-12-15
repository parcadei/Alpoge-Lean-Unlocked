import P.GOfLefschetzAndSymmetricOperators_M54323

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.T
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration MonotoneOrbitBounds K A MvPowerSeries Filter Topology
open multivariate_polynomial_analytic_hypothesis (CommonFormallyEtaleHypersurfaceChart)

theorem algebraic_relation_of_cofinite_specializations {R : Type} [CommRing R] (φ : R →+* PowerSeries ℂ) {a : R} (h : IsIntegral ℤ a) : φ a = .C (φ a).constantCoeff := by
  obtain ⟨r, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ (φ a) (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible
    (h.map_of_comp_eq (Int.castRingHom ℂ) φ (RingHom.ext_int _ _))))
  rw [← e]; exact congrArg _ (PowerSeries.constantCoeff_C r).symm
theorem paired_bounds_base_change {s : HomogeneousMonomialCircuit} {m : ℕ} {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] {t : Fin m → R} {B t' B'}
    {ψ : R →+* PowerSeries A} {Z} (G : PairedRepresentationBounds s.H s.μ A) (τ : A →+* A') (ι : R' →+* R)
    (e : ∀ i, ι (t' i) = t i ∧ ∀ c, ι (B' i c) = B i c) (h : Com_101 s t B ψ Z) :
    Com_101 s t' B' ((PowerSeries.map τ).comp (ψ.comp ι)) (τ ∘ Z) := by
  obtain ⟨Y, a, b, c⟩ := h
  have d : ∀ f : PowerSeries A, (f.map τ).derivativeFun = f.derivativeFun.map τ := fun f => PowerSeries.ext fun i =>
    (PowerSeries.coeff_derivative _ i).trans ((congrArg τ (PowerSeries.coeff_derivative f i)).trans (by simp)).symm
  have b := induced_homology_map b (PowerSeries.map τ)
  have c := congrArg (Matrix.map · (PowerSeries.map τ)) c
  rw [Matrix.map_mul, (G.map PowerSeries.C).map_exp_sub_of_intertwines] at b
  simp only [Matrix.map_mul, ← map_matrix_ad] at c
  refine ⟨Y.map (PowerSeries.map τ), (congrArg τ.mapMatrix a).trans (map_one _), ?_, (Matrix.ext fun _ _ => d _).trans (c.trans ?_)⟩
  · convert b using 3; funext i; simp
  · congr 2; funext i; simp [d, e]

section
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} {P U : WittCoordinateLift e} {Δ : PowerSeriesFrobeniusLift Λ P} {ρ : ℝ}
  {ev eval_sum_eq_zero_map : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : transform_compatible e.s.N ℂ}
theorem analytic_bounds_of_variable_congruence (h3 : 3 < p) (o : Δ.power_series_evaluation_condition ρ U ev g) {t : e.w.V} (t0 : t ≠ 0) (tez_100 : ∀ x, eval_sum_eq_zero_map (.C x) = e.ι x) (twm_100 : ∀ i, t ∣ eval_sum_eq_zero_map (X i) - ev (X i)) :
    dist_le_of_observable_family_close (Ideal.span {t}) ev eval_sum_eq_zero_map := fun G => by
  obtain ⟨π, c, -, d⟩ := homogeneous_relation_matrix (e := e.toLoc) p fun i => ev (X i)
  obtain ⟨k, hk⟩ := embedding_norm_bound_of_galois_bounds (s := π) (c.elim (fun u => by rw [u]; exact (weighted_irreducibility_of_prime_gt_three h3).weight_lt_of_boundary_bound) fun ⟨i, u⟩ => by
    rw [u]; exact (o.2.2.1 i).trans_lt o.2.2.2.1) t0
  let q := Ideal.Quotient.mk (Ideal.span {t})
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun (analytic_slice_decomposition.lift_unique_1 (f := q.comp ev) (g := q.comp eval_sum_eq_zero_map) (I := (Ideal.span {π}).map q)
    (adic_complete_of_pow_le (J := ⊥) (k := k) inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (hk.trans Ideal.mk_ker.ge)))
    (fun i => Ideal.mem_map_of_mem q (Ideal.mem_span_singleton.2 (d i))) (fun x => congrArg q ((o.2.1 x).trans (tez_100 x).symm)) fun i =>
    (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (twm_100 i))).symm) G).symm
theorem ProjectiveLatticeEmbedding.on (E : ProjectiveLatticeEmbedding e) (N : commutator_eq_generator e.toLoc Δ.a (exi_103 Δ.c) Δ.F Δ.k⁻¹) (r1 : (p : ℝ)⁻¹ ≤ ρ) (o : Δ.power_series_evaluation_condition ρ U ev g) {Y Z}
    (y : SelfAdjointLieProjection e.H Δ.a (Ideal.span {(p : e.w.V)}) ev eval_sum_eq_zero_map Y) (t : ad e.H.L _ Z ^ 3 = 0) (fl : RingBifiltration e.H e.μ (ex e.H (-Z) * 1 * Y⁻¹)) :
    (∃ Q, AlgebraicCoordinateData U g (elliptic_quotient_parameter e Z) Q) ∧ ∀ Q, AlgebraicCoordinateData U g (elliptic_quotient_parameter e Z) Q → Δ.power_series_evaluation_condition ρ Q eval_sum_eq_zero_map (g * commuting_span_involution_bound e Y⁻¹) := by
  obtain ⟨r, v1, v2, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime⟩ := o
  have w := E.exists_bounded_degree_coefficients.2 p e.toLoc
  have ack_lower_bounds : valuation_transform_condition e.H ⊤ Δ.k := ⟨Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Y', y', -⟩ := ((E.K ⊤).ty _ _ _ (projective_chart_valuation_estimate integer_height_one_prime.1) _ _ _ (ev.comp Δ.F) (eval_sum_eq_zero_map.comp Δ.F) E.complex_coordinate_components fun f => y.1 _).1
  have q := N _ _ _ _ _ Y Y' E.complex_coordinate_components y.1 y y'
  rw [map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds), map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds)] at q
  replace q := congrArg (·⁻¹) q
  simp only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (analytic_at_det_of_entries (map_aeval_matrix ack_lower_bounds _))] at q
  have ay := MonotoneOrbitBounds.T.algebraic_adjoin_of_dimension_gap E.v (E.K Λ) Δ.ok.1 ⟨p, weighted_irreducibility_of_prime_gt_three E.binary_cubic_covariant_holds, y⟩
  obtain ⟨_, bounded_analytic_chart_of_prime, valuation_ideal_data_of_condition⟩ := E.G
  have gi := mul_mem le_mul_pow_succ_of_div_le ((E.algebraic_adjoin_of_dimension_gap e.ι (E.algebraic_adjoin_of_dimension_gap e.ι (bounded_analytic_chart_of_prime.mab_100 (map_natCast e.ι _ ▸ valuation_ideal_data_of_condition.map e.ι) ay.1 ay.2)).2.1).2.2 e.w.V.subtype)
  have pf := eq_zero_of_orthogonal_brackets (x := e.ι) (x' := eval_sum_eq_zero_map.comp MvPowerSeries.C) w.2.2.2.1 w.2.2.2.2.1.2 E.v fun x => by rw [← v1]; exact y.1 _
  rw [mul_one] at fl
  refine (E.mk' t (E.algebraic_adjoin_of_dimension_gap (e.K.subtype.comp e.W.subtype) le_mul_pow_succ_of_div_le).1.1.1 (map_aeval_matrix ack_lower_bounds ev) (induced_homology_map Δ.iso.2.1 _) integer_height_one_prime y' (by
    rw [mul_assoc, q, ← mul_assoc]; exact exists_leibniz_correction fl (induced_homology_map Δ.iso.2.1 _))).imp_right fun m Q s =>
    ⟨combine_submodule_power_bounds E.binary_cubic_covariant_holds r s.1.1, DFunLike.congr_fun pf, fun j => ?_, v3, gi, ?_⟩
  · rw [← sub_add_cancel (eval_sum_eq_zero_map _) (ev (X j))]
    exact (e.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ((eval_eq_zero_iff_dvd.1 (Ideal.mem_span_singleton.1 (y.1 _))).trans (valuation_aeval_le_height_pow.trans_le r1)) (v2 j))
  · have := m Q s
    rwa [q, map_mul, ← mul_assoc] at this

theorem analytic_pullback_valuation_estimate (etale_multiplicity_eq_mul : substitution_valuation_extension_condition) (eventually_exists_separating_form : analytic_growth_condition) (s : Top.is_admissible_form D) {M : ℕ} (L : multivariate_polynomial_analytic_hypothesis.Ari_100 p M) (complex_coordinate_components : comm_ring_condition p e.w.V) {w : ℂ → complex_coordinate_condition D.n ℝ} {i}
    (ana_103 : ∀ f ∈ D.affine_pullback_mem, AnalyticAt ℂ (fun ζ => f (w ζ)) 0) (mem_succ_of_bounded_iteration : ∀ᶠ ζ in 𝓝 0, w ζ ∈ D.X) (z0 : C.θ 3 (w 0) i ≠ 0)
    {ρ : _ → PowerSeries e.w.V} (exists_unique_power_series_lift : ∀ j, DifferentialTaylorMap (fun ζ => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i (w ζ) j) ((ρ j).map e.w.V.subtype))
    {y : (PowerSeries e.w.V →ₐ[e.w.V] e.w.V) → _} (exists_residue_unit_generator : ∀ ev, integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i (y ev) ∧ ∀ j, (ev (ρ j) : ℂ) = C.θ 3 (y ev) j / C.θ 3 (y ev) i)
    (val : ∀ n f, CommonFormallyEtaleHypersurfaceChart C e.v M n f → ∃ S : PowerSeries e.w.V, f (w 0) / C.θ 3 (w 0) i ^ n = S.constantCoeff ∧
      ∀ ev, f (y ev) / C.θ 3 (y ev) i ^ n = ev S) {n φ} (exists_valuation_comparison_family : CommonFormallyEtaleHypersurfaceChart C e.v M n φ) {S} (hS : ∀ ev, φ (y ev) / C.θ 3 (y ev) i ^ n = ev S) :
    DifferentialTaylorMap (fun ζ => φ (w ζ) / C.θ 3 (w ζ) i ^ n) (S.map e.w.V.subtype) := by
  have bs := (C.base 3 three_pos dvd_rfl).1
  have nz := mem_succ_of_bounded_iteration.and ((ana_103 _ (bs.integral_of_derivation_valuation_bounds i)).continuousAt.eventually_ne z0)
  obtain ⟨κ, wt⟩ := bs.full
  have exists_extension_matrix_data := (etale_multiplicity_eq_mul D C p e.v κ M wt L.1 L.2.1).1
  obtain ⟨m, G, bounded_relation_complexity_comp, hG⟩ := eventually_exists_separating_form D C κ M n φ i s wt L.1 L.2.1 ((exists_extension_matrix_data n φ).1 exists_valuation_comparison_family) _ mem_succ_of_bounded_iteration.self_of_nhds z0
  have : ∀ b, ∃ T, DifferentialTaylorMap (fun ζ => G b (w ζ) / C.θ 3 (w ζ) i ^ (n + m)) T ∧
      (T, fun ev => G b (y ev) / C.θ 3 (y ev) i ^ (n + m)) ∈ series_evaluation_algebra e.w.V := fun b => by
    obtain ⟨exists_valuation_comparison_family, R, r1, r2⟩ := hG b
    obtain ⟨β, exi_122, h_loc_15331⟩ := (exists_extension_matrix_data _ _).2 exists_valuation_comparison_family
    obtain ⟨T, h0, hT⟩ := val _ _ h_loc_15331
    have q : ∀ {y} {v : ℂ}, (β • G b) y / C.θ 3 y i ^ (n + m) = v → β⁻¹ * v = G b y / C.θ 3 y i ^ (n + m) := fun v => by
      rw [← v, Pi.smul_apply, smul_eq_mul, mul_div_assoc, inv_mul_cancel_left₀ exi_122]
    have mm := (series_evaluation_algebra _).smul_mem (series_eval_pair_mem T) β⁻¹
    rw [Prod.smul_mk, show β⁻¹ • (fun ev => _) = _ from funext fun ev => q (hT ev)] at mm
    have bifiltration_and_deriv_compatibility_of_over := fun j => series_eval_pair_mem (ρ j)
    simp only [(exists_residue_unit_generator _).2] at bifiltration_and_deriv_compatibility_of_over
    exact ⟨_, taylor_relation_of_eventually_eval_zero exists_unique_power_series_lift ((ana_103 _ exists_valuation_comparison_family.1).div ((ana_103 _ (bs.integral_of_derivation_valuation_bounds _)).pow _) (pow_ne_zero _ z0)) (nz.mono fun ζ v => r1 _ v.1 v.2) r2
      (series_eq_zero_of_evaluations_zero complex_coordinate_components (rel _ (r := fun ev => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i (y ev)) bifiltration_and_deriv_compatibility_of_over mm R) fun ev => r1 _ (exists_residue_unit_generator ev).1.1 (exists_residue_unit_generator ev).1.2.1) (q h0), mm⟩
  choose T t1 t2 using this
  have q : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → G true y / C.θ 3 y i ^ (n + m) - G false y / C.θ 3 y i ^ (n + m) = φ y / C.θ 3 y i ^ n :=
    fun y v z => by rw [← sub_div, ← bounded_relation_complexity_comp y v, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ z)]
  have z := sub_mem (sub_mem (t2 true) (t2 false)) (series_eval_pair_mem S)
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk] at z
  rw [← sub_eq_zero.1 (series_eq_zero_of_evaluations_zero complex_coordinate_components z fun ev => sub_eq_zero.2 ((q _ (exists_residue_unit_generator ev).1.1 (exists_residue_unit_generator ev).1.2.1).trans (hS ev)))]
  exact taylor_map_germ_congr (PadicIsometricAction.sub_mem (x := (T true, _)) (y := (T false, _)) (t1 true) (t1 false)) (nz.mono fun ζ v => q _ v.1 v.2)
end
variable (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (fb : ComplexMatrixHypotheses) (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : RankedValueSpace.valuation_reduction_principle)
include ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red
theorem exists_uniform_correspondence_bound_1 (lx : zero_free_polydisc_criterion) (derivation_triple : ideal_condition_6) : frobenius_lift_coordinate_realization := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := integer_matrix_certificate_spec ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx D C g s
  obtain ⟨c2, -, h2⟩ := derivation_triple _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ P Δ
  have E : ProjectiveLatticeEmbedding e := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := exists_bounded_degree_coefficients.2 p e.toLoc
  obtain ⟨o, is_term_eval_section, pc⟩ := Δ.ok
  obtain ⟨f1, f2, φ, G, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := Δ.iso
  obtain ⟨i, P₀, galois_valuation_estimate, u⟩ := Δ.frobenius_constant_coeff_compatibility
  have ack_lower_bounds : valuation_transform_condition e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have N : commutator_eq_generator e.toLoc Δ.a (exi_103 Δ.c) Δ.F Δ.k⁻¹ := fun A _ => K.nat _ _ _ o A _ _ _ ⊤ _ _ (projective_chart_valuation_estimate u.1) fun i =>
    h2 Λ p _ prod_vars_is_homogeneous (by omega) (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ _ _ o _ _ _ _ ⊤ _ e.valuation_ring_endomorphism Δ.a.φ (.id _) Δ.F Δ.a.G G _ (affine_relations_of_lift e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (is_term_eval_section i).2, pc⟩ ⟨1, K.tendsto_of_flat_valuation_transfer o (exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds o.pad.1) _, (one_mul _).symm⟩ map_ring_bifiltration_exp_mul_exp
      (relation_inv lie_bracket_matrix_intertwine (analytic_at_det_of_entries ack_lower_bounds)) _ (bounded_polynomial_projection o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 MvPowerSeries.C (Δ.a.d i))
  clear h1 h2 w
  refine ⟨fun affine_lie_morphism_of_torsion_fixed => ?_, fun ρ U ev g v => ⟨⟨(E.algebraic_adjoin_of_dimension_gap (e.K.subtype.comp e.W.subtype) v.2.2.2.2.1).1.1.1, _, _, _, (map_aeval_matrix ack_lower_bounds ev).1, induced_homology_map f2 _,
    v.2.2.2.2.2⟩, fun r1 => ⟨fun z Q s zero_free_polydisc_iff_ring_bifiltration m => ?_, fun B eval_sum_eq_zero_map constantZero_1 tez_100 twm_100 => ?_⟩⟩⟩
  · have := equivalence_symm (E.eq galois_valuation_estimate affine_lie_morphism_of_torsion_fixed ⟨affine_lie_morphism_of_torsion_fixed.1, _, _, _, (map_aeval_matrix ack_lower_bounds (e.ι.comp constantCoeff)).1, induced_homology_map f2 _, u⟩)
    exact ⟨e.ι.comp constantCoeff, residue_map_eq_of_prime galois_valuation_estimate.1 this, fun x => congrArg e.ι (constantCoeff_C x), fun j => by simp, zero_lt_one,
      (E.algebraic_adjoin_of_dimension_gap e.W.subtype i).2.2 e.K.subtype, etale_solution_reindex_iff u this⟩
  · obtain ⟨Z, rfl, t⟩ := exists_common_annihilating_polynomial s
    rw [pow_one] at zero_free_polydisc_iff_ring_bifiltration m
    have t := cont_diff_at_transformed_operator t p
    obtain ⟨eval_sum_eq_zero_map, Y, -, y, -, f'⟩ := o097893 K o E.complex_coordinate_components ev (siegel_arithmetic_action_mul (exists_det_one_parameters E.g_of_lefschetz_and_symmetric_operators (ad_neg_cube_eq_zero t) (valuation_tuple_equivalent.exi_106 fun i z => m i fun q => z (Subtype.ext q))) one_action_witt_lift)
      (dvd_entry_of_weight_lt ring_bifiltration_one)
    exact ⟨eval_sum_eq_zero_map, _, (E.on N r1 v y t f').2 Q zero_free_polydisc_iff_ring_bifiltration⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 constantZero_1
  have pd := bounded_matrix_comparison_prime_power prod_vars_is_homogeneous E.binary_cubic_covariant_holds E.v B
  obtain ⟨⟨Y, y, -⟩, y'⟩ := K.ty _ _ _ o _ _ _ ev eval_sum_eq_zero_map pd (analytic_bounds_of_variable_congruence E.binary_cubic_covariant_holds v (pow_ne_zero _ ad_sq_sub_two_i_smul_ad_eq_zero) tez_100 fun i => eval_eq_zero_iff_dvd.2 ((twm_100 i).trans (valuation_prime_pow_1 _).ge))
  obtain ⟨Z, ⟨z, fl⟩, -⟩ := (K.exists_congruent_lift_of_small_coordinates _ _ _ o _ _ _ ev pd).2 Y (y' Y y).1 fun i j l => by
    simpa [ring_bifiltration_one i j l] using Ideal.mem_span_singleton.1 ((y' Y y).2.1 i j)
  have t := (pow_three _).trans (E.g_of_lefschetz_and_symmetric_operators.exi_200 z z z)
  have q := exists_double_option_extension E.g_of_lefschetz_and_symmetric_operators (cont_diff_at_transformed_operator t (p ^ (B + 1)))
  obtain ⟨⟨Q, s⟩, m⟩ := E.on N r1 v y (cont_diff_at_transformed_operator t _) (bifiltration_mul_inv (by rw [mul_one, q]; exact ring_bifiltration_one) fl (analytic_at_det_of_entries (y' Y y).1) (isUnit_det_of_left_inverse q))
  exact ⟨_, Q, _, fun i v => z i fun q => v (by simp [q]), analytic_bound_of_valuation_estimates t, s, m Q s⟩

theorem normalized_inverse_of_scaling (lx : zero_free_polydisc_criterion) : exists_bounded_invariant_family_and_order := fun D C g s => (integer_matrix_certificate_spec ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx D C g s).imp fun _ H => ⟨H.1, by
  rintro p _ e q l P h ⟨i, c, x, j, a, f, u⟩
  have E := H.2 p e q l
  have K := E.K ⊤
  have a : valuation_transform_condition e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  have pa := prime_ring_condition_power_series (σ := Fin e.s.m) E.v
  have G := K.g_of_lefschetz_and_symmetric_operators _ _ pa.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i', f₀, co, -⟩ := e.integral_matrix_bound_data.fn _ c u.1
  obtain ⟨Z, int_109⟩ : ∃ Z : complex_coordinate_condition e.s.N (MvPowerSeries (Fin e.s.m) e.w.V), Z = ∑ k, Pi.single (e.s.low k).1 (X k) := ⟨_, rfl⟩
  have z : wit_100 e.H e.μ ⊤ Z := fun r v => ⟨by
    rw [int_109, Finset.sum_apply] at v
    obtain ⟨k, -, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    obtain rfl : r = e.s.low k := by_contra fun q => v (Pi.single_eq_of_ne q _)
    have := e.hH.2.2 (e.s.low k); rw [(e.s.low k).2] at this; omega, trivial⟩
  have t := (pow_three _).trans (G.exi_200 z z z)
  obtain ⟨ψ, Y, -, y, ay, fl⟩ := o097893 K (projective_chart_valuation_estimate u.1) (exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds pa) (MvPowerSeries.C.comp x)
    (siegel_arithmetic_action_mul (exists_det_one_parameters G (ad_neg_cube_eq_zero (cont_diff_at_transformed_operator t p)) fun _ _ => trivial) (map_aeval_matrix a MvPowerSeries.C)) (dvd_entry_of_weight_lt (induced_homology_map f _))
  have key : ∀ {A : Type} [CommRing A] (τ : _ →+* A) (ι : e.w.V →+* A), τ.comp MvPowerSeries.C = ι →
      SelfAdjointLieProjection e.H (exi_103 c) (Ideal.span {(p : A)}) (ι.comp x) (τ.comp ψ) (Y.map τ) ∧
      RingBifiltration e.H e.μ (ex e.H (-((p : A) • τ ∘ Z)) * j.map ι * (Y.map τ)⁻¹) := by
    rintro A _ τ _ rfl
    have := induced_homology_map fl τ
    rw [Matrix.map_mul, Matrix.map_mul, map_weighted_eval_sum_iff (analytic_at_det_of_entries ay), G.map_exp_sub_of_intertwines, show τ ∘ (-(_ • Z)) = -((p : A) • τ ∘ Z) by funext i; simp] at this
    exact ⟨self_adjoint_lie_projection_map τ y (map_span_nat_cast_le τ), this⟩
  refine ⟨i', fun r => ψ (f₀ r), (injective_iff_map_eq_zero (mulVecLin _)).2 fun w hw => ?_, fun ev Q y' F zero_free_polydisc_iff_ring_bifiltration r => ?_⟩
  · obtain ⟨frame_residual, pair_eq_code_of_equality⟩ := key constantCoeff (.id _) constantCoeff_comp_C
    rw [show constantCoeff ∘ Z = 0 by funext i; simp [int_109, Pi.single_apply, apply_ite constantCoeff], smul_zero, neg_zero, PairedRepresentationBounds.ex_zero_2,
      one_mul, show j.map (RingHom.id _) = j from rfl] at pair_eq_code_of_equality
    have a0 := map_aeval_matrix ay constantCoeff
    have := exists_leibniz_correction (exists_nonzero_product_inv_mem pair_eq_code_of_equality (analytic_at_det_of_entries (siegel_arithmetic_action_mul a (eval_fixed_of_mem a0)))) f
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (analytic_at_det_of_entries a0), nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries a)] at this
    have x0 := K.eq_of_coefficient_map_eq (projective_chart_valuation_estimate u.1) E.complex_coordinate_components frame_residual.1 frame_residual this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors e.w.V) w
    choose v wed_100 using hb
    let d : MvPowerSeries (Fin e.s.m) e.w.V →+ e.w.V := .mk' (fun G => ∑ k, constantCoeff (pderiv k G) * v k) fun _ _ => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    have L : ArithmeticCompatibility constantCoeff d := fun _ _ => by
      simp only [d, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    obtain ⟨s, s1, s2⟩ := e.integral_matrix_bound_data.eta _ c u.1 i' f₀ co
    have d0 := derivation_of_leibniz_1 (x := constantCoeff.comp ψ) E.v s s1 s2 (d := d.comp ψ.toAddMonoidHom)
      (fun a b => (congrArg d (map_mul ψ a b)).trans (L _ _)) fun r => Subtype.val_injective (by
        have := congrArg (b.1 • ·) (congrFun hw r)
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.smul_sum, ← mul_smul_comm, ← wed_100] at this
        simpa [d, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, -coeff_zero_eq_constantCoeff] using this)
    obtain ⟨mixed_anticommutator_eq_scaled_delta, f1⟩ := key L.exists_bounded_germ_expression (TrivSqZeroExt.inlHom _ _) (RingHom.ext fun r => TrivSqZeroExt.ext (constantCoeff_C r)
      (show d _ = 0 by simp [d]))
    have pd := exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds (prime_ring_condition_dual_numbers E.v)
    rw [show L.exists_bounded_germ_expression.comp ψ = (TrivSqZeroExt.inlHom _ _).comp x from RingHom.ext fun r => TrivSqZeroExt.ext
      (DFunLike.congr_fun x0 r).symm (d0 r)] at mixed_anticommutator_eq_scaled_delta
    rw [(K.ty _ _ _ (projective_chart_valuation_estimate u.1) _ _ _ _ _ pd mixed_anticommutator_eq_scaled_delta.1).1.unique mixed_anticommutator_eq_scaled_delta (K.tendsto_of_flat_valuation_transfer (projective_chart_valuation_estimate u.1) pd _), inv_one, mul_one, ← smul_neg] at f1
    have := ((K.exists_congruent_lift_of_small_coordinates _ _ _ (projective_chart_valuation_estimate u.1) _ _ _ ((TrivSqZeroExt.inlHom _ _).comp x) pd).2 1 one_action_witt_lift fun i j l => by
      rw [ring_bifiltration_one i j l]; exact dvd_zero _).unique (y₁ := -(L.exists_bounded_germ_expression ∘ Z)) (y₂ := 0) ⟨fun i q => z i fun v => q (by simp [v]), by
        rw [one_mul]; exact ring_bifiltration_of_mul_right (induced_homology_map f _) (analytic_at_det_of_entries (map_aeval_matrix a _)).isRegular f1⟩ ⟨fun _ q => (q rfl).elim, by
        rw [smul_zero, PairedRepresentationBounds.ex_zero_2, one_mul]; exact ring_bifiltration_one⟩
    refine funext fun k => (smul_eq_zero.1 ((wed_100 k).symm.trans ?_)).resolve_left (nonZeroDivisors.coe_ne_zero b)
    have : d (Z (e.s.low k)) = 0 := congrArg TrivSqZeroExt.snd (neg_eq_zero.1 (congrFun this (e.s.low k)))
    simpa [d, int_109, Pi.single_apply, Subtype.val_inj, pderiv_X, apply_ite constantCoeff] using this
  · obtain ⟨mixed_anticommutator_eq_scaled_delta, f1⟩ := key ev.toRingHom (.id _) (RingHom.ext ev.commutes)
    obtain ⟨F₀, o, -⟩ := exists_factor_of_etale_solution E.binary_cubic_covariant_holds dvd_rfl r ((E.mk' (cont_diff_at_transformed_operator (by rw [ad_cube_map, t, Matrix.map_zero _ (map_zero _)]) _) i a f u mixed_anticommutator_eq_scaled_delta f1).2 Q (by
        convert zero_free_polydisc_iff_ring_bifiltration using 1; funext i; simp [int_109, Pi.single_apply, apply_ite ev, Finset.mul_sum, apply_ite Subtype.val]))
    exact ⟨(co _ _ _ o).1.2.1, fun r => ((co _ _ _ o).2 r).symm⟩⟩

theorem exists_branched_fibers_and_pullback : analytic_continuation_of_valued_polynomial := fun _ _ _ lx etale_multiplicity_eq_mul eventually_exists_separating_form analytic_polynomial_criterion_holds polynomial_condition_of_analytic_family ideal_condition_of_automorphic_bound _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := integer_matrix_certificate_spec ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx D C g s
  obtain ⟨c2, -, h2⟩ := ideal_condition_of_automorphic_bound g.toHomogeneousMonomialCircuit
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l M k P h y F z w L ⟨i, c₀, x₀, j₀, a₀, f₀, u₀⟩ r cont_diff_at_smul_fderiv_apply ln
  have E : ProjectiveLatticeEmbedding e := h1 p e rfl (by omega)
  replace h2 := h2 p e.toLoc rfl (by omega)
  clear h1 ideal_condition_of_automorphic_bound l c0
  have h3 := E.binary_cubic_covariant_holds
  have bs := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨F₁, h_loc_18639, rfl⟩ := exists_factor_of_etale_solution h3 L.2.1 r u₀
  obtain ⟨g, scaled_observable_preserves_invariant_tensors, ξ, F₀, mem_of_compatible_ring_lift, hξ⟩ := e.matrix_specialization_of_nonzero_coord.2.2.2.local_orbit_comparison p prod_vars_is_homogeneous e.fix.1 e.w y (integral_condition_of_series_eval h_loc_18639)
  obtain ⟨c, com_124, ι, x, hx, ht, -, on⟩ := e.integral_matrix_bound_data.analytic_matrix_criterion_1 g scaled_observable_preserves_invariant_tensors (ξ.codRestrict e.w.V hξ) y F₀ mem_of_compatible_ring_lift
  have o : c.power_series_evaluation_condition x y F₀ := (on _ _ _).2 (hx ▸ mem_of_compatible_ring_lift)
  have lo := lx D _ _ _ (zero_free_polydisc_of_evaluation o)
  obtain ⟨q, -, rfl⟩ := exists_transition_matrix lx (zero_free_polydisc_of_evaluation o) (zero_free_polydisc_of_evaluation h_loc_18639)
  rw [← Matrix.mul_assoc _ q] at r ln
  have u := r.2.elim fun _ v => etale_solution_of_power_series com_124 v.2 (mul_mem_matrix_set (mem_grid_of_level_three L.2.1 v.1) r.1) o
  obtain ⟨j, a, f, v⟩ := E.power_series_map_of_derivations u u₀
  rw [v, mul_assoc, show j₀.map _ * commuting_span_involution_bound e j = _ from (map_mul (commuting_span_involution_bound e) _ _).symm] at r ln u
  replace a := siegel_arithmetic_action_mul (Λ := ⊤) ⟨a₀, fun _ _ _ => trivial⟩ a
  replace f := exists_leibniz_correction f₀ f
  generalize j₀ * j = j at r ln u a f
  obtain ⟨Z, rfl, t⟩ := exists_common_annihilating_polynomial cont_diff_at_smul_fderiv_apply
  have t' := exists_aut_of_nilpotent_ad (eval_fixed_of_mem a) t
  replace ln : BranchedFiberData e.toHomogeneousMonomialCircuit F₀ (elliptic_quotient_parameter e ((p : e.w.V) ^ 1 • j⁻¹ *ᵥ Z)) w := ⟨(analytic_bound_of_valuation_estimates t').1, ln.2.mono fun ζ m => zero_free_translate_iff.1 (by
    have := zero_free_of_left_mul lx (zero_free_translate_iff.2 m) (map_aeval_matrix (eval_fixed_of_mem a) e.w.V.subtype).1 (induced_homology_map (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries a)) _)
    rwa [← Matrix.mul_assoc h⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), ← Matrix.mul_assoc,
      mul_exp_eq_exp_action_mul (map_aeval_matrix (eval_fixed_of_mem a) _), mulVec_neg, mulVec_smul, map_mul_vec_comp_eq_comp_mul_vec, mulVec_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ F₀,
      show j⁻¹.map _ * commuting_span_involution_bound e j = _ from (map_mul (commuting_span_involution_bound e) _ _).symm, nonsing_inv_mul _ (analytic_at_det_of_entries a), map_one, Matrix.one_mul] at this)⟩
  rw [pow_one] at ln ⊢
  obtain ⟨ψ, rfl, -, exists_local_modular_solution, h_loc_7446⟩ := h2 c.R (exi_103 c) x _ (projective_chart_valuation_estimate com_124) t'
  clear h2 u₀ h_loc_18639 v
  obtain ⟨ψ', a1, a2, h_arg_11506, exists_unique_power_series_lift⟩ := polynomial_condition_of_analytic_family D C e.toHomogeneousMonomialCircuit _ _ g ξ y F₀ _ w mem_of_compatible_ring_lift ln
  have a0 : ∀ r, ((ψ (ι r)).map e.w.V.subtype).constantCoeff = ξ r := fun r => congrArg Subtype.val (DFunLike.congr_fun hx r)
  obtain rfl := analytic_polynomial_criterion_holds D C e.toHomogeneousMonomialCircuit _ _ g _ ψ' _ (fun r => (a0 r).trans (a1 r).symm) (fun b => (algebraic_relation_of_cofinite_specializations _ (map_isIntegral_int g.o
    (NumberField.RingOfIntegers.isIntegral b))).trans ((congrArg _ (a0 _)).trans (a2 b).symm)) (paired_bounds_base_change E.g_of_lefschetz_and_symmetric_operators _ ι ht exists_local_modular_solution) h_arg_11506
  have co : integral_matrix_polynomial_bound.SmoothCoordinateFrame c g.i (ι ∘ g.f) := fun x y F o => by
    obtain ⟨m, -, v, -⟩ := g.fr _ _ _ ((on _ _ _).1 o)
    have z : C.θ 3 y g.i ≠ 0 := fun z => bs.model.ne y m (funext fun j => (v j).symm.trans (mul_eq_zero_of_right _ z))
    have v : ∀ j, (x (ι (g.f j)) : ℂ) = _ := fun j => eq_div_of_mul_eq z (v j)
    exact ⟨⟨m, z, fun j => v j ▸ Subtype.property _, g.exists_bounded_eliminant_of_invariant_family.imp fun T b => ⟨b.1, fun j m => v j ▸
      (e.w.V.valuation_eq_one_iff _).1 ((b.2 j m).map (x.comp ι))⟩⟩, v⟩
  have nb : ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, (∃ Q, AlgebraicCoordinateData P h ((ev .X).1 • elliptic_quotient_parameter e ((p : e.w.V) • Z)) Q) ∧
      ∀ Q, AlgebraicCoordinateData P h ((ev .X).1 • elliptic_quotient_parameter e ((p : e.w.V) • Z)) Q → ∃ h', EtaleSolution Q c (ev.toRingHom.comp ψ) h' := fun ev => by
    obtain ⟨Y, y, f'⟩ := h_loc_7446 ev
    rw [show (ev .X).1 • elliptic_quotient_parameter e ((p : e.w.V) • Z) = elliptic_quotient_parameter e ((ev .X * p) • Z) from funext fun _ => (mul_assoc _ _ _).symm]
    exact (E.mk' (cont_diff_at_transformed_operator t _) i a f u y (bifiltration_mul_inv (by
      rwa [mul_assoc, mul_exp_eq_exp_action_mul a, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (analytic_at_det_of_entries a), one_mulVec, ← mul_assoc, exists_double_option_extension E.g_of_lefschetz_and_symmetric_operators (cont_diff_at_transformed_operator t _),
        one_mul]) f' (analytic_at_det_of_entries (MonotoneOrbitBounds.T.algebraic_adjoin_of_dimension_gap E.v (E.K ⊤) (projective_chart_valuation_estimate com_124) ⟨p, weighted_irreducibility_of_prime_gt_three h3, y⟩).1) (isUnit_det_of_left_inverse (exists_double_option_extension E.g_of_lefschetz_and_symmetric_operators (cont_diff_at_transformed_operator t' _))))).imp_right
      fun m Q s => ⟨_, m Q s⟩
  have val := fun n f => E.exists_etale_chart_auxiliary (k := k) (n := n) (f := f) etale_multiplicity_eq_mul (σ := Unit) L u co
  choose Q hQ using fun ev => (nb ev).1
  choose y' F' hy using fun ev => exists_lie_data_of_compatible_valuations h3 L r (hQ ev).1.1
  choose h' hh using fun ev => (nb ev).2 _ (hQ ev)
  have exists_residue_unit_generator := fun ev => (exists_factor_of_etale_solution h3 L.2.1 (hy ev) (hh ev)).elim fun _ o => co _ _ _ o.1
  obtain rfl := lo.1 (w 0) (zero_smul ℂ (elliptic_quotient_parameter e _) ▸ ln.2.self_of_nhds)
  have ana_103 : ∀ f ∈ D.affine_pullback_mem, AnalyticAt ℂ (fun ζ => f (w ζ)) 0 := fun f ⟨⟨φ, d, v⟩, _⟩ =>
    have n := ((lo.2.2.2.2 _ ln.1).2 w ln).1.eventually_analyticAt.and ln.2
    ((d.comp (fun _ m => m.1.differentiableAt.differentiableWithinAt) fun ζ m => ⟨_, m.2.1, rfl⟩).analyticAt n).congr
      (n.mono fun ζ m => (v _ m.2.1).symm)
  refine ⟨g.i, (co _ _ _ o).1, fun n φ exists_valuation_comparison_family => ?_⟩
  obtain ⟨S, hS⟩ := val n φ exists_valuation_comparison_family
  let e0 : PowerSeries e.w.V →ₐ[e.w.V] e.w.V := ⟨PowerSeries.constantCoeff, PowerSeries.constantCoeff_C⟩
  exact ⟨S, analytic_pullback_valuation_estimate etale_multiplicity_eq_mul eventually_exists_separating_form s L E.v ana_103 (ln.2.mono fun _ m => m.1) (co _ _ _ o).1.2.1 (ρ := fun j => ψ (ι (g.f j))) exists_unique_power_series_lift exists_residue_unit_generator (fun n f exists_valuation_comparison_family =>
    (val n f exists_valuation_comparison_family).imp fun T hT => ⟨(hT e0 P _ _ _ (combine_submodule_power_bounds h3 (hQ e0).1.1 (compatible_valuation_family_symm h3 (hQ e0).1.1)) u r).2, fun ev =>
      (hT ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2⟩) exists_valuation_comparison_family fun ev => (hS ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2,
    fun ev Q y F s v => ((nb ev).2 Q s).elim fun _ b => hS ev Q _ y F s.1.1 b v⟩

end finite_scale_index.PadicLieComparison.T
