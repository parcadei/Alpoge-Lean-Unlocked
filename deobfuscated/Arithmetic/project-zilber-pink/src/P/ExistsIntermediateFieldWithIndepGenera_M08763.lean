import P.EllipticRelationDescent_M14044
import P.IsRationalIsomorphismWithDenominators_M92544
import P.BoundedComplexityPolynomialLocus_M76477
import P.PeriodGrowthBounds_M84981

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.ArithmeticProjectorData
open Matrix MvPolynomial Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open finite_scale_index.weight_submonoid.P (mem_algebraic_numbers_iff_1)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (Alg_100 FilteredMatrixExpansion)
open W (aeval_eq_zero_iff_of_prime_relation exists_fraction_of_adjoin_eq TaggedMatrixPreservation integral_matrix_candidates theta_valuation_condition)
variable {D D' : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {C' : D'.LevelIndexedCoordinateFamily} {M M' r r' q L : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {z' : complex_coordinate_condition D'.n ℝ → Fin r' → ℂ}
  {σ : ℂ ≃+* ℂ} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ}

variable (C M z) in
structure Eqv : Prop where
  pos : 0 < M ∧ 3 ∣ M
  ne : ∀ y ∈ D.X, z y ≠ 0
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, HomogeneousEliminationData (z y) (z y') → ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y
  eqv : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ Alg_100, σ a = a) → ∀ y y', FilteredMatrixExpansion D.X (C.θ M) σ y y' → HomogeneousEliminationData (fun i => σ (z y i)) (z y')
theorem fixes_level_root (s : ∀ a ∈ Alg_100, σ a = a) (p : 0 < M) (d : 3 ∣ M) : σ (C.ζ M) = C.ζ M := s _ (mem_algebraic_numbers_iff_1.2 (C.base M p d).2)
theorem exists_ring_maps_with_nilpotent_images {κ : Type} [Fintype κ] {u u' : κ → ℂ} (h : HomogeneousEliminationData (fun i => σ (u i)) u') : ∃ t : ℂ, t ≠ 0 ∧ ∀ n (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n → eval u' Q = t ^ n * σ (eval u (map σ.symm.toRingHom Q)) := by
  obtain ⟨t, t0, rfl⟩ := h
  refine ⟨t, t0, fun n Q h => (BoundedIntegralSolution.homogeneous_ideal_vanishes_smul h _ _).trans (congrArg _ (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := eval fun i => σ (u i))
    (g := σ.toRingHom.comp ((eval u).comp (map σ.symm.toRingHom))) (fun a => by simp) fun i => by simp) Q))⟩
theorem eqv_of_affine_relation (exists_integral_commutator_expansion : unit_valuation_locus_realization) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) {w Δ : ℕ} (E : TaggedMatrixPreservation D M w z Δ) (Z : integral_matrix_candidates D M w (C.θ M) z) : Eqv C M z := by
  obtain ⟨-, p, d, -⟩ := E.pos
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨⟨β, hβ⟩, -⟩ := exists_integral_commutator_expansion D
  have matrix_transform_complexity : ∀ y ∈ D.X, z y ≠ 0 := fun y hy n => let ⟨J, blo_104⟩ := E.scalar_eq_zero_of_tangent_relation β hβ y hy
    blo_104 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  refine ⟨⟨p, d⟩, matrix_transform_complexity, E.sep, fun σ s y y' h => ?_⟩
  obtain ⟨-, -, e, P, p1, ⟨x₀, x0, a, n0⟩, p2⟩ := Z
  obtain ⟨k, com_109, wt⟩ := (C.base M p d).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero com_109.ne'
  choose R r1 r2 using fun i j => (wt w _).1 ((by ring : w + w * k = (k + 1) * w) ▸ tripotent_decomposition_mul (E.exists_valuation_comparison_family i) (orthogonal_decomposition_pow (E.exists_valuation_comparison_family j) k))
  have projective_realization_bound : ∀ {n} {Q : MvPolynomial _ ℂ}, Q.IsHomogeneous n → D.OrthogonalTripotentDecomposition M ((k + 1) * n) fun x => eval (C.θ M x) Q :=
    fun h => (wt _ _).2 ⟨_, h, fun _ _ => rfl⟩
  have pf : ∀ i, map σ.symm.toRingHom (P i) = P i := fun i => MvPolynomial.ext _ _ fun μ =>
    (coeff_map _ _ _).trans (σ.symm_apply_eq.2 (s _ (mem_algebraic_numbers_iff_1.2 ((p1 i).2 μ))).symm)
  obtain ⟨j, n⟩ := Function.ne_iff.1 (matrix_transform_complexity y' h.2.1)
  refine homogeneous_elimination_of_weighted_matrix (fun o => matrix_transform_complexity y h.1 (_root_.funext fun i => σ.map_eq_zero_iff.1 (congrFun o i))) (matrix_transform_complexity y' h.2.1) fun i l => ?_
  have key := congrArg σ (det_pow_mul_prod_det_eq c (tripotent_decomposition_mul (E.exists_valuation_comparison_family i) (projective_realization_bound ((r1 l j).map σ.symm.toRingHom))).1.1
    (tripotent_decomposition_mul (E.exists_valuation_comparison_family l) (projective_realization_bound ((r1 i j).map σ.symm.toRingHom))).1.1 (projective_realization_bound (p1 a).1).1.1 (fun x hx => mul_eq_mul_right_iff.2
      (or_iff_not_imp_right.2 fun n1 => ?_)) ⟨x₀, x0, n0⟩ y h.1)
  · obtain ⟨t, t0, ht⟩ := exists_ring_maps_with_nilpotent_images h.2.2
    have a1 := (r2 l j y' h.2.1).trans (ht _ _ (r1 l j))
    have a2 := (r2 i j y' h.2.1).trans (ht _ _ (r1 i j))
    rw [map_mul, map_mul] at key
    exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (z y i) * a1 - σ (z y l) * a2 + t ^ w * key)
  obtain ⟨e1, e2⟩ := C.ex M σ p d (fixes_level_root s p d)
  obtain ⟨x', u, m, g⟩ := e1 x hx
  obtain ⟨-, hx', h'⟩ := e2 _ _ _ m g
  obtain ⟨t, t0, ht⟩ := exists_ring_maps_with_nilpotent_images h'
  obtain ⟨v, wed_100⟩ := p2 x hx
  obtain ⟨v', hv'⟩ := p2 x' hx'
  have b : ∀ i, v' * z x' i = t ^ e * (σ v * σ (z x i)) := fun i => (congrFun hv' i).symm.trans ((ht _ _ (p1 i).1).trans (by
    rw [pf, ← map_mul]; exact congrArg (fun o => t ^ e * σ o) (congrFun wed_100 i)))
  have v0 : σ v ≠ 0 := σ.map_ne_zero_iff.2 (left_ne_zero_of_mul ((congrFun wed_100 a).symm.trans_ne n1))
  have a1 := (r2 l j x' hx').trans (ht _ _ (r1 l j))
  have a2 := (r2 i j x' hx').trans (ht _ _ (r1 i j))
  have a3 : σ (z x i) * z x' l = σ (z x l) * z x' i := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e t0) v0) (by
    linear_combination z x' i * b l - z x' l * b i)
  refine σ.injective (mul_left_cancel₀ (pow_ne_zero w t0) ?_)
  rw [map_mul, map_mul]
  linear_combination σ (z x l) * a2 - σ (z x i) * a1 + z x' j ^ k * a3

variable (fn : galois_level_hom_compatibility) (b : IsRationalIsomorphismWithDenominators D D' α α' q) (E : Eqv C M z) (E' : Eqv C' M' z') (h_loc_19327 : 0 < L) (d : M ∣ L) (d' : q * M' ∣ L)
include fn b E E' h_loc_19327 d d'
theorem both (s : ∀ a ∈ Alg_100, σ a = a) {y y' u} (m : C.GaloisLevelCompatibility σ y y' u) (g : ConjugatePeriodLattice L (u L) 1) :
    HomogeneousEliminationData (fun i => σ (z y i)) (z y') ∧ HomogeneousEliminationData (fun i => σ (z' (aeval_eq_zero_iff_of_prime_relation α y) i)) (z' (aeval_eq_zero_iff_of_prime_relation α y')) :=
  ⟨E.eqv σ s _ _ ((C.ex M σ E.pos.1 E.pos.2 (fixes_level_root s E.pos.1 E.pos.2)).2 _ _ _ m
    (conjugate_period_lattice_trans ((C.wf _ _ _ _ m).2.2.2.1 M L h_loc_19327 d) (conjugate_period_lattice_of_dvd_1 d g))),
      E'.eqv σ s _ _ (move fn b C' E'.pos.1 E'.pos.2 h_loc_19327 d' (fixes_level_root s E'.pos.1 E'.pos.2) m g)⟩
theorem exists_intermediate_degree_dvd (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (c2 : F.card_common_zeros_le_of_not_dvd) {y} (hy : y ∈ D.X) : ∃ K : IntermediateField (exists_fraction_of_adjoin_eq (z y)) ℂ, FiniteDimensional (exists_fraction_of_adjoin_eq (z y)) K ∧
    IsGalois (exists_fraction_of_adjoin_eq (z y)) K ∧ finrank (exists_fraction_of_adjoin_eq (z y)) K ∣ Nat.card (transform_compatible D.n (ZMod L))ˣ ∧ exists_fraction_of_adjoin_eq (z' (aeval_eq_zero_iff_of_prime_relation α y)) ≤ K.toSubfield := by
  have : NeZero L := ⟨h_loc_19327.ne'⟩
  have := (elliptic_relation_descent D.n (L := L)).1
  have d3 := E.pos.2.trans d
  have s : ∀ σ : ℂ ≃ₐ[exists_fraction_of_adjoin_eq (z y)] ℂ, ∀ a ∈ Alg_100, σ.toRingEquiv a = a := fun σ a h => σ.commutes ⟨a, (le_sup_left : Alg_100 ≤ exists_fraction_of_adjoin_eq (z y)) h⟩
  have ex : ∀ σ : ℂ ≃ₐ[exists_fraction_of_adjoin_eq (z y)] ℂ, ∃ v, C.GaloisLevelCompatibility σ.toRingEquiv y y v := fun σ => by
    obtain ⟨y', u, m, g⟩ := (C.ex L _ h_loc_19327 d3 (fixes_level_root (s σ) h_loc_19327 d3)).1 y hy
    obtain ⟨t, -, ht⟩ := (both fn b E E' h_loc_19327 d d' (s σ) m g).1
    obtain ⟨j, n⟩ := Function.ne_iff.1 (E.ne y hy)
    have hy' := (C.wf _ _ _ _ m).2.1
    have k : ∀ i, z y' i = t * (z y i / z y j * σ (z y j)) := fun i => (congrFun ht i).trans (congrArg (t * ·) (by
      rw [← show σ (z y i / z y j) = z y i / z y j from σ.commutes ⟨_, (le_sup_right : _ ≤ exists_fraction_of_adjoin_eq (z y))
        (Subfield.subset_closure ⟨(i, j), rfl⟩)⟩, ← map_mul, div_mul_cancel₀ _ n]
      rfl))
    obtain ⟨γ, g1, rfl⟩ := E.sep y hy y' hy' (homogeneous_elimination_of_weighted_matrix (E.ne y hy) (E.ne y' hy') fun i l => by rw [k i, k l]; ring)
    have := ((local_matrix_mul_vec_mem D (graded_matrix_ring C) _ _ _ _ m).2.2.1 γ⁻¹ (inv_mem (generated_le_of_subset E.pos.2 g1))).1
    rw [inverse_action_action] at this
    exact ⟨_, this⟩
  choose v wed_100 using ex
  have un : ∀ {σ u u'}, C.GaloisLevelCompatibility σ y y u → C.GaloisLevelCompatibility σ y y u' → ConjugatePeriodLattice L (u' L) (u L) := fun {σ u u'} m m' => by
    obtain ⟨β, evr_100, blm_100, def_100⟩ := (graded_matrix_ring C).aeval_preserves_congruence m (one_mem _) (by rw [analytic_on_complex_ball.P.one_matrix_action]; exact m')
    obtain rfl := analytic_matrix_data.PolynomialMatrixReduction.exists_embedding_transcendental_image c2 evr_100 hy blm_100.symm
    simpa only [Units.val_one, mul_one, one_mul] using def_100 L h_loc_19327
  let f : (ℂ ≃ₐ[exists_fraction_of_adjoin_eq (z y)] ℂ) →* transform_compatible D.n (ZMod L) := ⟨⟨fun σ => (Int.castRingHom (ZMod L)).mapMatrix (v σ L), by
    have m := (graded_matrix_ring C).one' hy (one_mem _)
    rw [analytic_on_complex_ball.P.one_matrix_action] at m
    exact (period_congruence_iff_map_matrix_eq.1 (un m (wed_100 1))).trans (map_one _)⟩, fun σ τ => (period_congruence_iff_map_matrix_eq.1 (un (C.mul _ _ _ _ _ _ _ (wed_100 τ) (wed_100 σ)) (wed_100 (σ * τ)))).trans (map_mul _ _ _)⟩
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := sum_mul_fixed_vectors a2 (countable_finitely_generated_field (z y)) f.toHomUnits
  refine ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, sup_le (fun a h => scaled_product_le_scaled_sq a fun σ _ => s σ a h) (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p =>
    scaled_product_le_scaled_sq _ fun σ o => ?_))⟩
  obtain ⟨t, t0, ht⟩ := (both fn b E E' h_loc_19327 d d' (s σ) (wed_100 σ) (period_congruence_iff_map_matrix_eq.2 ((congrArg Units.val o).trans (map_one _).symm))).2
  exact (map_div₀ σ _ _).trans ((mul_div_mul_left _ _ t0).symm.trans (congrArg₂ (· / ·) (congrFun ht p.1) (congrFun ht p.2)).symm)

omit fn b E E' h_loc_19327 d d' in
theorem exists_intermediate_field_with_indep_generators (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (c2 : F.card_common_zeros_le_of_not_dvd) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : theta_valuation_of_analytic_differential := fun exists_integral_commutator_expansion _ _ fn _ S D D' r r' M M' w w' z z' Δ N is_compatible_lie_extension E E' Z Z' => by
  replace E := eqv_of_affine_relation exists_integral_commutator_expansion matrix_reduction_of_auxiliary_bounds E Z
  replace E' := eqv_of_affine_relation exists_integral_commutator_expansion matrix_reduction_of_auxiliary_bounds E' Z'
  have com_109 : ∀ D : IsHypersurfacePresentation, 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℚ) D.mem)))
  have h_loc_19327 := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos is_compatible_lie_extension 2) (com_109 D)) (com_109 D')) E.pos.1) E'.pos.1
  obtain ⟨L, hL⟩ : ∃ L, L = N ^ 2 * (scaled_mul_mem_filtration D.L ℤ).det.natAbs * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs * M * M' := ⟨_, rfl⟩
  have d1 : N ^ 2 * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs * M ∣ L := ⟨(scaled_mul_mem_filtration D.L ℤ).det.natAbs * M', by rw [hL]; ring⟩
  have d2 : N ^ 2 * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs * M' ∣ L := ⟨(scaled_mul_mem_filtration D.L ℤ).det.natAbs * M, by rw [hL]; ring⟩
  have d3 := (dvd_mul_left _ _).trans d1
  have analytic_complexity_bound := (dvd_mul_left _ _).trans d2
  have valuation_bound_of_zero_free_polydisc := E.pos.2.trans d3
  rw [← hL] at h_loc_19327 ⊢
  have : NeZero L := ⟨h_loc_19327.ne'⟩
  have := (elliptic_relation_descent D.n (L := L)).1
  refine ⟨_, Nat.card_pos, (elliptic_relation_descent D.n).2, fun α I exi_145 => ?_⟩
  obtain ⟨α', b⟩ := exists_inverse_with_denominator I exi_145
  have exists_alg_equiv_of_fixed_values : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ Alg_100, σ a = a) → ∀ y ∈ D'.X, ∃ y' ∈ D'.X, ∃ t : ℂ, t ≠ 0 ∧ ∀ i j,
      z (aeval_eq_zero_iff_of_prime_relation α y') i * z' y' j = t * σ (z (aeval_eq_zero_iff_of_prime_relation α y) i * z' y j) := fun σ s y hy => by
    obtain ⟨y', u, m, g⟩ := ((S.C D').ex L σ h_loc_19327 valuation_bound_of_zero_free_polydisc (fixes_level_root s h_loc_19327 valuation_bound_of_zero_free_polydisc)).1 y hy
    obtain ⟨⟨t, t0, ht⟩, t', t1, ht'⟩ := both fn b E' E h_loc_19327 analytic_complexity_bound d1 s m g
    exact ⟨y', ((S.C D').wf _ _ _ _ m).2.1, t' * t, mul_ne_zero t1 t0, fun i j => by rw [ht, ht', map_mul, mul_mul_mul_comm t']; rfl⟩
  refine ⟨⟨dq _ _ _ _ Alg_100 algebraic_numbers_countable_3.to_subtype fun σ s y hy => ?_, fun y hy _ => ?_⟩, dq _ _ _ _ Alg_100 algebraic_numbers_countable_3.to_subtype fun σ s y hy => ?_,
    fun y hy _ => ?_⟩
  · obtain ⟨y', h, t, t0, ht⟩ := exists_alg_equiv_of_fixed_values σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => ht p.1 p.2⟩
  · rw [congrArg (fun n => Nat.card (transform_compatible n (ZMod L))ˣ) I.2.1.symm]
    exact exists_intermediate_degree_dvd fn b E' E h_loc_19327 analytic_complexity_bound d1 a2 c2 hy
  · obtain ⟨y', h, t, t0, ht⟩ := exists_alg_equiv_of_fixed_values σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => (mul_comm _ _).trans ((ht p.2 p.1).trans (congrArg (fun o => t * σ o) (mul_comm _ _)))⟩
  · have := exists_intermediate_degree_dvd fn b.symm E E' h_loc_19327 d3 d2 a2 c2 (y := aeval_eq_zero_iff_of_prime_relation α y) (b.hom.1.2 y hy)
    rw [← rational_action_mul, b.inv.2, growth_one_apply] at this
    exact this

end finite_scale_index.polynomial_differential_condition_15.ArithmeticProjectorData
