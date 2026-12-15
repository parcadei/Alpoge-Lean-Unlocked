import P.ContDiffAtSmulFderivApply_M47527
import P.ExistsUniformAdjointResidualBound_M70619
import P.LocalizationRelationOfWeightedSumEqZer_M00373

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra finite_scale_index.L
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials Gal_100)
open fib_100 (representation_sequence_condition rational_matrix_bound_base map_mod_principal surjective_intertwiner_comp_automorphism parabolic_lie_automorphism_transform map_ad_mul_transform assemble_one_eq_one exists_integral_matrix_lift conjugate_period_lattice_iff_local scaled_compatibility_iff_intertwines map_mod_principal_mul map_rat_matrix_one rational_matrix_cast_injective)

section
variable {n p M N d d' : ℕ} {α β X Y : transform_compatible n ℚ} {A B : transform_compatible n ℤ} {u u' w : ℕ → transform_compatible n ℤ}
theorem equivalent_of_conjugate_lattices (h : ConjugatePeriodLattice N A B) : Eqv p N (pairing_condition_of_abs_det_le A) (pairing_condition_of_abs_det_le B) := by
  choose Z e using h
  refine ⟨0, of Z, Matrix.ext fun i j => ?_⟩
  simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)
theorem equiv_mul_left_right (h : Eqv p (N * d * d') X Y) (b : pairing_condition_of_abs_det_le B = (d : ℚ) • β) (a : pairing_condition_of_abs_det_le A = (d' : ℚ) • α) : Eqv p N (β * X * α) (β * Y * α) :=
  let ⟨k, Z, e⟩ := h
  ⟨k, B * Z * A, by
    rw [← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, coordinate_map_mul_vec, coordinate_map_mul_vec, a, b]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_assoc, mul_comm (d' : ℚ)]⟩
theorem exists_prime_power_clearing_denominators (h : Eqv p N X (pairing_condition_of_abs_det_le A)) : ∃ k B, pairing_condition_of_abs_det_le B = ((p ^ k : ℕ) : ℚ) • X :=
  let ⟨k, Z, e⟩ := h
  ⟨k, (p : ℤ) ^ k • A + (N : ℤ) • Z, by
    rw [show pairing_condition_of_abs_det_le (_ + _) = pairing_condition_of_abs_det_le _ + pairing_condition_of_abs_det_le _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, matrix_cast_smul, matrix_cast_smul]
    push_cast
    linear_combination (norm := module) -e⟩
theorem exists_scaled_matrix (c : representation_sequence_condition u') (c' : representation_sequence_condition w) (i : rational_matrix_bound_base u * rational_matrix_bound_base u' = 1) (e : rational_matrix_bound_base w * map_mod_principal α = map_mod_principal β * rational_matrix_bound_base u) (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α) :
    ∃ B, pairing_condition_of_abs_det_le B = (d : ℚ) • β := (exists_integral_matrix_lift ((c'.mul (.const A)).mul c) (by
  rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, show fib_100.pairing_condition_of_abs_det_le A = _ from a, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc, mul_assoc, i, mul_one])).imp
    fun _ => Eq.symm
theorem conjugate_period_lattice_of_smul (c : representation_sequence_condition u) (c' : representation_sequence_condition w) (e : rational_matrix_bound_base w * map_mod_principal α = map_mod_principal β * rational_matrix_bound_base u) (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α) (b : pairing_condition_of_abs_det_le B = (d : ℚ) • β) (o : 0 < N) :
    ConjugatePeriodLattice N (w N * A) (B * u N) := (conjugate_period_lattice_iff_local (c'.mul (.const A)) ((representation_sequence_condition.const B).mul c)).2 (by
  rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, parabolic_lie_automorphism_transform, show fib_100.pairing_condition_of_abs_det_le A = _ from a, show fib_100.pairing_condition_of_abs_det_le B = _ from b, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc]) N o
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p M N d : ℕ} {α β δ : transform_compatible D.n ℚ} {u w : ℕ → transform_compatible D.n ℤ} {σ : ℂ ≃+* ℂ} {y y' z : complex_coordinate_condition D.n ℝ} {v : PadicComplexValuation p}
theorem cyclotomic_exponents_compatible (m : C.GaloisLevelCompatibility σ y y' u) : representation_sequence_condition u := (C.wf _ _ _ _ m).2.2.2.1
theorem exists_inverse_conjugate_lattice (m : C.GaloisLevelCompatibility σ y y' u) : ∃ u', C.GaloisLevelCompatibility σ.symm y' y u' ∧ rational_matrix_bound_base u * rational_matrix_bound_base u' = 1 :=
  let ⟨u', a, b⟩ := C.inv _ _ _ _ m
  ⟨u', a, mul_eq_one_comm.1 ((surjective_intertwiner_comp_automorphism u' u).symm.trans ((map_ad_mul_transform b).trans assemble_one_eq_one))⟩
theorem level_correspondence_compatibility_1 (fn : galois_level_hom_compatibility) (h : WeightedPullbackData D D d α) (m : C.GaloisLevelCompatibility σ y y' u) (m' : C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) z w) :
    ∃ β, WeightedPullbackData D D d β ∧ rational_matrix_bound_base w * map_mod_principal α = map_mod_principal β * rational_matrix_bound_base u ∧ z = trdeg_of_independent_coordinate_polynomials β y' := by
  obtain ⟨β, b, l, e⟩ := fn D D C C σ α y y' z u w h.2.1 m m'
  obtain ⟨β', b', l', -⟩ := fn D D C C σ α⁻¹ _ z y' w u (exists_left_inverse_pullback h).2.1 m' (show C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α⁻¹ (trdeg_of_independent_coordinate_polynomials α y)) y' u by
    rwa [← action_iff_mul_action, inv_mul_of_weighted_pullback h, trace_one_ne_zero_of_finite_extension])
  rw [scaled_compatibility_iff_intertwines (cyclotomic_exponents_compatible m) (cyclotomic_exponents_compatible m')] at l
  rw [scaled_compatibility_iff_intertwines (cyclotomic_exponents_compatible m') (cyclotomic_exponents_compatible m)] at l'
  obtain ⟨u', a, i⟩ := exists_inverse_conjugate_lattice m
  obtain ⟨w', a', i'⟩ := exists_inverse_conjugate_lattice m'
  have r : β * β' = 1 := rational_matrix_cast_injective (by
    rw [map_mod_principal_mul, map_rat_matrix_one, ← mul_one (map_mod_principal β'), ← i', ← mul_assoc (map_mod_principal β'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (rational_matrix_bound_base w), ← map_mod_principal_mul,
      mul_inv_eq_one_of_weighted_pullback h, map_rat_matrix_one, mul_one])
  obtain rfl := inv_eq_right_inv r
  obtain ⟨o, -, -, -, ⟨_, s⟩, _, t⟩ := weighted_pullback_self_iff.1 h
  exact ⟨β, weighted_pullback_self_iff.2 ⟨o, r, b, b', exists_scaled_matrix (cyclotomic_exponents_compatible a) (cyclotomic_exponents_compatible m') i l s, exists_scaled_matrix (cyclotomic_exponents_compatible a') (cyclotomic_exponents_compatible m) i' l' t⟩, l, e⟩
theorem conjugate_congruence_change_level (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d β) (c : representation_sequence_condition u) (c' : representation_sequence_condition w) (e : rational_matrix_bound_base w * map_mod_principal α = map_mod_principal β * rational_matrix_bound_base u) (o : 0 < N) :
    Eqv p N (β * pairing_condition_of_abs_det_le (u (N * d * d)) * α⁻¹) (pairing_condition_of_abs_det_le (w N)) := by
  obtain ⟨d0, -, -, -, ⟨A, a⟩, A', a'⟩ := weighted_pullback_self_iff.1 h
  obtain ⟨B, b⟩ := (weighted_pullback_self_iff.1 h').2.2.2.2.1
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have q := mul_pos (mul_pos o d0) d0
  have := equiv_mul_left_right (equivalent_of_conjugate_lattices (p := p) (conjugate_period_lattice_of_smul c c' e a b q)) (β := (d : ℚ)⁻¹ • 1) (det_bound_one.trans (smul_inv_smul₀ n _).symm) a'
  rw [coordinate_map_mul_vec, coordinate_map_mul_vec, a, b] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, inv_smul_smul₀ n, smul_inv_smul₀ n, mul_assoc _ α, mul_inv_eq_one_of_weighted_pullback h, mul_one] at this
  exact eqv_symm (eqv_trans (equivalent_of_conjugate_lattices (c' _ _ q ⟨_, mul_assoc ..⟩)) this)
theorem exists_weighted_pullback_of_prime_power (hp : p.Prime) (h : WeightedPullbackData D D d α) {k : ℕ} {A} (a : pairing_condition_of_abs_det_le A = ((p ^ k : ℕ) : ℚ) • α) : ∃ j, WeightedPullbackData D D (p ^ j) α := by
  obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 h
  have e := congrArg det (L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem)] at e
  obtain ⟨s, t⟩ : ∃ s : ℤ, s = α.det := (mul_self_eq_one_iff.1 e).elim (⟨1, by simp [·]⟩) (⟨-1, by simp [·]⟩)
  refine ⟨k + k * (D.n - 1), weighted_pullback_self_iff.2 ⟨pow_pos hp.pos _, h1, h2, h3, ⟨(p : ℤ) ^ (k * (D.n - 1)) • A, ?_⟩, ((p : ℤ) ^ k * s) • A.adjugate, ?_⟩⟩
  · rw [matrix_cast_smul, a, smul_smul]; congr 1; push_cast; ring
  · rw [matrix_cast_smul, show pairing_condition_of_abs_det_le A.adjugate = (pairing_condition_of_abs_det_le A).adjugate from (Int.castRingHom ℚ).map_adjugate A, a, adjugate_smul,
      inv_eq_left_inv (B := α.det • α.adjugate) (by rw [smul_mul_assoc, adjugate_mul, smul_smul, e, one_smul]), smul_smul, smul_smul, ← t]
    congr 1; push_cast; rw [Fintype.card_fin]; ring
theorem scaled_pullback_row_array {S : Subring ℂ} (h : WeightedPullbackData D D d α) : LabelledRowArray S ((d : ℂ) • intermediate_field_of_polynomial_hypotheses α) := fun i j => by
  obtain ⟨A, e⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
  have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this ⊢
  exact this ▸ intCast_mem S _
theorem weighted_pullback_of_equiv (hp : p.Prime) (v : PadicComplexValuation p) (c : d.Coprime p) (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d β) (k : WeightedPullbackData D D p δ) {A}
    (e : Eqv p M (α * δ * β) (pairing_condition_of_abs_det_le A)) : WeightedPullbackData D D p (α * δ * β) := by
  obtain ⟨_, _, a⟩ := exists_prime_power_clearing_denominators e
  obtain ⟨j, b⟩ := exists_weighted_pullback_of_prime_power hp (weighted_pullback_comp (weighted_pullback_comp h k) h') a
  have r : ∀ {α β δ}, WeightedPullbackData D D d α → WeightedPullbackData D D d β → WeightedPullbackData D D p δ → LabelledRowArray v.V.toSubring ((p : ℂ) • intermediate_field_of_polynomial_hypotheses (α * δ * β)) := fun h h' k => by
    rw [matrix_lift_mul_2, matrix_lift_mul_2, ← smul_mul_assoc, ← mul_smul_comm]
    exact (((labelled_rows_of_weighted_pullback hp c h).mul (scaled_pullback_row_array k)).mul (labelled_rows_of_weighted_pullback hp c h')).le hermitian_subring_le
  obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 b
  exact weighted_pullback_self_iff.2 ⟨hp.pos, h1, h2, h3, exists_matrix_prime_smul hp b (r h h' k), exists_matrix_prime_smul hp (exists_left_inverse_pullback b) (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc]; exact r (exists_left_inverse_pullback h') (exists_left_inverse_pullback h) (exists_left_inverse_pullback k))⟩
open IntermediateField in
theorem exists_base_coordinates_of_galois_stable_line (coordinate_bound_of_growth : parametrization_local_height_condition) (K : BoundedLieFiltration) (f : FiniteDimensional ℚ K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) :
    holds_after_finite_extension fun p v => ∀ σ, section_coordinate_condition v.V p σ → σ ζ = ζ ∧ ∀ a ∈ K, σ a = a :=
  have := adjoin.finiteDimensional a.isIntegral
  holds_after_finite_extension_mono (analytic_parametrization_and (weight_splitting_after_extension (ℚ⟮ζ⟯ ⊔ K) inferInstance) (analytic_parametrization_of_fin_condition (coordinate_bound_of_growth.1 _ inferInstance))) fun _ _ _ h σ s =>
    ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_left (b := K) (mem_adjoin_simple_self ℚ ζ)), fun _ m => h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_right (b := K) m)⟩
variable {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization}
theorem ne_zero_of_order_eq_one (m : T.PadicComplexRealization) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 := by
  obtain ⟨I, h, -⟩ := m.scalar_eq_zero_of_tangent_relation x
  exact ⟨_, left_ne_zero_of_mul (map_mul (T.ev x) _ _ ▸ h)⟩
theorem exists_veronese_factorization (is : Is o 1 C M m) {x x'} (h : SiegelGeometry.F.FilteredMatrixExpansion D.X (C.θ M) σ (o.pr x) (o.pr x')) :
    ∃ t, ∀ i, t * T.ev x' (m.z i) = σ (T.ev x (m.z i)) := by
  obtain ⟨a, e, k, -⟩ := is.exists_veronese_factorization
  obtain ⟨s, b⟩ := k x
  obtain ⟨s', b'⟩ := k x'
  obtain ⟨t, t0, r⟩ := h.2.2
  obtain ⟨i, n⟩ := ne_zero_of_order_eq_one m x'
  have := left_ne_zero_of_mul (b' i ▸ n)
  refine ⟨σ s / (s' * t ^ (a + 1)), fun i => ?_⟩
  rw [b, b', trace_one_ne_zero_of_finite_extension, trace_one_ne_zero_of_finite_extension, r, map_mul, map_prod]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
theorem mat_inv (o : ProjectiveRealization T D) (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem mem_of_iterate_smul_relation : continuous_measure_condition_2 := fun _ fn cn ex coordinate_bound_of_growth trace_mul_nilpotent_eq_zero partial_derivative_relations D C M T o m M0 lie_word_functional_list is c 𝔱 b r => by
  obtain ⟨K, f, k⟩ := trace_mul_nilpotent_eq_zero D C c M (partial_derivative_relations D c 𝔱 b).1 M0 lie_word_functional_list
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (exists_base_coordinates_of_galois_stable_line coordinate_bound_of_growth K f (C.base M M0 lie_word_functional_list).2) (analytic_parametrization_large_primes M)) (analytic_parametrization_and r.1.2 (cn D c 𝔱 M b M0 lie_word_functional_list)))
    fun p v hp ⟨⟨fx, exi_138⟩, rc, hh⟩ δ η x d ty e bounded_relation_complexity_of_section_coordinate co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 lie_word_functional_list (fx σ s).1
  obtain ⟨z, w, monodromy_sup, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := level_correspondence_compatibility_1 fn h mu monodromy_sup
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' exi_138 hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := eqv_trans (eqv_trans (equiv_mul_left_right q (weighted_pullback_self_iff.1 h').2.2.2.2.1.choose_spec (weighted_pullback_self_iff.1 h).2.2.2.2.2.choose_spec)
    (conjugate_congruence_change_level h h' (cyclotomic_exponents_compatible mu) (cyclotomic_exponents_compatible monodromy_sup) l M0)) (equivalent_of_conjugate_lattices g)
  obtain ⟨t, ht⟩ := exists_veronese_factorization (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ monodromy_sup g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, mat_inv]
    exact ⟨weighted_pullback_of_equiv hp v co h' (exists_left_inverse_pullback h) (hh _ ty).1.1 q, det_bound_one ▸ q, d, _, _, co, h, h', by rw [mul_assoc, inv_mul_of_weighted_pullback h, mul_one]⟩
  · have := m.is_algebraic_eval_of_cartier_image bounded_relation_complexity_of_section_coordinate (T.ρ η⁻¹ (m.z i))
    rwa [← T.eval_smul_transform η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this

end finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
