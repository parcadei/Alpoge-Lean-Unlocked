module
public import P.PolynomialConditionOfGenusBound_M25857
public import P.CoprimeReductionPair_M23537
public import P.MonicSpecializationBound_M73552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

private theorem mapped_polynomial_coeff_relation {g d : ℕ} {X : ApproximateRootTranslations g d} {l : HeightOneSpectrum (𝓞 X.F)}
    (r : LocalFieldTower X.K X.exists_seq_lift_with_algebraic_extension X.L l) {p : X.F[X]} {q : r.reduction.base_valuation_subring[X]}
    (hpq : q.map (algebraMap _ X.exists_seq_lift_with_algebraic_extension) = p.map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)) (i : ℕ) :
    algebraMap X.F X.L (p.coeff i) ∈ r.reduction.W := by
  have h := congrArg (fun t => t.coeff i) hpq
  simp only [coeff_map] at h
  rw [IsScalarTower.algebraMap_apply X.F X.exists_seq_lift_with_algebraic_extension X.L, ← h]
  exact ValuationSubring.mem_comap.1 (q.coeff i).2

private theorem algebra_map_aeval_mem {g d : ℕ} {X : ApproximateRootTranslations g d} {W : ValuationSubring X.L} {x : X.K}
    (hx : algebraMap X.K X.L x ∈ W) {p : X.F[X]} (hp : ∀ i, algebraMap X.F X.L (p.coeff i) ∈ W) :
    algebraMap X.K X.L (aeval x p) ∈ W := by
  rw [aeval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (hp i) (pow_mem hx _)

private theorem div_mem_of_valuation_eq_one {L : Type} [Field L] (W : ValuationSubring L) {a b : L} (ha : a ∈ W)
    (hb : W.valuation b = 1) : a / b ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rw [map_div₀, hb, div_one]
  exact ha

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e}
  {f : chart_finite_index s.σ.g → X.K} {b : BranchCoordinateData s X.F} {P : PrimitiveElementDerivationData X.F} {J : ℝ} (he : X.PrescribedLocalNorms J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem BoundedBivariateRepresentative.finite_place_le_one_of_mem {N : X.F[X][Y]} {u : X.K} (h : C.BoundedBivariateRepresentative (C.pair l).1 N u)
    (hu : algebraMap X.K X.L u ∈ (X.place l hl).reduction.W) : ∀ z ∈ specialization_set N, FinitePlace.mk l z ≤ 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [finite_place_le_one_iff_1]
  by_cases hN : N = 0
  · simp [hN]
  have hg := C.left_integral_valuation_presentation he hl
  have exists_weighted_homogeneous_monic_relation : N.natDegree < (C.valuation_comparison_of_linear_forms (.inl (C.pair l).1)).residue_degree_eq_finrank_of_surjective := by
    rw [C.comparison_degree_eq_mul, WeightedBasisData.polynomial_index_degree, Sum.elim_inl, mul_one]
    exact (natDegree_lt_iff_degree_lt hN).2 h.degree_lt
  have hmem : aevalAeval (C.valuation_comparison_of_linear_forms (.inl (C.pair l).1)).T (C.affine_y (C.pair l).1) N ∈
      (X.place l hl).reduction.W.comap (algebraMap X.K X.L) := by
    change algebraMap X.K X.L (aevalAeval (C.x_coord (C.pair l).1) (C.affine_y (C.pair l).1) N) ∈
      (X.place l hl).reduction.W
    rw [h.eq]
    exact hu
  exact hg.low_degree_eval_condition N exists_weighted_homogeneous_monic_relation hmem j i

theorem PrimitiveFractionBounds.finite_place_le_one_of_mem (h : C.PrimitiveFractionBounds (C.pair l).1 (C.pair l).2 P) (hb : C.GaloisRestrictionWitness f b)
    (hf : ∀ i, f i ∈ X.dis_101 l hl i.1.1) (hU : FinitePlace.mk l b.U ≤ 1) :
    ∀ z ∈ P.relation_generator_set b (C.pair l).1 s.weighted_basis_size, FinitePlace.mk l z ≤ 1 := by
  obtain ⟨e', G, G', lie_bracket_eq_zero_of_ne, hG, -, -⟩ := C.exists_integral_tuple_of_valuation_bound l hl
  have hr := C.eventual_prime_sum_estimate he hl (C.pair l).1 lie_bracket_eq_zero_of_ne hG
  have hp := C.coprime_reduction_pair he hl
  obtain ⟨m, n, hm, hmn, hmm, hnn⟩ := hp.coprime
  have key : ∀ z : X.F, algebraMap X.F X.L z ∈ (X.place l hl).reduction.W → FinitePlace.mk l z ≤ 1 :=
    fun z hz => (finite_place_le_one_iff_1 l z).2 (((X.place l hl).liesOver z).1 hz)
  have h_measurable_42 : algebraMap X.K X.L (C.regular_away_from_pole_criterion (C.pair l).1) ∈ (X.place l hl).reduction.W :=
    (ValuationSubring.valuation_le_one_iff _ _).1 hr.reduction_eq_one.le
  have hX : algebraMap X.K X.L (C.x_coord (C.pair l).1) ∈ (X.place l hl).reduction.W := hr.isPrimitive.mem
  have h_loc_17342 : (n ^ s.weighted_basis_size).map (algebraMap _ X.exists_seq_lift_with_algebraic_extension) = P.n.map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension) := by
    rw [h.n_eq, Polynomial.map_pow, Polynomial.map_pow, hnn]
  have h_loc_10101 : (m ^ s.weighted_basis_size).map (algebraMap _ X.exists_seq_lift_with_algebraic_extension) =
      (P.auxiliary_poly ^ s.weighted_basis_size).map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension) := by
    rw [h.auxiliary_poly_eq_frame, Polynomial.map_pow, Polynomial.map_pow, hmm]
  have hn := mapped_polynomial_coeff_relation (X.place l hl) h_loc_17342
  have hpn := mapped_polynomial_coeff_relation (X.place l hl) h_loc_10101
  have h_loc_12721 (j : Fin 3) : algebraMap X.K X.L (C.local_pair_coordinate (C.pair l).1 (C.pair l).2 j * C.regular_away_from_pole_criterion (C.pair l).1) ∈
      (X.place l hl).reduction.W := by
    rw [map_mul]
    exact mul_mem (hp.integrality_of_power_relations j) h_measurable_42
  intro z hz
  simp only [PrimitiveElementDerivationData.relation_generator_set, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
  · exact hU
  · obtain ⟨⟨i, j⟩, rfl⟩ := hz
    rw [hb.exists_local_hypersurface_presentation]
    exact key _ (hr.coeff_mem j i)
  · exact h.num.finite_place_le_one_of_mem he hl (h_loc_12721 1) z hz
  · exact h.den.finite_place_le_one_of_mem he hl (h_loc_12721 0) z hz
  · refine h.polar.finite_place_le_one_of_mem he hl ?_ z hz
    rw [map_div₀]
    refine div_mem_of_valuation_eq_one _ (algebra_map_aeval_mem hX hn) ?_
    rw [map_pow, map_pow, hr.reduction_eq_one, one_pow]
  · refine h.wronskian.finite_place_le_one_of_mem he hl ?_ z hz
    rw [map_div₀]
    refine div_mem_of_valuation_eq_one _ ?_ ?_
    · rw [map_mul, map_mul]
      exact mul_mem (algebra_map_aeval_mem hX hn) (algebra_map_aeval_mem hX hpn)
    · rw [coordinate_pair_derivation_identity C _ _ h.num h.den]
      simp only [map_mul, map_pow]
      rw [hr.reduction_eq_one, hp.reduction_at_zero_eq_one, hp.valuation_derivation_red_eq_exp]
      simp
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hn i)
  · obtain ⟨i, rfl⟩ := hz
    have hd : (m ^ s.weighted_basis_size).map (algebraMap _ X.exists_seq_lift_with_algebraic_extension) ∣
        1 - P.a.map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension) * (n ^ s.weighted_basis_size).map (algebraMap _ X.exists_seq_lift_with_algebraic_extension) := by
      rw [h_loc_10101, h_loc_17342]
      simpa [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd (algebraMap X.F X.exists_seq_lift_with_algebraic_extension) h.exists_integer_of_power_basis_exists_root
    have exists_weighted_homogeneous_monic_relation : (P.a.map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)).degree < ((m ^ s.weighted_basis_size).map (algebraMap _ X.exists_seq_lift_with_algebraic_extension)).degree := by
      rw [h_loc_10101, degree_map, degree_map]
      exact h.degree_lt
    obtain ⟨c, hc⟩ := coeff_mem_range_of_modular_inverse (algebraMap _ X.exists_seq_lift_with_algebraic_extension) (hm.pow _) hmn.pow exists_weighted_homogeneous_monic_relation hd i
    rw [coeff_map] at hc
    apply key
    rw [IsScalarTower.algebraMap_apply X.F X.exists_seq_lift_with_algebraic_extension X.L, ← hc]
    exact ValuationSubring.mem_comap.1 c.2
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hpn i)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hz
    rw [hb.exists_local_hypersurface_presentation]
    have h_loc_10644 := C.bounded_representative_mod_monic (C.pair l).1 (b.auxiliary_variable_polynomial_transform (C.pair l).1 (s.basis i))
    refine key _ ((hr.homogeneous_family_nonzero_chart.separating_element_valuation_bound X.transcendental (X.place l hl).isPrimitive
      hr.isPrimitive (y := C.regular_away_from_pole_criterion (C.pair l).1 ^ (i.1.1 * s.σ.eight_times_genus_sub_one)) ?_ (hf i).1 h_loc_10644.degree_lt ?_).1 (hf i) k j)
    · rw [map_pow, map_pow, hr.reduction_eq_one, one_pow]
    · rw [h_loc_10644.eq, hb.auxiliary_variable_polynomial_transform]

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
