module
public import P.Value_M01369
public import P.CoordinateDataOfFieldCondition_M12445
public import P.WeightedPhaseMem_M37002
import P.MonicRelationFromPointwiseBounds_M28838
import P.Points_M97251
import P.MemFinitePlaceSubringIff_M81500
import P.MonicSpecializationBound_M73552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ}

structure AdjoinedPolynomialFamily.ExponentialIntegrabilityBounds {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ}
    (t : AdjoinedPolynomialFamily κ N F) (η : Frame F K) (u : κ → K) : Prop where
  eqn : ∀ c, t.χ c = η.adjoin_relation_polynomial (u c)
  trace : ∀ γ, t.τ γ = η.polynomial_of_adjoin_element (∏ c, u c ^ (γ c : ℕ))

theorem LocalHeightFamily.exists_scaled_coefficient_table {Ω φ : Type} (V : LocalHeightFamily hT s d Ω) {b : BranchCoordinateData s V.dedekind_fiber}
    (hb : ∀ o, (V.C o).GaloisRestrictionWitness (V.f o) (b.map_abelian_variety_points (V.value_1 o))) (sc : φ → dimension_indexed_polynomial_indices s.σ.g → V.dedekind_fiber) :
    ∃ t : WeightedCoefficientTable s φ V.dedekind_fiber, t.scale = sc ∧
      (∀ o (c : WeightedLineSystem s φ), (t.map_abelian_variety_points (V.value_1 o)).IsNormalizedClassScaling c (b.map_abelian_variety_points (V.value_1 o))) ∧
      ∀ o f η, ((t.map_abelian_variety_points (V.value_1 o)).table f η).ExponentialIntegrabilityBounds ((V.C o).valuation_comparison_of_linear_forms η)
        fun c => V.value_1 o (sc f c) • (V.C o).transformed_coordinate_bound (V.f o) η c := by
  have h_mem_1359 : b.IsNormalizedClassScaling :=
    BranchCoordinateData.IsNormalizedClassScaling.monic_relation_from_pointwise_bounds compatible_sections_subring.section_evaluation_family fun o => (hb o).polynomial_condition_of_genus_bound
  have hn : 0 < s.σ.eight_times_genus_sub_one := by have := s.σ.eight_le_genus_bound; omega
  have key := fun (f : φ) (η : s.polynomial_family_index_1) =>
    parameter_eq_specialized_coordinate (F := fun o => (V.X o).F) (K := fun o => (V.X o).K) (J := V.J)
      (x := fun o => (V.C o).x_coord (s.standard_chart η)) (y := fun o => (V.C o).affine_y (s.standard_chart η))
      (η := fun o => (V.C o).valuation_comparison_of_linear_forms η) (D := (8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) s.scaled_genus_degree_succ hn
      (s.polynomial_index_degree_pos η) (BranchCoordinateData.polynomial_index_degree_conditions h_mem_1359.branch (sc f) η)
      (fun o => by rw [← BranchCoordinateData.map_linear_forms_comparison]; exact (hb o).coordinate_data_of_field_condition _ η)
      (fun o => by rw [← BranchCoordinateData.map_linear_forms_comparison]; exact (hb o).common_denominator_nonzero _ η)
      (fun o => by rw [← BranchCoordinateData.map_linear_forms_comparison]; exact ((hb o).bounded_residue_coordinates_unique _ η).symm)
      (fun o c => by
        rw [← BranchCoordinateData.map_linear_forms_comparison, (hb o).value_eq_sum_over_extensions]
        exact ((V.C o).transformed_coordinate_estimate (fun i => (V.bounded i).mem o) η c).smul _)
  choose tb denominator_mul_height_le_prod using key
  refine ⟨⟨sc, tb⟩, rfl, fun o c f η _ => ?_, fun o f η => ⟨fun c => ?_, fun γ => ?_⟩⟩
  · change ((tb f η).map_abelian_variety_points (V.value_1 o)).MonicRelationCertificate
      ((b.map_abelian_variety_points (V.value_1 o)).valuation_comparison_of_linear_forms (fun i => V.value_1 o (sc f i)) η) _ _
    rw [BranchCoordinateData.map_linear_forms_comparison]
    exact (denominator_mul_height_le_prod f η o).1
  · change ((tb f η).map_abelian_variety_points (V.value_1 o)).χ c = _
    rw [(denominator_mul_height_le_prod f η o).2.1 c, ← BranchCoordinateData.map_linear_forms_comparison, (hb o).value_eq_sum_over_extensions]
  · change ((tb f η).map_abelian_variety_points (V.value_1 o)).τ γ = _
    rw [(denominator_mul_height_le_prod f η o).2.2 γ, ← BranchCoordinateData.map_linear_forms_comparison]
    simp only [(hb o).value_eq_sum_over_extensions]

variable {F K κ : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ} {t : AdjoinedPolynomialFamily κ N F}
  {η : Frame F K} {u : κ → K}

theorem AdjoinedPolynomialFamily.ExponentialIntegrabilityBounds.finite_place_le_one_of_mem (h : t.ExponentialIntegrabilityBounds η u) {l : HeightOneSpectrum (𝓞 F)}
    (hu : ∀ c, u c ∈ η.finite_place_subring l) : ∀ z ∈ t.exists_sum_mul_of_mem_gen, FinitePlace.mk l z ≤ 1 := by
  rintro z (hz | hz)
  · obtain ⟨c, weighted_polynomial_degree, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    exact (finite_place_le_one_iff_1 l _).2 (Frame.integral_coeff_adjoin_relation (hu c) weighted_polynomial_degree.2 weighted_polynomial_degree.1)
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    exact (finite_place_le_one_iff_1 l _).2
      (Frame.integral_polynomial_of_mem_finite_place (prod_mem fun c _ => pow_mem (hu c) _) i)

theorem AdjoinedPolynomialFamily.ExponentialIntegrabilityBounds.valued_linear_size_family_bound (h : t.ExponentialIntegrabilityBounds η u) {v : InfinitePlace F} {B D n : ℕ}
    (hD : ∀ c, η.local_value_condition D (u c)) (hn : η.residue_degree_eq_finrank_of_surjective ≤ n) (hB : n * D ≤ B) (hB' : Fintype.card κ * N * D ≤ B) {M : ℝ}
    (hM : 1 ≤ M) (hu : ∀ c, η.valued_linear_size v B (u c) ≤ M) :
    ∀ z ∈ t.exists_sum_mul_of_mem_gen, v z ≤ degree_constant_1 B * 2 ^ n * M ^ (n + Fintype.card κ * N) := by
  have hC : (0 : ℝ) ≤ degree_constant_1 B := zero_le_one.trans (one_le_degree_constant B)
  rintro z (hz | hz)
  · obtain ⟨c, weighted_polynomial_degree, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    refine ((hD c).valued_linear_size_power_bound ((Nat.mul_le_mul_right D hn).trans hB) weighted_polynomial_degree.1 weighted_polynomial_degree.2).trans ?_
    have h1 : max 1 (η.valued_linear_size v B (u c)) ≤ M := max_le hM (hu c)
    have h2 : max 1 (η.valued_linear_size v B (u c)) ^ η.residue_degree_eq_finrank_of_surjective ≤ M ^ (n + Fintype.card κ * N) :=
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 _).trans (pow_le_pow_right₀ hM (by omega))
    have h3 : (2 : ℝ) ^ η.residue_degree_eq_finrank_of_surjective ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    gcongr
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    have hsum : ∑ c, (γ c : ℕ) ≤ Fintype.card κ * N := by
      calc ∑ c, (γ c : ℕ) ≤ ∑ _c : κ, N := Finset.sum_le_sum fun c _ => (γ c).isLt.le
        _ = Fintype.card κ * N := by simp
    have hb : η.local_value_condition B (∏ c, u c ^ (γ c : ℕ)) :=
      (Frame.local_value_prod_pow hD _).mono ((Nat.mul_le_mul_right D hsum).trans hB')
    have hs : η.valued_linear_size v B (∏ c, u c ^ (γ c : ℕ)) ≤ M ^ (n + Fintype.card κ * N) := by
      refine (Frame.valued_linear_size_prod_le _ _).trans ?_
      simp only [Frame.valued_linear_size_pow]
      calc ∏ c, η.valued_linear_size v B (u c) ^ (γ c : ℕ) ≤ ∏ c, M ^ (γ c : ℕ) := by
            gcongr
            all_goals first | exact hu _ | exact Frame.valued_linear_size_nonneg (η := η) (v := v) (B := B) _ |
              exact fun c _ => pow_nonneg (Frame.valued_linear_size_nonneg (η := η) (v := v) (B := B) _) _
        _ = M ^ (∑ c, (γ c : ℕ)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ (n + Fintype.card κ * N) := pow_le_pow_right₀ hM (by omega)
    have exists_weighted_homogeneous_monic_relation : (η.residue_degree_eq_finrank_of_surjective : ℝ) ≤ 2 ^ n := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
    refine (hb.valued_linear_size_bound_1 i).trans ?_
    gcongr
    exact Frame.valued_linear_size_nonneg _

end w_arith.scalar_extension_condition_1
