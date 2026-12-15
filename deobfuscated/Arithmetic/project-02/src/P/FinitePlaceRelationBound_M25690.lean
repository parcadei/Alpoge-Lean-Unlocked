module
public import P.ExistsLtwoCoordinate_M27442

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type} {V : LocalHeightFamily hT s d Ω} {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (MarkedLineFamily s)}

private theorem infinite_place_inv_nat_le_one {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {q : ℕ}
    (hq : 0 < q) : v ((q : F)⁻¹) ≤ 1 := by
  have wed_100 : v (q : F) = q := by
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [map_inv₀, wed_100]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)

theorem LocalMarkedLineData.Isw_100.finite_place_relation_bound {o : Ω} {h : LocalMarkedLineData V pivot A c δ o} {D : WeightedThetaTable s Λ (V.X o).F}
    (hD : h.Isw_100 D) {l : HeightOneSpectrum (𝓞 (V.X o).F)} (hl : h.number_field_extension_identity l ∈ Λ) :
    (∀ z ∈ D.relation_generator_set (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) ⟨_, hl⟩, FinitePlace.mk l z ≤ 1) ∧
      D.encard_ge_of_short_vector (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) ⟨_, hl⟩ = (h.U : (V.X o).F)⁻¹ := by
  have hfin := h.ideal_data_eq l
  have he : (h.number_field_extension_identity l).place_degree_bound = 0 := by simp [MarkedLineFamily.place_degree_bound, hfin.finite]
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show FinitePlace.mk l (D.base.computable_inv ^ (h.number_field_extension_identity l).place_degree_bound) ≤ 1
        rw [he, pow_zero, map_one]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        exact (hD.table _ η).finite_place_le_one_of_mem (fun c => hfin.mem η hη c) z hz
    · rw [hD.θ]
      show FinitePlace.mk l (if (h.number_field_extension_identity l).infinite then _ else 1) ≤ 1
      rw [hfin.finite]
      exact (map_one _).le
    · obtain ⟨N, hN, h_loc_8813⟩ := hfin.inverse
      rw [hD.M ⟨_, hl⟩ N hN j, finite_place_le_one_iff_1]
      show l.valuation _ (h.U * (h.q : (V.X o).F) ^ (8 * (h.number_field_extension_identity l).place_degree_bound) * _ * N pivot j) ≤ 1
      rw [he, mul_zero, pow_zero, mul_one]
      exact h_loc_8813 j
  · show D.base.size_le_2 * D.base.computable_inv ^ (h.number_field_extension_identity l).place_degree_bound = _
    rw [he, pow_zero, mul_one, hD.size_le_2]

theorem LocalMarkedLineData.exists_uniform_marked_line_bound (s : WeightedBasisData) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ {hT : FramePoleHypotheses} {d : ℕ} {Ω : Type} {V : LocalHeightFamily hT s d Ω} {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ}
      {δ : ℝ} {Λ : Set (MarkedLineFamily s)} {o : Ω} {h : LocalMarkedLineData V pivot A c δ o} {D : WeightedThetaTable s Λ (V.X o).F},
      h.Isw_100 D → ∀ {v : InfinitePlace (V.X o).F} (wed_100 : h.dedekind_extension_identity v ∈ Λ),
        (∀ z ∈ D.relation_generator_set (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) ⟨_, wed_100⟩, v z ≤ Real.exp (c' * (V.X o).size)) ∧
          D.encard_ge_of_short_vector (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) ⟨_, wed_100⟩ = ((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : (V.X o).F) := by
  obtain ⟨K, hK, h_loc_10451⟩ : ∃ K : ℝ, 2 ≤ K ∧ degree_constant_1 s.unimodular_tuple_pair_height_weight * 2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.eight_times_genus_sub_one * s.β.d + Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  refine ⟨max c 0 + K + 2, by linarith [le_max_right c 0], ?_⟩
  intro hT d Ω V pivot A δ Λ o h D hD v wed_100
  have hinf := h.inherited_eq v
  have he : (h.dedekind_extension_identity v).place_degree_bound = 1 := by simp [MarkedLineFamily.place_degree_bound, hinf.infinite]
  have log_height_le_of_size_bound := (V.X o).one_le_prod_max_abs_1
  have h_le_6030 : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) log_height_le_of_size_bound
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have h_le_8082 : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).exists_etale_factorization_1 i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.computable_inv ^ (h.dedekind_extension_identity v).place_degree_bound) ≤ _
        rw [he, pow_one, hD.computable_inv]
        linarith [infinite_place_inv_nat_le_one v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, wed_100⟩ η).valued_linear_size_family_bound (B := s.unimodular_tuple_pair_height_weight)
          (D := (8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound)
          (fun c => ((V.C o).transformed_coordinate_estimate hf η c).smul _) ((V.C o).linear_forms_degree_le η)
          s.pair_weight_lower_bound.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.dedekind_extension_identity v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.power_bound_of_exponent_cases v a]
    · obtain ⟨N, hN, h_loc_8813⟩ := hinf.inverse
      rw [hD.M ⟨_, wed_100⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.dedekind_extension_identity v).place_degree_bound) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (h_loc_8813 j).trans h_le_8082
  · show D.base.size_le_2 * D.base.computable_inv ^ (h.dedekind_extension_identity v).place_degree_bound = _
    rw [he, pow_one, hD.size_le_2, hD.computable_inv]
    push_cast
    rw [mul_inv]

end w_arith.scalar_extension_condition_1
