module
public import P.UniformBasisBound_M24525
public import P.LeJumpOfLeIterate_M54223
public import P.FinitePlaceRelationBound_M25690
public import P.EvalWeightedHomogeneousScale_M70646
public import P.FamilySizeLeIterate_M46406
import all P.FinitePlaceRelationBound_M25690

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type} {V : LocalHeightFamily hT s d Ω}
  {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (MarkedLineFamily s)} {o : Ω}
  {h : LocalMarkedLineData V pivot A c δ o} {D : WeightedThetaTable s Λ (V.X o).F}

theorem LocalMarkedLineData.Isw_100.pivot_chart_exponential_bound (hG : Num_100 G) (hs : s.UniformBasisBound b) (hc : c ≤ b) (hD : h.Isw_100 D)
    {v : InfinitePlace (V.X o).F} (wed_100 : h.dedekind_extension_identity v ∈ Λ) :
    ∀ z ∈ D.relation_generator_set (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) ⟨_, wed_100⟩, v z ≤ Real.exp ((jump_1^[5] G b : ℕ) * (V.X o).size) := by
  set K := max s.weighted_basis_size_1 2
  have hK : 2 ≤ K := le_max_right _ _
  have h_loc_10451 : degree_constant_1 s.unimodular_tuple_pair_height_weight * 2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.eight_times_genus_sub_one * s.β.d + Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ) ≤ K :=
    (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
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
  have key : ∀ z ∈ D.relation_generator_set (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) ⟨_, wed_100⟩, v z ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    intro z hz
    rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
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
  have hb : (max c 0 + K + 2 : ℝ) ≤ (G^[42] b : ℕ) := by
    have h0 : max c 0 ≤ (G^[40] b : ℕ) := hG.real_comp_embedding (i := 0) (max_le hc (Nat.cast_nonneg _)) (by omega)
    have h1 : K ≤ (G^[40] b : ℕ) := max_le (hs.family_size_le_iterate (i := 0) hG) (hG.succ_le_pow_of_two_le (hG.exists_uniform_auxiliary_threshold (i := 38) (by norm_num)))
    have h2 : (2 : ℝ) ≤ (G^[41] b : ℕ) := hG.succ_le_pow_of_two_le (hG.exists_uniform_auxiliary_threshold (i := 39) (by norm_num))
    exact hG.add_le_iterate_succ_of_le_of_le (hG.add_le_iterate_succ_of_le_of_le h0 h1) h2
  have hj : (G^[42] b : ℝ) ≤ (jump_1^[5] G b : ℕ) :=
    Nat.cast_le.2 (hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate (n := 42) (by norm_num) le_rfl) (by norm_num))
  exact fun z hz => (key z hz).trans (Real.exp_le_exp.2 (by nlinarith))

end w_arith.scalar_extension_condition_1
