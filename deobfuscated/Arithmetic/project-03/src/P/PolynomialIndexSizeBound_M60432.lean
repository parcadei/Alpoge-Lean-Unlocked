module
public import P.ExistsBoundedPowerExpansion_M31982
public import P.WeightedSizeLe_M80595
public import P.EvalWeightedHomogeneousScale_M39248

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type} {V : LocalHeightFamily hT s d Ω}
  {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (MarkedLineFamily s)} {o : Ω}
  {h : LocalMarkedLineData V pivot A c δ o} {D : WeightedThetaTable s Λ (V.X o).F}

private theorem eq_inv_det_smul_adjugate_of_mul_eq_one {α K : Type*} [Fintype α] [DecidableEq α] [Field K] {N B : Matrix α α K}
    (hN : N * B = 1) : N = B.det⁻¹ • B.adjugate := by
  rw [← Matrix.inv_eq_left_inv hN, Matrix.inv_def, Ring.inverse_eq_inv']

private theorem MarkedLineFamily.polynomial_index_size_bound {R : Type} [CommRing R] (ν : WeightedRingFiltration R) (hG : Num_100 G) (t : MarkedLineFamily s)
    {tendsto_inv_one : chart_finite_index s.σ.g → R} {computable_inv : R} (ht : ∀ i, ν.size (tendsto_inv_one i) ≤ b) (hq : ν.size computable_inv ≤ b) (hA : A ≤ b)
    (c : dimension_indexed_polynomial_indices s.σ.g) : ν.size (t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv c) ≤ G^[1] b := by
  rcases c with i | _ | _
  · exact ν.size_ite_le hG (ν.size_ite_le hG (hG.up (i := 0) (ht i) (Nat.zero_le 1)) (ν.pow_le_span_bounded_monomials hG (i := 0) hq hA)) (ν.one_le_log_norm_discr_sum hG)
  · exact ν.size_ite_le hG (ν.one_le_log_norm_discr_sum hG) (ν.nonneg_of_filtration_level hG)
  · exact ν.one_le_log_norm_discr_sum hG

theorem LocalMarkedLineData.Isw_100.auxiliary_index_card_le (hG : Num_100 G) (hs : s.UniformBasisBound b) (hd : d ≤ b) (hV : V.UniformBasisBound b) (hA : A ≤ b)
    (hc : c ≤ b) (hD : h.Isw_100 D) (hΛ : h.filtration_pair_component = Λ) :
    D.classes.UniformBasisBound (weighted_degree_filtration_3 _) (jump_1^[7] G b) ∧
      (∀ f, ∀ z ∈ D.relation_generator_set (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) f,
        (field_weight_filtration (V.X o).F (V.J o)).size z ≤ jump_1^[7] G b) ∧
      ∀ f, (field_weight_filtration (V.X o).F (V.J o)).size (D.encard_ge_of_short_vector (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) f) ≤ jump_1^[7] G b := by
  classical
  set ν := field_weight_filtration (V.X o).F (V.J o)
  have hinv : ∀ x : (V.X o).F, ν.size x⁻¹ = ν.size x := fun x => filtration_size_inv x
  have h_loc_7048 : c * V.J o ≤ b * max 1 (V.J o) := by
    have blo_104 : 1 ≤ V.J o := (V.X o).one_le_prod_max_abs_1.trans (V.size_le o)
    rw [max_eq_right blo_104]
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  have hq : ν.size (h.q : (V.X o).F) ≤ b := size_nat_cast_le_of_log_le (h.log_modulus_le.trans h_loc_7048)
  have hU : ν.size (h.U : (V.X o).F) ≤ b := size_nat_cast_le_of_log_le (h.log_height_parameter_bound.trans h_loc_7048)
  have h_loc_19775 : ν.size (h.q : (V.X o).F)⁻¹ ≤ b := (hinv _).trans_le hq
  have aev_102 : ∀ l c, ν.size (h.eval_weighted_homogeneous_scale l c) ≤ G^[1] b := fun l =>
    l.polynomial_index_size_bound ν hG (fun i => (hinv _).trans_le (field_size_le_iff.mpr ((h.field_data_eq i).trans h_loc_7048))) h_loc_19775 hA
  have hε : ∀ f, (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot).ε f ≤ G^[1] b := fun f =>
    ((MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot).epsilon_le_one_div_hundred f).trans hG.one_le_log_norm_discr_sum
  have hH : Num_100 (jump_1^[6] G) := hG.prime_power_window_iterate_jump_1 6
  have up : ∀ {x n l : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → 1 ≤ l → x ≤ jump_1^[l] G b := fun hn hx hl =>
    hG.le_jump_iterate_of_le (k := 1) (by rw [Function.iterate_one]; exact hG.le_jump_of_le_iterate hn hx) hl
  have continuous_matrix_eq : G^[1] b ≤ (jump_1^[6] G)^[1] b := by
    rw [Function.iterate_one (f := jump_1^[6] G)]
    exact up (n := 1) (by norm_num) le_rfl (by norm_num)
  have low : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ jump_1^[7] G b := fun hn hx => up hn hx (by norm_num)
  have top : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ (jump_1^[6] G)^[n] b → x ≤ jump_1^[7] G b := fun hn hx =>
    hG.le_jump_succ_of_le_iterate hn hx
  have h_loc_11017 : ∀ f η, (D.classes.table f η).UniformBasisBound ν ((jump_1^[6] G)^[2] b) := fun f η => by
    have hb : b ≤ (jump_1^[6] G)^[1] b := hH.le_iterate_of_growth 1 b
    have := LocalHeightFamily.UniformBasisBound.exists_bounded_power_expansion hG (hs.mono hb) (hd.trans hb) (hV.mono hb) o η
      (fun c => (aev_102 f.1 c).trans continuous_matrix_eq) (hD.table f η)
    exact ⟨fun c => hG.le_iterate_jump_succ le_rfl (this.eqn c), fun γ => hG.le_iterate_jump_succ le_rfl (this.trace γ)⟩
  refine ⟨⟨fun _ _ => weighted_size_le _, fun f η => (h_loc_11017 f η).residue_degree_eq_finrank_of_surjective.mono (top (n := 2) (by norm_num) le_rfl)⟩,
    fun f z hz => ?_, fun f => ?_⟩
  · simp only [WeightedThetaTable.relation_generator_set, WeightedCoefficientTable.relation_generator_set, AdjoinedPolynomialFamily.exists_sum_mul_of_mem_gen, specialization_set, complex_coeff_set, Set.mem_union,
      Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hz
    rcases hz with ((rfl | ⟨η, -, (⟨c', weighted_polynomial_degree, rfl⟩ | ⟨γ, k, rfl⟩)⟩) | ⟨a, rfl⟩) | ⟨j, rfl⟩
    · rw [hD.computable_inv]
      exact low (n := 2) (by norm_num) (ν.pow_le_span_bounded_monomials hG (hG.up (i := 0) h_loc_19775 (Nat.zero_le 1)) (hε f))
    · exact top (n := 4) (by norm_num) (ν.exp_bound_of_scale_separation hH (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hH ((h_loc_11017 f η).eqn c') _) _)
    · exact top (n := 3) (by norm_num) (ν.exp_bound_of_scale_separation hH ((h_loc_11017 f η).trace γ) _)
    · rw [hD.θ]
      have ht : ν.size (h.t ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) ≤ b :=
        field_size_le_iff.mpr ((h.field_data_eq _).trans h_loc_7048)
      exact low (n := 4) (by norm_num) (ν.size_ite_le hG (ν.mat_101 hG (hG.up (i := 0) ht (by norm_num))
        (ν.pow_le_span_bounded_monomials hG (hG.up (i := 0) h_loc_19775 (by norm_num)) (hG.exists_uniform_auxiliary_threshold (i := 0) (by norm_num)))) (ν.one_le_log_norm_discr_sum hG))
    · obtain ⟨N, hN⟩ : ∃ N, N * (V.C o).period_matrix (V.f o) f.1 (h.eval_weighted_homogeneous_scale f.1) = 1 := by
        rcases (hΛ.symm ▸ f.2 : f.1 ∈ h.filtration_pair_component) with ⟨l, hl⟩ | ⟨v, wed_100⟩
        · obtain ⟨N, hN, -⟩ := (h.ideal_data_eq l).inverse
          exact ⟨N, by rw [← hl]; exact hN⟩
        · obtain ⟨N, hN, -⟩ := (h.inherited_eq v).inverse
          exact ⟨N, by rw [← wed_100]; exact hN⟩
      rw [hD.M f N hN j, eq_inv_det_smul_adjugate_of_mul_eq_one hN, Matrix.smul_apply, smul_eq_mul]
      have hB : ∀ l a, ν.size ((V.C o).period_matrix (V.f o) f.1 (h.eval_weighted_homogeneous_scale f.1) l a) ≤ (jump_1^[6] G)^[7] b := by
        intro l a
        rw [LocalPolynomialData.period_matrix, Matrix.of_apply, ← (hD.table f (f.1.line l)).trace]
        exact hH.up (ν.exp_bound_of_scale_separation hH ((h_loc_11017 f _).trace _) _) (by norm_num)
      have hcard : Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) ≤ (jump_1^[6] G)^[7] b :=
        hH.card_fin_le_iterate (polynomial_index_le_iterate hH (hH.hei_100 3 hs.model.prime_matrix_condition_of_siegel_geometry) (hH.exists_uniform_auxiliary_threshold (i := 1) (by norm_num)))
      have h_loc_8813 := ν.mat_101 hH (by rw [hinv]; exact ν.valuation_det_le_mul_prod hH hcard hB) (ν.adjugate_entry_bound hH hcard hB pivot j)
      have he : f.1.place_degree_bound ≤ 1 := (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot).epsilon_le_one_div_hundred f
      have h_loc_1570 := ν.mat_101 hH (hH.hei_100 12 hU)
        (ν.pow_le_span_bounded_monomials hH (hH.hei_100 11 hq) (hH.exists_uniform_auxiliary_threshold (x := 8 * f.1.place_degree_bound) (i := 9) (by omega)))
      exact top (n := 15) (by norm_num) (ν.mat_101 hH (ν.mat_101 hH h_loc_1570 (hH.up ((aev_102 _ _).trans continuous_matrix_eq) (by norm_num)))
        (hH.up h_loc_8813 (by norm_num)))
  · rw [WeightedThetaTable.encard_ge_of_short_vector, hD.size_le_2, hD.computable_inv]
    exact low (n := 3) (by norm_num) (ν.mat_101 hG (hG.up (i := 0) ((hinv _).trans_le hU) (by norm_num))
      (ν.pow_le_span_bounded_monomials hG (hG.up (i := 0) h_loc_19775 (Nat.zero_le 1)) (hε f)))

end w_arith.scalar_extension_condition_1
