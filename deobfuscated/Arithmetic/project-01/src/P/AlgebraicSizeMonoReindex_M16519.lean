module
public import P.AlgebraicIndependentOfFrameNeZero_M01726
public import P.MatrixCoordinateHomRankData_M49039
public import P.MapAevalInt_M03213
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}
private theorem algebraic_size_mono_reindex {τ τ' K : Type} [CommRing K] {e : τ' → τ} (he : Function.Injective e) {y : τ → K}
    {x : K} {a b : ℕ} (hab : a ≤ b) (h : Alg_102 a (fun i => y (e i)) x) : Alg_102 b y x := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_22190⟩ := h
  have hinj : Function.Injective (Option.map e) := Option.map_injective he
  refine ⟨rename (Option.map e) H, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun h0 => h_ne_zero_173 (rename_injective _ hinj (h0.trans (map_zero _).symm))
  · exact (totalDegree_rename_le _ H).trans (h_loc_24104.1.trans hab)
  · rw [support_rename_of_injective hinj,
      Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hinj h]
    simp only [coeff_rename_mapDomain _ hinj]
    exact h_loc_24104.2.trans (Nat.pow_le_pow_right two_pos hab)
  · rw [aeval_rename]
    have hy : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x fun i => y (e i) := by
      funext o
      cases o <;> rfl
    rw [hy]
    exact h_loc_22190

private theorem alg_of_size_period_generator {τ : Type} (y : τ → period_scalar_algebra g) (hM : 0 < M) {b : ℕ} (hb : 8 * M ^ 2 ≤ b) :
    Alg_102 b y (period_generator_1 g M (.inl none)) := by
  classical
  set k := 8 * M ^ 2 with hk
  have matrix_comparison_of_local_data : k ≠ 0 := by positivity
  have scaled_root_bound : residue_character_component M ^ k = 1 := by
    have h := (Complex.isPrimitiveRoot_exp k matrix_comparison_of_local_data).pow_eq_one
    rw [residue_character_component]
    push_cast [hk] at h ⊢
    exact h
  have eva_108 : (Finsupp.single (none : Option τ) k) ≠ 0 := Finsupp.single_ne_zero.2 matrix_comparison_of_local_data
  have hsupp : (X none ^ k - 1 : MvPolynomial (Option τ) ℤ).support = {Finsupp.single none k, 0} := by
    ext m
    simp only [mem_support_iff, coeff_sub, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : Finsupp.single none k = m
    · subst h1
      simp [eva_108, eva_108.symm]
    · by_cases h2 : (0 : Option τ →₀ ℕ) = m
      · subst h2
        simp [h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨X none ^ k - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.support) h0
    simp only [hsupp, support_zero] at this
    exact Finset.insert_ne_empty _ _ this
  · refine (totalDegree_sub _ _).trans ?_
    simp only [totalDegree_X_pow, totalDegree_one]
    omega
  · rw [hsupp, Finset.sum_pair eva_108]
    calc _ = 2 := by simp [coeff_X_pow, coeff_one, eva_108, eva_108.symm]
      _ ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
  · simp only [map_sub, map_pow, aeval_X, map_one, Option.elim, period_generator_1, Sum.elim_inl]
    rw [AlgHom.commutes, ← map_pow, scaled_root_bound, map_one, sub_self]

theorem eventually_exists_frame_nonzero_index (h : rank_parameter_condition g M) :
    (∃ f : Frame g M, frame_index M f ≠ 0) ∧ ∃ E : Fin g → Der_100 g M, rank_index_polynomial M E ≠ 0 := by
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  obtain ⟨x₀, h_arg_10531, h_arg_9899⟩ := exists_siegel_lift_with_value (g := g) ht 1
  obtain ⟨σ, hσ, hστ⟩ := h.2 _ ht
  let ev : rational_polynomial_subalgebra g M →+* ℂ :=
    (w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀).toRingHom.comp (rational_polynomial_subalgebra g M).val.toRingHom
  have h_loc_11326 : ev (rank_reindex_matrix M σ) ≠ 0 := by
    change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_reindex_matrix M σ).1 ≠ 0
    rw [rank_reindex_matrix, SubmonoidClass.coe_finsetProd, map_prod]
    rw [theta_level_value] at hστ
    convert hστ using 1
    refine Finset.prod_congr rfl fun s _ => ?_
    change (theta_constant M (σ s)).1 x₀ = _
    rw [theta_coordinate_apply, h_arg_9899, h_arg_10531, one_mul]
  have key : ∀ {ι : Type} (v : ι → rational_polynomial_subalgebra g M),
      rank_reindex_matrix M σ ∈ (Ideal.span (Set.range v)).radical → ∃ i, (v i : polynomial_index_space_1 g) ≠ 0 := by
    intro ι v hx
    by_contra wed_100
    push Not at wed_100
    have hle : Ideal.span (Set.range v) ≤ RingHom.ker ev :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [ev, wed_100 i])
    exact h_loc_11326 ((RingHom.ker_isPrime ev).radical_le_iff.2 hle hx)
  exact ⟨key _ (h.1 σ hσ).1, key _ (h.1 σ hσ).2⟩

theorem polynomial_family_condition_holds : jacobian_polynomial_family_condition := by
  intro G G' hL g M s hlo_168 hs hR
  obtain ⟨hg2, hM, -, -, -, -, -, hTR, -⟩ := hlo_168
  have hG : Num_100 G := hL.1
  obtain ⟨⟨f, hf⟩, ⟨E, hE⟩⟩ := eventually_exists_frame_nonzero_index hTR
  obtain ⟨c, hy⟩ := exists_algebraically_independent_periods hM hf hE
  have hMs : M ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have hgs : g ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h2s : 2 ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] s := hG.up (i := 0) (by simp only [Function.iterate_zero, id]; omega) (by norm_num)
  have hMg : M ^ g ≤ G^[1] s := hG.pow_le_span_bounded_monomials hMs hgs
  have hgg : g * g ≤ G^[1] s := hG.mat_101 hgs hgs
  have h_le_3895 : Fintype.card (Der_100 g M) ≤ G^[2] s := by
    have : Fintype.card (Der_100 g M) = M ^ g * M ^ g := by simp [Der_100]
    rw [this]
    exact hG.mat_101 hMg hMg
  have h_le_6181 : Fintype.card (upper_triangular_indices g) ≤ g * g :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hBI : Fintype.card (polynomial_grid g) ≤ G^[2] s := by
    rw [Fintype.card_option]
    exact hG.lev_100 (h_le_6181.trans hgg) h1
  have h_le_5518 : Fintype.card (Frame g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.pow_le_span_bounded_monomials h_le_3895 hBI
  have h_mem_2016 : Fintype.card (Fin g → Der_100 g M) ≤ G^[3] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.pow_le_span_bounded_monomials h_le_3895 (hG.up hgs (by norm_num))
  have h_le_2402 : Fintype.card (Der_100 g M) ≤ G^[3] s := hG.up h_le_3895 (by norm_num)
  have hτ : Fintype.card (polynomial_grid g ⊕ Fin (g + 1)) ≤ G^[3] s := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hG.lev_100 hBI (hG.lev_100 (hG.up hgs (by norm_num)) (hG.up h1 (by norm_num)))
  have hι : Fintype.card (Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M)) ⊕
      Der_100 g M) ≤ G^[7] s := by
    simp only [Fintype.card_sum, Fintype.card_option]
    have h4 := hG.lev_100 h_le_5518 h_mem_2016
    have h5 := hG.lev_100 (hG.up h_le_2402 (by norm_num)) h4
    have abv_100 := hG.lev_100 h5 (hG.up h1 (by norm_num))
    exact hG.lev_100 abv_100 (hG.up h_le_2402 (by norm_num))
  have scaled_root_bound : 8 * M ^ 2 ≤ G^[3] s :=
    hG.mat_101 ((by norm_num : 8 ≤ 1000).trans (hG.thousand_le_majorant s)) (hG.up (hG.pow_le_span_bounded_monomials hMs h2s) (by norm_num))
  have hsG : s ≤ G' s := hL.le (i := 0) (by simp) (by norm_num)
  refine ⟨polynomial_grid g ⊕ Fin (g + 1), inferInstance, _, hy, hL.le hτ (by norm_num), hL.le hι (by norm_num), ?_⟩
  rintro ((_ | o) | a)
  · exact alg_of_size_period_generator _ hM (hL.le scaled_root_bound (by norm_num))
  · exact algebraic_size_mono_reindex Sum.inl_injective hsG (period_generator_of_frame hR f o)
  · exact algebraic_size_mono_reindex Function.injective_id hsG (period_scalar_of_frame hR f c a)

end w_arith.AbelianHeights_1.PolynomialRelations_11
