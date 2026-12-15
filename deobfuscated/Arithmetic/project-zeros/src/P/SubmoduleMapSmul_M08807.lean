module
public import P.PolynomialTransformDegreeBound_M51897
public import P.CoeffSumMonomials_M49518
public import P.LogQuadraticBound_M64423
public import P.EvalMemComplexityFiltration_M64247
public import P.PolynomialExpressionBoundMapOfMonomial_M22454

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.weighted_atlas_transform.PolynomialMatrixAction Ari_102.weighted_atlas_transform.MatrixPolynomials

section Helpers

variable {K : Type} [Field K]

theorem swapped_pair_proportional {x y : K} (h : (x, y) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ((y, x) : K × K) = c • field_range_le_of_ratios_generate (tangent_minor_cross_identity x y) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => h (by simp [hy])
    refine ⟨y, hy, ?_⟩
    simp [tangent_minor_cross_identity, field_range_le_of_ratios_generate]
  · refine ⟨x, hx, ?_⟩
    simp only [tangent_minor_cross_identity, hx, ite_false, field_range_le_of_ratios_generate, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hx]

theorem projective_evaluation_row_apply {ι : Type} [Fintype ι] (f : ι → K[X]) {e : ℕ} (hf : ∀ j, (f j).natDegree < e)
    (s : OnePoint K) (j : ι) :
    (binary_monomial_row (field_range_le_of_ratios_generate s) e * exists_independent_test_columns f e) () j = s.elim ((f j).coeff (e - 1)) fun a => (f j).eval a := by
  simp only [Matrix.mul_apply, binary_monomial_row, exists_independent_test_columns]
  induction s using OnePoint.rec with
  | infty =>
    simp only [field_range_le_of_ratios_generate, OnePoint.elim_infty, one_pow, one_mul]
    have he : 0 < e := (Nat.zero_le _).trans_lt (hf j)
    rw [Finset.sum_eq_single (⟨e - 1, by omega⟩ : Fin e)]
    · simp
    · intro i _ hi
      have h0 : e - 1 - (i : ℕ) ≠ 0 := by
        intro h0
        apply hi
        ext
        simp only
        omega
      simp [zero_pow h0]
    · simp
  | coe a =>
    simp only [field_range_le_of_ratios_generate, OnePoint.elim_some, one_pow, mul_one]
    rw [eval_eq_sum_range' (hf j), ← Fin.sum_univ_eq_sum_range (fun i => (f j).coeff i * a ^ i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem submodule_map_smul {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] {c : K} (hc : c ≠ 0)
    (t : Matrix κ ι K) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  have key : ∀ (d : K) (t' : Matrix κ ι K), A.map (d • t') ≤ A.map t' := by
    intro d t'
    rw [int_102.Sub.le_iff_pointwise]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
    refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨d • x, A.1.smul_mem d hx, ?_⟩
    rw [matrix_action_smul, map_smul]
  refine le_antisymm (key c t) ?_
  calc A.map t = A.map (c⁻¹ • c • t) := by rw [inv_smul_smul₀ hc]
    _ ≤ A.map (c • t) := key _ _

theorem comap_bot_of_injective_mul_vec {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {T : Matrix κ ι K} (hT : ∀ c, Matrix.mulVec T c = 0 → c = 0) : int_102.Sub.exi_108 T (⊥ : M.Sub κ) = ⊥ := by
  have exists_det_difference_representation : LinearMap.ker (Matrix.toLin' T) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => hT c (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' T) exists_det_difference_representation
  have hL : LinearMap.toMatrix' g * T = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
  apply int_102.Sub.ext
  intro x
  simp only [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot]
  constructor
  · intro hx
    have h := congrArg (arithmeticAction_1 M.W (LinearMap.toMatrix' g)) hx
    rwa [← matrix_mul_action_eq_comp_apply, hL, one_matrix_action, map_zero] at h
  · rintro rfl
    exact map_zero _

end Helpers

section Subst

variable {K : Type} [Field K] {F G : K[X]}

theorem nat_degree_partial_eval_le_total_degree (n i : ℕ) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ i * polynomial_pair_index F G + (n - 1 - i) * polynomial_pair_index F G :=
  natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le _ (le_max_right _ _))
    (natDegree_pow_le_of_le _ (le_max_left _ _)))

theorem nat_degree_pow_mul_pow_le {n i : ℕ} (hi : i < n) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ polynomial_pair_index F G * (n - 1) := by
  refine (nat_degree_partial_eval_le_total_degree n i).trans (le_of_eq ?_)
  rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem eval_pair_ne_zero_of_coprime (hFG : IsCoprime F G) (a : K) : (F.eval a, G.eval a) ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := hFG
  intro h
  have h1 : F.eval a = 0 := congrArg Prod.fst h
  have h2 : G.eval a = 0 := congrArg Prod.snd h
  have := congrArg (eval a) hpq
  simp [eval_add, eval_mul, h1, h2] at this

theorem top_coeff_pair_ne_zero (hδ : 1 ≤ polynomial_pair_index F G) : (F.coeff (polynomial_pair_index F G), G.coeff (polynomial_pair_index F G)) ≠ 0 := by
  intro h
  have h1 : F.coeff (polynomial_pair_index F G) = 0 := congrArg Prod.fst h
  have h2 : G.coeff (polynomial_pair_index F G) = 0 := congrArg Prod.snd h
  rcases le_total G.natDegree F.natDegree with hle | hle
  · have hd : polynomial_pair_index F G = F.natDegree := max_eq_left hle
    have hF : F ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h1
    exact leadingCoeff_ne_zero.2 hF h1
  · have hd : polynomial_pair_index F G = G.natDegree := max_eq_right hle
    have hG : G ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h2
    exact leadingCoeff_ne_zero.2 hG h2

theorem exists_nonvanishing_projective_evaluation (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (s : OnePoint K) {n e : ℕ} {u : K[X]}
    (hu : u.natDegree + (polynomial_pair_index F G * (n - 1) + 1) ≤ e) :
    ∃ c : K, (s.elim (u.coeff (e - (polynomial_pair_index F G * (n - 1) + 1))) (fun a => u.eval a) ≠ 0 → c ≠ 0) ∧
      binary_monomial_row (field_range_le_of_ratios_generate s) e * rectangular_polynomial_matrix u (polynomial_pair_index F G * (n - 1) + 1) e * polynomial_pair_matrix_1 F G (polynomial_pair_index F G) n =
        c • binary_monomial_row (field_range_le_of_ratios_generate (rational_map_apply F G s)) n := by
  have hS : polynomial_pair_matrix_1 F G (polynomial_pair_index F G) n =
      exists_independent_test_columns (fun i : Fin n => G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) (polynomial_pair_index F G * (n - 1) + 1) := rfl
  rw [Matrix.mul_assoc, hS, matrix_mul_test_columns u (fun i => Nat.lt_succ_of_le (nat_degree_pow_mul_pow_le i.2)) e]
  have exists_weighted_homogeneous_monic_relation : ∀ i : Fin n, (u * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))).natDegree < e := fun i =>
    natDegree_mul_le.trans_lt (by have := nat_degree_pow_mul_pow_le (F := F) (G := G) i.2; omega)
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨w, hw, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := swapped_pair_proportional (top_coeff_pair_ne_zero hδ)
    refine ⟨u.coeff (e - (polynomial_pair_index F G * (n - 1) + 1)) * w ^ (n - 1),
      fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : rational_map_apply F G OnePoint.infty = tangent_minor_cross_identity (F.coeff (polynomial_pair_index F G)) (G.coeff (polynomial_pair_index F G)) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have height_bihomogeneous_le := congrArg (fun p => binary_monomial_row p n () i) exists_ad_nilpotent_eigenvector_of_row_pairings
    simp only [binary_monomial_row_smul, Matrix.smul_apply, smul_eq_mul] at height_bihomogeneous_le
    rw [projective_evaluation_row_apply _ exists_weighted_homogeneous_monic_relation, OnePoint.elim_infty, Matrix.smul_apply, smul_eq_mul]
    have hi : (i : ℕ) < n := i.2
    have hsum : (i : ℕ) * polynomial_pair_index F G + (n - 1 - i) * polynomial_pair_index F G = polynomial_pair_index F G * (n - 1) := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]
    have he1 : e - 1 = (e - (polynomial_pair_index F G * (n - 1) + 1)) + ((i : ℕ) * polynomial_pair_index F G + (n - 1 - i) * polynomial_pair_index F G) := by
      rw [hsum]
      omega
    have h_loc_19712 : G.natDegree ≤ polynomial_pair_index F G := le_max_right _ _
    have h_diff_80 : F.natDegree ≤ polynomial_pair_index F G := le_max_left _ _
    rw [he1, coeff_mul_add_eq_of_natDegree_le (by omega) (nat_degree_partial_eval_le_total_degree n i),
      coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ h_loc_19712) (natDegree_pow_le_of_le _ h_diff_80),
      coeff_pow_of_natDegree_le h_loc_19712, coeff_pow_of_natDegree_le h_diff_80]
    have h_ne_171 : G.coeff (polynomial_pair_index F G) ^ (i : ℕ) * F.coeff (polynomial_pair_index F G) ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * binary_monomial_row (field_range_le_of_ratios_generate (tangent_minor_cross_identity (F.coeff (polynomial_pair_index F G)) (G.coeff (polynomial_pair_index F G)))) n () i := height_bihomogeneous_le
    rw [h_ne_171]
    ring
  | coe a =>
    obtain ⟨w, hw, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := swapped_pair_proportional (eval_pair_ne_zero_of_coprime hFG a)
    refine ⟨u.eval a * w ^ (n - 1), fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : rational_map_apply F G (a : OnePoint K) = tangent_minor_cross_identity (F.eval a) (G.eval a) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have height_bihomogeneous_le := congrArg (fun p => binary_monomial_row p n () i) exists_ad_nilpotent_eigenvector_of_row_pairings
    simp only [binary_monomial_row_smul, Matrix.smul_apply, smul_eq_mul] at height_bihomogeneous_le
    rw [projective_evaluation_row_apply _ exists_weighted_homogeneous_monic_relation, OnePoint.elim_some, Matrix.smul_apply, smul_eq_mul]
    have h_ne_171 : G.eval a ^ (i : ℕ) * F.eval a ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * binary_monomial_row (field_range_le_of_ratios_generate (tangent_minor_cross_identity (F.eval a) (G.eval a))) n () i := height_bihomogeneous_le
    rw [eval_mul, eval_mul, eval_pow, eval_pow, h_ne_171]
    ring

end Subst

section Family

variable {K : Type} [Field K] {M : Fin_101.{0} K} {F G : K[X]}

theorem map_monomial_le_rational_fiber (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (𝔟 : SaturatedSiegelFamilyData M) (s : OnePoint K)
    (e : ℕ) : (transform_siegel_family_1 F G (polynomial_pair_index F G) 𝔟.b e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e) ≤ 𝔟.exi_113 (field_range_le_of_ratios_generate (rational_map_apply F G s)) := by
  unfold transform_siegel_family_1
  rw [Fin_101.map_isup]
  refine iSup_le fun n => ?_
  rw [Fin_101.map_isup]
  refine iSup_le fun u => ?_
  rw [Fin_101.map_isup]
  refine iSup_le fun hu => ?_
  obtain ⟨c, -, hc⟩ := exists_nonvanishing_projective_evaluation hFG hδ s hu
  rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, hc]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, int_102.Sub.map_zero_matrix]
    exact bot_le
  · rw [submodule_map_smul hc0]
    exact le_iSup (fun m => (𝔟.b m).map (binary_monomial_row (field_range_le_of_ratios_generate (rational_map_apply F G s)) m)) n

theorem rational_image_le_transformed_image (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (𝔟 : SaturatedSiegelFamilyData M) (s : OnePoint K)
    (n : ℕ) : (𝔟.b n).map (binary_monomial_row (field_range_le_of_ratios_generate (rational_map_apply F G s)) n) ≤
      (transform_siegel_family_1 F G (polynomial_pair_index F G) 𝔟.b (polynomial_pair_index F G * (n - 1) + 1)).map
        (binary_monomial_row (field_range_le_of_ratios_generate s) (polynomial_pair_index F G * (n - 1) + 1)) := by
  have hu : (1 : K[X]).natDegree + (polynomial_pair_index F G * (n - 1) + 1) ≤ polynomial_pair_index F G * (n - 1) + 1 := by simp
  obtain ⟨c, hc0, hc⟩ := exists_nonvanishing_projective_evaluation hFG hδ s hu
  have h_le_6229 : c ≠ 0 := hc0 (by induction s using OnePoint.rec <;> simp)
  have hmem : ((𝔟.b n).map (polynomial_pair_matrix_1 F G (polynomial_pair_index F G) n)).map (rectangular_polynomial_matrix 1 (polynomial_pair_index F G * (n - 1) + 1)
      (polynomial_pair_index F G * (n - 1) + 1)) ≤ transform_siegel_family_1 F G (polynomial_pair_index F G) 𝔟.b (polynomial_pair_index F G * (n - 1) + 1) :=
    le_iSup_of_le n (le_iSup_of_le (1 : K[X]) (le_iSup_of_le hu le_rfl))
  refine le_trans ?_ (int_102.Sub.map_monomial_1 _ hmem)
  rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, hc, submodule_map_smul h_le_6229]

theorem coprime_power_matrix_injective (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) {n e : ℕ} (he : polynomial_pair_index F G * n ≤ e)
    (c : Fin n × Fin (polynomial_pair_index F G) → K)
    (hc : Matrix.mulVec (exists_independent_test_columns (fun p : Fin n × Fin (polynomial_pair_index F G) =>
      X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e) c = 0) : c = 0 := by
  have exists_weighted_homogeneous_monic_relation : ∀ p : Fin n × Fin (polynomial_pair_index F G),
      (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).natDegree < e := by
    intro p
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have h1 := nat_degree_pow_mul_pow_le (F := F) (G := G) p.1.2
    have h2 : polynomial_pair_index F G * (n - 1) + polynomial_pair_index F G = polynomial_pair_index F G * n := by
      rw [← Nat.mul_succ]
      congr 1
      have := p.1.2
      omega
    have := p.2.2
    omega
  have exists_mvpolynomial_of_bivariate : ∑ r : Fin (polynomial_pair_index F G), X ^ (r : ℕ) *
      ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0 := by
    ext k
    rw [coeff_zero]
    have hcoeff : (∑ r : Fin (polynomial_pair_index F G), X ^ (r : ℕ) *
        ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k =
        ∑ p : Fin n × Fin (polynomial_pair_index F G),
          (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).coeff k * c p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show X ^ (r : ℕ) * (C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) =
        C (c (i, r)) * (X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) by ring, coeff_C_mul, mul_comm]
    rw [hcoeff]
    by_cases hk : k < e
    · have := congrFun hc ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, exists_independent_test_columns] using this
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by have := exists_weighted_homogeneous_monic_relation p; omega), zero_mul]
  have h := coeff_eq_zero_of_coprime_power_sum hFG hδ (fun r i => c (i, r)) exists_mvpolynomial_of_bivariate
  funext p
  exact congrFun (congrFun h p.2) p.1

theorem polynomial_transform_ratio_multiplier (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (b : Inv_100 M) {n e : ℕ}
    (he : polynomial_pair_index F G * n ≤ e) : (polynomial_pair_index F G : ℝ) * Fin_101.eta_100 (b n) ≤ Fin_101.eta_100 (transform_siegel_family_1 F G (polynomial_pair_index F G) b e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [subspace_weight_empty_eq_zero, mul_zero]
    exact ENNReal.toReal_nonneg
  set T := exists_independent_test_columns (fun p : Fin n × Fin (polynomial_pair_index F G) =>
    X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e with hT
  have hcol : ∀ r : Fin (polynomial_pair_index F G), rectangular_polynomial_matrix (X ^ (r : ℕ)) (polynomial_pair_index F G * (n - 1) + 1) e * polynomial_pair_matrix_1 F G (polynomial_pair_index F G) n =
      exists_independent_test_columns (fun i : Fin n => X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) e := fun r =>
    matrix_mul_test_columns _ (fun i => Nat.lt_succ_of_le (nat_degree_pow_mul_pow_le i.2)) e
  have hle : (int_102.Sub.wei_100 fun _ : Fin (polynomial_pair_index F G) => b n).map T ≤ transform_siegel_family_1 F G (polynomial_pair_index F G) b e := by
    rw [int_102.Sub.le_iff_pointwise]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
    have hx' := int_102.Sub.mem_weighted_product_iff.1 hx
    have hsplit : arithmeticAction_1 M.W T x = ∑ r : Fin (polynomial_pair_index F G),
        arithmeticAction_1 M.W (rectangular_polynomial_matrix (X ^ (r : ℕ)) (polynomial_pair_index F G * (n - 1) + 1) e * polynomial_pair_matrix_1 F G (polynomial_pair_index F G) n)
          (fun i => x (i, r)) := by
      simp_rw [hcol]
      funext k
      simp only [hT, binary_map_apply_eq_sum, Finset.sum_apply, exists_independent_test_columns, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsplit]
    refine Submodule.sum_mem _ fun r _ => ?_
    have exists_weighted_homogeneous_monic_relation : (X ^ (r : ℕ) : K[X]).natDegree + (polynomial_pair_index F G * (n - 1) + 1) ≤ e := by
      rw [natDegree_X_pow]
      have h2 : polynomial_pair_index F G * (n - 1) + polynomial_pair_index F G = polynomial_pair_index F G * n := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have := r.2
      omega
    have hsub : ((b n).map (polynomial_pair_matrix_1 F G (polynomial_pair_index F G) n)).map (rectangular_polynomial_matrix (X ^ (r : ℕ)) (polynomial_pair_index F G * (n - 1) + 1) e) ≤
        transform_siegel_family_1 F G (polynomial_pair_index F G) b e :=
      le_iSup_of_le n (le_iSup_of_le (X ^ (r : ℕ)) (le_iSup_of_le exists_weighted_homogeneous_monic_relation le_rfl))
    refine int_102.Sub.le_iff_pointwise.1 hsub ?_
    rw [int_102.Sub.ring_map_comp_compatible]
    exact int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, hx' r, rfl⟩
  have exists_det_difference_representation : int_102.Sub.exi_108 T (⊥ : M.Sub (Fin e)) = ⊥ :=
    comap_bot_of_injective_mul_vec fun c hc => coprime_power_matrix_injective hFG hδ he c hc
  have hlg := Fin_101.weight_eq_map_add_inf_ker T (int_102.Sub.wei_100 fun _ : Fin (polynomial_pair_index F G) => b n)
  rw [exists_det_difference_representation, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero, Fin_101.product_dimension_eq_sum] at hlg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlg
  rw [hlg]
  exact Fin_101.subspace_measure_strict_mono.monotone hle

end Family

section Main

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {F G : K[X]} {𝔟 : SaturatedSiegelFamilyData M}

theorem coprime_matrix_model_bound (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle) :
    (transform_model_data F G (polynomial_pair_index F G) 𝔟).polynomial_measure_principle ∧ (transform_model_data F G (polynomial_pair_index F G) 𝔟).exi_111 = 𝔟.exi_111 ∧
      ∀ e, transform_siegel_family_1 F G (polynomial_pair_index F G) 𝔟.b e ≤ (transform_model_data F G (polynomial_pair_index F G) 𝔟).b e := by
  have h_le_3796 : 0 ≤ 𝔟.exi_111 := by
    rw [← 𝔟.fiber_rank_eq (one_point_factor_ne_zero (OnePoint.infty : OnePoint K))]
    exact ENNReal.toReal_nonneg
  have con_105 : ∀ n : ℕ, (n : ℝ) * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b n) ≤ 𝔟.coefficient_bound_of_algebraic_independence := fun n => le_ciSup h_loc_701 n
  have prime_bound_le : (0 : ℝ) ≤ polynomial_pair_index F G := Nat.cast_nonneg _
  obtain ⟨h1, h2, -, h4, -⟩ := SaturatedSiegelFamilyData.gen_mem_filtration (polynomial_transform_degree_bound F G (polynomial_pair_index F G) 𝔟.b) 𝔟.exi_111
    (polynomial_pair_index F G * (𝔟.coefficient_bound_of_algebraic_independence + 𝔟.exi_111))
    (fun s e => (Fin_101.subspace_measure_strict_mono.monotone (map_monomial_le_rational_fiber hFG hδ 𝔟 s e)).trans
      (𝔟.fiber_rank_eq (one_point_factor_ne_zero _)).le)
    (fun e => by
      have hq := polynomial_transform_ratio_multiplier hFG hδ 𝔟.b (Nat.mul_div_le e (polynomial_pair_index F G))
      have hd := con_105 (e / polynomial_pair_index F G)
      have hlt : (e : ℝ) < polynomial_pair_index F G * ((e / polynomial_pair_index F G : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ e (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hd prime_bound_le, mul_le_mul_of_nonneg_right hlt.le h_le_3796])
  exact ⟨h1, h2, h4⟩

theorem transform_model_measure_principle (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle) :
    (transform_model_data F G (polynomial_pair_index F G) 𝔟).polynomial_measure_principle :=
  (coprime_matrix_model_bound hFG hδ h_loc_701).1

theorem transform_model_rank (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle) :
    (transform_model_data F G (polynomial_pair_index F G) 𝔟).exi_111 = 𝔟.exi_111 :=
  (coprime_matrix_model_bound hFG hδ h_loc_701).2.1

theorem transform_model_fiber (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle) (s : OnePoint K) :
    (transform_model_data F G (polynomial_pair_index F G) 𝔟).exi_113 (field_range_le_of_ratios_generate s) = 𝔟.exi_113 (field_range_le_of_ratios_generate (rational_map_apply F G s)) := by
  obtain ⟨-, hrk, hle⟩ := coprime_matrix_model_bound hFG hδ h_loc_701
  have has_independent_restrictions : 𝔟.exi_113 (field_range_le_of_ratios_generate (rational_map_apply F G s)) ≤ (transform_model_data F G (polynomial_pair_index F G) 𝔟).exi_113 (field_range_le_of_ratios_generate s) := by
    refine iSup_le fun n => (rational_image_le_transformed_image hFG hδ 𝔟 s n).trans
      ((int_102.Sub.map_monomial_1 _ (hle _)).trans ?_)
    exact le_iSup (fun e => ((transform_model_data F G (polynomial_pair_index F G) 𝔟).b e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) _
  have heq : Fin_101.eta_100 ((transform_model_data F G (polynomial_pair_index F G) 𝔟).exi_113 (field_range_le_of_ratios_generate s)) = Fin_101.eta_100 (𝔟.exi_113 (field_range_le_of_ratios_generate (rational_map_apply F G s))) := by
    rw [SaturatedSiegelFamilyData.fiber_rank_eq _ (one_point_factor_ne_zero _), SaturatedSiegelFamilyData.fiber_rank_eq _ (one_point_factor_ne_zero _), hrk]
  by_contra eva_108
  exact (Fin_101.subspace_measure_strict_mono (lt_of_le_of_ne has_independent_restrictions (Ne.symm eva_108))).ne heq.symm

theorem transform_model_coefficient_bound (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle) :
    (transform_model_data F G (polynomial_pair_index F G) 𝔟).coefficient_bound_of_algebraic_independence ≤ polynomial_pair_index F G * 𝔟.coefficient_bound_of_algebraic_independence := by
  obtain ⟨-, hrk, hle⟩ := coprime_matrix_model_bound hFG hδ h_loc_701
  have prime_bound_le : (0 : ℝ) ≤ polynomial_pair_index F G := Nat.cast_nonneg _
  refine ciSup_le fun e => ?_
  refine ((transform_model_data F G (polynomial_pair_index F G) 𝔟).rank_difference_bound (Nat.le_mul_of_pos_left e hδ)).trans ?_
  have h1 : Fin_101.eta_100 (transform_siegel_family_1 F G (polynomial_pair_index F G) 𝔟.b (polynomial_pair_index F G * e)) ≤
      Fin_101.eta_100 ((transform_model_data F G (polynomial_pair_index F G) 𝔟).b (polynomial_pair_index F G * e)) := Fin_101.subspace_measure_strict_mono.monotone (hle _)
  have h2 := polynomial_transform_ratio_multiplier hFG hδ 𝔟.b (le_refl (polynomial_pair_index F G * e))
  have h3 : (e : ℝ) * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e) ≤ 𝔟.coefficient_bound_of_algebraic_independence := le_ciSup h_loc_701 e
  have h4 := mul_le_mul_of_nonneg_left h3 prime_bound_le
  simp only [hrk, Nat.cast_mul]
  nlinarith

end Main

end ExtendedRiemannHypothesis_1.ring_lift_compatible
