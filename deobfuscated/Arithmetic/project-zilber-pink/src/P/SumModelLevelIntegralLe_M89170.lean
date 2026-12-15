module
public import P.WeightedIncidenceOperator_M91876
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M48227
public import P.ModelLevelIntegralConstTop_M92907
public import P.ModelFiberLeRestrictedSpace_M87424
public import P.ValuationExponentNonneg_M07124
public import P.ExistsMatrixFactorization_M30862
public import P.ResidueCongrMul_M65960
public import P.OpLeftInverse_M44294
public import P.FrobeniusDescentEqMap_M02088
public import P.MatrixAtInfty_M49035
public import P.MapAddLeSup_M69789

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem trunc_unipotent_congruence {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* prime_field_alg_closure P} (u : O) {q e : ℕ} {real_polynomial_pair_set_condition : Matrix (Fin q) (Fin e) O}
    (h_loc_22050 : ∀ i j, ((P : ℕ) : O) ∣ real_polynomial_pair_set_condition i j -
      (toPol_101 (trunc ℤ q e) * symmetric_power_matrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    real_polynomial_pair_set_condition.map ι = induced_rectangular_matrix (projective_point_matrix ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) q e := by
  have dif_105 : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).det = 1 := by
    simp [Matrix.det_fin_two]
  rw [← projective_point_matrix_map ι u, map_symmetric_power_adjugate ι dif_105 q e]
  have hadj : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have trace_bound_of_entry_bounds : (toPol_101 (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext i j; simp [trunc]
  rw [hadj, ← trace_bound_of_entry_bounds]
  have hP : ι ((P : ℕ) : O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero (prime_field_alg_closure P) (P : ℕ)
  ext i j
  simp only [Matrix.map_apply]
  obtain ⟨c, hc⟩ := h_loc_22050 i j
  have := congrArg ι hc
  rw [map_sub, map_mul, hP, zero_mul] at this
  exact sub_eq_zero.1 this

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

theorem coordinate_matrix_map (T : Closed_1) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (IntegralMatrixHypotheses : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).exi_108 IntegralMatrixHypotheses) ≤
      ∑ i : Fin q, T.rel S (U.exi_108 (complexity_select_option ℤ (fun _ : Unit => i) * IntegralMatrixHypotheses)) := by
  classical
  rw [int_102.Sub.weighted_pow_eq_aeval]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i => U.exi_108 (complexity_select_option ℤ fun _ : Unit => i)).exi_108 IntegralMatrixHypotheses) ≤
      ∑ i ∈ s, T.rel S (U.exi_108 (complexity_select_option ℤ (fun _ : Unit => i) * IntegralMatrixHypotheses)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.inf_empty, int_102.Sub.matrix_comap_top, Finset.sum_empty]
      exact le_of_eq (T.ree_100 le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, int_102.Sub.comap_inf_1, Finset.sum_insert ha, int_102.Sub.matrix_pullback_comp]
      set MatrixModules := U.exi_108 (complexity_select_option ℤ (fun _ : Unit => a) * IntegralMatrixHypotheses) with h_loc_2332
      set rank_bound := (s.inf fun i => U.exi_108 (complexity_select_option ℤ fun _ : Unit => i)).exi_108 IntegralMatrixHypotheses with h_le_854
      refine (RelativeSubmoduleMeasure.rel_triangle_1 T.toRelativeSubmoduleMeasure S (S ⊓ MatrixModules) (MatrixModules ⊓ rank_bound)).trans ?_
      rw [T.rel_inf_right]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm MatrixModules rank_bound]
      exact RelativeSubmoduleMeasure.rel_inf_le_2 T.toRelativeSubmoduleMeasure S rank_bound MatrixModules
  exact key Finset.univ

theorem map_le_pow_of_integral (T : Closed_1) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
    (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ := by
  refine (int_102.Sub.map_monomial_1 g ho).trans ?_
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  rw [int_102.Sub.variable_pow_eq_sum_iff_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [int_102.Sub.aeval_mem_submodule_pow] at hx ⊢
  intro k
  have hsum : (∑ i, fun _ : Unit => g k i • x i) ∈ T.o.1 :=
    Submodule.sum_mem _ fun i _ => by
      have h1 := Submodule.smul_mem _ (g k i) (hx i)
      convert h1 using 1
      all_goals (try (funext u; exact (int_smul_eq_zsmul T.mod _ _).symm))
  convert hsum using 1
  funext u
  simp only [Finset.sum_apply, binary_map_apply_eq_sum]
  exact Finset.sum_congr rfl fun c _ => by
    exact int_smul_eq_zsmul T.mod _ _

theorem prime_digit_weight_bound {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)} (Z : GradedCoefficientSystem B ι R) (𝔟 : SaturatedSiegelFamilyData M)
    (u : O) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (h_loc_23993 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.model_level_integral 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.exi_111 - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        Fin_101.eta_100 (M := R) ((Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) q e)) := by
  classical
  obtain ⟨real_polynomial_pair_set_condition, V, L, h_loc_24243, h_loc_21044, h_loc_22050, -⟩ := exists_matrix_factorization_1 (P : ℕ) P.2 u hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := B.disjoint_average_norm_dist_bounds (𝔟.b e) with h_loc_17124
  have hSP : B.T.PrincipalPartBasis S := (B.prime_congruence_1 (𝔟.b e)).1
  set X := B.frobenius_descent_of_stable real_polynomial_pair_set_condition S with h_loc_21112
  have h_loc_4813 : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun κ _ => B.T.matrix_card_le κ (B.T.mem_valuation_subring_of_is_integral_2 κ)
  set U : B.T.Sub Unit := B.T.exists_uniform_valuation_bound_of_is_algebraic (E : ℝ) (B.T.o.pow Unit) with hU
  have h_loc_2679 : ∀ i : Fin q, B.frobenius_descent_of_stable (binary_monomial_row (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S =
      X.map (complexity_select_option ℤ (fun _ : Unit => i) * V) := by
    intro i
    rw [← B.frobenius_descent_eq_map, B.op_left_inverse]
    congr 1
    ext k j
    have hij := congrFun (congrFun h_loc_24243 i) j
    simp only [progression_eval_matrix] at hij
    simp only [binary_monomial_row, one_pow, mul_one]
    rw [hij]
    simp [Matrix.mul_apply, complexity_select_option]
    rfl
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i : Fin q, B.model_level_integral 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      (B.T.rel (B.frobenius_descent_of_stable (binary_monomial_row (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤ E * 𝔟.exi_111 ∧
      B.T.rel (B.frobenius_descent_of_stable (binary_monomial_row (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ := by
    intro i
    set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
    set I := B.disjoint_average_norm_dist_bounds (𝔟.exi_113 (algebraMap O 𝔽 s, 1)) with h_arg_6165
    have hIP : B.T.PrincipalPartBasis I := (B.prime_congruence_1 _).1
    have h_loc_25047 : B.T.exi_111 I = 𝔟.exi_111 := by
      rw [h_arg_6165, (B.prime_congruence_1 _).2, 𝔟.fiber_rank_eq (p := (algebraMap O 𝔽 s, 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.exi_111 := h_loc_25047 ▸ ENNReal.toReal_nonneg
    have hY : B.frobenius_descent_of_stable (binary_monomial_row (s, 1) e) S ≤ I := by
      refine (B.local_subspace_map (binary_monomial_row (s, 1) e) (𝔟.b e)).trans (B.disjoint_average_norm_dist_bounds.monotone ?_)
      have height_bihomogeneous_le : (toF (𝔽 := 𝔽) (binary_monomial_row (s, 1) e) : Matrix Unit (Fin e) 𝔽) = binary_monomial_row (algebraMap O 𝔽 s, 1) e := by
        rw [toF, map_binary_monomial_row, map_one]
      rw [height_bihomogeneous_le]
      exact le_iSup (fun e => (𝔟.b e).map (binary_monomial_row (algebraMap O 𝔽 s, 1) e)) e
    have hsum := Ari_102.PolynomialMatrixMethods.principal_basis_power_measure (T := B.T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [h_loc_25047] at hsum
    have eva_108 : B.T.rel I (B.frobenius_descent_of_stable (binary_monomial_row (s, 1) e) S ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (E : ℝ) I) +
        B.T.rel (B.frobenius_descent_of_stable (binary_monomial_row (s, 1) e) S) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 eva_108
    refine ⟨?_, h2⟩
    have h_loc_5811 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at h_loc_5811
    have hle : B.model_level_integral 𝔟 s E ≤ (B.T.rel I (B.frobenius_descent_of_stable (binary_monomial_row (s, 1) e) S ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (E : ℝ) I)).toReal := by
      unfold model_level_integral
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have height_bihomogeneous_le : ∀ i : Fin q, B.T.rel (B.frobenius_descent_of_stable (binary_monomial_row (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U =
      B.T.rel X (U.exi_108 (complexity_select_option ℤ (fun _ : Unit => i) * V)) := by
    intro i
    rw [h_loc_2679 i, RelativeSubmoduleMeasure.rel_map_eq_rel_preimage B.T.toRelativeSubmoduleMeasure]
  set matrix_radius_condition := B.T.exists_uniform_valuation_bound_of_is_algebraic (E : ℝ) (B.T.o.pow (Fin q)) with h_arg_4920
  set C' := B.T.exists_uniform_valuation_bound_of_is_algebraic ((E : ℝ) - w) (B.T.o.pow (Fin q)) with h_loc_13171
  have h_loc_2730 : U.pow (Fin q) = matrix_radius_condition := by
    rw [hU, h_arg_4920, Closed_1.pow_unit_1, Closed_1.transform_pow (T := B.T) _ (by simpa [Closed_1.pow_unit_1] using h_loc_4813 Unit)]
  have hBC : matrix_radius_condition ∈ B.T.C (Fin q) := B.T.iterate_mem_ratio_closure _ _ (h_loc_4813 _)
  have hXC : X ∈ B.T.C (Fin q) := B.matrix_class_compat real_polynomial_pair_set_condition S hSP.1
  have int_109 : X ⊓ matrix_radius_condition.exi_108 V ≤ C' := by
    set integral_matrix_candidates := X ⊓ matrix_radius_condition.exi_108 V with h_arg_7554
    have hZC : integral_matrix_candidates ∈ B.T.C (Fin q) := B.T.subspace_correspondence_inf_matrix V X hXC matrix_radius_condition hBC
    have h_loc_6571 : integral_matrix_candidates.map V ≤ matrix_radius_condition := int_102.Sub.map_le_iff_le_comap_2.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have h_loc_8932 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have log_height_nat_cast_le_finrank_mul : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [log_height_nat_cast_le_finrank_mul, padicValInt.of_nat]
    have hell : int_102.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        integral_matrix_candidates = B.T.exists_uniform_valuation_bound_of_is_algebraic (w : ℝ) integral_matrix_candidates := by
      rw [B.prime_condition_of_integral_family integral_matrix_candidates hZC _ hc0, h_loc_8932]
    have hlo_148 : B.T.exists_uniform_valuation_bound_of_is_algebraic (w : ℝ) integral_matrix_candidates ≤ matrix_radius_condition := by
      rw [← hell, ← h_loc_21044, ← int_102.Sub.ring_map_comp_compatible L V integral_matrix_candidates]
      refine (int_102.Sub.map_monomial_1 L h_loc_6571).trans ?_
      rw [h_arg_4920, ← Closed_1.map_end_pow_apply (T := B.T) _ L (h_loc_4813 _)]
      exact (Closed_1.transform_le_transform_iff (T := B.T) _ (B.T.matrix_mem_1 L _ (h_loc_4813 _)) (h_loc_4813 _)).2
        (map_le_pow_of_integral B.T L le_rfl)
    have h2 : B.T.exists_uniform_valuation_bound_of_is_algebraic (w : ℝ) C' = matrix_radius_condition := by
      rw [h_loc_13171, h_arg_4920, ← Closed_1.matrix_pow_prod_add_single (T := B.T) _ _ (h_loc_4813 _)]; congr 1; ring
    refine (Closed_1.transform_le_transform_iff (T := B.T) (w : ℝ) hZC (B.T.iterate_mem_ratio_closure _ _ (h_loc_4813 _))).1 ?_
    rw [h2]; exact hlo_148
  have hrel : B.T.rel X C' ≤ B.T.rel X (matrix_radius_condition.exi_108 V) := by
    rw [← B.T.rel_inf_right X (matrix_radius_condition.exi_108 V)]
    exact RelativeSubmoduleMeasure.rel_antitone_right_1 B.T.toRelativeSubmoduleMeasure X int_109
  have ten_101 : B.T.rel X (matrix_radius_condition.exi_108 V) ≤
      ∑ i : Fin q, B.T.rel (B.frobenius_descent_of_stable (binary_monomial_row (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U := by
    rw [← h_loc_2730]
    refine (coordinate_matrix_map B.T X U V).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (height_bihomogeneous_le i).symm
  have hfin : ∑ i : Fin q, B.T.rel (B.frobenius_descent_of_stable (binary_monomial_row (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (exists_ad_nilpotent_eigenvector_of_row_pairings i).2
  have h_loc_23015 : X ≤ B.T.o.pow (Fin q) :=
    ((B.iso (Fin q)).monotone (int_102.Sub.map_monomial_1 real_polynomial_pair_set_condition ((B.iso (Fin e)).symm.monotone hSP.2.1))).trans (B.matrix_action_1 real_polynomial_pair_set_condition)
  have hconv := Closed_1.convex_on_rank_profile (T := B.T) hXC h_loc_23015
  set t : ℝ := (E : ℝ) - w with h_arg_10601
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by rw [h_arg_10601]; linarith
  have h_loc_22954 : B.T.exists_monic_annihilator_of_commute X 0 = 0 := by
    unfold Closed_1.exists_monic_annihilator_of_commute
    rw [Closed_1.zero_stage_eq_self (T := B.T) (h_loc_4813 _), B.T.ree_100 h_loc_23015]; rfl
  have h_le_8491 : t * B.T.exists_monic_annihilator_of_commute X 1 ≤ B.T.exists_monic_annihilator_of_commute X t := by
    have exc_101 : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one exc_101]; exact mem_base_of_mem_dvr_localizations
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 exc_101.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, h_loc_22954] at this
    rw [one_div_mul_cancel exc_101.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this exc_101.le
    rw [← mul_assoc, mul_one_div_cancel exc_101.ne', one_mul] at h3
    exact h3
  have blo_104 : Fin_101.eta_100 (M := R) ((Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) q e)) =
      B.T.exists_monic_annihilator_of_commute X 1 := by
    rw [← trunc_unipotent_congruence u h_loc_22050]
    exact Z.matrix_submodule_compatibility_3 real_polynomial_pair_set_condition (𝔟.b e)
  have h_loc_24232 : t * B.T.exists_monic_annihilator_of_commute X 1 ≤
      ∑ i : Fin q, (B.T.rel (B.frobenius_descent_of_stable (binary_monomial_row (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal := by
    refine h_le_8491.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (exists_ad_nilpotent_eigenvector_of_row_pairings i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans ten_101)
  have h_loc_15213 : ∑ i : Fin q, B.model_level_integral 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      ∑ i : Fin q, (B.T.rel (B.frobenius_descent_of_stable (binary_monomial_row (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤
        q * E * 𝔟.exi_111 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (exists_ad_nilpotent_eigenvector_of_row_pairings i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [blo_104]
  linarith

theorem sum_model_level_integral_le {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)} (Z : GradedCoefficientSystem B ι R) {𝔟 : SaturatedSiegelFamilyData M}
    (h : 𝔟.polynomial_measure_principle) (u : O) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.model_level_integral 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.exi_111 + E * Z.valuation_pow_degree_le_of_total_degree_le 𝔟 ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := exists_matrix_factorization_1 (P : ℕ) P.2 u hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with h_arg_5646
  set x : OnePoint (prime_field_alg_closure P) := ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) with hx
  have hρ : 0 ≤ 𝔟.exi_111 := by
    rw [← 𝔟.fiber_rank_eq (p := ((0 : 𝔽), (1 : 𝔽))) (by simp), ← (B.prime_congruence_1 _).2]
    exact ENNReal.toReal_nonneg
  have h_loc_11950 : 0 ≤ Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := Z.valuation_exponent_nonneg h x q
  have blo_104 : Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q) ≤ q * 𝔟.exi_111 := by
    have := h_loc_11950; unfold GradedCoefficientSystem.valuation_pow_degree_le_of_total_degree_le at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with h_loc_23993 | h_loc_23993
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast h_loc_23993.trans hw
    have h2 : 0 ≤ (E : ℝ) * Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := mul_nonneg (Nat.cast_nonneg E) h_loc_11950
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg tan_101 hρ)
    calc ∑ i : Fin q, B.model_level_integral 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.exi_111 :=
          Finset.sum_le_sum fun i _ => B.model_level_integral_le 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.exi_111 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.exi_111 + E * Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := by nlinarith
  · have h_loc_8290 : (w : ℝ) + 1 ≤ E := by exact_mod_cast h_loc_23993
    have key := fun e => B.prime_digit_weight_bound        Z 𝔟 u hq E e h_loc_8290
    have hlim := Z.tendsto_finite_rank_measure_2 𝔟              x q
    have hle : ∑ i : Fin q, B.model_level_integral 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
        q * E * 𝔟.exi_111 - ((E : ℝ) - w) * Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.exi_111)) key
    have h_le_8654 : (w : ℝ) * Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q) ≤ 2 * q ^ 2 * 𝔟.exi_111 := by
      rcases le_or_gt 0 (Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q)) with h_loc_16021 | h_loc_16021
      · calc (w : ℝ) * Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q) ≤ (2 * q) * (q * 𝔟.exi_111) :=
              mul_le_mul hw' blo_104 h_loc_16021 (by positivity)
          _ = 2 * q ^ 2 * 𝔟.exi_111 := by ring
      · have : (w : ℝ) * Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) h_loc_16021.le
        nlinarith [mul_nonneg (mul_nonneg tan_101 tan_101) hρ]
    unfold GradedCoefficientSystem.valuation_pow_degree_le_of_total_degree_le
    nlinarith

end PrimeIdealModel
end com_125.Field
