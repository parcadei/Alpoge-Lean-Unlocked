module

public import P.IntegrableModelLevelStep_M08553
public import P.ExistsFactorialMatrixFactorization_M51405
public import P.CastIntMatrixFromCols_M85005

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

private theorem progression_eval_matrix_row (v : ℤ) {q : ℕ} (e : ℕ) (i : Fin q) :
    complexity_select_option ℤ (fun _ : Unit => i) * integer_power_matrix (P : ℕ) v q e = PolynomialMatrixMethods.ev (v + (P : ℕ) * (i : ℕ)) e := by
  ext k j
  simp [Matrix.mul_apply, complexity_select_option, integer_power_matrix, PolynomialMatrixMethods.ev_apply_eq_ev_proj]

private theorem integral_matrix_factorization_1 (T : Closed_1) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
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

private theorem cast_zmod_int_eq (v : ℤ) : kronecker_mul_vec_apply_1 P (v : ZMod P) = (v : prime_field_alg_closure P) := by
  unfold kronecker_mul_vec_apply_1
  rw [ZMod.natCast_val, ZMod.cast_intCast]
  exact dvd_refl _

private theorem trunc_symmetric_power_cast (v : ℤ) (q e : ℕ) :
    induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P (v : ZMod P))) q e =
      cast_int_matrix (prime_field_alg_closure P) (trunc ℤ q e * symmetric_power_matrix !![(1 : ℤ), v; 0, 1] e) := by
  have hg : (projective_point_matrix (exists_complex_point_of_maximal_ideal P (v : ZMod P)) : Matrix (Fin 2) (Fin 2) (prime_field_alg_closure P)) = !![1, -(v : prime_field_alg_closure P); 0, 1] := by
    simp [projective_point_matrix, exists_complex_point_of_maximal_ideal, cast_zmod_int_eq]
  have hinv : (symmetric_power_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P (v : ZMod P))) e)⁻¹ = symmetric_power_matrix !![(1 : prime_field_alg_closure P), (v : prime_field_alg_closure P); 0, 1] e := by
    apply Matrix.inv_eq_left_inv
    rw [← symmetric_power_matrix_mul, hg, Matrix.mul_fin_two, ← symmetric_power_matrix_one (A := prime_field_alg_closure P) e]
    congr 1
    rw [Matrix.one_fin_two]
    simp
  unfold induced_rectangular_matrix
  rw [hinv]
  show _ = (trunc ℤ q e * symmetric_power_matrix !![(1 : ℤ), v; 0, 1] e).map (Int.castRingHom (prime_field_alg_closure P))
  rw [Matrix.map_mul, map_symmetric_power_matrix]
  congr 1
  · ext i j
    simp [trunc]
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem map_le_power_of_le (T : Closed_1) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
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

private theorem cast_polynomial_matrix_eq {q e : ℕ} {real_polynomial_pair_set_condition M : Matrix (Fin q) (Fin e) ℤ} (h : ∀ i j, ((P : ℕ) : ℤ) ∣ real_polynomial_pair_set_condition i j - M i j) :
    cast_int_matrix (prime_field_alg_closure P) real_polynomial_pair_set_condition = cast_int_matrix (prime_field_alg_closure P) M := by
  ext i j
  simp only [cast_int_matrix, Matrix.map_apply]
  have := (CharP.intCast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ) _).2 (h i j)
  push_cast at this
  exact sub_eq_zero.1 this

private theorem prime_digit_weight_bound (𝔟 : SaturatedSiegelFamilyData A.M) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (h_loc_23993 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, model_level_integral P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
      q * E * 𝔟.exi_111 - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        Fin_101.eta_100 (M := (A.res P).M) ((restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P (v : ZMod P))) q e)) := by
  classical
  obtain ⟨real_polynomial_pair_set_condition, V, L, h_loc_24243, h_loc_21044, h_loc_22050, -⟩ := exists_factorial_matrix_factorization (P : ℕ) P.2 v hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := A.disjoint_average_norm_dist_bounds P (𝔟.b e) with h_loc_17124
  set IntegralMatrixHypotheses := integer_power_matrix (P : ℕ) v q e with h_arg_2512
  have hSP : (A.pl P).T.PrincipalPartBasis S := (A.prime_congruence_1 P (𝔟.b e)).1
  have h_loc_4813 : ∀ (ι : Type) [Fintype ι], (A.pl P).T.o.pow ι ∈ (A.pl P).T.C ι := fun ι _ => (A.pl P).T.matrix_card_le ι ((A.pl P).T.mem_valuation_subring_of_is_integral_2 ι)
  set U : (A.pl P).T.Sub Unit := (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (E : ℝ) ((A.pl P).T.o.pow Unit) with hU
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i : Fin q, model_level_integral P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ((A.pl P).T.rel (S.map (PolynomialMatrixMethods.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ E * 𝔟.exi_111 ∧
      (A.pl P).T.rel (S.map (PolynomialMatrixMethods.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ := by
    intro i
    set s : ℤ := v + (P : ℕ) * (i : ℕ) with hs
    set I := A.disjoint_average_norm_dist_bounds P (𝔟.exi_113 ((s : ℚ), 1)) with h_arg_6165
    have hIP : (A.pl P).T.PrincipalPartBasis I := (A.prime_congruence_1 P _).1
    have h_loc_25047 : (A.pl P).T.exi_111 I = 𝔟.exi_111 := by
      rw [h_arg_6165, (A.prime_congruence_1 P _).2, 𝔟.fiber_rank_eq (p := ((s : ℚ), 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.exi_111 := h_loc_25047 ▸ ENNReal.toReal_nonneg
    have hY : S.map (PolynomialMatrixMethods.ev s e) ≤ I := by
      refine (A.local_subspace_map P (PolynomialMatrixMethods.ev s e) (𝔟.b e)).trans ((A.disjoint_average_norm_dist_bounds P).monotone ?_)
      rw [PolynomialMatrixMethods.cast_eval_eq_monomial_row]
      exact le_iSup (fun e => (𝔟.b e).map (binary_monomial_row ((s : ℚ), 1) e)) e
    have hsum := PolynomialMatrixMethods.principal_basis_power_measure (T := (A.pl P).T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [h_loc_25047] at hsum
    have eva_108 : (A.pl P).T.rel I (S.map (PolynomialMatrixMethods.ev s e) ⊔ (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (E : ℝ) I) + (A.pl P).T.rel (S.map (PolynomialMatrixMethods.ev s e)) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 eva_108
    refine ⟨?_, h2⟩
    have h_loc_5811 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at h_loc_5811
    have hle : model_level_integral P 𝔟 s E ≤ ((A.pl P).T.rel I (S.map (PolynomialMatrixMethods.ev s e) ⊔ (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (E : ℝ) I)).toReal := by
      unfold model_level_integral
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have height_bihomogeneous_le : ∀ i : Fin q, (A.pl P).T.rel (S.map (PolynomialMatrixMethods.ev (v + (P : ℕ) * (i : ℕ)) e)) U =
      (A.pl P).T.rel S (U.exi_108 (complexity_select_option ℤ (fun _ : Unit => i) * IntegralMatrixHypotheses)) := by
    intro i
    rw [h_arg_2512, progression_eval_matrix_row, RelativeSubmoduleMeasure.rel_map_eq_rel_preimage (A.pl P).T.toRelativeSubmoduleMeasure]
  set B := (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (E : ℝ) ((A.pl P).T.o.pow (Fin q)) with h_arg_4920
  set C' := (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic ((E : ℝ) - w) ((A.pl P).T.o.pow (Fin q)) with h_loc_13171
  have h_loc_2730 : U.pow (Fin q) = B := by
    rw [hU, h_arg_4920, Closed_1.pow_unit_1, Closed_1.transform_pow (T := (A.pl P).T) _ (by simpa [Closed_1.pow_unit_1] using h_loc_4813 Unit)]
  have hBC : B ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.iterate_mem_ratio_closure _ _ (h_loc_4813 _)
  have int_109 : S ⊓ B.exi_108 IntegralMatrixHypotheses ≤ C'.exi_108 real_polynomial_pair_set_condition := by
    set Z := S ⊓ B.exi_108 IntegralMatrixHypotheses with h_arg_7554
    have hZC : Z ∈ (A.pl P).T.C (Fin e) := (A.pl P).T.subspace_correspondence_inf_matrix IntegralMatrixHypotheses S hSP.1 B hBC
    have hXC : Z.map real_polynomial_pair_set_condition ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.matrix_mem_1 real_polynomial_pair_set_condition Z hZC
    have h_loc_2253 : (Z.map real_polynomial_pair_set_condition).map V ≤ B := by
      rw [int_102.Sub.ring_map_comp_compatible, ← h_loc_24243]; exact int_102.Sub.map_le_iff_le_comap_2.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have h_loc_8932 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have log_height_nat_cast_le_finrank_mul : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [log_height_nat_cast_le_finrank_mul, padicValInt.of_nat]
    have hell : int_102.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        (Z.map real_polynomial_pair_set_condition) = (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (w : ℝ) (Z.map real_polynomial_pair_set_condition) := by
      rw [A.exists_monic_annihilator_of_commute P (Z.map real_polynomial_pair_set_condition) hXC _ hc0, h_loc_8932]
    have hlo_148 : (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (w : ℝ) (Z.map real_polynomial_pair_set_condition) ≤ B := by
      rw [← hell]
      calc int_102.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
            (Z.map real_polynomial_pair_set_condition) = ((Z.map real_polynomial_pair_set_condition).map V).map L := by rw [int_102.Sub.ring_map_comp_compatible L V (Z.map real_polynomial_pair_set_condition), h_loc_21044]
        _ ≤ B.map L := int_102.Sub.map_monomial_1 L h_loc_2253
        _ ≤ B := by
          rw [h_arg_4920, ← Closed_1.map_end_pow_apply (T := (A.pl P).T) _ L (h_loc_4813 _)]
          exact (Closed_1.transform_le_transform_iff (T := (A.pl P).T) _ ((A.pl P).T.matrix_mem_1 L _ (h_loc_4813 _)) (h_loc_4813 _)).2 (map_le_power_of_le (A.pl P).T L le_rfl)
    have hX : Z.map real_polynomial_pair_set_condition ≤ C' := by
      have h2 : (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (w : ℝ) C' = B := by
        rw [h_loc_13171, h_arg_4920, ← Closed_1.matrix_pow_prod_add_single (T := (A.pl P).T) _ _ (h_loc_4813 _)]; congr 1; ring
      refine (Closed_1.transform_le_transform_iff (T := (A.pl P).T) (w : ℝ) hXC ((A.pl P).T.iterate_mem_ratio_closure _ _ (h_loc_4813 _))).1 ?_
      rw [h2]; exact hlo_148
    exact int_102.Sub.map_le_iff_le_comap_2.1 hX
  have hrel : (A.pl P).T.rel (S.map real_polynomial_pair_set_condition) C' ≤ (A.pl P).T.rel S (B.exi_108 IntegralMatrixHypotheses) := by
    rw [RelativeSubmoduleMeasure.rel_map_eq_rel_preimage (A.pl P).T.toRelativeSubmoduleMeasure, ← (A.pl P).T.rel_inf_right S (B.exi_108 IntegralMatrixHypotheses)]
    exact RelativeSubmoduleMeasure.rel_antitone_right_1 (A.pl P).T.toRelativeSubmoduleMeasure S int_109
  have ten_101 : (A.pl P).T.rel S (B.exi_108 IntegralMatrixHypotheses) ≤ ∑ i : Fin q, (A.pl P).T.rel (S.map (PolynomialMatrixMethods.ev (v + (P : ℕ) * (i : ℕ)) e)) U := by
    rw [← h_loc_2730]
    refine (integral_matrix_factorization_1 (A.pl P).T S U IntegralMatrixHypotheses).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (height_bihomogeneous_le i).symm
  have hfin : ∑ i : Fin q, (A.pl P).T.rel (S.map (PolynomialMatrixMethods.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (exists_ad_nilpotent_eigenvector_of_row_pairings i).2
  set X := S.map real_polynomial_pair_set_condition with h_loc_21112
  have h_mem_246 : X ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.matrix_mem_1 real_polynomial_pair_set_condition S hSP.1
  have h_loc_23015 : X ≤ (A.pl P).T.o.pow (Fin q) := map_le_power_of_le (A.pl P).T real_polynomial_pair_set_condition hSP.2.1
  have hconv := Closed_1.convex_on_rank_profile (T := (A.pl P).T) h_mem_246 h_loc_23015
  set t : ℝ := (E : ℝ) - w with h_arg_10601
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by rw [h_arg_10601]; linarith
  have h_loc_22954 : (A.pl P).T.exists_monic_annihilator_of_commute X 0 = 0 := by
    unfold Closed_1.exists_monic_annihilator_of_commute
    rw [Closed_1.zero_stage_eq_self (T := (A.pl P).T) (h_loc_4813 _), (A.pl P).T.ree_100 h_loc_23015]; rfl
  have h_le_8491 : t * (A.pl P).T.exists_monic_annihilator_of_commute X 1 ≤ (A.pl P).T.exists_monic_annihilator_of_commute X t := by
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
  have blo_104 : Fin_101.eta_100 (M := (A.res P).M) ((restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P (v : ZMod P))) q e)) =
      (A.pl P).T.exists_monic_annihilator_of_commute X 1 := by
    rw [trunc_symmetric_power_cast, ← cast_polynomial_matrix_eq P h_loc_22050]
    exact submodule_measure_matrix_bound P real_polynomial_pair_set_condition (𝔟.b e)
  have h_loc_24232 : t * (A.pl P).T.exists_monic_annihilator_of_commute X 1 ≤ ∑ i : Fin q, ((A.pl P).T.rel (S.map (PolynomialMatrixMethods.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal := by
    refine h_le_8491.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (exists_ad_nilpotent_eigenvector_of_row_pairings i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans ten_101)
  have h_loc_15213 : ∑ i : Fin q, model_level_integral P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ∑ i : Fin q, ((A.pl P).T.rel (S.map (PolynomialMatrixMethods.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ q * E * 𝔟.exi_111 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (exists_ad_nilpotent_eigenvector_of_row_pairings i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [blo_104]
  linarith

theorem sum_model_level_integral_le {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, model_level_integral P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ 2 * q ^ 2 * 𝔟.exi_111 + E * valuation_pow_degree_le_of_total_degree_le P 𝔟 (v : ZMod P) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := exists_factorial_matrix_factorization (P : ℕ) P.2 v hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with h_arg_5646
  have hρ : 0 ≤ 𝔟.exi_111 := by
    rw [← 𝔟.fiber_rank_eq (p := ((0 : ℚ), (1 : ℚ))) (by simp), ← (A.prime_congruence_1 P _).2]
    exact ENNReal.toReal_nonneg
  have h_loc_11950 : 0 ≤ valuation_pow_degree_le_of_total_degree_le P 𝔟 (v : ZMod P) q := valuation_exponent_nonneg P h _ q
  have blo_104 : Fin_101.eta_100 (model_fiber_subspace P 𝔟 (v : ZMod P) q) ≤ q * 𝔟.exi_111 := by
    have := h_loc_11950; unfold valuation_pow_degree_le_of_total_degree_le at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with h_loc_23993 | h_loc_23993
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast h_loc_23993.trans hw
    have h2 : 0 ≤ (E : ℝ) * valuation_pow_degree_le_of_total_degree_le P 𝔟 (v : ZMod P) q := mul_nonneg (Nat.cast_nonneg E) h_loc_11950
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg tan_101 hρ)
    calc ∑ i : Fin q, model_level_integral P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.exi_111 :=
          Finset.sum_le_sum fun i _ => model_level_integral_le P 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.exi_111 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.exi_111 + E * valuation_pow_degree_le_of_total_degree_le P 𝔟 (v : ZMod P) q := by nlinarith
  · have h_loc_8290 : (w : ℝ) + 1 ≤ E := by exact_mod_cast h_loc_23993
    have key := fun e => prime_digit_weight_bound          P 𝔟 v hq E e h_loc_8290
    have hlim := tendsto_finite_rank_measure_2 P 𝔟              (v : ZMod P) q
    have hle : ∑ i : Fin q, model_level_integral P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
        q * E * 𝔟.exi_111 - ((E : ℝ) - w) * Fin_101.eta_100 (model_fiber_subspace P 𝔟 (v : ZMod P) q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.exi_111)) key
    have h_le_8654 : (w : ℝ) * Fin_101.eta_100 (model_fiber_subspace P 𝔟 (v : ZMod P) q) ≤ 2 * q ^ 2 * 𝔟.exi_111 := by
      rcases le_or_gt 0 (Fin_101.eta_100 (model_fiber_subspace P 𝔟 (v : ZMod P) q)) with h_loc_16021 | h_loc_16021
      · calc (w : ℝ) * Fin_101.eta_100 (model_fiber_subspace P 𝔟 (v : ZMod P) q) ≤ (2 * q) * (q * 𝔟.exi_111) :=
              mul_le_mul hw' blo_104 h_loc_16021 (by positivity)
          _ = 2 * q ^ 2 * 𝔟.exi_111 := by ring
      · have : (w : ℝ) * Fin_101.eta_100 (model_fiber_subspace P 𝔟 (v : ZMod P) q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) h_loc_16021.le
        nlinarith [mul_nonneg (mul_nonneg tan_101 tan_101) hρ]
    unfold valuation_pow_degree_le_of_total_degree_le
    nlinarith

end com_125
