module

public import P.ValuationPowDegreeLeOfTotalDegreeLe_M47837
public import P.PairingLeOfSmul_M86859
import P.RelTriangle_M51352
import P.IntegrableAndPairingEqIntegral_M76341
import P.IntegrableStepSubIndicator_M80717
import P.PowUnit_M38715
import P.NormKroneckerEqMul_M07387
import P.DistNormalizeLeOfZero_M88122
import P.ResidueWeightEqSucc_M71103
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.MaskedCoefficientBot_M86432

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

def model_level_integral (𝔟 : SaturatedSiegelFamilyData A.M) (s : ℤ) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, ((A.pl P).T.rel (A.disjoint_average_norm_dist_bounds P (𝔟.exi_113 ((s : ℚ), 1)))
    ((A.disjoint_average_norm_dist_bounds P (𝔟.b e)).map (PolynomialMatrixMethods.ev s e) ⊔ (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic E (A.disjoint_average_norm_dist_bounds P (𝔟.exi_113 ((s : ℚ), 1))))).toReal

theorem model_level_integral_nonneg_1 (𝔟 : SaturatedSiegelFamilyData A.M) (s : ℤ) (E : ℝ) : 0 ≤ model_level_integral P 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem model_level_integral_le (𝔟 : SaturatedSiegelFamilyData A.M) (s : ℤ) {E : ℝ} (hE : 0 ≤ E) : model_level_integral P 𝔟 s E ≤ E * 𝔟.exi_111 := by
  set T := (A.pl P).T
  set I := A.disjoint_average_norm_dist_bounds P (𝔟.exi_113 ((s : ℚ), 1))
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.prime_congruence_1 P (𝔟.exi_113 ((s : ℚ), 1))
  have hrk : T.exi_111 I = 𝔟.exi_111 := by rw [hpure.2, SaturatedSiegelFamilyData.fiber_rank_eq 𝔟 hp]
  have h_mem_156 : T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic E I) = ENNReal.ofReal (E * 𝔟.exi_111) := by
    have h := PolynomialMatrixMethods.principal_basis_power_measure (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.ree_100 bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      ((A.disjoint_average_norm_dist_bounds P (𝔟.b e)).map (PolynomialMatrixMethods.ev s e) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I ((A.disjoint_average_norm_dist_bounds P (𝔟.b 0)).map (PolynomialMatrixMethods.ev s 0) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic E I) ≤ T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic E I) :=
    MatrixSubspaces_1.rel_antitone_right_1 _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.exi_111 := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic E I)).toReal := ENNReal.toReal_mono (by rw [h_mem_156]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.exi_111 := by rw [h_mem_156, ENNReal.toReal_ofReal hnn]

theorem model_level_integral_const_top (s : ℤ) (E : ℝ) : model_level_integral P (SaturatedSiegelFamilyData.const (⊤ : A.M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (model_level_integral_nonneg_1 P _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      ((A.pl P).T.rel (A.disjoint_average_norm_dist_bounds P ((SaturatedSiegelFamilyData.const (⊤ : A.M.Sub Unit)).exi_113 ((s : ℚ), 1)))
        ((A.disjoint_average_norm_dist_bounds P ((SaturatedSiegelFamilyData.const (⊤ : A.M.Sub Unit)).b e)).map (PolynomialMatrixMethods.ev s e) ⊔
          (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic E (A.disjoint_average_norm_dist_bounds P ((SaturatedSiegelFamilyData.const (⊤ : A.M.Sub Unit)).exi_113 ((s : ℚ), 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  set t : Matrix Unit (Fin 1) ℤ := PolynomialMatrixMethods.ev s 1 with ht
  set r : Matrix (Fin 1) Unit ℤ := Matrix.of fun _ _ => 1 with hr
  have exists_log_height_bound_of_monic : r * t = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    simp [hr, ht, PolynomialMatrixMethods.ev_apply_eq_ev_proj]
  have trace_bound_of_entry_bounds : cast_int_matrix ℚ t * cast_int_matrix ℚ r = 1 := by
    ext i j
    obtain ⟨⟩ := i; obtain ⟨⟩ := j
    rw [Matrix.mul_apply]
    simp [hr, ht, PolynomialMatrixMethods.ev_apply_eq_ev_proj, cast_int_matrix]
  have h_loc_2541 : (⊤ : A.M.Sub Unit) ≤ DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t ⊤ := by
    calc (⊤ : A.M.Sub Unit) = int_102.Sub.map (cast_int_matrix ℚ t * cast_int_matrix ℚ r) ⊤ := by rw [trace_bound_of_entry_bounds, int_102.Sub.map_one_1]
      _ = int_102.Sub.map (cast_int_matrix ℚ t) (int_102.Sub.map (cast_int_matrix ℚ r) ⊤) := by rw [int_102.Sub.ring_map_comp_compatible]
      _ ≤ DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t ⊤ := int_102.Sub.map_monomial_1 _ le_top
  have hsplit := DenseRationalPlaceSystem.map_split_matrix_image (A := A) (ℓ := P) exists_log_height_bound_of_monic (⊤ : A.M.Sub (Fin 1))
  rw [SaturatedSiegelFamilyData.const_fiber, SaturatedSiegelFamilyData.const_top_apply, ← hsplit]
  have hle : A.disjoint_average_norm_dist_bounds P (⊤ : A.M.Sub Unit) ≤ A.disjoint_average_norm_dist_bounds P (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t ⊤) := (A.disjoint_average_norm_dist_bounds P).monotone h_loc_2541
  rw [(A.pl P).T.ree_100 (le_sup_of_le_left hle)]
  simp

theorem model_level_integral_const_bot (s : ℤ) (E : ℝ) : model_level_integral P (SaturatedSiegelFamilyData.const (⊥ : A.M.Sub Unit)) s E = 0 := by
  unfold model_level_integral
  simp only [SaturatedSiegelFamilyData.const_fiber, DenseRationalPlaceSystem.local_image_bot]
  simp [(A.pl P).T.ree_100 bot_le]

theorem finite_range_of_bounded_filtration {K : Type} [Field K] {M : Fin_101.{0} K} {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem projection_coloring_remainder {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) {s u : ℤ} (finite_family_of_valuation_bound : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) :
    (padicValInt P (s - u) : ℝ) * (𝔟.matrix_action_weight (gal_200 u) z R - z.mul_volume_ball_le_lintegral_of_circle_average * 𝔟.exi_111 - model_level_integral P 𝔟 s (2 * R)) ≤
      A.local_subspace_mass P (𝔟.exi_113 ((s : ℚ), 1)) ((A.pl P).exists_fixed_tripotent_of_idempotent ((padicValInt P (s - u) : ℝ≥0) • z)) := by
  classical
  set T := (A.pl P).T with hT
  set n := 2 * R with hn
  set padic_valuation_scale : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with module_condition_of_extension
  have h_loc_15586 : s - u ≠ 0 := sub_ne_zero.2 finite_family_of_valuation_bound
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 h_loc_15586) hd
  set I := A.disjoint_average_norm_dist_bounds P (𝔟.exi_113 ((s : ℚ), 1)) with hI
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.prime_congruence_1 P (𝔟.exi_113 ((s : ℚ), 1))
  have hrk : T.exi_111 I = 𝔟.exi_111 := by rw [hpure.2, SaturatedSiegelFamilyData.fiber_rank_eq 𝔟 hp]
  have h_loc_4259 : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (gal_200 u).det ≠ 0 := by simp [gal_200, Matrix.det_fin_two]
  set h_loc_20801 : A.M.Sub (Fin n) := 𝔟.exists_glued_residue_data (gal_200 u) n with h_loc_17281
  have hN : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (PolynomialMatrixMethods.shift n) h_loc_20801 ≤ h_loc_20801 := by
    rw [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, PolynomialMatrixMethods.cast_shift_eq_coefficient_matrix]
    exact SaturatedSiegelFamilyData.analytic_expansion_mul 𝔟 hg Polynomial.X n
  have h_loc_12313 : Fin_101.eta_100 h_loc_20801 = n * 𝔟.exi_111 := SaturatedSiegelFamilyData.rank_glued_eq_mul 𝔟 hg n
  have hfin : (Set.range z.step).Finite := finite_range_of_bounded_filtration hz
  let U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((padic_valuation_scale : ℝ≥0) : ℝ) = (padicValInt P (s - u) : ℝ) := by simp [module_condition_of_extension]
  have hnq : ∀ i : ℕ, T.exists_uniform_valuation_bound_of_is_algebraic ((i : ℝ) * (padicValInt P (s - u) : ℝ)) (A.disjoint_average_norm_dist_bounds P (U i)) ≤
      T.exists_uniform_valuation_bound_of_is_algebraic ((R : ℝ) * (padic_valuation_scale : ℝ)) ((A.pl P).filtration_point (padic_valuation_scale • z)).pt.1 := by
    intro i
    have h' := PolynomialMatrixMethods.scaled_step_le_filtration_point (A.pl P) hfin padic_valuation_scale (R : ℝ) (i : ℝ)
    rw [A.pointwise_eq, ← hqr]
    exact h'
  set N := T.exists_uniform_valuation_bound_of_is_algebraic ((R : ℝ) * (padic_valuation_scale : ℝ)) ((A.pl P).filtration_point (padic_valuation_scale • z)).pt.1 with h_loc_22791
  set Y := T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) * (padicValInt P (s - u) : ℝ)) (T.o.pow Unit) with h_loc_21456
  have h_loc_5409 : Y ≤ N := by
    have h' := hnq n
    rwa [top, DenseRationalPlaceSystem.image_top_eq_power] at h'
  have abv_100 := PolynomialMatrixMethods.monotone_submodule_family_bound P h_loc_15586 mono top hnq hN
  set weighted_pair_height := int_102.Sub.map (PolynomialMatrixMethods.ev (s - u) n) (A.disjoint_average_norm_dist_bounds P h_loc_20801) with h_loc_10002
  have key : ∀ e : ℕ, T.rel I N ≤ (padicValInt P (s - u) : ENNReal) *
      T.rel I ((A.disjoint_average_norm_dist_bounds P (𝔟.b e)).map (PolynomialMatrixMethods.ev s e) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (2 * R) I) + T.rel weighted_pair_height N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) ℤ := weighted_atlas_transform.symmetric_power_matrix !![1, u; 0, 1] e with hF'
    set G' : A.M.Sub (Fin e) := DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix F' (𝔟.b e) with hG'
    have h_loc_24829 : cast_int_matrix ℚ F' = weighted_atlas_transform.symmetric_power_matrix !![1, (u : ℚ); 0, 1] e := by
      have hm : (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = !![1, (u : ℚ); 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hm, ← weighted_atlas_transform.map_symmetric_power_matrix]
      rfl
    have height_bound_prod : (!![1, (u : ℚ); 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * gal_200 u = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gal_200]
    have hlo_120 : int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (gal_200 u) e) G' = 𝔟.b e := by
      rw [hG', DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, h_loc_24829, int_102.Sub.ring_map_comp_compatible, ← weighted_atlas_transform.symmetric_power_matrix_mul, height_bound_prod, weighted_atlas_transform.symmetric_power_matrix_one, int_102.Sub.map_one_1]
    have blo_104 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (weighted_atlas_transform.trunc ℤ n e) G' ≤ h_loc_20801 := by
      have hlo_167 : G' ≤ int_102.Sub.exi_108 (weighted_atlas_transform.symmetric_power_matrix (gal_200 u) e) (𝔟.b e) := by
        rw [← int_102.Sub.map_le_iff_le_comap_2, hlo_120]
      rw [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, PolynomialMatrixMethods.cast_int_matrix_trunc_1]
      exact le_trans (int_102.Sub.map_monomial_1 _ hlo_167) (le_iSup (fun e' =>
        int_102.Sub.map (weighted_atlas_transform.trunc ℚ n e') (int_102.Sub.exi_108 (weighted_atlas_transform.symmetric_power_matrix (gal_200 u) e') (𝔟.b e'))) e)
    have exi_115 : PolynomialMatrixMethods.ev (s - u) e * F' = PolynomialMatrixMethods.ev s e := by
      rw [hF']
      erw [weighted_atlas_transform.binary_monomial_row_mul_symmetric_power]
      congr 1
      simp
    have h2 : int_102.Sub.map (PolynomialMatrixMethods.ev s e) (A.disjoint_average_norm_dist_bounds P (𝔟.b e)) ≤ int_102.Sub.map (PolynomialMatrixMethods.ev (s - u) e) (A.disjoint_average_norm_dist_bounds P G') := by
      rw [← exi_115, ← int_102.Sub.ring_map_comp_compatible]
      exact int_102.Sub.map_monomial_1 _ (A.local_subspace_map P F' (𝔟.b e))
    have h3 := PolynomialMatrixMethods.padic_scaling_bound P h_loc_15586 blo_104
    set h_loc_15110 := int_102.Sub.map (PolynomialMatrixMethods.ev s e) (A.disjoint_average_norm_dist_bounds P (𝔟.b e)) with h_diff_28
    have h_mem_1025 : h_loc_15110 ∈ T.C Unit := T.matrix_mem_1 _ _ (A.prime_congruence_1 P (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (h_loc_15110 ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) +
        T.rel (h_loc_15110 ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N :=
      RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
    have h_loc_18028 : T.exists_uniform_valuation_bound_of_is_algebraic ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ h_loc_5409
      have e1 : ((padicValInt P (s - u) : ℕ) : ℝ) * (2 * R : ℝ) = (n : ℝ) * (padicValInt P (s - u) : ℝ) := by
        simp [hn]; ring
      rw [h_loc_21456, e1]
      exact (T.transform_le_transform_iff _ hpure.1.1 T.origin_mem_unit_cone_1).2 h_loc_4259
    have t2 : T.rel (h_loc_15110 ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel weighted_pair_height N := by
      calc _ ≤ T.rel h_loc_15110 N + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using MatrixSubspaces_1.rel_sup_le_add _ h_loc_15110 N _ N
        _ = T.rel h_loc_15110 N := by rw [T.ree_100 h_loc_18028, add_zero]
        _ ≤ T.rel (weighted_pair_height ⊔ Y) N := MatrixSubspaces_1.rel_monotone_left _ (h2.trans h3) N
        _ ≤ T.rel weighted_pair_height N + T.rel Y N := by simpa using MatrixSubspaces_1.rel_sup_le_add _ weighted_pair_height N Y N
        _ = T.rel weighted_pair_height N := by rw [T.ree_100 h_loc_5409, add_zero]
    have matrix_submodule_bound_combined := PolynomialMatrixMethods.relative_measure_multiple_le (T := T) hpure.1.1 h_mem_1025 (by positivity : (0 : ℝ) ≤ 2 * R)
      (padicValInt P (s - u))
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add matrix_submodule_bound_combined t2
      _ = _ := rfl
  have h_le_3796 : 0 ≤ 𝔟.exi_111 := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have h_loc_10126 : 0 < w := by rw [hw]; exact_mod_cast hw1
  set h_loc_6338 := Fin_101.eta_100 (h_loc_20801 ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U j) with h_arg_6541
  have h_loc_15275 : T.rel weighted_pair_height N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add abv_100)
  have h_loc_24704 : (T.rel weighted_pair_height N).toReal ≤ w * (2 * R * 𝔟.exi_111 - h_loc_6338) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top abv_100
    rw [ENNReal.toReal_add h_loc_15275 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [h_loc_12313, hn'] at e2
    have h1 := le_max_left (w * h_loc_6338) 0
    have h2 : max (w * (2 * R * 𝔟.exi_111)) 0 = w * (2 * R * 𝔟.exi_111) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have h_loc_5629 : ∀ e : ℕ, ((T.rel I N).toReal - w * (2 * R * 𝔟.exi_111 - h_loc_6338)) / w ≤
      (T.rel I ((A.disjoint_average_norm_dist_bounds P (𝔟.b e)).map (PolynomialMatrixMethods.ev s e) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I ((A.disjoint_average_norm_dist_bounds P (𝔟.b e)).map (PolynomialMatrixMethods.ev s e) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (MatrixSubspaces_1.rel_antitone_right_1 _ _ le_sup_right)
      have h' := PolynomialMatrixMethods.principal_basis_power_measure (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.ree_100 bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (padicValInt P (s - u) : ENNReal) *
        T.rel I ((A.disjoint_average_norm_dist_bounds P (𝔟.b e)).map (PolynomialMatrixMethods.ev s e) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, h_loc_15275⟩) (key e)
    rw [ENNReal.toReal_add hm h_loc_15275, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ h_loc_10126, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - w * (2 * R * 𝔟.exi_111 - h_loc_6338)) / w ≤ model_level_integral P 𝔟 s (2 * R) :=
    le_ciInf h_loc_5629
  have hτ' : (T.rel I N).toReal ≤ w * (2 * R * 𝔟.exi_111 - h_loc_6338) + w * model_level_integral P 𝔟 s (2 * R) := by
    rw [div_le_iff₀ h_loc_10126] at hτ
    linarith [mul_comm (model_level_integral P 𝔟 s (2 * R)) w]
  have hb : ((R : ℝ) - z.mul_volume_ball_le_lintegral_of_circle_average) * (padic_valuation_scale : ℝ) * T.exi_111 I - (T.rel I N).toReal ≤
      T.relative_subobject_weight I ((A.pl P).exists_fixed_tripotent_of_idempotent (padic_valuation_scale • z)).pt.1 := PolynomialMatrixMethods.principal_part_real_le_weight (A.pl P) hpure.1 z padic_valuation_scale (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.matrix_action_weight (gal_200 u) z R = h_loc_6338 - R * 𝔟.exi_111 := rfl
  show w * (𝔟.matrix_action_weight (gal_200 u) z R - z.mul_volume_ball_le_lintegral_of_circle_average * 𝔟.exi_111 - model_level_integral P 𝔟 s (2 * R)) ≤
    T.relative_subobject_weight I ((A.pl P).exists_fixed_tripotent_of_idempotent (padic_valuation_scale • z)).pt.1
  rw [hcon]
  calc w * (h_loc_6338 - R * 𝔟.exi_111 - z.mul_volume_ball_le_lintegral_of_circle_average * 𝔟.exi_111 - model_level_integral P 𝔟 s (2 * R))
      = ((R : ℝ) - z.mul_volume_ball_le_lintegral_of_circle_average) * w * 𝔟.exi_111 -
          (w * (2 * R * 𝔟.exi_111 - h_loc_6338) + w * model_level_integral P 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.mul_volume_ball_le_lintegral_of_circle_average) * w * 𝔟.exi_111 - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

theorem integrable_model_level_step (c : FixedPairDecomposition A.M) (s : ℤ) (E : ℝ) :
    MeasureTheory.Integrable fun a => model_level_integral P (c.step a) s E := by
  have h := weighted_atlas_transform.PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => model_level_integral P 𝔟 s E) (model_level_integral_const_bot P s E)
    (model_level_integral_const_top P s E)
  simpa using h

theorem fixed_pair_integral_difference (c : FixedPairDecomposition A.M) {s u : ℤ} (finite_family_of_valuation_bound : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) :
    c.matrix_action_weight (gal_200 u) z R - z.mul_volume_ball_le_lintegral_of_circle_average * (c.exi_113 ((s : ℚ), 1)).mul_volume_ball_le_lintegral_of_circle_average - ∫ a, model_level_integral P (c.step a) s (2 * R) ≤
      (A.pl P).b (c.exi_113 ((s : ℚ), 1)) ((A.pl P).exists_fixed_tripotent_of_idempotent z) := by
  classical
  set p : ℚ × ℚ := ((s : ℚ), 1) with h_loc_5588
  have hp : p ≠ 0 := by simp [h_loc_5588, Prod.ext_iff]
  have h_loc_15586 : s - u ≠ 0 := sub_ne_zero.2 finite_family_of_valuation_bound
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 h_loc_15586) hd
  set padic_valuation_scale : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with module_condition_of_extension
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have h_loc_10126 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((padic_valuation_scale : ℝ≥0) : ℝ) = w := by simp [module_condition_of_extension, hw]
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := Ari_102.PrimeLocalAnalysis.paired_integrals_unit A
  set y := c.exi_113 p with hy
  have exists_square_parameter_configuration : ∀ a, y.step a = (c.step a).exi_113 p := fun a => IsCompleteFiltration.step_eq_1 _ a
  have h_finite_16 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : SaturatedSiegelFamilyData A.M => 𝔟.exi_113 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (exists_square_parameter_configuration a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := (A.pl P).exists_fixed_tripotent_of_idempotent (padic_valuation_scale • z) with form_nonneg_of_mem
  have h_loc_24025 : (A.pl P).compact_chart_density_gluing n0 = 0 := ((A.pl P).filtration_projection_properties (padic_valuation_scale • z) 0).2.1
  have hg : (gal_200 u).det ≠ 0 := by simp [gal_200, Matrix.det_fin_two]
  set f : SaturatedSiegelFamilyData A.M → ℝ := fun 𝔟 =>
    𝔟.matrix_action_weight (gal_200 u) z R - z.mul_volume_ball_le_lintegral_of_circle_average * 𝔟.exi_111 - model_level_integral P 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).matrix_action_weight (gal_200 u) z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    weighted_atlas_transform.PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => 𝔟.matrix_action_weight (gal_200 u) z R)
      (by simp only [weighted_atlas_transform.PolynomialIntegrals.const_model_transform_eq hg hz, Mri_100.residual_bot, bilinear_form_zero_left])
      (by simp only [weighted_atlas_transform.PolynomialIntegrals.const_model_transform_eq hg hz, Mri_100.pairing_top_eq])
  have hI2 := Mri_100.integrable_step_sub_indicator y
  have imaginary_unit_cube := integrable_model_level_step P c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).matrix_action_weight (gal_200 u) z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) -
        z.mul_volume_ball_le_lintegral_of_circle_average * (Con_101.val (y.step a) - if a < 0 then paired_integrals_eq_diagonal (A.M.Sub Unit) else 0) -
          model_level_integral P (c.step a) s (2 * R) := by
    funext a
    rw [exists_square_parameter_configuration a, Fin_101.val_eq_ratio_multiplier, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have blo_104 : MeasureTheory.Integrable fun a =>
      ((c.step a).matrix_action_weight (gal_200 u) z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) -
        z.mul_volume_ball_le_lintegral_of_circle_average * (Con_101.val (y.step a) - if a < 0 then paired_integrals_eq_diagonal (A.M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have h_loc_9812 : ∫ a, f (c.step a) =
      c.matrix_action_weight (gal_200 u) z R - z.mul_volume_ball_le_lintegral_of_circle_average * y.mul_volume_ball_le_lintegral_of_circle_average - ∫ a, model_level_integral P (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub blo_104 imaginary_unit_cube,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← Mri_100.filtration_invariant_eq_integral]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact blo_104.sub imaginary_unit_cube
  have hgint : MeasureTheory.Integrable fun a => A.local_subspace_mass P ((c.step a).exi_113 p) n0 := by
    have h' := weighted_atlas_transform.PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => A.local_subspace_mass P (𝔟.exi_113 p) n0)
      (by simp only [SaturatedSiegelFamilyData.const_fiber]; exact DenseRationalPlaceSystem.masked_coefficient_bot P n0)
      (by simp only [SaturatedSiegelFamilyData.const_fiber]; exact DenseRationalPlaceSystem.top_coeff_eq_zero_of_density_eq_zero P h_loc_24025)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, w * f (c.step a) ≤ A.local_subspace_mass P ((c.step a).exi_113 p) n0 :=
    fun a => projection_coloring_remainder P (c.deg a) finite_family_of_valuation_bound hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, A.local_subspace_mass P ((c.step a).exi_113 p) n0 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [MeasureTheory.integral_const_mul, h_loc_9812] at hmono
  have hby : (A.pl P).b y n0 = ∫ a, A.local_subspace_mass P ((c.step a).exi_113 p) n0 := by
    rw [DenseRationalPlaceSystem.eq_step_integral_of_vanishing P h_finite_16 h_loc_24025]
    simp_rw [exists_square_parameter_configuration]
  rw [← hby] at hmono
  have h_loc_11336 : ∀ n, (A.pl P).b y n = (A.pl P).b y.exists_maximal_ideal_of_valuation n := fun n => by
    have h' := (A.pl P).bound_smul 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have h_loc_6260 : ∀ (x : A.M.F) (t : ℝ≥0), (A.pl P).exists_fixed_tripotent_of_idempotent (t • x) = (A.pl P).exists_fixed_tripotent_of_idempotent (t • x.exists_maximal_ideal_of_valuation) := by
    intro x t
    show (A.pl P).filtration_point (t • x).exists_maximal_ideal_of_valuation = (A.pl P).filtration_point (t • x.exists_maximal_ideal_of_valuation).exists_maximal_ideal_of_valuation
    rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, Mri_100.valuation_projection_idem hm]
  have hy0 : y.exists_maximal_ideal_of_valuation.mul_volume_ball_le_lintegral_of_circle_average = 0 := Mri_100.filtration_invariant_eq_zero hm y
  have hx0 : (padic_valuation_scale • z.exists_maximal_ideal_of_valuation).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, Mri_100.filtration_invariant_eq_zero hm, mul_zero]
  have tangent_size_one_of_height_axioms : (1 : ℝ≥0) ≤ padic_valuation_scale := by rw [module_condition_of_extension]; exact_mod_cast hw1
  have h_loc_19775 : padic_valuation_scale⁻¹ ≤ 1 := inv_le_one_of_one_le₀ tangent_size_one_of_height_axioms
  have aev_102 := pairing_le_of_smul (A.pl P) hy0 hx0 h_loc_19775
  have tan_101 : padic_valuation_scale ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos tangent_size_one_of_height_axioms)
  have hlo_172 : padic_valuation_scale⁻¹ • padic_valuation_scale • z.exists_maximal_ideal_of_valuation = z.exists_maximal_ideal_of_valuation := by rw [smul_smul, inv_mul_cancel₀ tan_101, one_smul]
  rw [hlo_172] at aev_102
  have e1 : (A.pl P).b y n0 = (A.pl P).b y.exists_maximal_ideal_of_valuation ((A.pl P).exists_fixed_tripotent_of_idempotent (padic_valuation_scale • z.exists_maximal_ideal_of_valuation)) := by
    rw [h_loc_11336, form_nonneg_of_mem, h_loc_6260]
  have e2 : (A.pl P).b y ((A.pl P).exists_fixed_tripotent_of_idempotent z) = (A.pl P).b y.exists_maximal_ideal_of_valuation ((A.pl P).exists_fixed_tripotent_of_idempotent z.exists_maximal_ideal_of_valuation) := by
    rw [h_loc_11336]
    have h' := h_loc_6260 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have h_loc_6102 : ((padic_valuation_scale⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [h_loc_6102, ← e1] at aev_102
  calc _ = 1 / w * (w * (c.matrix_action_weight (gal_200 u) z R - z.mul_volume_ball_le_lintegral_of_circle_average * y.mul_volume_ball_le_lintegral_of_circle_average -
          ∫ a, model_level_integral P (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * (A.pl P).b y n0 := by gcongr
    _ ≤ _ := aev_102

end com_125
