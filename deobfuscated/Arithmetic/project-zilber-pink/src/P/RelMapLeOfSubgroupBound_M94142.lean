module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.DegreeFiltrationFormula_M90104
public import P.BoundAfterSpecialization_M96062
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.TendstoNormalizedDepthWeight_M17947
public import P.FiltrationSumProjection_M65838
public import P.ResidueWeightEqSucc_M71103

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace EmbeddingMeasure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem map_binary_monomial_row_2 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (weighted_atlas_transform.binary_monomial_row x e).map φ = weighted_atlas_transform.binary_monomial_row (φ x.1, φ x.2) e := by
  ext i j
  simp [weighted_atlas_transform.binary_monomial_row, map_mul, map_pow]

theorem rank_map_le_difference {K : Type} [CommRing K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) {A B : M.Sub ι} (hAB : A ≤ B) :
    Fin_101.eta_100 (B.map t) - Fin_101.eta_100 (A.map t) ≤ Fin_101.eta_100 B - Fin_101.eta_100 A := by
  have hA := Fin_101.weight_eq_map_add_inf_ker t A
  have hB := Fin_101.weight_eq_map_add_inf_ker t B
  have hK : Fin_101.eta_100 (A ⊓ int_102.Sub.exi_108 t ⊥) ≤ Fin_101.eta_100 (B ⊓ int_102.Sub.exi_108 t ⊥) :=
    Fin_101.subspace_measure_strict_mono.monotone (inf_le_inf_right _ hAB)
  linarith

theorem residue_polynomial_criterion {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k)
    (hE : E.IsValuationRingSpecialization p E') (q : 𝓞 L × 𝓞 L) (hq : E'.uniform_polynomial_criterion (p.1.ι q.1, p.1.ι q.2)) :
    E.uniform_polynomial_criterion ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, wed_100⟩ := hq
  refine ⟨fun h' => h0 ?_, fun v height_cons_one_le_sum => wed_100 v ?_⟩
  · have h1 : (q.1 : L) = 0 := congrArg Prod.fst h'
    have h2 : (q.2 : L) = 0 := congrArg Prod.snd h'
    have h_loc_21736 : q.1 = 0 := by exact_mod_cast h1
    have h2' : q.2 = 0 := by exact_mod_cast h2
    simp [h_loc_21736, h2']
  · have hc : (((E.exists_factorial_unit_threshold_of_std v 0 0 * q.1 + E.exists_factorial_unit_threshold_of_std v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      have := height_cons_one_le_sum
      simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, toF, Matrix.map_apply] at this
      push_cast
      exact this
    have hz : E.exists_factorial_unit_threshold_of_std v 0 0 * q.1 + E.exists_factorial_unit_threshold_of_std v 0 1 * q.2 = 0 := by exact_mod_cast hc
    have := congrArg p.1.ι hz
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hE.1 v, Matrix.map_apply]
    simpa [map_add, map_mul] using this

theorem rel_map_le_of_subgroup_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k)
    (hE : E.IsValuationRingSpecialization p E') (q : 𝓞 L × 𝓞 L) (n : ℕ) :
    Con_101.rel ((E'.map_111 n).map (weighted_atlas_transform.binary_monomial_row (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.map_111 n).map (weighted_atlas_transform.binary_monomial_row ((q.1 : L), (q.2 : L)) n))) ≤
      Fin_101.eta_100 (E'.map_111 n) - Fin_101.eta_100 (E.map_111 n) := by
  have homogeneous_pred : (h.res p).red (PrimeMatrixMethods.lam E.z E.R) = PrimeMatrixMethods.lam E'.z E.R := by
    simp only [PrimeMatrixMethods.lam, GradedCoefficientSystem.derivative_sum_reduction]
    congr 1
    funext i
    rw [hE.2.1]
    simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step]
  have hΓ := degree_filtration_formula (algebraMap (𝓞 L) L) E.toData_1 E.exists_factorial_unit_threshold_of_std (fun v => E.cast v) E.one n
  have h_loc_25132 := degree_filtration_formula p.1.ι E' E.exists_factorial_unit_threshold_of_std hE.1 E.one n
  rw [hE.2.2] at h_loc_25132
  have h_loc_10644 : (h.res p).red (E.map_111 n) ≤ E'.map_111 n := by
    rw [hΓ, h_loc_25132, ← homogeneous_pred]
    exact GradedCoefficientSystem.bound_after_specialization (h.res p) _ _
  have exi_115 : toF (weighted_atlas_transform.binary_monomial_row q n) = weighted_atlas_transform.binary_monomial_row ((q.1 : L), (q.2 : L)) n := map_binary_monomial_row_2 _ q n
  have h_loc_15145 : (weighted_atlas_transform.binary_monomial_row q n).map p.1.ι = weighted_atlas_transform.binary_monomial_row (p.1.ι q.1, p.1.ι q.2) n := map_binary_monomial_row_2 _ q n
  have hJX : ((h.res p).red (E.map_111 n)).map (weighted_atlas_transform.binary_monomial_row (p.1.ι q.1, p.1.ι q.2) n) ≤
      (h.res p).red ((E.map_111 n).map (weighted_atlas_transform.binary_monomial_row ((q.1 : L), (q.2 : L)) n)) := by
    rw [← exi_115, ← h_loc_15145]
    exact (h.res p).relation_bound_map_int_matrix _ _
  have hJY : ((h.res p).red (E.map_111 n)).map (weighted_atlas_transform.binary_monomial_row (p.1.ι q.1, p.1.ι q.2) n) ≤
      (E'.map_111 n).map (weighted_atlas_transform.binary_monomial_row (p.1.ι q.1, p.1.ι q.2) n) := int_102.Sub.map_monomial_1 _ h_loc_10644
  have hlen := rank_map_le_difference (weighted_atlas_transform.binary_monomial_row (p.1.ι q.1, p.1.ι q.2) n) h_loc_10644
  rw [(h.res p).eventually_exists_bounded_ratio_multiplier_1] at hlen
  have hmono := Fin_101.subspace_measure_strict_mono.monotone (le_inf hJY hJX)
  simp only [Con_101.rel, Fin_101.val_eq_ratio_multiplier]
  linarith

theorem residue_fiber_dist_le {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k)
    (hE : E.IsValuationRingSpecialization p E') (q : 𝓞 L × 𝓞 L) (hq : E'.uniform_polynomial_criterion (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))) (E'.exi_113 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.arithmetic_compatibility_of_three_comparisons * ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)) := by
  have hoff := residue_polynomial_criterion h E p E' hE q hq
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by
    unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons
    rw [hE.2.2]
  have hidx : ∀ a, E'.exists_common_coordinate_indexing a = E.exists_common_coordinate_indexing a := fun a => by
    unfold weighted_atlas_transform.Data_1.exists_common_coordinate_indexing
    rw [h_loc_4634]
  have hXs : ∀ a, (h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.map_111 (E.exists_common_coordinate_indexing a)).map (weighted_atlas_transform.binary_monomial_row ((q.1 : L), (q.2 : L)) (E.exists_common_coordinate_indexing a))) := fun a => by
    simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step]
    rw [E.step_eq_map_binary_monomial hoff a]
  have h_mem_1290 : ∀ a, (E'.exi_113 (p.1.ι q.1, p.1.ι q.2)).step a =
      (E'.map_111 (E.exists_common_coordinate_indexing a)).map (weighted_atlas_transform.binary_monomial_row (p.1.ι q.1, p.1.ι q.2) (E.exists_common_coordinate_indexing a)) := fun a => by
    rw [E'.step_eq_map_binary_monomial hq a, hidx a]
  have h_le_3977 : Mri_100.BoundedFiltration (E.exi_113 ((q.1 : L), (q.2 : L))) E.arithmetic_compatibility_of_three_comparisons := by
    rw [← E.fiber_value_eq_of_criterion hoff]
    exact weighted_atlas_transform.bounded_of_integral_filtration (E.integral_filtration_at_infty hoff.1)
  have hWY : Mri_100.BoundedFiltration (E'.exi_113 (p.1.ι q.1, p.1.ι q.2)) E.arithmetic_compatibility_of_three_comparisons := by
    rw [← h_loc_4634, ← E'.fiber_value_eq_of_criterion hq]
    exact weighted_atlas_transform.bounded_of_integral_filtration (E'.integral_filtration_at_infty hq.1)
  have h_loc_687 : ∀ a, (h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.exi_113 ((q.1 : L), (q.2 : L))).step a) := fun a => by
    simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step]
  have h_loc_22594 : Mri_100.BoundedFiltration (h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))) E.arithmetic_compatibility_of_three_comparisons := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [h_loc_687, h_le_3977.low a ha, GradedCoefficientSystem.reduction_top_1]
    · rw [h_loc_687, h_le_3977.high a ha, GradedCoefficientSystem.reduction_bot]
  have h_loc_21451 : (E'.exi_113 (p.1.ι q.1, p.1.ι q.2)).mul_volume_ball_le_lintegral_of_circle_average = (h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← E'.fiber_value_eq_of_criterion hq, E'.projection_weight_eq_sum_1 hq.1]
    simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_value]
    rw [← E.fiber_value_eq_of_criterion hoff, E.projection_weight_eq_sum_1 hoff.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE.2.1 v]
    simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_value]
  set G : ℕ → ℝ := fun n => Con_101.rel ((E'.map_111 n).map (weighted_atlas_transform.binary_monomial_row (p.1.ι q.1, p.1.ι q.2) n))
    ((h.res p).red ((E.map_111 n).map (weighted_atlas_transform.binary_monomial_row ((q.1 : L), (q.2 : L)) n))) with h_loc_7129
  have hG : ∀ a, Con_101.rel ((E'.exi_113 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))).step a) = G (E.exists_common_coordinate_indexing a) := fun a => by
    rw [hXs, h_mem_1290]
  have hint : ∫ a, Con_101.rel ((E'.exi_113 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))).step a) =
      1 * ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, G (E.exists_common_coordinate_indexing ((i : ℝ) * 1)) := by
    rw [integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons)]
    · simp only [hG]
    · intro a
      rw [hG, hG]
      congr 1
      unfold weighted_atlas_transform.Data_1.exists_common_coordinate_indexing
      simp [Int.ceil_intCast]
    · intro a ha
      have ha' : a ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℝ) := by linarith
      rw [hWY.low a ha', h_loc_22594.low a ha']
      simp [Con_101.rel]
    · intro a ha
      have ha' : a > (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by linarith
      rw [hWY.high a ha']
      simp [Con_101.rel]
  have h_loc_11208 : ∀ i : ℤ, E.exists_common_coordinate_indexing ((i : ℝ) * 1) = ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - i + 1).toNat := fun i => by
    unfold weighted_atlas_transform.Data_1.exists_common_coordinate_indexing
    simp [Int.ceil_intCast]
  have hsum : ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, G (E.exists_common_coordinate_indexing ((i : ℝ) * 1)) ≤
      ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)) := by
    calc ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, G (E.exists_common_coordinate_indexing ((i : ℝ) * 1))
        ≤ ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, (Fin_101.eta_100 (E'.map_111 ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - i + 1).toNat) -
            Fin_101.eta_100 (E.map_111 ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - i + 1).toNat)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [h_loc_11208]
          exact rel_map_le_of_subgroup_bound h E p E' hE q _
      _ = ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)) := by
          refine Finset.sum_nbij' (fun i => ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - i + 1).toNat) (fun e => (E.arithmetic_compatibility_of_three_comparisons : ℤ) + 1 - e)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at hi ⊢
            omega
          · intro e he
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at he ⊢
            omega
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_coe] at hi
            omega
          · intro e he
            simp only [Finset.mem_Icc, Finset.mem_coe] at he
            omega
          · intro i _
            rfl
  have h_loc_21076 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  rw [dist_comm]
  calc dist (E'.exi_113 (p.1.ι q.1, p.1.ι q.2)) (h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))) ^ 2
      ≤ 2 * E.arithmetic_compatibility_of_three_comparisons * ∫ x, |x.1 - x.2| ∂Mri_100.theta_add_two_smul (E'.exi_113 (p.1.ι q.1, p.1.ι q.2))
          (h.map_105 p (E.exi_113 ((q.1 : L), (q.2 : L)))) := (Mri_100.second_moment_sub_le_integral_dist hWY h_loc_22594).1
    _ = 2 * E.arithmetic_compatibility_of_three_comparisons * (2 * (1 * ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, G (E.exists_common_coordinate_indexing ((i : ℝ) * 1)))) := by
      rw [Mri_100.integral_abs_sub_eq_twice_rel h_loc_21451, hint]
    _ ≤ 2 * E.arithmetic_compatibility_of_three_comparisons * (2 * (1 * ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)))) := by
      gcongr
    _ = 4 * E.arithmetic_compatibility_of_three_comparisons * ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)) := by ring

end EmbeddingMeasure

end com_125.Field
