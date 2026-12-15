module

public import P.ValuationPowDegreeLeOfTotalDegreeLe_M47837
public import P.SumEquivFinSymm_M25606

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

open Classical in
def residue_point_subspace (𝔟 : SaturatedSiegelFamilyData A.M) (y : A.M.F) (R : ℕ) (s : OnePoint (prime_field_alg_closure P)) : (A.res P).M.Sub (Fin (2 * R)) :=
  if s = OnePoint.infty then exists_common_integral_basis (A.map_105 P y) R
  else ⨆ e, (restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix s) (2 * R) e)

theorem red_integral_basis (y : A.M.F) (R : ℕ) : A.red P (exists_common_integral_basis y R) = exists_common_integral_basis (A.map_105 P y) R := by
  simp only [exists_common_integral_basis, DenseRationalPlaceSystem.derivative_sum_reduction, DenseRationalPlaceSystem.map_to_residue_field_step]

theorem projective_matrix_image_bound {𝔟 : SaturatedSiegelFamilyData A.M} (y : A.M.F) (R m : ℕ) (s : OnePoint (prime_field_alg_closure P)) :
    A.red P (𝔟.b m ⊓ (exists_common_integral_basis y R).exi_108 (induced_rectangular_matrix (projective_point_matrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      (residue_point_subspace P 𝔟 y R s).exi_108 (induced_rectangular_matrix (projective_point_matrix s) (2 * R) m) := by
  by_cases hs : s = OnePoint.infty
  · subst hs
    rw [matrix_at_infty_1, matrix_at_infty_1]
    unfold residue_point_subspace
    rw [ite_eq_left rfl, ← red_integral_basis]
    exact (DenseRationalPlaceSystem.bound_after_specialization (P := P) (integer_coefficient_matrix (2 * R) m) (𝔟.b m) (exists_common_integral_basis y R)).trans inf_le_right
  · unfold residue_point_subspace
    rw [ite_eq_right hs]
    refine ((A.red P).monotone inf_le_left).trans ?_
    rw [← int_102.Sub.map_le_iff_le_comap_2]
    exact le_iSup (fun e => (restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix s) (2 * R) e)) m

theorem projective_ratio_multiplier_bound {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (y : A.M.F) (R m : ℕ) :
    Fin_101.eta_100 (M := A.M) (𝔟.b m ⊓ (exists_common_integral_basis y R).exi_108 (induced_rectangular_matrix (projective_point_matrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).b m ⊓ ⨅ i : Fin (exceptional_projective_points P).card,
        (residue_point_subspace P 𝔟 y R ((exceptional_projective_points P).equivFin.symm i).1).exi_108
          (induced_rectangular_matrix (projective_point_matrix ((exceptional_projective_points P).equivFin.symm i).1) (2 * R) m)) := by
  refine (A.eventually_exists_bounded_ratio_multiplier_1 P _).symm.le.trans (Fin_101.ratio_multiplier_mono ?_)
  exact le_inf (((A.red P).monotone inf_le_left).trans ((model_transform_bounds P h).2.2.2 m))
    (le_iInf fun i => projective_matrix_image_bound P y R m _)

theorem sum_projective_ratio_multiplier_bound {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (y : A.M.F) (R : ℕ) :
    ∑ i : Fin (exceptional_projective_points P).card, Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).exists_glued_residue_data
        (projective_point_matrix ((exceptional_projective_points P).equivFin.symm i).1) (2 * R) ⊓ residue_point_subspace P 𝔟 y R ((exceptional_projective_points P).equivFin.symm i).1) =
      (restrict_model P 𝔟).matrix_action_weight (projective_point_matrix OnePoint.infty) (A.map_105 P y) R + R * 𝔟.exi_111 +
        ∑ v : ZMod P, (2 * R * 𝔟.exi_111 - valuation_pow_degree_le_of_total_degree_le P 𝔟 v (2 * R)) := by
  rw [sum_equiv_fin_symm (exceptional_projective_points P) (fun s => Fin_101.eta_100 (M := (A.res P).M)
    ((restrict_model P 𝔟).exists_glued_residue_data (projective_point_matrix s) (2 * R) ⊓ residue_point_subspace P 𝔟 y R s)), sum_projective_line]
  congr 1
  · unfold residue_point_subspace
    rw [ite_eq_left rfl, SaturatedSiegelFamilyData.matrix_action_weight, (model_transform_bounds P h).2.1]
    ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold residue_point_subspace
    rw [ite_eq_right (finite_point_ne_infty P v)]
    change Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).exists_glued_residue_data (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) ⊓ model_fiber_subspace P 𝔟 v (2 * R)) = _
    rw [inf_eq_right.2 (model_fiber_le_restricted_space P h v (2 * R)), valuation_pow_degree_le_of_total_degree_le]
    push_cast
    ring

theorem sum_const_projective_points (R : ℕ) : ∑ _i : Fin (exceptional_projective_points P).card, 2 * R = P * (2 * R) + 2 * R := by
  rw [sum_equiv_fin_symm (exceptional_projective_points P) (fun _ => 2 * R), sum_projective_line, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  ring

theorem infty_projection_weight_estimate {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (y : A.M.F) (R : ℕ) :
    𝔟.matrix_action_weight (projective_point_matrix OnePoint.infty) y R - 𝔟.coefficient_bound_of_algebraic_independence + ∑ v : ZMod P, valuation_pow_degree_le_of_total_degree_le P 𝔟 v (2 * R) ≤
      (restrict_model P 𝔟).matrix_action_weight (projective_point_matrix OnePoint.infty) (A.map_105 P y) R - (restrict_model P 𝔟).coefficient_bound_of_algebraic_independence := by
  obtain ⟨hfd, hrk, -, -⟩ := model_transform_bounds P h
  have h_ne_zero_250 : ∀ s : OnePoint ℚ, (projective_point_matrix s).det ≠ 0 := fun s => by rw [det_projective_point_matrix]; exact one_ne_zero
  have h_loc_10199 : ∀ s : OnePoint (prime_field_alg_closure P), (projective_point_matrix s).det ≠ 0 := fun s => by rw [det_projective_point_matrix]; exact one_ne_zero
  set constraint_indicator_product : ℕ → ℝ := fun m => Fin_101.eta_100 (M := A.M) (𝔟.b m ⊓ ⨅ _v : Fin 1,
    (exists_common_integral_basis y R).exi_108 (induced_rectangular_matrix (projective_point_matrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) with dimension_eq
  set joint_observable_filtration : ℕ → ℝ := fun m => Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).b m ⊓ ⨅ i : Fin (exceptional_projective_points P).card,
    (residue_point_subspace P 𝔟 y R ((exceptional_projective_points P).equivFin.symm i).1).exi_108
      (induced_rectangular_matrix (projective_point_matrix ((exceptional_projective_points P).equivFin.symm i).1) (2 * R) m)) with dimension_eq_1
  have hQ := 𝔟.tendsto_finite_rank_measure_1 (k := 1) (fun _ => projective_point_matrix OnePoint.infty) (fun _ => h_ne_zero_250 _)
    (fun v w hvw => absurd (Subsingleton.elim v w) hvw) (fun _ => 2 * R) (fun _ => exists_common_integral_basis y R)
  have hK := (restrict_model P 𝔟).tendsto_finite_rank_measure_1 (fun i => projective_point_matrix ((exceptional_projective_points P).equivFin.symm i).1) (fun _ => h_loc_10199 _)
    (Ari_102.PrimeLocalAnalysis.projective_minor_eq (exceptional_projective_points P)) (fun _ => 2 * R)
    (fun i => residue_point_subspace P 𝔟 y R ((exceptional_projective_points P).equivFin.symm i).1)
  have hS1 : ∑ _v : Fin 1, 2 * R = 2 * R := by simp
  have hQ' : Filter.Tendsto (fun e => constraint_indicator_product (e + 2 * R) - Fin_101.eta_100 (M := A.M) (𝔟.b e)) Filter.atTop
      (nhds (Fin_101.eta_100 (M := A.M) (𝔟.exists_glued_residue_data (projective_point_matrix OnePoint.infty) (2 * R) ⊓ exists_common_integral_basis y R))) := by
    have h1 : Filter.Tendsto (fun e => constraint_indicator_product (e + ∑ _v : Fin 1, 2 * R) - Fin_101.eta_100 (M := A.M) (𝔟.b e)) Filter.atTop
        (nhds (∑ _v : Fin 1, Fin_101.eta_100 (M := A.M) (𝔟.exists_glued_residue_data (projective_point_matrix OnePoint.infty) (2 * R) ⊓ exists_common_integral_basis y R))) := hQ
    rw [hS1, Fin.sum_univ_one] at h1
    exact h1
  set K' := P * (2 * R) with hK'
  have h_le_1872 : ∑ _i : Fin (exceptional_projective_points P).card, 2 * R = K' + 2 * R := sum_const_projective_points P R
  have hK2 : Filter.Tendsto (fun e => joint_observable_filtration (e + (K' + 2 * R)) - Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).b e))
      Filter.atTop (nhds ((restrict_model P 𝔟).matrix_action_weight (projective_point_matrix OnePoint.infty) (A.map_105 P y) R + R * 𝔟.exi_111 +
        ∑ v : ZMod P, (2 * R * 𝔟.exi_111 - valuation_pow_degree_le_of_total_degree_le P 𝔟 v (2 * R)))) := by
    have h2 : Filter.Tendsto (fun e => joint_observable_filtration (e + ∑ _i : Fin (exceptional_projective_points P).card, 2 * R) -
        Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).b e)) Filter.atTop
        (nhds (∑ i : Fin (exceptional_projective_points P).card, Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).exists_glued_residue_data
          (projective_point_matrix ((exceptional_projective_points P).equivFin.symm i).1) (2 * R) ⊓
            residue_point_subspace P 𝔟 y R ((exceptional_projective_points P).equivFin.symm i).1))) := hK
    rw [h_le_1872, sum_projective_ratio_multiplier_bound P h y R] at h2
    exact h2
  have hA := hQ'.comp (Filter.tendsto_add_atTop_nat K')
  have hB := h.tendsto_of_controlled_product.comp (Filter.tendsto_add_atTop_nat K')
  have hD : Filter.Tendsto (fun e : ℕ => (e : ℝ) * 𝔟.exi_111 - Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).b e))
      Filter.atTop (nhds (restrict_model P 𝔟).coefficient_bound_of_algebraic_independence) := by
    have := hfd.tendsto_of_controlled_product
    rwa [hrk] at this
  have hle : ∀ e : ℕ, ((fun e => constraint_indicator_product (e + 2 * R) - Fin_101.eta_100 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e -
      ((fun e : ℕ => (e : ℝ) * 𝔟.exi_111 - Fin_101.eta_100 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e + K' * 𝔟.exi_111 ≤
      (joint_observable_filtration (e + (K' + 2 * R)) - Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).b e)) -
        ((e : ℝ) * 𝔟.exi_111 - Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).b e)) := by
    intro e
    simp only [Function.comp]
    have hm : e + K' + 2 * R = e + (K' + 2 * R) := by omega
    have h12 : constraint_indicator_product (e + (K' + 2 * R)) ≤ joint_observable_filtration (e + (K' + 2 * R)) := by
      simp only [dimension_eq, dimension_eq_1, iInf_const]
      exact projective_ratio_multiplier_bound P h y R _
    rw [hm]
    push_cast
    linarith
  have hlim := le_of_tendsto_of_tendsto' ((hA.sub hB).add_const ((K' : ℝ) * 𝔟.exi_111)) (hK2.sub hD) hle
  have hc : Fin_101.eta_100 (M := A.M) (𝔟.exists_glued_residue_data (projective_point_matrix OnePoint.infty) (2 * R) ⊓ exists_common_integral_basis y R) =
      𝔟.matrix_action_weight (projective_point_matrix OnePoint.infty) y R + R * 𝔟.exi_111 := by
    rw [SaturatedSiegelFamilyData.matrix_action_weight]; ring
  rw [hc] at hlim
  have hsum : ∑ v : ZMod P, (2 * R * 𝔟.exi_111 - valuation_pow_degree_le_of_total_degree_le P 𝔟 v (2 * R)) =
      (K' : ℝ) * 𝔟.exi_111 - ∑ v : ZMod P, valuation_pow_degree_le_of_total_degree_le P 𝔟 v (2 * R) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hK']
    push_cast
    ring
  rw [hsum] at hlim
  linarith

theorem valuation_sum_le_bilinear_form {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) (q : ℕ)
    {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) :
    𝔟.matrix_action_weight (projective_point_matrix OnePoint.infty) y R - 𝔟.coefficient_bound_of_algebraic_independence + ∑ v : ZMod P, valuation_pow_degree_le_of_total_degree_le P 𝔟 v q ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((restrict_model P 𝔟).exi_113 p)) (A.map_105 P y) := by
  obtain ⟨hfd, -, -, -⟩ := model_transform_bounds P h
  set R' := max R q with hR'
  have hyR : is_bounded_integral_filtration y R' := hy.mono (le_max_left _ _)
  have hlo_123 : is_bounded_integral_filtration (A.map_105 P y) R' := DenseRationalPlaceSystem.bounded_filtration_map_residue P hyR
  have h_ne_zero_250 : (projective_point_matrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have h_loc_10199 : (projective_point_matrix (OnePoint.infty : OnePoint (prime_field_alg_closure P))).det ≠ 0 := by
    rw [det_projective_point_matrix]; exact one_ne_zero
  have hc : 𝔟.matrix_action_weight (projective_point_matrix OnePoint.infty) y R = 𝔟.matrix_action_weight (projective_point_matrix OnePoint.infty) y R' := by
    rw [← SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration h_ne_zero_250 𝔟 hy, SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration h_ne_zero_250 𝔟 hyR]
  have h_loc_11950 : ∑ v : ZMod P, valuation_pow_degree_le_of_total_degree_le P 𝔟 v q ≤ ∑ v : ZMod P, valuation_pow_degree_le_of_total_degree_le P 𝔟 v (2 * R') :=
    Finset.sum_le_sum fun v _ => valuation_exponent_mono P h v (by omega)
  have key := infty_projection_weight_estimate P h y R'
  let D : Data_1 (A.res P).M 1 :=
    { g := fun _ => projective_point_matrix OnePoint.infty
      det := fun _ => h_loc_10199
      exists_uniform_weight_relation := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => A.map_105 P y
      R := fun _ => R'
      int := fun _ => hlo_123 }
  have hD := D.model_fiber_comparison hfd hp
  rw [fiber_eq_at_nonzero D p hp] at hD
  have exists_weighted_homogeneous_monic_relation : D.model_configuration_size (restrict_model P 𝔟) =
      (restrict_model P 𝔟).matrix_action_weight (projective_point_matrix OnePoint.infty) (A.map_105 P y) R' - (restrict_model P 𝔟).coefficient_bound_of_algebraic_independence := by
    simp [Data_1.model_configuration_size, D]
  rw [exists_weighted_homogeneous_monic_relation] at hD
  linarith

end com_125
