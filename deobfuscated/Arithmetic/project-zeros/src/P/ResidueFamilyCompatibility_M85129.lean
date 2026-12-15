module
public import P.ScalarFiberConditions_M61046
public import P.LieWordBoundOfInjectiveSumElim_M28524
public import P.UniformizationRowSum_M79874
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import P.ReduceLieEquation_M12329
import P.ExistsValuationComparisonFamily_M93186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

namespace ProjectionMeasure

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem residue_family_compatibility : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω := by
  have h := uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
      fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [derivation_minor_term]
    rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rwa [e] at h

omit [NeZero p] in
theorem scalar_step_lifted_basis (x : witt_vector_ring p) : IntegralDifferentialBasis (scalar_step_matrix r x) := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix (scalar_step_matrix r x)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, det_elementary_matrix_1, map_one]
    exact isUnit_one
  exact Matrix.linearIndependent_rows_of_isUnit unit

omit [NeZero p] in
theorem map_scalar_step_matrix (v : ℤ) : (scalar_step_matrix r v).map (Int.cast : ℤ → witt_vector_ring p) = scalar_step_matrix r (v : witt_vector_ring p) := by
  ext i l
  simp [scalar_step_matrix, Matrix.map_apply]

omit [Fact p.Prime] [NeZero p] in
theorem power_series_lift_eq_matrix {n : ℕ} (v : ℤ) (Z : Fin (r + 1) → ZMod (p ^ n)) (α : Fin (r + 1)) :
    exists_unique_power_series_lift (v : ZMod (p ^ n)) Z α = ∑ β, ((scalar_step_matrix r v α β : ℤ) : ZMod (p ^ n)) * Z β := by
  simp [exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix]

omit [NeZero p] in
theorem witt_coeff_zero_eq_teichmuller (s : padic_matrix_set_transform p) (v : ℤ) :
    (WittVector.teichmuller p s + ((v : ℤ) : witt_vector_ring p)).coeff 0 =
      (WittVector.teichmuller p (s + (v : padic_matrix_set_transform p))).coeff 0 := by
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  congr 1
  exact map_intCast (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p)) v

omit [NeZero p] in
theorem translation_smul_coe [DecidableEq (padic_matrix_set_transform p)] (v s : padic_matrix_set_transform p) :
    padic_invertible_matrix v • (s : OnePoint (padic_matrix_set_transform p)) = ((s + v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [padic_invertible_matrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

end ProjectionMeasure

open ProjectionMeasure

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem generator_lift_root_eq_witt (hic : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c U)) (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    {η : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) {g : residue_coordinate_space} {v : ℤ}
    (hg : prime_power_lift_condition_reindex g (fun ω α => derivation_minor_term (m := m) ι r α ω) = fun ω => exists_unique_power_series_lift (v : ZMod (p ^ (m + 1))) ((fun ω α => derivation_minor_term (m := m) ι r α ω) ω)) :
    TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η = TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (v : padic_matrix_set_transform p)) η := by
  have hunif := residue_family_compatibility (p := p) (m := m) (r := r) ι
  have e : (fun ω α => ∑ β, ((scalar_step_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * derivation_minor_term (m := m) ι r β ω) =
      fun ω => exists_unique_power_series_lift (v : ZMod (p ^ (m + 1))) (fun α => derivation_minor_term (m := m) ι r α ω) := by
    funext ω α
    rw [power_series_lift_eq_matrix]
  have double_le_scaled_pow : siegel_uniformization_1 fun ω α => ∑ β, ((scalar_step_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * derivation_minor_term (m := m) ι r β ω := by
    rw [e]
    exact witt_coefficient_submodule_membership.uniformization_int_smul hunif _
  have hL : (fun α => prime_power_lift_condition_reindex g (derivation_minor_term (m := m) ι r α)) =
      fun α ω => ∑ β, ((scalar_step_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * derivation_minor_term (m := m) ι r β ω := by
    funext α ω
    have h1 := congrFun (congrFun hg ω) α
    exact h1.trans (congrFun (congrFun e ω) α).symm
  have key : ∀ s : padic_matrix_set_transform p, s ≠ 0 → s ≠ 1 → s + (v : padic_matrix_set_transform p) ≠ 0 → s + (v : padic_matrix_set_transform p) ≠ 1 →
      (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η).exi_113 (s : OnePoint (padic_matrix_set_transform p)) =
        (TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (v : padic_matrix_set_transform p)) η).exi_113 (s : OnePoint (padic_matrix_set_transform p)) := by
    intro s h0 h1 h_loc_23187 h_loc_21736
    rw [TranscendentalParameter.hom_apply_fiber, TranscendentalParameter.finite_fiber_matrix_action, translation_smul_coe]
    have e1 := hη.fib (Units.mk0 s h0) h1
    have e2 := hη.fib (Units.mk0 (s + (v : padic_matrix_set_transform p)) h_loc_23187) h_loc_21736
    simp only [Units.val_mk0] at e1 e2
    rw [e1, e2]
    change g • ξ (derivation_minor_term ι r) (scalar_step_matrix r (WittVector.teichmuller p s)) (exi_102 (m + 1) c) = _
    rw [hξ.2.modular_action_equivariance _ _ _ _ hunif (scalar_step_lifted_basis _), hL,
      hξ.2.pull (derivation_minor_term ι r) (scalar_step_matrix r v) (scalar_step_matrix r (WittVector.teichmuller p s)) _ hunif double_le_scaled_pow (scalar_step_lifted_basis _),
      map_scalar_step_matrix, matrix_family_mul]
    exact witt_coordinate_congr S hU hUI ok hξ hc hic hunif (witt_coeff_zero_eq_teichmuller s v)
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  set h_loc_10258 := TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η with h_loc_13027
  set h_loc_41 := TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (v : padic_matrix_set_transform p)) η with h_loc_22405
  have exi_115 : ∀ᶠ s in Filter.cofinite, h_loc_10258.exi_113 s = h_loc_41.exi_113 s := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)),
      ((-(v : padic_matrix_set_transform p) : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 - (v : padic_matrix_set_transform p) : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))} :
        Set (OnePoint (padic_matrix_set_transform p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := hmem
      refine hs (key t (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])) (fun h => power_growth_estimate_of_le_pow ?_) (fun h => polynomial_bound_by_sixth_power ?_))
      · rw [eq_neg_of_add_eq_zero_left h]
      · rw [eq_sub_of_add_eq h]
  have h_loc_5274 : matrix_family_bilinear_form h_loc_10258 h_loc_41 = matrix_family_bilinear_form h_loc_10258 h_loc_10258 :=
    tendsto_nhds_unique (TranscendentalParameter.tendsto_specialized_pairing (ξ := h_loc_10258) (η := h_loc_41))
      ((TranscendentalParameter.tendsto_specialized_pairing (ξ := h_loc_10258) (η := h_loc_10258)).congr' (exi_115.mono fun s hs => by
        show matrix_family_bilinear_form (h_loc_10258.exi_113 s) (h_loc_10258.exi_113 s) = matrix_family_bilinear_form (h_loc_10258.exi_113 s) (h_loc_41.exi_113 s)
        rw [hs]))
  have h_loc_5346 : matrix_family_bilinear_form h_loc_10258 h_loc_41 = matrix_family_bilinear_form h_loc_41 h_loc_41 :=
    tendsto_nhds_unique (TranscendentalParameter.tendsto_specialized_pairing (ξ := h_loc_10258) (η := h_loc_41))
      ((TranscendentalParameter.tendsto_specialized_pairing (ξ := h_loc_41) (η := h_loc_41)).congr' (exi_115.mono fun s hs => by
        show matrix_family_bilinear_form (h_loc_41.exi_113 s) (h_loc_41.exi_113 s) = matrix_family_bilinear_form (h_loc_10258.exi_113 s) (h_loc_41.exi_113 s)
        rw [hs]))
  have hd : dist h_loc_10258 h_loc_41 ^ 2 = 0 := by
    rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq]
    linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
