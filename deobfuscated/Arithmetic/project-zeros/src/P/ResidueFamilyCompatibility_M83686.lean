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

namespace ProjectiveMeasure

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

end ProjectiveMeasure

open ProjectiveMeasure

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem witt_lift_family_comparison (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {a a' : Fin (r + 1) → ℕ → ℝ≥0} (ha : coefficient_level_condition (m + 1) a) (ha' : coefficient_level_condition (m + 1) a') (h_arg_4957 : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero a' U))
    {η η' : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ a η)
    (complex_coordinates : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ a' η')
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1))} (int_109 : siegel_uniformization_1 Z) {g g' : residue_coordinate_space} {v₀ h_arg_9546 : ℤ}
    (hg : prime_power_lift_condition_reindex g (fun ω α => derivation_minor_term (m := m) ι r α ω) = fun ω => exists_unique_power_series_lift (v₀ : ZMod (p ^ (m + 1))) (Z ω))
    (hg' : prime_power_lift_condition_reindex g' (fun ω α => derivation_minor_term (m := m) ι r α ω) = fun ω => exists_unique_power_series_lift (h_arg_9546 : ZMod (p ^ (m + 1))) (Z ω)) :
    matrix_family_bilinear_form (TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (-(v₀ : padic_matrix_set_transform p))) (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η))
             (TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (-(h_arg_9546 : padic_matrix_set_transform p))) (TranscendentalParameter.hom (W.act.hom g') (W.ratio_multiplier_eq g' Unit) η')) =
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero a U) (eq_zero_of_forall_lie_eq_zero a' U) := by
  have hunif := ProjectiveMeasure.residue_family_compatibility (p := p) (m := m) (r := r) ι
  have hZ' : siegel_uniformization_1 fun ω α => (fun (α : Fin (r + 1)) ω => Z ω α) α ω := int_109
  have double_le_scaled_pow : ∀ v : ℤ, siegel_uniformization_1 fun ω α => ∑ β, ((scalar_step_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) *
      (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
    intro v
    have e : (fun ω α => ∑ β, ((scalar_step_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) *
        (fun (α : Fin (r + 1)) ω => Z ω α) β ω) = fun ω => exists_unique_power_series_lift (v : ZMod (p ^ (m + 1))) (Z ω) := by
      funext ω α
      exact (ProjectiveMeasure.power_series_lift_eq_matrix v (Z ω) α).symm
    rw [e]
    exact witt_coefficient_submodule_membership.uniformization_int_smul int_109 _
  have key : ∀ {b : Fin (r + 1) → ℕ → ℝ≥0} {ζ : scalar_extension_condition_1 p W.M}, ScalarFiberConditions S ι hφ (X := X) (U := U) ξ b ζ →
      ∀ {k : residue_coordinate_space} {v : ℤ}, prime_power_lift_condition_reindex k (fun ω α => derivation_minor_term (m := m) ι r α ω) =
        (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ (m + 1))) (Z ω)) →
      ∀ t : padic_matrix_set_transform p, t + -(v : padic_matrix_set_transform p) ≠ 0 → t + -(v : padic_matrix_set_transform p) ≠ 1 →
      (TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (-(v : padic_matrix_set_transform p))) (TranscendentalParameter.hom (W.act.hom k) (W.ratio_multiplier_eq k Unit) ζ)).exi_113 (t : OnePoint (padic_matrix_set_transform p)) =
        ξ (fun (α : Fin (r + 1)) ω => Z ω α)
          (scalar_step_matrix r (WittVector.teichmuller p (t + -(v : padic_matrix_set_transform p)) + ((v : ℤ) : witt_vector_ring p))) (exi_102 (m + 1) b) := by
    intro b ζ hζ k v hk t h_ne_zero_207 hne1
    have hL : (fun α => prime_power_lift_condition_reindex k (derivation_minor_term (m := m) ι r α)) =
        fun α ω => ∑ β, ((scalar_step_matrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
      funext α ω
      have h1 := congrFun (congrFun hk ω) α
      exact h1.trans (ProjectiveMeasure.power_series_lift_eq_matrix v (Z ω) α)
    rw [TranscendentalParameter.finite_fiber_matrix_action, ProjectiveMeasure.translation_smul_coe, TranscendentalParameter.hom_apply_fiber]
    have e1 := hζ.fib (Units.mk0 (t + -(v : padic_matrix_set_transform p)) h_ne_zero_207) hne1
    simp only [Units.val_mk0] at e1
    rw [e1]
    change k • ξ (derivation_minor_term ι r) (scalar_step_matrix r (WittVector.teichmuller p (t + -(v : padic_matrix_set_transform p)))) (exi_102 (m + 1) b) = _
    rw [hξ.2.modular_action_equivariance _ _ _ _ hunif (ProjectiveMeasure.scalar_step_lifted_basis _), hL,
      hξ.2.pull (fun (α : Fin (r + 1)) ω => Z ω α) (scalar_step_matrix r v)
        (scalar_step_matrix r (WittVector.teichmuller p (t + -(v : padic_matrix_set_transform p)))) _ hZ' (double_le_scaled_pow v) (ProjectiveMeasure.scalar_step_lifted_basis _),
      ProjectiveMeasure.map_scalar_step_matrix, matrix_family_mul]
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  have exi_115 : ∀ᶠ s in Filter.cofinite,
      matrix_family_bilinear_form ((TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (-(v₀ : padic_matrix_set_transform p))) (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η)).exi_113 s)
        ((TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (-(h_arg_9546 : padic_matrix_set_transform p))) (TranscendentalParameter.hom (W.act.hom g') (W.ratio_multiplier_eq g' Unit) η')).exi_113 s) =
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero a U) (eq_zero_of_forall_lie_eq_zero a' U) := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((v₀ : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)),
      (((v₀ : padic_matrix_set_transform p) + 1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((h_arg_9546 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)),
      (((h_arg_9546 : padic_matrix_set_transform p) + 1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))} : Set (OnePoint (padic_matrix_set_transform p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := hmem
      apply hs
      have a0 : t + -(v₀ : padic_matrix_set_transform p) ≠ 0 := fun h => n0 (by rw [show t = (v₀ : padic_matrix_set_transform p) by linear_combination h])
      have a1 : t + -(v₀ : padic_matrix_set_transform p) ≠ 1 := fun h => n1 (by rw [show t = (v₀ : padic_matrix_set_transform p) + 1 by linear_combination h])
      have exi_122 : t + -(h_arg_9546 : padic_matrix_set_transform p) ≠ 0 := fun h => power_growth_estimate_of_le_pow (by rw [show t = (h_arg_9546 : padic_matrix_set_transform p) by linear_combination h])
      have evr_100 : t + -(h_arg_9546 : padic_matrix_set_transform p) ≠ 1 := fun h => polynomial_bound_by_sixth_power (by rw [show t = (h_arg_9546 : padic_matrix_set_transform p) + 1 by linear_combination h])
      have hx : (WittVector.teichmuller p (t + -(h_arg_9546 : padic_matrix_set_transform p)) + ((h_arg_9546 : ℤ) : witt_vector_ring p)).coeff 0 =
          (WittVector.teichmuller p (t + -(v₀ : padic_matrix_set_transform p)) + ((v₀ : ℤ) : witt_vector_ring p)).coeff 0 := by
        rw [ProjectiveMeasure.witt_coeff_zero_eq_teichmuller, ProjectiveMeasure.witt_coeff_zero_eq_teichmuller, neg_add_cancel_right, neg_add_cancel_right]
      rw [key hη hg t a0 a1, key complex_coordinates hg' t exi_122 evr_100, witt_coordinate_congr S hU hUI ok hξ ha' h_arg_4957 hZ' hx]
      exact witt_coordinate_uniformization S hU hUI ok hξ ha ha' hZ' _
  refine tendsto_nhds_unique (TranscendentalParameter.tendsto_specialized_pairing _ _) ?_
  exact tendsto_const_nhds.congr' (exi_115.mono fun s hs => hs.symm)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
