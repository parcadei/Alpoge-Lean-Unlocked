module
public import P.SignedLevelBlockLift_M87529
public import P.FieldRangeLeOfRatiosGenerate_M29038
public import P.DistSmulAutomorphism_M16781
public import P.BoxGluingCoordinate_M27275
public import P.NonnegativeFamilyBoundSmul_M30762
public import P.WeightedMatrixConditionZero_M29295
public import P.ExistsBoundAfterMatrixMap_M75375

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

def padic_invertible_matrix (v : padic_matrix_set_transform p) : GL (Fin 2) (padic_matrix_set_transform p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two_of])

def measure_of_coefficients (c : Fin (r + 1) → ℕ → ℝ≥0) : W.M.F := theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term ι r α ω) 1

structure ScalarFiberConditions (ξ : local_measure_index W (m + 1)) (c : Fin (r + 1) → ℕ → ℝ≥0) (η : scalar_extension_condition_1 p W.M) : Prop where
  frobenius_scaling_of_admissible : η.transcendental_parameter_condition
  fib : ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 →
    η.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = ξ (derivation_minor_term ι r) (scalar_step_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p))) (exi_102 (m + 1) c)
  uniform_points_of_component_cover : TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (indexed_signed_level_realization hφ (X := X) r).up η =
    -matrix_family_bilinear_form (indexed_signed_level_realization hφ (X := X) r).exi_145 (measure_of_coefficients (U := U) (m := m) S ι c)
  recursive_weight_step : TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (indexed_signed_level_realization hφ (X := X) r).exi_145 η = -matrix_family_bilinear_form (indexed_signed_level_realization hφ (X := X) r).up (measure_of_coefficients (U := U) (m := m) S ι c)
  dg : η.coefficient_bound_of_algebraic_independence ≤ -matrix_family_bilinear_form (indexed_signed_level_realization hφ (X := X) r).up (measure_of_coefficients (U := U) (m := m) S ι c) - matrix_family_bilinear_form (indexed_signed_level_realization hφ (X := X) r).exi_145 (measure_of_coefficients (U := U) (m := m) S ι c)

theorem witt_lift_open_interval_bound (hr : 1 ≤ r) (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c) :
    ∃ η : scalar_extension_condition_1 p W.M, ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η := by
  have hκ : 0 < pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := ok.pos
  have h1 : (finite_integer_weights r) 1 = 1 := by
    unfold finite_integer_weights
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hk : -finite_integer_weights r ≠ 0 := by
    intro h
    have h' := congrArg (fun f : ℕ →₀ ℤ => f 1) h
    simp [Finsupp.neg_apply, h1] at h'
  have hat : ∀ a, (indexed_signed_level_realization hφ (X := X) r).up.exists_computable_theta_level {a} = 0 := fun a => by
    show (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-finite_integer_weights r)).up).exists_computable_theta_level {a} = 0
    rw [Fin_101.map_preserves_theta_level]
    exact ExtendedRiemannHypothesis_1.PrimeMeasureTheory.slice_measure_singleton_zero X hκ hk a
  obtain ⟨h_le_634, h_loc_1758⟩ := PrimeDensity_5.signed_level_realization_apply_1 S ι hφ (r := r) hU hUI ok hX
  obtain ⟨η, hfin, hlo_133, h0, hinf, con_105⟩ := ExtendedRiemannHypothesis_1.PrimeMeasureTheory.padic_unit_family_estimate (N := indexed_signed_level_realization hφ (X := X) r) hat h_le_634 h_loc_1758
    (PrimeDensity_5.derivation_minor_projection_eq_zero S ι hU hUI hc) (PrimeDensity_5.signed_level_realization_spec S ι hφ hU hUI ok hX hc)
    (fun s => ξ (derivation_minor_term ι r) (scalar_step_matrix r (WittVector.teichmuller p s)) (exi_102 (m + 1) c))
    (fun s => witt_lift_affine_relation S ι hφ hU hUI ok hξ hX hc s)
  exact ⟨η, hfin, fun s hs => hlo_133 s (Units.ne_zero s) hs, h0, hinf, con_105⟩

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
