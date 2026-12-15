module
public import P.FieldRangeLeOfRatiosGenerate_M29038
public import P.ScalarFiberConditions_M61046
public import P.MatrixFactorZero_M63174
public import P.SiegelUniformizationMinor_M92525
public import P.RecursiveWeightProjectionEq_M69342
public import P.RecoverScaledCoordinate_M59830
public import P.SignOrderOfOpen_M39321
public import P.ResidueFamilyCompatibility_M83686
public import P.NonnegativeFamilyBoundSmul_M13290
public import P.UniformizationRowSum_M79874
public import P.EvenThetaResidueMatrix_M04166
public import P.AuxiliaryPolynomialBoundsPow_M95040
public import P.ExistsDisjointReindexing_M63296
public import P.ReduceLieEquation_M12329

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

namespace PrimeIndexSampling

omit [W.IsDense] in
theorem siegel_uniformization_minor (ι : ℕ ↪ ℕ) (m r : ℕ) :
    siegel_uniformization_1 (fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω) := by
  have h := uniformization_of_basis_images (p := p) (ι := ι) (1 : fib_100 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
      fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [derivation_minor_term]
    rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rwa [e] at h

theorem equivariant_prime_affine_relation [NeZero p] {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ ima_100 p) {lam : ℝ≥0} (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
    {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition (m + 1) c) {η : scalar_extension_condition_1 p W.M}
    (hη : PrimeIntegration.ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) :
    FixedResidueParameters S (m + 1) U (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 c η := by
  obtain ⟨hcon, hlo_133, h_loc_6445, hfix, hpos, hneg⟩ := PrimeIntegration.affine_level_approximation S ι hφ hU hUI ok hξ hX hc hη
  have hinf := PrimeIntegration.affine_level_error_bound S ι hφ hU hUI ok hξ hX hc hη
  have szp_100 := PrimeIntegration.witt_lift_coefficient_extension S ι hφ hU hUI ok hξ hX hc hη
  have h0 : marked_geometric_fiber.field_range_le_of_ratios_generate p (some (0 : ℤ)) = ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    simp [marked_geometric_fiber.field_range_le_of_ratios_generate, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, exists_intermediate_field_with_indep_generators]
  refine ⟨hη.frobenius_scaling_of_admissible, hfix, hpos, hneg, h_loc_6445, fun y hy hg => ?_, fun hg => ?_, fun hf => (hinf hf).1,
    fun hf => (hinf hf).2.1, fun hf => (hinf hf).2.2.1, fun hf => (hinf hf).2.2.2, fun hi => (szp_100 hi).1,
    fun hi => (szp_100 hi).2⟩
  · rw [h0]
    exact hcon y hy hg
  · rw [h0]
    exact hlo_133 hg

end PrimeIndexSampling

theorem exists_integer_filtration (hW : com_125.pri_102) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ ima_100 p) {lam : ℝ≥0}
    (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (hn : 1 ≤ n) :
    ∃ η : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → scalar_extension_condition_1 p W.M,
      (∀ v₀ c, coefficient_level_condition n c → FixedResidueParameters S n U Z v₀ c (η v₀ c)) ∧
      ∀ v₀ c h_arg_9546 c', coefficient_level_condition n c → coefficient_level_condition n c' → prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c' U) →
        matrix_family_bilinear_form (η v₀ c) (η h_arg_9546 c') = sign_order_distance p n (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c' U) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ι⟩ : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.indexed_lift_measure_bound hU hUI ok m ι
  obtain ⟨ξ, hξ⟩ := ExtendedRiemannHypothesis_1.PrimeReduction_3.even_theta_residue_matrix p W D S U lam m hU hUI ok
  have hN : ∀ c : Fin (r + 1) → ℕ → ℝ≥0, ∃ η : scalar_extension_condition_1 p W.M,
      coefficient_level_condition (m + 1) c → PrimeIntegration.ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η := by
    intro c
    by_cases hc : coefficient_level_condition (m + 1) c
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · obtain ⟨η, h⟩ := PrimeProductMeasure.exists_witt_lift_parameter S ι hφ hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
      · obtain ⟨η, h⟩ := PrimeIntegration.witt_lift_open_interval_bound S ι hφ hr hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
    · exact ⟨TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ 0, fun h => absurd h hc⟩
  choose h_loc_230 parameter_pos_1 using hN
  have hL := PrimeIndexSampling.siegel_uniformization_minor (p := p) ι m r
  have hG : ∀ v₀ : ℤ, ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (fun ω α => derivation_minor_term (m := m) ι r α ω) =
      fun ω => exists_unique_power_series_lift (v₀ : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v₀ => PrimeLocalAnalysis.PrimeIndexedMeasures.exists_disjoint_reindexing hL (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)
  choose g hg using hG
  refine ⟨fun v₀ c => TranscendentalParameter.exists_polynomial_mobius_transform (PrimeIntegration.padic_invertible_matrix (-(v₀ : padic_matrix_set_transform p)))
      (TranscendentalParameter.hom (W.act.hom (g v₀)) (W.ratio_multiplier_eq (g v₀) Unit) (h_loc_230 c)), fun v₀ c hc => ?_,
    fun v₀ c h_arg_9546 c' hc hc' hi => ?_⟩
  · exact PrimeIntegration.prime_measure_open_level_bound S hW hU hUI int_109 hc
      (PrimeIntegration.coefficient_level_measure_estimate S hU.measurableSet hUI hL (hg v₀) hc (PrimeIndexSampling.equivariant_prime_affine_relation S hU hUI ok ι hφ hξ hX hc (parameter_pos_1 c hc)))
  · exact PrimeIntegration.witt_lift_family_comparison S ι hφ hU hUI ok hξ hX hc hc' hi (parameter_pos_1 c hc) (parameter_pos_1 c' hc') int_109 (hg v₀) (hg h_arg_9546)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
