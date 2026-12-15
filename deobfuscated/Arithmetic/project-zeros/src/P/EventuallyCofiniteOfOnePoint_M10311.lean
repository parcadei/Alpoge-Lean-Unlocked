module
public import P.ScalarFiberConditions_M61046
public import P.EqOfSquareCornerBounds_M47320
public import P.IntegralityInvariantUnderModification_M41177
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.PrimeMeasure_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}


omit [NeZero p] in
private theorem eventually_cofinite_of_one_point {P : OnePoint (padic_matrix_set_transform p) → Prop}
    (h : ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 → P ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))} :
    Set (OnePoint (padic_matrix_set_transform p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem witt_lift_coefficient_estimate (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    {η : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) {w : W.M.F}
    (hw : (indexed_signed_level_realization hφ (X := X) r).weighted_witt_matrix_condition w) :
    matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ w) η = matrix_family_bilinear_form w (measure_of_coefficients (U := U) (m := m) S ι c) := by
  classical
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hfix : ∀ (D : ℕ) (t : (padic_matrix_set_transform p)ˣ), unit_action_hom ((indexed_signed_level_realization hφ (X := X) r).tor p D t)⁻¹ • w = w := by
    intro D t
    refine Ari_102.Pri_101.uni_112 fun a => ?_
    rw [← map_inv, Sig_100.tor_fst]
    exact Sig_100.sta_104 (hw a) _
  have h_loc_12328 : ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 →
      matrix_family_bilinear_form w (η.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) = matrix_family_bilinear_form w (measure_of_coefficients (U := U) (m := m) S ι c) := by
    intro s hs
    rw [hη.fib s hs]
    obtain ⟨c', hc'⟩ := witt_lift_affine_relation S ι hφ hU hUI ok hξ hX hc s
    have lim : Tendsto (fun D : ℕ => isi_100 w * (|c'| / (p : ℝ) ^ D * √(Ari_102.paired_integrals_eq_diagonal (W.M.Sub Unit))))
        atTop (𝓝 0) := by
      simpa using ((ExtendedRiemannHypothesis_1.PrimeReduction_3.prime_measure_square_corner_bounds.tendsto_div_qparam_pow p |c'|).mul_const
        (√(Ari_102.paired_integrals_eq_diagonal (W.M.Sub Unit)))).const_mul (isi_100 w)
    have hle : |matrix_family_bilinear_form w (ξ (derivation_minor_term ι r) (scalar_step_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p))) (exi_102 (m + 1) c)) -
        matrix_family_bilinear_form w (measure_of_coefficients (U := U) (m := m) S ι c)| ≤ 0 := by
      refine ge_of_tendsto lim ?_
      filter_upwards [hc'] with D hD
      have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
      have hd := ExtendedRiemannHypothesis_1.PrimeReduction_3.prime_measure_square_corner_bounds.dist_le_of_near_nonneg_pairing (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
      have he : matrix_family_bilinear_form w (measure_of_coefficients (U := U) (m := m) S ι c) =
          matrix_family_bilinear_form w (unit_action_hom ((indexed_signed_level_realization hφ (X := X) r).tor p D (transform_padic_unit D s))⁻¹ • measure_of_coefficients (U := U) (m := m) S ι c) := by
        conv_rhs => rw [← hfix D (transform_padic_unit D s)]
        rw [lattice_automorphism_subgroup.bilinear_form_smul_invariant]
      rw [he]
      refine (pairing_sub_profile_bound _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (matrix_norm_nonneg _))
      rw [dist_comm]
      exact hd
    have h0 := abs_nonpos_iff.mp hle
    linarith
  have exi_115 : ∀ᶠ s in cofinite, matrix_family_bilinear_form ((TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ w : scalar_extension_condition_1 p W.M).exi_113 s) (η.exi_113 s) = matrix_family_bilinear_form w (measure_of_coefficients (U := U) (m := m) S ι c) :=
    eventually_cofinite_of_one_point fun s hs => by rw [TranscendentalParameter.recover_lattice_coordinate]; exact h_loc_12328 s hs
  exact tendsto_nhds_unique (TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ w) η)
    (tendsto_const_nhds.congr' (exi_115.mono fun s h => h.symm))

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.PrimeMeasure_8
