module

public import P.ConfigurationMapNormalization_M98452
public import P.WeightedFiberDistanceBound_M72929

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.LocalMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem residue_dist_small_exception {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z) :
    sc.ω.hol_101 (1 / 10) fun P => dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤
      sc.e + √((isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + H Z) := by
  obtain ⟨-, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  have hst : ∀ τ, nonnegative_function_family_bound m (a τ) := by
    obtain ⟨-, -, g, -, -, h_mem_1067⟩ := ha
    exact fun τ => (h_mem_1067 τ).1
  obtain ⟨-, -, hM⟩ := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  rw [hn] at hM
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ hM le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.GermExpressionBound := hIn hP
  obtain ⟨E, hE⟩ := ArithmeticVolume_6.residue_value_ne_base hc ha hq hX P hP
  have hle_121 : w.prime_power_approximation_1 P m sc.τ E (fun _ => w.conjugate_integer_family 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by linarith [sc.tau_pos])⟩
  set x := R.pow_100 a q X with hx
  set c : (w.A.res P).M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a i.2) (E i)
    with h_arg_12545
  have h1 : dist (w.dist_le_of_rare_residue_error P x) c ≤ sc.e := hQ E hle_121
  have hpos : 0 ≤ matrix_family_bilinear_form c (witt_lift_matrix_condition (w.A.res P) Z) := by
    classical
    haveI : NeZero ((P : ℕ) ^ m) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [matrix_family_pairing_comm]
    refine le_trans ?_ (Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le _ _ _)
    refine Finset.sum_nonneg fun i _ => ?_
    exact (w.cone_valuation_distance_bound P (hst i.2) (com_125.siegel_uniformization_coordinate_3 (q := fun _ => (P : ℕ) ^ m) (by convert hE.1) i) int_109).trans_eq (matrix_family_pairing_comm _ _)
  rw [w.residue_error_eq_restriction hSp int_109]
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition (w.A.res P) Z) ^ 2 = H Z := local_value_sq_eq int_109
  have hr : isi_100 (w.dist_le_of_rare_residue_error P x) = isi_100 x := (w.projection_preserves_coordinate_and_size hSp x).2
  have hnc : isi_100 c ≤ isi_100 x + sc.e := by
    have h_loc_16003 := dist_triangle c (w.dist_le_of_rare_residue_error P x) 0
    have h_loc_21736 : dist c (w.dist_le_of_rare_residue_error P x) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : isi_100 c = dist c 0 := rfl
    have hr0 : isi_100 (w.dist_le_of_rare_residue_error P x) = dist (w.dist_le_of_rare_residue_error P x) 0 := rfl
    linarith
  have hdc : dist c (witt_lift_matrix_condition (w.A.res P) Z) ≤ √((isi_100 x + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_symm_integral]
    have h0 := matrix_norm_nonneg c
    nlinarith
  calc dist (w.dist_le_of_rare_residue_error P x) (witt_lift_matrix_condition (w.A.res P) Z)
      ≤ dist (w.dist_le_of_rare_residue_error P x) c + dist c (witt_lift_matrix_condition (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((isi_100 x + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.LocalMeasure_2
