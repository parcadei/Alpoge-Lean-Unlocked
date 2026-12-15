module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.InvariantPairApproximation_M30483
public import P.DiagonalLeMatrixBilinearForm_M47586

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.diagonal_le_matrix_bilinear_form (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (B : FilteredNilpotentGenerators) :
    -com_125.Cone.paired_integrals_eq_diagonal P n a ≤ matrix_family_bilinear_form (w.exists_derivation_over_algebraic_extension.con_100 P n a E) (B.exi_106 (w.A.res P)) :=
  w.exists_derivation_over_algebraic_extension.diagonal_le_matrix_bilinear_form P hP ha hE B

theorem FlatUltrafilterModel.InvariantPairApproximation.residue_error_comparison {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (B : FilteredNilpotentGenerators) :
    sc.ω.hol_101 sc.e fun P => dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (B.exi_106 w.W)) ≤
      sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.W) ^ 2 + 2 * weight_family_integral sc.n a) := by
  have hN : sc.ω.hol_101 sc.e _ := J.names X hX
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hSp : P ∈ w.GermExpressionBound := J.generated_algebra_of_ideal_bounds (Finset.mem_coe.2 hP)
  obtain ⟨E, h_loc_1940⟩ := w.exists_prime_power_coordinate_pair hSp (n := sc.n) (β := β) hX
  have hE : w.prime_power_lift_condition_1 P sc.n sc.τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) := by
    refine prime_power_lift_condition_1.mono h_loc_1940 ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have h_mem_1963 : ((P : ℝ) ^ sc.n) ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_loc_19448 _
    have height_bound_scaled_monomial := J.hat
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
    have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_1963
    rw [div_le_iff₀ hq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E := ⟨_, rfl⟩
  have h1 : dist (w.dist_le_of_rare_residue_error P (J.Y X)) c ≤ sc.e := by subst hc; exact hQ E hE
  have h_loc_10644 : w.dist_le_of_rare_residue_error P (B.exi_106 w.W) = B.exi_106 (w.A.res P) := by
    unfold FilteredNilpotentGenerators.exi_106
    rw [w.residue_projection_smul_1 hSp, w.finite_coordinate_element_residue hSp]
  have hnB : isi_100 (B.exi_106 (w.A.res P)) = isi_100 (B.exi_106 w.W) := by
    rw [← h_loc_10644]; exact (w.projection_preserves_coordinate_and_size hSp _).2
  rw [h_loc_10644]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  have h_loc_18941 : com_125.Cone.paired_integrals_eq_diagonal P sc.n a = weight_family_integral sc.n a :=
    paired_integral_eq_weight_integral w.exists_int_of_linear_tests P J.concatenate_intervals.1 J.supp (sc.exists_computable_growth_exponent P hP).1
  have hpos : -weight_family_integral sc.n a ≤ matrix_family_bilinear_form c (B.exi_106 (w.A.res P)) := by
    subst hc
    have h := w.diagonal_le_matrix_bilinear_form P h7 J.concatenate_intervals (prime_power_lift_condition_1.eventually_norm_sub_fderiv_le_second_variable hE) B
    rw [h_loc_18941] at h
    exact h
  have hnc : isi_100 c ≤ isi_100 (J.Y X) + sc.e := by
    have h_loc_16003 := dist_triangle c (w.dist_le_of_rare_residue_error P (J.Y X)) 0
    have h_loc_21736 : dist c (w.dist_le_of_rare_residue_error P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : isi_100 c = dist c 0 := rfl
    have hr0 : isi_100 (w.dist_le_of_rare_residue_error P (J.Y X)) = dist (w.dist_le_of_rare_residue_error P (J.Y X)) 0 := rfl
    have hr : isi_100 (w.dist_le_of_rare_residue_error P (J.Y X)) = isi_100 (J.Y X) := (w.projection_preserves_coordinate_and_size hSp _).2
    linarith
  have hdc : dist c (B.exi_106 (w.A.res P)) ≤
      √((isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.W) ^ 2 + 2 * weight_family_integral sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_symm_integral, hnB]
    have h0 := matrix_norm_nonneg c
    nlinarith
  calc dist (w.dist_le_of_rare_residue_error P (J.Y X)) (B.exi_106 (w.A.res P))
      ≤ dist (w.dist_le_of_rare_residue_error P (J.Y X)) c + dist c (B.exi_106 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.W) ^ 2 + 2 * weight_family_integral sc.n a) :=
        add_le_add h1 hdc

end com_125.Field.Quantitative_1
