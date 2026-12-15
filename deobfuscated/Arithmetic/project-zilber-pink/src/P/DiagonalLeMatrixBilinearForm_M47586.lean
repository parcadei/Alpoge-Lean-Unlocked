module
public import P.WeightedFiberDistanceBound_M57983
public import P.PairedIntegralEqWeightIntegral_M81353
public import P.HomogeneousFormBound_M62594
public import P.MapFinsetSum_M10057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem uniform_unit_family {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) : siegel_uniformization_1 (fun ω (_ : Unit) => E ω) := by
  obtain ⟨⟨I, hI⟩, hpr⟩ := hE
  refine ⟨⟨I, ?_⟩, fun c => ?_⟩
  · intro x y h
    funext u
    exact hI h
  · have h_loc_4613 : (fun ω => (fun _ : Unit => E ω) = c) = fun ω => E ω = c () := by
      funext ω
      apply propext
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; cases u; exact h
    rw [h_loc_4613, hpr, Fintype.card_fun, Fintype.card_unit, pow_one]

theorem FlatUltrafilterModel.diagonal_le_matrix_bilinear_form (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (B : FilteredNilpotentGenerators) :
    -com_125.Cone.paired_integrals_eq_diagonal P n a ≤ matrix_family_bilinear_form (w.con_100 P n a E) (B.exi_106 (w.A.res P)) := by
  unfold FlatUltrafilterModel.con_100
  rw [dif_pos hP]
  have hneg : B.exi_106 (w.A.res P) = (w.core P).exi_102 (B.exi_106 (w.core P).W') := by
    unfold FilteredNilpotentGenerators.exi_106
    rw [(w.core P).map_smul_residue, map_finite_coordinate_element (w.core P)]
  rw [hneg, ((w.core P).preserves_pairing_and_invariant _ _).1]
  have h := com_125.Cone.homogeneous_form_bound (w.sys P hP) (σ := Unit) (A := fun _ => a) (F := fun ω _ => E ω)
    (fun _ => ha) (uniform_unit_family hE) B
  simpa [com_125.Cone.homogeneous_mem_span_of_degree_gt, prime_power_fiber_scaling_finset_sum] using h

theorem FlatUltrafilterModel.InvariantPairApproximation.residue_error_comparison {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) (B : FilteredNilpotentGenerators) :
    sc.ω.hol_101 sc.e fun P => dist (w.A.map_105 P (J.Y X)) (w.A.map_105 P (B.exi_106 w.A.toNormalizedMeasureAction)) ≤
      sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 + 2 * weight_family_integral sc.n a) := by
  have hN : sc.ω.hol_101 sc.e _ := J.names X hX
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨E, hE⟩ := J.exists_prime_power_lift w hX hP
  have h1 := hQ E hE
  have h_loc_10644 : w.A.map_105 P (B.exi_106 w.A.toNormalizedMeasureAction) = B.exi_106 (w.A.res P) := by
    unfold FilteredNilpotentGenerators.exi_106
    rw [map_to_residue_field_smul, restrict_coordinate_element]
  have hnB : isi_100 (B.exi_106 (w.A.res P)) = isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) := by
    rw [← h_loc_10644]; exact DenseRationalPlaceSystem.integrality_test_map_residue P _
  rw [h_loc_10644]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  have hpos := w.diagonal_le_matrix_bilinear_form P h7 J.concatenate_intervals hE.eventually_norm_sub_fderiv_le_second_variable B
  have h_loc_18941 : com_125.Cone.paired_integrals_eq_diagonal P sc.n a = weight_family_integral sc.n a :=
    paired_integral_eq_weight_integral w.exists_int_of_linear_tests P J.concatenate_intervals.1 J.supp (sc.exists_computable_growth_exponent P hP).1
  rw [h_loc_18941] at hpos
  have hnc : isi_100 (w.con_100 P sc.n a E) ≤ isi_100 (J.Y X) + sc.e := by
    have h_loc_16003 := dist_triangle (w.con_100 P sc.n a E) (w.A.map_105 P (J.Y X)) 0
    have h_loc_21736 : dist (w.con_100 P sc.n a E) (w.A.map_105 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : isi_100 (w.con_100 P sc.n a E) = dist (w.con_100 P sc.n a E) 0 := rfl
    have hr0 : isi_100 (w.A.map_105 P (J.Y X)) = dist (w.A.map_105 P (J.Y X)) 0 := rfl
    have hr : isi_100 (w.A.map_105 P (J.Y X)) = isi_100 (J.Y X) := DenseRationalPlaceSystem.integrality_test_map_residue P _
    linarith
  have hdc : dist (w.con_100 P sc.n a E) (B.exi_106 (w.A.res P)) ≤
      √((isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 + 2 * weight_family_integral sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_symm_integral, hnB]
    have h0 := matrix_norm_nonneg (w.con_100 P sc.n a E)
    nlinarith
  calc dist (w.A.map_105 P (J.Y X)) (B.exi_106 (w.A.res P))
      ≤ dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) + dist (w.con_100 P sc.n a E) (B.exi_106 (w.A.res P)) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 + 2 * weight_family_integral sc.n a) :=
        add_le_add h1 hdc

end com_125
