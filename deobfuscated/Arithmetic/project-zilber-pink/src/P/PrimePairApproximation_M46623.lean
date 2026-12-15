module
public import P.InvariantPairApproximation_M30483
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.CardCoordinateExtension_M32419
public import P.UniformizationOfEncodingBounds_M73993
public import P.PairedIntegralEqWeightIntegral_M81353
public import P.FinsetSumMemCone_M52545

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.PrimeLocalAnalysis.ResidueSums com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_residue_auxiliary_space (w : FlatUltrafilterModel L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : characteristic_locus → ZMod ((P : ℕ) ^ n))
      (Q : characteristic_locus → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → mem_of_coordinate_extension w.D q),
      Function.Injective dec ∧ siegel_uniformization_1 (exi_114 E Q) ∧
        w.prime_power_lift_condition_1 P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.conjugate_integer_family β X) ∧
        thi_100 (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  let log_104 : ∀ Γ : Type, Γ ≃ (Unit → Γ) := fun Γ =>
    { toFun := fun x _ => x, invFun := fun g => g (), left_inv := fun _ => rfl,
      right_inv := fun g => funext fun u => by cases u; rfl }
  have h_loc_20584 : siegel_uniformization_1 (fun o (_ : Unit) => X o) := siegel_uniformization_comp_equiv hX (log_104 _)
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, h_loc_10644, hU, -, hpr⟩ :=
    uniformization_of_indep_local w (β := β) (σ := Unit) (q := fun _ => q) (X := fun _ => X) h_loc_20584 (loc_const ())
      (indep_const_of_loc h_loc_20584.1) hP (n := n) (fun _ => hm)
  have hUp : siegel_uniformization_1 (exi_114 (E ()) (Q ())) := by
    exact siegel_uniformization_comp_equiv hU (Equiv.piUnique fun α : Unit => ZMod ((P : ℕ) ^ n) × Θ α)
  refine ⟨Θ (), hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨siegel_uniformization_fst_of_prod_1 hUp, le_trans (event_functional_mono ?_) (hpr ())⟩,
    hpr ()⟩
  intro o eva_108 heq
  apply eva_108
  show E () o = w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o))
  rw [heq, h_loc_10644]

theorem injective_decoder_estimate {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ Γ' Θ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Θ] [DecidableEq Θ] [Fintype Γ'] [DecidableEq Γ'] (dec : Γ × Θ → Γ') (h_mem_1416 : Function.Injective dec)
    (E : characteristic_locus → Γ) (Q : characteristic_locus → Θ) :
    witt_lift_matrix_condition W (fun o => dec (E o, Q o)) = witt_lift_matrix_condition W (exi_114 E Q) := by
  refine valuation_matrix_eq_of_same_fibers (fun o o' h => ?_) (fun o o' h => ?_)
  · have h' : (E o, Q o) = (E o', Q o') := h
    show dec (E o, Q o) = dec (E o', Q o')
    rw [h']
  · exact h_mem_1416 h

theorem FlatUltrafilterModel.independent_uniform_profile (w : FlatUltrafilterModel L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) {Δ : Type} {Z : characteristic_locus → Δ}
    (h_subset_72 : Indep E Z) : matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) (exi_114 E Z)) (w.exists_derivation_over_algebraic_extension.con_100 P n a E) = com_125.Cone.paired_integrals_eq_diagonal P n a :=
  w.exists_derivation_over_algebraic_extension.independent_uniform_profile P hP ha hE h_subset_72

theorem FlatUltrafilterModel.InvariantPairApproximation.prime_pair_approximation (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (w.conjugate_integer_family β X) →
      dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ≤ sc.e) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ≤ sc.e ∧
      |matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) X) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) - weight_family_integral sc.n a| ≤
        (isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.GermExpressionBound := J.generated_algebra_of_ideal_bounds hP
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have hτ := sc.tau_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have h_le_62 : sc.lo ≤ P := (sc.exists_computable_growth_exponent P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_loc_19448 _
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (le_trans hP0 h_loc_19448) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have height_bound_scaled_monomial := J.hat
  have h_loc_13118 : sc.Y ^ sc.n ≤ sc.τ * q := by
    have hlo_156 : sc.Y ^ sc.n ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
      have : (1 : ℝ) ≤ 10 * (Fintype.card w.D : ℝ) := by linarith
      nlinarith
    linarith
  have h_le_2088 := sc.tau_eq_1
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one adj_101]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have parabolic_lie_automorphism_iff_real : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, _, _, _, E, indexed_auxiliary_polynomial_1, dec, hinj, h_le_784, h_loc_13119, h_loc_14888⟩ := exists_residue_auxiliary_space w (β := β) hSp hX parabolic_lie_automorphism_iff_real
  have h_le_4907 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (⟨h_loc_13119.1, le_trans h_loc_13119.2 h_le_4907⟩), ?_⟩
  have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  have h_loc_4228 : Indep E indexed_auxiliary_polynomial_1 := (uniform_pair_iff.mp h_le_784).2.2
  have h_loc_3572 := w.independent_uniform_profile P h_le_1176 J.concatenate_intervals (siegel_uniformization_fst_of_prod_1 h_le_784) h_loc_4228
  rw [paired_integral_eq_weight_integral w.exists_int_of_linear_tests P J.concatenate_intervals.1 J.supp h_le_62, ← injective_decoder_estimate (w.A.res P) dec hinj E indexed_auxiliary_polynomial_1] at h_loc_3572
  have h_loc_7266 : Loc (fun o => dec (E o, indexed_auxiliary_polynomial_1 o)) := h_le_784.1.comp dec
  have hcard : Real.log (Fintype.card (mem_of_coordinate_extension w.D q)) ≤ sc.T := by
    rw [w.card_coordinate_extension_1]; push_cast; rw [Real.log_pow]; exact J.measure_eq_1
  have h_loc_6784 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ adj_101]; nlinarith
  have h_loc_20398 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_loc_6784 4
  have h_loc_12451 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have h_analytic_41 := dist_le_of_rare_disagreement_1 (w.A.res P) hX.1 h_loc_7266 h_loc_14888 h_loc_12451 hcard
  have pairing_sub_left := approximation_exponent_le_2 hT he he1 (by positivity) (le_trans h_le_4907 h_le_2088)
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at h_loc_3572
  have hnc : isi_100 (c) ≤ isi_100 (J.Y X) + sc.e := by
    have h_loc_16003 := dist_triangle (c) (w.dist_le_of_rare_residue_error P (J.Y X)) 0
    have h_loc_21736 : dist (c) (w.dist_le_of_rare_residue_error P (J.Y X)) ≤ sc.e := by
      have h0 := hQ E ⟨h_loc_13119.1, le_trans h_loc_13119.2 h_le_4907⟩
      rw [← hc] at h0
      exact (dist_comm _ _).le.trans h0
    have hr : isi_100 (w.dist_le_of_rare_residue_error P (J.Y X)) = isi_100 (J.Y X) := (w.projection_preserves_coordinate_and_size hSp (J.Y X)).2
    have hr' : dist (w.dist_le_of_rare_residue_error P (J.Y X)) 0 = isi_100 (J.Y X) := hr
    calc isi_100 (c) = dist (c) 0 := rfl
      _ ≤ dist (c) (w.dist_le_of_rare_residue_error P (J.Y X)) + dist (w.dist_le_of_rare_residue_error P (J.Y X)) 0 := h_loc_16003
      _ ≤ sc.e + isi_100 (J.Y X) := add_le_add h_loc_21736 hr'.le
      _ = isi_100 (J.Y X) + sc.e := add_comm _ _
  have habs := Ari_102.MetricCone.pairing_sub_profile_bound (c) (witt_lift_matrix_condition (w.A.res P) X)
    (witt_lift_matrix_condition (w.A.res P) fun o => dec (E o, indexed_auxiliary_polynomial_1 o))
  rw [matrix_family_pairing_comm (c), matrix_family_pairing_comm (c), h_loc_3572] at habs
  have hdist : dist (witt_lift_matrix_condition (w.A.res P) X) (witt_lift_matrix_condition (w.A.res P) fun o => dec (E o, indexed_auxiliary_polynomial_1 o)) ≤ 4 * sc.e / sc.T := by
    have : 2 * exists_uniform_approximation_exponent ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := h_analytic_41
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have h_loc_4851 : 0 ≤ isi_100 (J.Y X) + sc.e := by have := matrix_norm_nonneg (J.Y X); linarith
  calc _ ≤ isi_100 (c) * dist (witt_lift_matrix_condition (w.A.res P) X)
        (witt_lift_matrix_condition (w.A.res P) fun o => dec (E o, indexed_auxiliary_polynomial_1 o)) := habs
    _ ≤ (isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hdist dist_nonneg h_loc_4851

end com_125.Field.Quantitative_1
