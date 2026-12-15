module
public import P.ExistsIterateCloseToConstant_M47972
public import P.ChangeModulus_M63690
public import P.DistResidueMapLe_M30227
public import P.EntropyLeLogCardOfLoc_M03106
public import P.BoundedCoordinateFamilyEstimate_M20407
public import P.SumIteratesEqIterateSum_M44202
public import P.ResidueConditionAddSmul_M34394
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.FiltrationEstimateOfIndep_M65340

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeResidues_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125

theorem bilinear_form_le_residue (w : FlatUltrafilterModel) (P : Nat.Primes) (a b : w.A.M.F) :
    matrix_family_bilinear_form a b ≤ matrix_family_bilinear_form (w.A.map_105 P a) (w.A.map_105 P b) := by
  have h1 := dist_sq_eq_symm_integral a b
  have h2 := dist_sq_eq_symm_integral (w.A.map_105 P a) (w.A.map_105 P b)
  rw [DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue] at h2
  have h3 := w.dist_residue_map_le_1 P a b
  have h4 := dist_nonneg (x := w.A.map_105 P a) (y := w.A.map_105 P b)
  nlinarith

theorem valuation_matrix_residue (w : FlatUltrafilterModel) (P : Nat.Primes) {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) :
    w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) = witt_lift_matrix_condition (w.A.res P) Z :=
  w.A.map_to_residue_field_apply_of_eventual_model P (eventual_residue_model_of_local h)

theorem bounded_parameter_pair_estimate {Y : Type} [MulAction (↥residue_coordinate_space) Y] [MetricSpace Y] [MetricCone Y] [Had_100 Y]
    [IsIsometricSMul (↥residue_coordinate_space) Y] [SMulCommClass (↥residue_coordinate_space) ℝ≥0 Y] {Γ : Type} {Z : characteristic_locus → Γ} {x y : Y}
    (hx : PrimeLocalAnalysis.bou_100 Z x) (hy : PrimeLocalAnalysis.bou_100 Z y) : PrimeLocalAnalysis.bou_100 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box_add, hx g hg, hy g hg]

theorem bounded_parameter_set_smul_nnreal {Y : Type} [MulAction (↥residue_coordinate_space) Y] [MetricSpace Y] [MetricCone Y] [Had_100 Y]
    [IsIsometricSMul (↥residue_coordinate_space) Y] [SMulCommClass (↥residue_coordinate_space) ℝ≥0 Y] {Γ : Type} {Z : characteristic_locus → Γ} {x : Y}
    (hx : PrimeLocalAnalysis.bou_100 Z x) (c : ℝ≥0) : PrimeLocalAnalysis.bou_100 Z (c • x) := by
  intro g hg
  rw [smul_comm g c x, hx g hg]

theorem reindex_inv_reindex_1 {Γ : Type} (g : ↥residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z := by
  funext ω
  simp [prime_power_lift_condition_reindex, Equiv.Perm.inv_def]

theorem indep_of_ne {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j} (h : joint_observable_condition Z)
    {a b : ι} (hab : a ≠ b) : Indep (Z a) (Z b) := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_reindex_disjoint_dependencies
  have h1 := (indep_of_disjoint_supports (hI a) (hI b) (hd hab)).prime_power_lift_condition_reindex g⁻¹
  rwa [reindex_inv_reindex_1, reindex_inv_reindex_1] at h1

theorem trace_siegel_uniformization {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, characteristic_locus → ZMod (q α)} {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P}
    (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) (α : σ) :
    siegel_uniformization_1 (X α) ∧ siegel_uniformization_1 (residue_coordinate_2 DifferentialHeightData α) ∧ Indep (X α) (residue_coordinate_2 DifferentialHeightData α) := by
  obtain ⟨hX, hW, hi⟩ := uniform_pair_iff.mp h_le_2645
  have h_cont_42 : siegel_uniformization_1 fun ω β => residue_coordinate_2 DifferentialHeightData β ω :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hW (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P)
  refine ⟨(joint_iff_marginals_and_independence.mp hX).1 α, (joint_iff_marginals_and_independence.mp h_cont_42).1 α, hi.mono (fun ω ω' h => congrFun h α) ?_⟩
  intro ω ω' h
  funext k
  simp only [residue_coordinate_2, h]

theorem uniformization_joint_trace {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, characteristic_locus → ZMod (q α)} {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P}
    (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) (α : σ) :
    siegel_uniformization_1 (fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k) ∧
      Indep (X α) (fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k) := by
  obtain ⟨_, h_analytic_53, hi⟩ := trace_siegel_uniformization h_le_2645 α
  have h := Indep.finite_polynomial_system_estimate h_analytic_53 hi.symm fun x => Equiv.addLeft (fun _ : Fin n => (((x.val : ℕ) : ℤ) : ZMod P))
  exact ⟨h.1, h.2.symm⟩

variable (w : FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

omit [∀ α, NeZero (v α)] in
theorem equivariant_observable_at (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, characteristic_locus → ZMod (q α)}
    {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) (β : σ) :
    PrimeLocalAnalysis.bou_100 (exi_114 (X β) (residue_coordinate_2 DifferentialHeightData β)) (modular_coordinate_transform w Ω v S X DifferentialHeightData β) := by
  obtain ⟨h_le_6741, h_le_6269, _⟩ := trace_siegel_uniformization h_le_2645 β
  have hB1 : observable_relation (X β) (exi_114 (X β) (residue_coordinate_2 DifferentialHeightData β)) := fun ω ω' h => congrArg Prod.fst h
  have submodule_independence : observable_relation (residue_coordinate_2 DifferentialHeightData β) (exi_114 (X β) (residue_coordinate_2 DifferentialHeightData β)) := fun ω ω' h => congrArg Prod.snd h
  have finite_module_eq : observable_relation (change_modulus_1 (Ω β) (v β) (X β)) (exi_114 (X β) (residue_coordinate_2 DifferentialHeightData β)) := fun ω ω' h => by
    have h1 : X β ω = X β ω' := congrArg Prod.fst h
    simp only [change_modulus_1, h1]
  refine bounded_parameter_pair_estimate (bounded_parameter_pair_estimate (((hS β).exists_base_coordinates_of_galois_stable_line h_le_6741).mono hB1) (bounded_parameter_set_smul_nnreal ((bounded_parameter_set_of_loc ?_).mono finite_module_eq) _))
    ((bounded_parameter_set_of_loc h_le_6269.1).mono submodule_independence)
  exact h_le_6741.1.smooth_curve_pair_function fun ω ω' h => by simp only [change_modulus_1, h]

omit [∀ α, NeZero (v α)] in
theorem uniformization_trace_coordinate (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    {X : ∀ α, characteristic_locus → ZMod (q α)} {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P}
    (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) (α : σ) {Γ : Type} {Z : characteristic_locus → Γ}
    (int_109 : observable_relation Z (exi_114 (X α) (residue_coordinate_2 DifferentialHeightData α))) :
    matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (modular_coordinate_transform w Ω v S X DifferentialHeightData α) ≤
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := by
  rw [matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum Finset.univ _)]
  refine le_trans (le_of_eq ?_) (sum_bilinear_form_le _ _ _)
  rw [Finset.sum_eq_single α]
  · intro β _ hβ
    have hind : Indep (exi_114 (X β) (residue_coordinate_2 DifferentialHeightData β)) Z :=
      (indep_of_ne (trace_uniformization_consequence h_le_2645) hβ).mono (fun _ _ h => h) int_109
    rw [matrix_family_pairing_comm]
    exact (bilinear_pair_of_indep hind (equivariant_observable_at w S hS h_le_2645 β)).2
  · intro h
    exact absurd (Finset.mem_univ α) h

omit [∀ α, NeZero (v α)] in
theorem equivariant_coordinate_estimate (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, characteristic_locus → ZMod (q α)}
    {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) (α : σ) :
    ((n : ℝ) - 2) * Real.log P ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k) (modular_coordinate_transform w Ω v S X DifferentialHeightData α) := by
  obtain ⟨h_loc_2332, h_analytic_53, h_arg_699⟩ := trace_siegel_uniformization h_le_2645 α
  obtain ⟨_, hTi⟩ := uniformization_joint_trace h_le_2645 α
  have h_le_6203 : observable_relation (change_modulus_1 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [change_modulus_1, h]
  have h_loc_16937 : observable_relation (derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α))) (X α) := fun ω ω' h => by simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, h]
  have h1 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k) (S α (X α)) = 0 := by
    rw [matrix_family_pairing_comm]
    exact (bilinear_pair_of_indep hTi ((hS α).exists_base_coordinates_of_galois_stable_line h_loc_2332)).2
  have h2 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k)
      ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) = 0 := by
    rw [matrix_family_bilinear_form_smul_right, (independent_sum_and_orthogonality (hTi.symm.mono (fun _ _ h => h) h_le_6203)).2, mul_zero]
  have h3 : ((n : ℝ) - 2) * Real.log P ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k)
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α)) := by
    rw [matrix_family_pairing_comm]
    exact log_prime_pairing_lower _ h_analytic_53 (h_loc_2332.1.smooth_curve_pair_function h_loc_16937) (h_arg_699.symm.mono (fun _ _ h => h) h_loc_16937)
  have h4 := pairing_box_add_of_opposite (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k) (S α (X α))
    ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))
  have h5 := pairing_box_add_of_opposite (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k)
    (S α (X α) ⊞₂ (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α))
  unfold modular_coordinate_transform
  linarith

theorem factor_modulus_observable (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F)
    {X : ∀ α, characteristic_locus → ZMod (q α)} {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P}
    (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) (α : σ) {κ₁ : ℝ}
    (hpos : -κ₁ ≤ matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))) :
    (n : ℝ) * Real.log (v α) - κ₁ ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) (modular_coordinate_transform w Ω v S X DifferentialHeightData α) := by
  obtain ⟨h_loc_2332, h_analytic_53, h_arg_699⟩ := trace_siegel_uniformization h_le_2645 α
  have h_le_6203 : observable_relation (change_modulus_1 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [change_modulus_1, h]
  have h_loc_10340 := siegel_uniformization_change_modulus (hq α) h_loc_2332
  have hH : H (change_modulus_1 (Ω α) (v α) (X α)) = Real.log (v α) := by rw [h_loc_10340.H, ZMod.card]
  have h1 := matrix_family_pairing_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) (S α (X α))
  have h2 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))
      ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) = n * Real.log (v α) := by
    rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, local_value_sq_eq h_loc_10340.1, hH]
    simp
  have h3 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α)) = 0 :=
    (independent_sum_and_orthogonality (h_arg_699.mono h_le_6203 (fun _ _ h => h))).2
  have h4 := pairing_box_add_of_opposite (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) (S α (X α))
    ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))
  have h5 := pairing_box_add_of_opposite (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))
    (S α (X α) ⊞₂ (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α))
  unfold modular_coordinate_transform
  linarith

omit [∀ α, NeZero (q α)] in
theorem prime_array_estimate {K : Type} [Field K] (W : NormalizedMeasureAction K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    [∀ α, NeZero (q α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)} {P n : ℕ} [NeZero P]
    {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) (is_term_sum : σ → ℝ≥0) :
    exists_iterate_close_to_constant W (augmented_residue_family P n Ω v X DifferentialHeightData) (Sum.elim (fun p => 1 - is_term_sum p.2) fun α => (n : ℝ≥0) * (1 - is_term_sum α)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (1 - is_term_sum α) • witt_lift_matrix_condition W (fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - is_term_sum α)) • witt_lift_matrix_condition W (change_modulus_1 (Ω α) (v α) (X α)) := by
  obtain ⟨int_109, -, -⟩ := residue_digit_uniformization hq h_le_2645
  have hL := int_109.1
  have key : ∀ α, exists_iterate_close_to_constant W (augmented_residue_family P n Ω v X DifferentialHeightData) ((1 - is_term_sum α) • ∑ k : Fin n, Pi.single (Sum.inl (k, α)) 1 +
      Pi.single (Sum.inr α) ((n : ℝ≥0) * (1 - is_term_sum α))) =
      (1 - is_term_sum α) • witt_lift_matrix_condition W (fun ω k => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - is_term_sum α)) • witt_lift_matrix_condition W (change_modulus_1 (Ω α) (v α) (X α)) := by
    intro α
    rw [iterate_add_3 W hK int_109 hL, close_to_constant_smul, iterate_single,
      ← iterate_reindex W hK int_109 hL (fun k : Fin n => Sum.inl (k, α)) (fun a b h => by simpa using h)]
    rfl
  simp_rw [← key]
  rw [sum_iterates_eq_iterate_sum W hK int_109 hL]
  congr 1
  funext i
  rcases i with ⟨k, β⟩ | β
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [Finset.sum_apply, Pi.single_apply]

theorem prime_power_equivariant_estimate (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, siegel_uniformization_1 X → (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0) {X : ∀ α, characteristic_locus → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} (hn : 1 ≤ n) {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod (P : ℕ)} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData))
    (is_term_sum : σ → ℝ≥0) (hsi : ∀ α, is_term_sum α ≤ 1) {T κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T)
    (hpos : ∀ α (Δ : Type) (Z : characteristic_locus → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)) :
    ∑ α, (1 - (is_term_sum α : ℝ)) * (((n : ℝ) - 2) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α) - 2 * n * κ₁) ≤
      matrix_family_bilinear_form (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData)))
        (exists_iterate_close_to_constant (w.A.res P) (augmented_residue_family (P : ℕ) n Ω v X DifferentialHeightData)
          (Sum.elim (fun p => 1 - is_term_sum p.2) fun α => (n : ℝ≥0) * (1 - is_term_sum α))) := by
  classical
  have hK : ∃ a : prime_field_alg_closure P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha⟩
  rw [prime_array_estimate (w.A.res P) hK hq h_le_2645 is_term_sum]
  refine le_trans ?_ (sum_bilinear_form_le _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨h_loc_2332, _, _⟩ := trace_siegel_uniformization h_le_2645 α
  have h_le_7039 := (uniformization_joint_trace h_le_2645 α).1.1
  have h_loc_10340 := siegel_uniformization_change_modulus (hq α) h_loc_2332
  have h_loc_6922 : observable_relation (fun ω k => derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k) (exi_114 (X α) (residue_coordinate_2 DifferentialHeightData α)) :=
    fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : residue_coordinate_2 DifferentialHeightData α ω = residue_coordinate_2 DifferentialHeightData α ω' := congrArg Prod.snd h
      simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, h1, h2]
  have h_loc_6571 : observable_relation (change_modulus_1 (Ω α) (v α) (X α)) (exi_114 (X α) (residue_coordinate_2 DifferentialHeightData α)) := fun ω ω' h => by
    have h1 : X α ω = X α ω' := congrArg Prod.fst h
    simp only [change_modulus_1, h1]
  have h_loc_17048 : H (change_modulus_1 (Ω α) (v α) (X α)) ≤ T := by
    rw [h_loc_10340.H, ZMod.card]
    refine le_trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))) ?_) (hT α)
    have h_mem_2487 : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have hP : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have : v α ≤ (P : ℕ) * q α := by
      rw [hq α]
      calc v α ≤ Ω α * v α := Nat.le_mul_of_pos_left _ h_mem_2487
        _ ≤ (P : ℕ) * (Ω α * v α) := Nat.le_mul_of_pos_left _ hP
    exact_mod_cast this
  have mem_base_of_mem_dvr_localizations := bilinear_form_le_residue w P (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData))
    (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k)
  have height_pair_one := bilinear_form_le_residue w P (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData))
    (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))
  rw [valuation_matrix_residue w P h_le_7039] at mem_base_of_mem_dvr_localizations
  rw [valuation_matrix_residue w P h_loc_10340.1] at height_pair_one
  have hb1 := uniformization_trace_coordinate w (Ω := Ω) (v := v) S hS h_le_2645 α h_loc_6922
  have hb2 := uniformization_trace_coordinate w (Ω := Ω) (v := v) S hS h_le_2645 α h_loc_6571
  have hc1 := equivariant_coordinate_estimate w (Ω := Ω) (v := v) S hS h_le_2645 α
  have nor_101 := factor_modulus_observable w hq S h_le_2645 α (n := n) (DifferentialHeightData := DifferentialHeightData) (hpos α _ _ h_loc_10340.1 h_loc_17048)
  have hb := pairing_box_add_of_opposite (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData)))
    ((1 - is_term_sum α) • witt_lift_matrix_condition (w.A.res P) fun ω k => derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α)) ω + residue_coordinate_2 DifferentialHeightData α ω k)
    (((n : ℝ≥0) * (1 - is_term_sum α)) • witt_lift_matrix_condition (w.A.res P) (change_modulus_1 (Ω α) (v α) (X α)))
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right] at hb
  refine le_trans ?_ hb
  have hs : ((1 - is_term_sum α : ℝ≥0) : ℝ) = 1 - (is_term_sum α : ℝ) := by rw [NNReal.coe_sub (hsi α), NNReal.coe_one]
  have det_eq_weight_two_minor : (((n : ℝ≥0) * (1 - is_term_sum α) : ℝ≥0) : ℝ) = n * (1 - (is_term_sum α : ℝ)) := by
    rw [NNReal.coe_mul, hs, NNReal.coe_natCast]
  rw [hs, det_eq_weight_two_minor]
  have h0 : 0 ≤ 1 - (is_term_sum α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsi α)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (le_trans hc1 (le_trans hb1 mem_base_of_mem_dvr_localizations)) h0
  have e2 := mul_le_mul_of_nonneg_left (le_trans nor_101 (le_trans hb2 height_pair_one)) (mul_nonneg form_nonneg_of_mem h0)
  have spe_100 := mul_nonneg (mul_nonneg h0 form_nonneg_of_mem) hκ₁
  nlinarith

end com_125.PrimeResidues_1
