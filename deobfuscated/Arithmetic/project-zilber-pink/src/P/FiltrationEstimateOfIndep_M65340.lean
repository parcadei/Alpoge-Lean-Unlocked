module
public import P.ExistsIterateCloseToConstant_M47972
public import P.ChangeModulus_M63690
public import P.DistResidueMapLe_M30227
public import P.EntropyLeLogCardOfLoc_M03106
public import P.BoundedCoordinateFamilyEstimate_M20407
public import P.SumIteratesEqIterateSum_M44202
public import P.ResidueConditionAddSmul_M34394
public import P.CharacteristicFamilyPostcomp_M47067
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeResidues_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125

def residue_coordinate_2 {σ : Type} {P n : ℕ} (DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P) (α : σ) : characteristic_locus → Fin n → ZMod P :=
  fun ω k => DifferentialHeightData ω k α

def modular_coordinate_transform (w : FlatUltrafilterModel) {σ : Type} {q : σ → ℕ} (Ω v : σ → ℕ) {P n : ℕ} (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F)
    (X : ∀ α, characteristic_locus → ZMod (q α)) (DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P) (α : σ) : w.A.M.F :=
  (S α (X α) ⊞₂ (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) ⊞₂
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α)


theorem bounded_parameter_pair {Y : Type} [MulAction (↥residue_coordinate_space) Y] [MetricSpace Y] [MetricCone Y] [Had_100 Y]
    [IsIsometricSMul (↥residue_coordinate_space) Y] [SMulCommClass (↥residue_coordinate_space) ℝ≥0 Y] {Γ : Type} {Z : characteristic_locus → Γ} {x y : Y}
    (hx : PrimeLocalAnalysis.bou_100 Z x) (hy : PrimeLocalAnalysis.bou_100 Z y) : PrimeLocalAnalysis.bou_100 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box_add, hx g hg, hy g hg]

theorem bounded_parameter_scale {Y : Type} [MulAction (↥residue_coordinate_space) Y] [MetricSpace Y] [MetricCone Y] [Had_100 Y]
    [IsIsometricSMul (↥residue_coordinate_space) Y] [SMulCommClass (↥residue_coordinate_space) ℝ≥0 Y] {Γ : Type} {Z : characteristic_locus → Γ} {x : Y} (c : ℝ≥0)
    (hx : PrimeLocalAnalysis.bou_100 Z x) : PrimeLocalAnalysis.bou_100 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem observable_relation_comp {Γ Δ : Type} (Z : characteristic_locus → Γ) (f : Γ → Δ) : observable_relation (f ∘ Z) Z := by
  intro ω ω' h
  simp only [Function.comp_apply, h]

theorem observable_of_joint_observable {Γ Δ : Type} (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).1

theorem observable_pair_right {Γ Δ : Type} (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).2

theorem coordinate_observable_of_tuple {σ : Type} {Γ : σ → Type} (Z : ∀ α, characteristic_locus → Γ α) (α : σ) :
    observable_relation (Z α) (fun ω β => Z β ω) := by
  intro ω ω' h
  exact congrFun h α

theorem nnreal_smul_finset_sum_character {Y : Type} [MetricSpace Y] [MetricCone Y] [Had_100 Y] {κ : Type} (c : ℝ≥0) (s : Finset κ)
    (u : κ → Y) : c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_metric_cone_box, ih]

theorem uniform_residue_coordinates_1 {σ : Type} [Fintype σ] [DecidableEq σ] {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P}
    (hW : siegel_uniformization_1 DifferentialHeightData) : siegel_uniformization_1 fun ω α => residue_coordinate_2 DifferentialHeightData α ω := by
  have := hW.comp (uniform_fibers_of_equiv (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P))
  exact this

theorem projection_color_eq_zero_of_local {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) :
    (witt_lift_matrix_condition W Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := (W.eventual_residue_invariants (eventual_residue_model_of_local h)).1

variable (w : FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem filtration_estimate_of_indep (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, siegel_uniformization_1 X → (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0) {X : ∀ α, characteristic_locus → ZMod (q α)} {P n : ℕ} [NeZero P]
    {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) :
    (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
        (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction DifferentialHeightData =
      prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData) := by
  classical
  obtain ⟨h_loc_4551, h_loc_11380, hI⟩ := uniform_pair_iff.mp h_le_2645
  obtain ⟨h_loc_2770, hXI⟩ := joint_iff_marginals_and_independence.mp h_loc_4551
  have hB := trace_uniformization_consequence h_le_2645
  have h_le_7995 : ∀ α, Loc (X α) := hXI.1
  have h_ne_zero_128 : ∀ α, observable_relation (change_modulus_1 (Ω α) (v α) (X α)) (X α) := fun α =>
    observable_relation_comp (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_loc_21044 : ∀ α, Loc (change_modulus_1 (Ω α) (v α) (X α)) := fun α =>
    (h_le_7995 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_loc_23300 : joint_observable_condition fun α => change_modulus_1 (Ω α) (v α) (X α) :=
    characteristic_family_postcomp hXI fun α x => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_loc_21245, h_loc_17559⟩ := joint_iff_marginals_and_independence.mp (uniform_residue_coordinates_1 h_loc_11380)
  have h_le_6571 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)) := by
    rw [← first_iterate_eq_joint_value w.A.toNormalizedMeasureAction h_loc_23300 h_loc_21044]
    simp only [exists_iterate_close_to_constant, Pi.one_apply, one_smul]
  have h_le_891 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction DifferentialHeightData = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α) := by
    have h := first_iterate_eq_joint_value w.A.toNormalizedMeasureAction h_loc_17559 h_loc_17559.1
    simp only [exists_iterate_close_to_constant, Pi.one_apply, one_smul] at h
    rw [h]
    refine valuation_matrix_eq_of_same_fibers ?_ ?_
    · intro ω ω' h
      funext k α
      exact congrFun (congrFun h α) k
    · intro ω ω' h
      funext α k
      exact congrFun (congrFun h k) α
  rw [h_le_6571, h_le_891, nnreal_smul_finset_sum_character]
  have h_loc_19559 : ∀ α, PrimeLocalAnalysis.bou_100 (X α) (S α (X α)) := fun α => (hS α).exists_base_coordinates_of_galois_stable_line (h_loc_2770 α)
  have h_mem_1680 : ∀ α, PrimeLocalAnalysis.bou_100 (X α) ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) :=
    fun α => bounded_parameter_scale _ ((bounded_parameter_set_of_loc (h_loc_21044 α)).mono (h_ne_zero_128 α))
  have h1 := (bounded_coordinate_family_estimate w.A hXI (x := fun α => S α (X α))
    (x' := fun α => (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))
    (fun α => ⟨h_loc_19559 α, hS0 α _ (h_loc_2770 α)⟩)
    (fun α => ⟨h_mem_1680 α, by rw [Mri_100.residue_weight_eq_succ, projection_color_eq_zero_of_local _ (h_loc_21044 α), mul_zero]⟩)).2.2
  rw [h1]
  have h2 := (bounded_coordinate_family_estimate w.A hB
    (x := fun α => S α (X α) ⊞₂ (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))
    (x' := fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α))
    (fun α => ⟨(bounded_parameter_pair (h_loc_19559 α) (h_mem_1680 α)).mono (observable_of_joint_observable _ _), by
      rw [Mri_100.filtration_sum_projection, hS0 α _ (h_loc_2770 α), Mri_100.residue_weight_eq_succ, projection_color_eq_zero_of_local _ (h_loc_21044 α)]; simp⟩)
    (fun α => ⟨(bounded_parameter_set_of_loc (h_loc_17559.1 α)).mono (observable_pair_right _ _), projection_color_eq_zero_of_local _ (h_loc_17559.1 α)⟩)).2.2
  rw [h2]
  rfl

theorem finite_auxiliary_estimate (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, siegel_uniformization_1 X → (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0) {X : ∀ α, characteristic_locus → ZMod (q α)} {P n : ℕ} [NeZero P]
    {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData)) ^ 2 = ∑ α, (isi_100 (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) + n * Real.log P) := by
  classical
  obtain ⟨h_loc_4551, h_loc_11380, hI⟩ := uniform_pair_iff.mp h_le_2645
  obtain ⟨h_loc_2770, hXI⟩ := joint_iff_marginals_and_independence.mp h_loc_4551
  have hB := trace_uniformization_consequence h_le_2645
  have h_le_7995 : ∀ α, Loc (X α) := hXI.1
  have h_ne_zero_128 : ∀ α, observable_relation (change_modulus_1 (Ω α) (v α) (X α)) (X α) := fun α =>
    observable_relation_comp (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_loc_21044 : ∀ α, Loc (change_modulus_1 (Ω α) (v α) (X α)) := fun α =>
    (h_le_7995 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_loc_21245, h_loc_17559⟩ := joint_iff_marginals_and_independence.mp (uniform_residue_coordinates_1 h_loc_11380)
  have h_mem_1994 : ∀ α, observable_relation (residue_coordinate_2 DifferentialHeightData α) DifferentialHeightData := fun α ω ω' h => by
    funext k
    simp only [residue_coordinate_2, h]
  have h_integrable_91 : ∀ α, Indep (X α) (residue_coordinate_2 DifferentialHeightData α) := fun α => hI.mono (coordinate_observable_of_tuple X α) (h_mem_1994 α)
  have h_loc_19559 : ∀ α, PrimeLocalAnalysis.bou_100 (X α) (S α (X α)) := fun α => (hS α).exists_base_coordinates_of_galois_stable_line (h_loc_2770 α)
  have h_mem_1680 : ∀ α, PrimeLocalAnalysis.bou_100 (X α) ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) :=
    fun α => bounded_parameter_scale _ ((bounded_parameter_set_of_loc (h_loc_21044 α)).mono (h_ne_zero_128 α))
  have h_loc_11788 : ∀ α, PrimeLocalAnalysis.bou_100 (exi_114 (X α) (residue_coordinate_2 DifferentialHeightData α)) (modular_coordinate_transform w Ω v S X DifferentialHeightData α) ∧
      (modular_coordinate_transform w Ω v S X DifferentialHeightData α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α =>
    ⟨bounded_parameter_pair ((bounded_parameter_pair (h_loc_19559 α) (h_mem_1680 α)).mono (observable_of_joint_observable _ _))
      ((bounded_parameter_set_of_loc (h_loc_17559.1 α)).mono (observable_pair_right _ _)), by
      unfold modular_coordinate_transform
      rw [Mri_100.filtration_sum_projection, Mri_100.filtration_sum_projection, hS0 α _ (h_loc_2770 α), Mri_100.residue_weight_eq_succ, projection_color_eq_zero_of_local _ (h_loc_21044 α),
        projection_color_eq_zero_of_local _ (h_loc_17559.1 α)]
      simp⟩
  have h := (bounded_coordinate_family_estimate w.A hB h_loc_11788 h_loc_11788).2.1
  rw [← pairing_self_eq_norm_sq, h]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pairing_self_eq_norm_sq]
  unfold modular_coordinate_transform
  have h0 := (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) (h_integrable_91 α) (bounded_parameter_pair (h_loc_19559 α) (h_mem_1680 α))).2
  have e1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) ^ 2 = Real.log (v α) := by
    rw [local_value_sq_eq (h_loc_21044 α), siegel_uniformization_1.H (siegel_uniformization_change_modulus (hq α) (h_loc_2770 α)), ZMod.card]
  have e2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α)) ^ 2 = n * Real.log P := by
    rw [local_value_sq_eq (h_loc_17559.1 α), siegel_uniformization_1.H (h_loc_21245 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow]
  rw [norm_add_sq_1, norm_add_sq_1, h0, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]
  simp only [NNReal.coe_natCast]
  rw [mul_pow, e1, e2]
  ring

theorem prime_power_auxiliary_estimate (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, siegel_uniformization_1 X → (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0) {X : ∀ α, characteristic_locus → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod (P : ℕ)} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) {T τ σ₀ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (h_loc_17262 : τ ≤ 1 / 4)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : characteristic_locus → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (valuation_of_directional_difference (X α) (κ ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (S α (X α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ σ₀)
    (k : Fin n) (g : ↥residue_coordinate_space) (hg : (∀ α, prime_power_lift_condition_reindex g (X α) = valuation_of_directional_difference (X α) fun ω => ((DifferentialHeightData ω k α).val : ℤ)) ∧ prime_power_lift_condition_reindex g DifferentialHeightData = DifferentialHeightData) :
    dist (g • prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData)) (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData)) ≤
      √(Fintype.card σ : ℝ) * (σ₀ + n * (2 * exists_uniform_approximation_exponent (2 * τ) T)) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨h_loc_4551, h_loc_11380, hI⟩ := uniform_pair_iff.mp h_le_2645
  obtain ⟨h_loc_2770, hXI⟩ := joint_iff_marginals_and_independence.mp h_loc_4551
  have hB := trace_uniformization_consequence h_le_2645
  have h_le_7995 : ∀ α, Loc (X α) := hXI.1
  have h_ne_zero_128 : ∀ α, observable_relation (change_modulus_1 (Ω α) (v α) (X α)) (X α) := fun α =>
    observable_relation_comp (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_loc_21044 : ∀ α, Loc (change_modulus_1 (Ω α) (v α) (X α)) := fun α =>
    (h_le_7995 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_loc_21245, h_loc_17559⟩ := joint_iff_marginals_and_independence.mp (uniform_residue_coordinates_1 h_loc_11380)
  have h_mem_1994 : ∀ α, observable_relation (residue_coordinate_2 DifferentialHeightData α) DifferentialHeightData := fun α ω ω' h => by
    funext k
    simp only [residue_coordinate_2, h]
  have h_integrable_91 : ∀ α, Indep (X α) (residue_coordinate_2 DifferentialHeightData α) := fun α => hI.mono (coordinate_observable_of_tuple X α) (h_mem_1994 α)
  have h_loc_19559 : ∀ α, PrimeLocalAnalysis.bou_100 (X α) (S α (X α)) := fun α => (hS α).exists_base_coordinates_of_galois_stable_line (h_loc_2770 α)
  have h_mem_1680 : ∀ α, PrimeLocalAnalysis.bou_100 (X α) ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) :=
    fun α => bounded_parameter_scale _ ((bounded_parameter_set_of_loc (h_loc_21044 α)).mono (h_ne_zero_128 α))
  have h_loc_11788 : ∀ α, PrimeLocalAnalysis.bou_100 (exi_114 (X α) (residue_coordinate_2 DifferentialHeightData α)) (modular_coordinate_transform w Ω v S X DifferentialHeightData α) ∧
      (modular_coordinate_transform w Ω v S X DifferentialHeightData α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α =>
    ⟨bounded_parameter_pair ((bounded_parameter_pair (h_loc_19559 α) (h_mem_1680 α)).mono (observable_of_joint_observable _ _))
      ((bounded_parameter_set_of_loc (h_loc_17559.1 α)).mono (observable_pair_right _ _)), by
      unfold modular_coordinate_transform
      rw [Mri_100.filtration_sum_projection, Mri_100.filtration_sum_projection, hS0 α _ (h_loc_2770 α), Mri_100.residue_weight_eq_succ, projection_color_eq_zero_of_local _ (h_loc_21044 α),
        projection_color_eq_zero_of_local _ (h_loc_17559.1 α)]
      simp⟩
  set matrix_pair_compatible_1 : σ → characteristic_locus → ℤ := fun α ω => ((DifferentialHeightData ω k α).val : ℤ) with h_loc_3366
  set c : ℝ := σ₀ + n * (2 * exists_uniform_approximation_exponent (2 * τ) T) with hc
  have h_mem_530 : ∀ α, prime_power_lift_condition_reindex g (residue_coordinate_2 DifferentialHeightData α) = residue_coordinate_2 DifferentialHeightData α := fun α => by
    funext ω k
    have h := congrFun hg.2 ω
    simp only [prime_power_lift_condition_reindex, residue_coordinate_2, Function.comp_apply] at h ⊢
    exact congrFun (congrFun h k) α
  have h_loc_17819 : ∀ α, Indep (X α) (matrix_pair_compatible_1 α) := fun α =>
    (h_integrable_91 α).mono (fun _ _ h => h) (observable_relation_comp (residue_coordinate_2 DifferentialHeightData α) fun c => ((c k).val : ℤ))
  have h_loc_8805 : ∀ α, siegel_uniformization_1 (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α)) := fun α =>
    (Indep.finite_polynomial_system_estimate (h_loc_2770 α) (h_integrable_91 α) fun c => Equiv.addRight ((((c k).val : ℤ)) : ZMod (q α))).1
  have h_loc_13881 : ∀ α, observable_relation (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α)) (exi_114 (X α) (residue_coordinate_2 DifferentialHeightData α)) := fun α ω ω' h => by
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    simp only [valuation_of_directional_difference, matrix_pair_compatible_1] at h1 h2 ⊢
    rw [h1, show DifferentialHeightData ω k α = DifferentialHeightData ω' k α from congrFun h2 k]
  have h_loc_3238 : ∀ α, observable_relation (change_modulus_1 (Ω α) (v α) (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α))) (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α)) := fun α =>
    observable_relation_comp _ fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_loc_15408 : ∀ α, Loc (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α)) := fun α => (hB.1 α).comp fun p : ZMod (q α) × (Fin n → ZMod P) =>
    p.1 + (((p.2 k).val : ℤ) : ZMod (q α))
  have h_loc_8765 : ∀ α, Loc (change_modulus_1 (Ω α) (v α) (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α))) := fun α =>
    (h_loc_15408 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hswap : ∀ α, modular_coordinate_transform w Ω v S X DifferentialHeightData α = (S α (X α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α)) ⊞₂
      (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)) := fun α => by
    unfold modular_coordinate_transform
    have h := (indep_dist_and_assoc (W := w.A.toNormalizedMeasureAction) (h_integrable_91 α).symm (mem_polar_cone_of_local (h_loc_17559.1 α)) (bounded_parameter_set_of_loc (h_loc_17559.1 α))
      (h_loc_19559 α) (h_mem_1680 α)).2
    rw [binary_sum_comm, h, binary_sum_comm (witt_lift_matrix_condition _ _)]
  have h_loc_2459 : ∀ α, g • modular_coordinate_transform w Ω v S X DifferentialHeightData α = (S α (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α)) ⊞₂
      (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α))) := fun α => by
    have h_loc_15804 : prime_power_lift_condition_reindex g (change_modulus_1 (Ω α) (v α) (X α)) = change_modulus_1 (Ω α) (v α) (prime_power_lift_condition_reindex g (X α)) := rfl
    rw [hswap, smul_box_add, smul_box_add, smul_comm, smul_local_observable g (h_loc_17559.1 α), smul_local_observable g (h_loc_21044 α), h_mem_530, hS α g (X α) (h_loc_2770 α), h_loc_15804,
      hg.1 α]
  have h_loc_18096 : ∀ α, PrimeLocalAnalysis.bou_100 (exi_114 (X α) (residue_coordinate_2 DifferentialHeightData α)) (g • modular_coordinate_transform w Ω v S X DifferentialHeightData α) ∧
      (g • modular_coordinate_transform w Ω v S X DifferentialHeightData α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α => by
    rw [h_loc_2459]
    refine ⟨bounded_parameter_pair (bounded_parameter_pair (((hS α).exists_base_coordinates_of_galois_stable_line (h_loc_8805 α)).mono (h_loc_13881 α))
      ((bounded_parameter_set_of_loc (h_loc_17559.1 α)).mono (observable_pair_right _ _))) (bounded_parameter_scale _ (((bounded_parameter_set_of_loc (h_loc_8765 α)).mono (h_loc_3238 α)).mono
      (h_loc_13881 α))), ?_⟩
    rw [Mri_100.filtration_sum_projection, Mri_100.filtration_sum_projection, hS0 α _ (h_loc_8805 α), Mri_100.residue_weight_eq_succ, projection_color_eq_zero_of_local _ (h_loc_8765 α),
      projection_color_eq_zero_of_local _ (h_loc_17559.1 α)]
    simp
  have bounded_field_representation_one : ∀ α, dist (g • modular_coordinate_transform w Ω v S X DifferentialHeightData α) (modular_coordinate_transform w Ω v S X DifferentialHeightData α) ≤ c := fun α => by
    rw [h_loc_2459, hswap]
    have h1 : dist (S α (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α))
        (S α (X α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α)) ≤ σ₀ :=
      hshift α (Fin n → ZMod P) (residue_coordinate_2 DifferentialHeightData α) (fun c => ((c k).val : ℤ)) (h_integrable_91 α) (h_loc_17559.1 α)
        (le_of_eq (by rw [siegel_uniformization_1.H (h_loc_21245 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
          Real.log_pow]))
        (fun c => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (c k)⟩)
    have hpr : thi_100 (fun ω => change_modulus_1 (Ω α) (v α) (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α)) ω ≠ change_modulus_1 (Ω α) (v α) (X α) ω) ≤ τ :=
      le_trans (directional_difference_measure_estimate (hq α) (h_loc_2770 α) (h_loc_17819 α) (B := ((P : ℕ) : ℝ))
        (fun ω => ⟨Int.natCast_nonneg _, by simp only [matrix_pair_compatible_1, Int.cast_natCast]; exact_mod_cast ZMod.val_lt _⟩))
        (hτ α)
    have hP1 : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have h_mem_2487 : 1 ≤ Ω α := Nat.pos_of_ne_zero fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    have h_le_85 : (v α : ℝ) ≤ (P : ℕ) * q α := by
      have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ h_mem_2487
      exact_mod_cast le_trans this (Nat.le_mul_of_pos_left _ hP1)
    have height_cons_one_le_sum : (0 : ℝ) < v α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have h_le_4907 : 0 ≤ τ := le_trans (by positivity) (hτ α)
    have adj_101 : 0 ≤ T := le_trans (Real.log_nonneg (by
      have : (1 : ℝ) ≤ v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
      linarith)) (hT α)
    have h_loc_4177 : Real.log (Fintype.card (ZMod (v α))) ≤ T := by
      rw [ZMod.card]
      exact le_trans (Real.log_le_log height_cons_one_le_sum h_le_85) (hT α)
    have h2 : dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α))))
        (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) ≤ 2 * exists_uniform_approximation_exponent τ T :=
      dist_le_of_rare_disagreement_1 w.A.toNormalizedMeasureAction (h_loc_8765 α) (h_loc_21044 α) hpr (by linarith) h_loc_4177
    have hmono : exists_uniform_approximation_exponent τ T ≤ exists_uniform_approximation_exponent (2 * τ) T := by
      unfold exists_uniform_approximation_exponent
      apply Real.sqrt_le_sqrt
      have := Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_4907, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : τ ≤ 2 * τ)
      nlinarith
    calc _ ≤ dist (S α (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α))
          (S α (X α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_coordinate_2 DifferentialHeightData α)) +
          dist ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α))))
            ((n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) := dist_translate_scaled_sum _ _ _ _
      _ ≤ c := by
        rw [MetricCone.dist_smul_smul, NNReal.coe_natCast]
        have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left (le_trans h2 (by linarith : 2 * exists_uniform_approximation_exponent τ T ≤ 2 * exists_uniform_approximation_exponent (2 * τ) T)) form_nonneg_of_mem
        linarith
  have hd := (bounded_coordinate_family_estimate w.A hB h_loc_18096 h_loc_11788).1
  rw [smul_finset_sum_character_1]
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => g • modular_coordinate_transform w Ω v S X DifferentialHeightData α) (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData)) ^ 2
        = 0 := by rw [hd]; simp
    have h0 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => g • modular_coordinate_transform w Ω v S X DifferentialHeightData α) (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData))
        = 0 := (pow_eq_zero_iff two_ne_zero).mp this
    rw [h0, Fintype.card_eq_zero]
    simp
  · have hc0 : 0 ≤ c := le_trans dist_nonneg (bounded_field_representation_one α₀)
    have hsq : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => g • modular_coordinate_transform w Ω v S X DifferentialHeightData α) (prime_power_fiber_scaling_finset_sum Finset.univ (modular_coordinate_transform w Ω v S X DifferentialHeightData)) ^ 2
        ≤ (Fintype.card σ : ℝ) * c ^ 2 := by
      rw [hd]
      calc ∑ α, dist (g • modular_coordinate_transform w Ω v S X DifferentialHeightData α) (modular_coordinate_transform w Ω v S X DifferentialHeightData α) ^ 2 ≤ ∑ _α : σ, c ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (bounded_field_representation_one α) 2
        _ = (Fintype.card σ : ℝ) * c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq

end com_125.PrimeResidues_1
