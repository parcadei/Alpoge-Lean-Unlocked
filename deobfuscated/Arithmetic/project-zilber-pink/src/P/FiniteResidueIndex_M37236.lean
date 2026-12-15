module
public import P.PrimePowerShiftEstimate_M74850
public import P.NonemptyClosedConvexClosedBall_M39319
public import P.FiniteCoordinateAction_M81204
public import P.SuccessiveMeasureBounds_M36440
public import P.LieRepresentationOfAdjointGeneration_M49111
public import P.ExistsCommonNumberField_M45846
public import P.SumFiltrationIncrementsCongr_M91076
public import P.SiegelUniformizationUnitShear_M48174
public import P.FamilyBoundSmul_M91798

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 PrimeMeasure_2

variable {p : ℕ} [Fact p.Prime]

def prime_power_digit (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

structure FiniteResidueIndex (W : prime_measure_space_2 p) (n : ℕ) (v : ℤ) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (I₀ : Finset prime_measure_index)
    (L L' : characteristic_locus → ℤ) (η : ℝ) where
  ρ : Type
  [fin : Fintype ρ]
  [dec : DecidableEq ρ]
  E₁ : characteristic_locus → ZMod (p ^ (n + 1))
  E₂ : characteristic_locus → ZMod (p ^ (n + 1))
  R : characteristic_locus → ρ
  R' : characteristic_locus → ρ
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun o => (E₁ o, E₂ o, R o, R' o)
  residue_affine_eq : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o
  cast_lift_eq : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_arg_7136 o
  observable_projection : observable_relation L (fin_110 I₀)
  observable_projection_prime : observable_relation L' (fin_110 I₀)
  mab_100 : dist (witt_lift_matrix_condition W L) (witt_lift_matrix_condition W (exi_114 E₁ R)) ≤ η
  valuation_aeval_lt_one_iff_specialize : dist (witt_lift_matrix_condition W L') (witt_lift_matrix_condition W (exi_114 (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) R')) ≤ η
  projection_dist_le : dist (witt_lift_matrix_condition W (fin_110 I₀)) (witt_lift_matrix_condition W fun o => (E₁ o, h_arg_7136 o, R o, R' o)) ≤ η

attribute [instance] FiniteResidueIndex.fin FiniteResidueIndex.dec

namespace FiniteResidueIndex

variable {W : prime_measure_space_2 p} {n : ℕ} {v : ℤ} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {I₀ : Finset prime_measure_index} {L L' : characteristic_locus → ℤ} {η : ℝ}
  (M : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η)

def coefficient_family_condition_1 : characteristic_locus → ZMod p × M.ρ := fun o => (prime_power_digit p n (M.E₁ o), M.R o)

def residue_fiber_coordinates : characteristic_locus → ZMod p × M.ρ :=
  fun o => (prime_power_digit p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o), M.R' o)

theorem siegel_uniformization_coordinates : siegel_uniformization_1 (fun o => ((h_arg_9710 o, h_arg_7136 o), M.coefficient_family_condition_1 o)) ∧ siegel_uniformization_1 (fun o => ((h_arg_9710 o, h_arg_7136 o), M.residue_fiber_coordinates o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  refine ⟨uniform_residue_coordinate_change (v : ZMod (p ^ n)) M.eventually_norm_sub_fderiv_le_second_variable M.residue_affine_eq M.cast_lift_eq, ?_⟩
  let sh : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ ≃ ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ :=
    { toFun := fun x => (x.1 + (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1 - (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hu := M.eventually_norm_sub_fderiv_le_second_variable.comp (uniform_fibers_of_equiv sh)
  refine uniform_residue_coordinate_change ((v : ZMod (p ^ n)) + (p : ZMod (p ^ n))) (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o)
    (B := M.E₂) (R := M.R') (R' := M.R) hu (fun o => ?_) M.cast_lift_eq
  rw [cast_residue_digit_sum, M.residue_affine_eq, M.cast_lift_eq]
  ring

variable [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)

open PrimeMeasureWeights PrimeIntegrals_1 in
theorem valuation_matrix_sum_formula (hW : pri_102) {ω : ℕ → ℝ → ℝ≥0} (hω : nonnegative_function_family_bound n ω) (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) :
    (sum_filtration_increments S n ω (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments S n ω h_arg_7136) ⊞₂ witt_lift_matrix_condition W (exi_114 M.E₁ M.R) =
        (sum_filtration_increments S n (extend_witt_coordinate_lift ω n) (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments S n ω h_arg_7136) ⊞₂
          witt_lift_matrix_condition W M.coefficient_family_condition_1 ∧
      (sum_filtration_increments S n ω (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments S n ω h_arg_7136) ⊞₂
          witt_lift_matrix_condition W (exi_114 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (sum_filtration_increments S n (extend_witt_coordinate_lift ω n) (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments S n ω h_arg_7136) ⊞₂
          witt_lift_matrix_condition W M.residue_fiber_coordinates := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2⟩ := M.siegel_uniformization_coordinates
  have ist_101 : Indep (exi_114 h_arg_9710 h_arg_7136) M.coefficient_family_condition_1 := siegel_uniformization_1.alg_100 h1
  have ite_101 : Indep (exi_114 h_arg_9710 h_arg_7136) M.residue_fiber_coordinates := siegel_uniformization_1.alg_100 h2
  refine ⟨?_, ?_⟩
  · refine residue_weight_comparison S hW hω (fun o => M.residue_affine_eq o) (siegel_uniformization_unit_shear h_loc_23810 _) ?_
    refine ist_101.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) = (h_arg_9710 o' + (v : ZMod (p ^ n)) * h_arg_7136 o', h_arg_7136 o')
    rw [a, b]
  · have h_loc_10644 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o := by
      intro o
      rw [cast_prime_power_eq, map_add, map_mul, map_natCast, ← cast_prime_power_eq, ← cast_prime_power_eq, M.residue_affine_eq, M.cast_lift_eq]
      push_cast
      ring
    refine residue_weight_comparison S hW hω h_loc_10644 (siegel_uniformization_unit_shear h_loc_23810 _) ?_
    refine ite_101.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) = (h_arg_9710 o' + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o', h_arg_7136 o')
    rw [a, b]

def int_100 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (sum_filtration_increments S (n + 1) (PrimeMeasureWeights.subring_mem_of_generators t lam e om n) M.E₁ ⊞₂ sum_filtration_increments S (n + 1) (PrimeMeasureWeights.coordinate_subspace t lam e om n) M.E₂) ⊞₂
    witt_lift_matrix_condition W M.R

def weighted_prime_element (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (sum_filtration_increments S (n + 1) (PrimeMeasureWeights.subring_mem_of_generators t lam e om n) (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) ⊞₂
      sum_filtration_increments S (n + 1) (PrimeMeasureWeights.coordinate_subspace t lam e om n) M.E₂) ⊞₂ witt_lift_matrix_condition W M.R'

open PrimeMeasureWeights in
theorem residue_pair_mid_eq (hW : pri_102) {t lam e RootCorootAxioms : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om) (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) :
    mid (M.int_100 S t lam e om) (M.weighted_prime_element S t lam e om) =
      Cone.projective_residue_weight S n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fun o => (M.E₁ o, h_arg_7136 o, M.R o, M.R' o)) := by
  exact com_125.PrimeMeasure_2.root_coroot_residue_relation S hW h h_loc_23810 M.eventually_norm_sub_fderiv_le_second_variable M.residue_affine_eq M.cast_lift_eq

open PrimeMeasureWeights in
theorem root_weight_estimate {h_loc_230 ϱ : ℝ} (hH : theta_measure_condition S n I₀ ![h_arg_9710, h_arg_7136] h_loc_230 ϱ) (hW : pri_102) {t lam e RootCorootAxioms : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om) (h_loc_1054 : RootCorootAxioms + n ≤ ϱ) (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) :
    measure_threshold_condition I₀ (h_loc_230 + 2 * η)
        ((sum_filtration_increments S n om (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments S n om h_arg_7136) ⊞₂
          witt_lift_matrix_condition W (exi_114 M.E₁ M.R)) ∧
      measure_threshold_condition I₀ (h_loc_230 + 2 * η)
        ((sum_filtration_increments S n om (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments S n om h_arg_7136) ⊞₂
          witt_lift_matrix_condition W (exi_114 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R')) ∧
      measure_threshold_condition I₀ (h_loc_230 + 2 * η) (M.int_100 S t lam e om) ∧ measure_threshold_condition I₀ (h_loc_230 + 2 * η) (M.weighted_prime_element S t lam e om) := by
  have hη : 0 ≤ η := le_trans dist_nonneg M.mab_100
  have hi₀ : i₀ ≤ n := by
    have := h.measure_eq_of_bound
    have h2 : 0 < 1 / (2 * e) := by have := h.ramification_index_pos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hst : nonnegative_function_family_bound n om := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.concatenate_intervals
    exact ⟨h₁, h₂, h₃, fun m hm => h₄ m (hi₀.trans hm)⟩
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.valuation_bound_of_four_term_relation i μ).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hA : measure_threshold_condition I₀ h_loc_230 (sum_filtration_increments S n om (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments S n om h_arg_7136) :=
    hH om om hst hst hb hb v
  have hA' : measure_threshold_condition I₀ h_loc_230
      (sum_filtration_increments S n om (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments S n om h_arg_7136) :=
    hH om om hst hst hb hb (v + p)
  have h_loc_14801 : siegel_uniformization_1 (exi_114 (exi_114 M.E₁ M.E₂) (exi_114 M.R M.R')) :=
    M.eventually_norm_sub_fderiv_le_second_variable.comp (uniform_fibers_of_equiv (Equiv.prodAssoc _ _ _).symm)
  have hI0 : Indep (exi_114 M.E₁ M.E₂) (exi_114 M.R M.R') := siegel_uniformization_1.alg_100 h_loc_14801
  have hU : siegel_uniformization_1 (exi_114 M.E₁ M.E₂) := h_loc_14801.exists_level_three_translate
  have hIR : Indep M.R (exi_114 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm
  have h_loc_20324 : Indep M.R' (exi_114 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hU' : siegel_uniformization_1 (exi_114 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := siegel_uniformization_unit_shear hU _
  have h_loc_17469 : Indep M.R' (exi_114 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := by
    refine h_loc_20324.mono (fun _ _ h => h) (fun o o' h => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o, M.E₂ o) = (M.E₁ o' + (p : ZMod (p ^ (n + 1))) * M.E₂ o', M.E₂ o')
    rw [h1, h2]
  have h_loc_13533 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
      h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o := by
    intro o
    rw [cast_residue_digit_sum, M.residue_affine_eq, M.cast_lift_eq]
    push_cast
    ring
  obtain ⟨-, -, h_mem_621, haS⟩ := coordinate_family_bounds h
  have h_loc_18401 : 0 ≤ ϱ := by
    have := h.valuation_bound_of_four_term_relation 0 0
    have := (om 0 0).coe_nonneg
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let a₀ : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then subring_mem_of_generators t lam e om n i μ - 1 else 0
  have ha₀ : nonnegative_function_family_bound n a₀ := by
    refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
    · by_cases hm : m < n
      · simp only [a₀, hm, ↓reduceIte]
        exact (haS.1 m).sub measurable_const
      · simp only [a₀, hm, ↓reduceIte]
        exact measurable_const
    · obtain ⟨B, hB⟩ := haS.2.1
      refine ⟨B, fun m μ => ?_⟩
      simp only [a₀]
      split_ifs
      · exact tsub_le_self.trans (hB m μ)
      · exact bot_le
    · simp only [a₀]
      split_ifs with h1 h2
      · exact tsub_le_tsub_right (haS.2.2.1 m μ) 1
      · exact absurd (by omega : m < n) h2
      · exact bot_le
      · exact le_rfl
    · funext μ
      simp [a₀, show ¬ m < n by omega]
  have h_loc_24305 : ∀ i, ∀ μ ∈ ima_100 p, subring_mem_of_generators t lam e om n i μ = (a₀ + Cone.pri_103 (n + 1) (1 : ℝ → ℝ≥0)) i μ := by
    intro i μ hμ
    rw [hW.1 p] at hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hy := cubic_splitting_height_rescale h hμ0
    have hca := scaled_coefficients_eq h hμ0 i
    simp only [Pi.add_apply, Cone.pri_103, a₀]
    obtain hi | hi | hi := lt_trichotomy i n
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
      have has_independent_restrictions : (1 : ℝ≥0) ≤ subring_mem_of_generators t lam e om n i μ := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one, hca.2.2.2 hi.le]
        have h0 : (0 : ℝ) ≤ exists_polynomial_testing_sequence om μ i := (om i μ).coe_nonneg
        have hq := (analytic_differentiability_condition_24.splitting_index_bounds hy i).1
        unfold analytic_differentiability_condition_24.a'
        linarith
      rw [tsub_add_cancel_of_le has_independent_restrictions]
    · subst hi
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, Pi.one_apply]
      apply NNReal.eq
      rw [hca.2.2.2 le_rfl, NNReal.coe_one]
      have hz : exists_polynomial_testing_sequence om μ i = 0 := by simp [exists_polynomial_testing_sequence, h.concatenate_intervals.2.2.2 i hi₀]
      have hq : analytic_differentiability_condition_24.q e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i i = 0 := by
        unfold analytic_differentiability_condition_24.q analytic_differentiability_condition_24.exists_integral_lift_of_integer
        rw [Finset.Ioo_self, Finset.sum_empty, (analytic_differentiability_condition_24.antitone_and_eventually_zero hy).2 i (by omega)]
        split_ifs <;> simp [hy.ratio_pos_1.le]
      unfold analytic_differentiability_condition_24.a'
      rw [hq, hz]
      norm_num
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hb₀ : ∀ i μ, (a₀ i μ : ℝ) ≤ ϱ := by
    intro i μ
    simp only [a₀]
    split_ifs with hi
    · by_cases hμ : 0 < μ
      · have hy := cubic_splitting_height_rescale h hμ
        have hca := scaled_coefficients_eq h hμ i
        have hq := analytic_differentiability_condition_24.splitting_index_bounds hy i
        rw [NNReal.coe_sub_def, hca.2.2.2 hi.le, NNReal.coe_one]
        refine max_le ?_ h_loc_18401
        unfold analytic_differentiability_condition_24.a'
        have := h.valuation_bound_of_four_term_relation i μ
        have : exists_polynomial_testing_sequence om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [PrimeMeasureWeights.subring_mem_of_generators, PrimeMeasureWeights.optional_place_transition, hμ, h_loc_18401]
    · simpa using h_loc_18401
  have hbc : ∀ i μ, (coordinate_subspace t lam e om n i μ : ℝ) ≤ ϱ := by
    intro i μ
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hy := cubic_splitting_height_rescale h hμ
        have hca := scaled_coefficients_eq h hμ i
        have hq := analytic_differentiability_condition_24.splitting_index_bounds hy i
        rw [(hca.2.2.1 hi).2.2.2.2]
        unfold analytic_differentiability_condition_24.c'
        have := h.valuation_bound_of_four_term_relation i μ
        have : exists_polynomial_testing_sequence om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [PrimeMeasureWeights.coordinate_subspace, PrimeMeasureWeights.optional_place_transition, hμ, h_loc_18401]
    · rw [h_mem_621.2.2.2 i (not_lt.1 hi)]
      simpa using h_loc_18401
  refine ⟨((hA.box (measure_threshold_of_le M.observable_projection M.mab_100)).mono (by linarith)),
    ((hA'.box (measure_threshold_of_le M.observable_projection_prime M.valuation_aeval_lt_one_iff_specialize)).mono (by linarith)), ?_, ?_⟩
  · have heq := interlaced_residue_profile_bound S hW (A := M.E₁) (B := M.E₂) (valuation_filtration_piece := M.R)
      (preserves_base_point_free_forms := fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (F₂ := h_arg_7136) ha₀ h_mem_621 h_loc_24305 M.residue_affine_eq M.cast_lift_eq hU hIR
    unfold int_100
    rw [heq]
    exact ((hH a₀ (coordinate_subspace t lam e om n) ha₀ h_mem_621 hb₀ hbc v).box (measure_threshold_of_le M.observable_projection M.mab_100)).mono (by linarith)
  · have heq := interlaced_residue_profile_bound S hW (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) (B := M.E₂)
      (valuation_filtration_piece := M.R') (preserves_base_point_free_forms := fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) (F₂ := h_arg_7136) ha₀ h_mem_621 h_loc_24305
      h_loc_13533 M.cast_lift_eq hU' h_loc_17469
    unfold weighted_prime_element
    rw [heq]
    exact ((hH a₀ (coordinate_subspace t lam e om n) ha₀ h_mem_621 hb₀ hbc (v + p)).box (measure_threshold_of_le M.observable_projection_prime M.valuation_aeval_lt_one_iff_specialize)).mono
      (by linarith)

end FiniteResidueIndex

private theorem integer_residue_observable_of_prime_window (H N' : ℕ) (v : ℤ) : observable_relation (integer_residue_observable H N' v) (fin_110 (prime_index_window H N')) := by
  intro ω ω' h
  have h₀ : ω (sum_sq_norm_inner_matrix_mul_vec_eq H 0) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq H 0) := by
    simpa [fin_110] using congrFun h ⟨sum_sq_norm_inner_matrix_mul_vec_eq H 0, by simp [prime_index_window]⟩
  have h₁ : ω (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) := by
    simpa [fin_110] using congrFun h ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 1, by simp [prime_index_window]⟩
  have h₂ : ω (sum_sq_norm_inner_matrix_mul_vec_eq N' 2) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq N' 2) := by
    simpa [fin_110] using congrFun h ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 2, by simp [prime_index_window]⟩
  simp only [integer_residue_observable, integer_observable, integer_coordinate_1, exists_uniform_adjoint_residual_bound, exists_geometric_bound_of_generators, h₀, h₁, h₂]

theorem ResiduePairLift.prime_window_residue_comparison {n H N' H' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (wed_100 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (h_le_7456 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) {τ : ℝ} (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : ResiduePairLift p n H N' v h_arg_9710 h_arg_7136 τ) (W : prime_measure_space_2 p) :
    Nonempty (FiniteResidueIndex W n v h_arg_9710 h_arg_7136 (prime_index_window H N') (integer_residue_observable H N' v) (integer_residue_observable H N' (v + p))
      (2 * int_to_lex_product τ (2 * Real.log (H * N') + 2))) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.prime_power_shift_estimate hH hN hHp wed_100 hv' h_le_7456 hQ h_loc_23810 h_loc_6163 hτ₁ W
  exact ⟨{
    ρ := Fin (residue_pair_lift_bound p n H N')
    E₁ := L.E₁
    E₂ := L.E₂
    R := L.R
    R' := L.R'
    eventually_norm_sub_fderiv_le_second_variable := L.eventually_norm_sub_fderiv_le_second_variable
    residue_affine_eq := L.residue_affine_eq
    cast_lift_eq := L.cast_lift_eq
    observable_projection := integer_residue_observable_of_prime_window H N' v
    observable_projection_prime := integer_residue_observable_of_prime_window H N' (v + p)
    mab_100 := h₁
    valuation_aeval_lt_one_iff_specialize := h₂
    projection_dist_le := h₃ }⟩

end com_125
