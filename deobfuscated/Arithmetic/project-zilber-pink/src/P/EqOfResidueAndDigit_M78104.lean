module
public import P.FiniteResidueIndex_M37236
public import P.BoundedProfileEstimate_M53961

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D)

namespace PrimeCountingMeasure

variable {n : ℕ} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)}

theorem eq_of_residue_and_digit {x y : ZMod (p ^ (n + 1))}
    (h1 : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n))) (h2 : prime_power_digit p n x = prime_power_digit p n y) :
    x = y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  unfold prime_power_digit at h2
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have hlt : ∀ z : ZMod (p ^ (n + 1)), z.val / p ^ n < p := fun z => by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp n), mul_comm, ← pow_succ]
    exact ZMod.val_lt z
  rw [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h2
  apply ZMod.val_injective
  rw [← Nat.mod_add_div x.val (p ^ n), ← Nat.mod_add_div y.val (p ^ n), h1, h2]

def prime_power_digit_equiv (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), prime_power_digit p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => eq_of_residue_and_digit (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

omit [W.IsDense] in
theorem family_bound_truncate_sub_one {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound (n + 1) a) :
    nonnegative_function_family_bound n (fun i μ => if i < n then a i μ - 1 else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact (ha.1 m).sub measurable_const
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact le_trans tsub_le_self (hB m μ)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact tsub_le_tsub_right (ha.2.2.1 m μ) 1
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem family_bound_truncate {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound (n + 1) a) :
    nonnegative_function_family_bound n (fun i μ => if i < n then a i μ else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact ha.1 m
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact hB m μ
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact ha.2.2.1 m μ
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem nonnegative_prime_projection_one (j : ℕ) : nonnegative_function_family_bound j (pri_103 j 1) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [pri_103]
    split_ifs
    · exact measurable_const
    · exact measurable_const
  · simp only [pri_103]
    split_ifs <;> simp
  · simp only [pri_103]
    split_ifs with h1 h2 <;> simp
    omega
  · simp only [pri_103]
    simp only [show ¬ m < j by omega, ↓reduceIte]

omit [W.IsDense] in
theorem sheared_pair_trace_relation {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (hU : siegel_uniformization_1 fun o => ((h_arg_9710 o, h_arg_7136 o), Z o))
    (c : ZMod (p ^ n)) : siegel_uniformization_1 (exi_114 (exi_114 (fun o => h_arg_9710 o + c * h_arg_7136 o) h_arg_7136) Z) := by
  let e : (ZMod (p ^ n) × ZMod (p ^ n)) × Γ ≃ (ZMod (p ^ n) × ZMod (p ^ n)) × Γ :=
    { toFun := fun q => ((q.1.1 + c * q.1.2, q.1.2), q.2)
      invFun := fun q => ((q.1.1 - c * q.1.2, q.1.2), q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU e

theorem bounded_profile_pair_estimate (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c)
    (harnack_imaginary_part : ∀ i ≤ n, ∀ μ ∈ ima_100 p, 1 ≤ a i μ) (han : ∀ μ ∈ ima_100 p, a n μ ≤ 1)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] {F₁ F₂ : characteristic_locus → ZMod (p ^ (n + 1))} {Q : characteristic_locus → ρ}
    {preserves_base_point_free_forms h_arg_2450 : characteristic_locus → ZMod (p ^ n)} (hF₁ : siegel_uniformization_1 F₁) (hF₂ : siegel_uniformization_1 F₂)
    (hr₁ : ∀ o, (((F₁ o).val : ℕ) : ZMod (p ^ n)) = preserves_base_point_free_forms o) (hr₂ : ∀ o, (((F₂ o).val : ℕ) : ZMod (p ^ n)) = h_arg_2450 o)
    (hU : siegel_uniformization_1 (exi_114 (exi_114 preserves_base_point_free_forms h_arg_2450) fun o => (prime_power_digit p n (F₁ o), Q o))) :
    (sum_filtration_increments OrthogonalMatrixSplitting n (fun i μ => if i < n then a i μ else 0) preserves_base_point_free_forms ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n c h_arg_2450) ⊞₂
        witt_lift_matrix_condition W (fun o => (prime_power_digit p n (F₁ o), Q o)) =
      (sum_filtration_increments OrthogonalMatrixSplitting (n + 1) a F₁ ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting (n + 1) c F₂) ⊞₂ witt_lift_matrix_condition W Q := by
  set top : characteristic_locus → ZMod p := fun o => prime_power_digit p n (F₁ o) with htop
  obtain ⟨hLE, h_loc_8499, h_loc_10636⟩ := uniform_pair_iff.1 hU
  obtain ⟨h_loc_4062, h_arg_13222, h_arg_13146⟩ := uniform_pair_iff.1 hLE
  obtain ⟨h_loc_23, h_loc_16678, h_mem_229⟩ := uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 top Q) from h_loc_8499)
  have fL : observable_relation preserves_base_point_free_forms (exi_114 preserves_base_point_free_forms h_arg_2450) := fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    exact h.1
  have h_loc_5461 : observable_relation h_arg_2450 (exi_114 preserves_base_point_free_forms h_arg_2450) := fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    exact h.2
  have rational_box_approximation_of_coordinates : observable_relation top (exi_114 top Q) := fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    exact h.1
  have jet_eval : observable_relation Q (exi_114 top Q) := fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    exact h.2
  have h_loc_13232 : Indep (exi_114 preserves_base_point_free_forms h_arg_2450) (exi_114 top Q) := h_loc_10636
  have h_ne_zero_522 : Indep preserves_base_point_free_forms top := h_loc_13232.mono fL rational_box_approximation_of_coordinates
  have h_loc_6248 : Indep top (exi_114 preserves_base_point_free_forms h_arg_2450) := h_loc_13232.symm.mono rational_box_approximation_of_coordinates (FiniteMeasureModels.random_variable_relation_refl _)
  set b : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then a i μ - 1 else 0 with h_arg_12842
  have hb : nonnegative_function_family_bound n b := family_bound_truncate_sub_one ha
  have hb1 : nonnegative_function_family_bound (n + 1) b := ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (by omega)⟩
  have hA : sum_filtration_increments OrthogonalMatrixSplitting (n + 1) a F₁ = sum_filtration_increments OrthogonalMatrixSplitting n b preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W F₁ := by
    rw [sum_filtration_increments_congr_1 OrthogonalMatrixSplitting (b := b + pri_103 (n + 1) 1) (fun i μ hμ => ?_), add_head_shift OrthogonalMatrixSplitting hb1 (nonnegative_prime_projection_one _) hF₁,
      rare_error_matrix_condition OrthogonalMatrixSplitting hW le_rfl hF₁, (filtration_sum_descends OrthogonalMatrixSplitting hb (Nat.le_succ n) hF₁).2]
    · have e1 : dist_le_of_rare_residue_error p n ∘ F₁ = preserves_base_point_free_forms := funext fun o => hr₁ o
      have e2 : dist_le_of_rare_residue_error p (n + 1) ∘ F₁ = F₁ := funext fun o => residue_comp_self _
      rw [e1, e2]
    · simp only [Pi.add_apply, h_arg_12842, pri_103]
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (harnack_imaginary_part i hi.le μ hμ)).symm
      · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Pi.one_apply, zero_add]
        exact le_antisymm (han μ hμ) (harnack_imaginary_part _ le_rfl μ hμ)
      · simp only [show ¬ i < n by omega, show ¬ i < n + 1 by omega, ↓reduceIte, ha.2.2.2 i (by omega)]
        simp
  have hX : sum_filtration_increments OrthogonalMatrixSplitting n (fun i μ => if i < n then a i μ else 0) preserves_base_point_free_forms = sum_filtration_increments OrthogonalMatrixSplitting n b preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W preserves_base_point_free_forms := by
    rw [sum_filtration_increments_congr_1 OrthogonalMatrixSplitting (b := b + pri_103 n 1) (fun i μ hμ => ?_), add_head_shift OrthogonalMatrixSplitting hb (nonnegative_prime_projection_one _) h_loc_4062,
      rare_error_matrix_condition OrthogonalMatrixSplitting hW le_rfl h_loc_4062]
    · have e2 : dist_le_of_rare_residue_error p n ∘ preserves_base_point_free_forms = preserves_base_point_free_forms := funext fun o => residue_comp_self _
      rw [e2]
    · simp only [Pi.add_apply, h_arg_12842, pri_103]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (harnack_imaginary_part i hi.le μ hμ)).symm
      · simp only [hi, ↓reduceIte, Pi.zero_apply, add_zero]
  have hC : sum_filtration_increments OrthogonalMatrixSplitting (n + 1) c F₂ = sum_filtration_increments OrthogonalMatrixSplitting n c h_arg_2450 := by
    rw [(filtration_sum_descends OrthogonalMatrixSplitting hc (Nat.le_succ n) hF₂).2]
    congr 1
    exact funext fun o => hr₂ o
  have hFE : witt_lift_matrix_condition W F₁ = witt_lift_matrix_condition W preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W top := by
    rw [← (independent_sum_and_orthogonality h_ne_zero_522).1]
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq] at h
      exact eq_of_residue_and_digit (by rw [hr₁, hr₁, h.1]) h.2
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq, htop]
      exact ⟨by rw [← hr₁ ω, ← hr₁ ω', h], by rw [h]⟩
  have int_109 : witt_lift_matrix_condition W (fun o => (prime_power_digit p n (F₁ o), Q o)) = witt_lift_matrix_condition W top ⊞₂ witt_lift_matrix_condition W Q := (independent_sum_and_orthogonality h_mem_229).1
  have h_loc_18031 := (OrthogonalMatrixSplitting.cone_additive_and_bounded h_loc_4062).2 _ (cone_of_nonnegative_family OrthogonalMatrixSplitting hb (E := preserves_base_point_free_forms))
  have h_loc_1913 := (OrthogonalMatrixSplitting.cone_additive_and_bounded h_loc_4062).2 _ (cone_of_nonnegative_family OrthogonalMatrixSplitting (family_bound_truncate ha) (E := preserves_base_point_free_forms))
  have exists_cartan_fixed_pointwise := (OrthogonalMatrixSplitting.cone_additive_and_bounded h_arg_13222).2 _ (cone_of_nonnegative_family OrthogonalMatrixSplitting hc (E := h_arg_2450))
  set X := sum_filtration_increments OrthogonalMatrixSplitting n (fun i μ => if i < n then a i μ else 0) preserves_base_point_free_forms with h_loc_21112
  set B := sum_filtration_increments OrthogonalMatrixSplitting n b preserves_base_point_free_forms with h_arg_4920
  set C := sum_filtration_increments OrthogonalMatrixSplitting n c h_arg_2450 with h_loc_13171
  have s1 : B ⊞₂ (witt_lift_matrix_condition W preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W top) = witt_lift_matrix_condition W top ⊞₂ X := by
    calc B ⊞₂ (witt_lift_matrix_condition W preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W top) = (witt_lift_matrix_condition W top ⊞₂ witt_lift_matrix_condition W preserves_base_point_free_forms) ⊞₂ B := by
          rw [binary_sum_comm (witt_lift_matrix_condition W preserves_base_point_free_forms) (witt_lift_matrix_condition W top), binary_sum_comm B]
      _ = witt_lift_matrix_condition W top ⊞₂ (witt_lift_matrix_condition W preserves_base_point_free_forms ⊞₂ B) :=
          (indep_dist_and_assoc h_ne_zero_522.symm (mem_polar_cone_of_local h_loc_23.1) (bounded_parameter_set_of_loc h_loc_23.1) (bounded_parameter_set_of_loc h_loc_4062.1) h_loc_18031.2).2.symm
      _ = witt_lift_matrix_condition W top ⊞₂ X := by rw [binary_sum_comm (witt_lift_matrix_condition W preserves_base_point_free_forms) B, hX]
  have s2 : (witt_lift_matrix_condition W top ⊞₂ X) ⊞₂ C = witt_lift_matrix_condition W top ⊞₂ (X ⊞₂ C) :=
    (indep_dist_and_assoc h_loc_6248 (mem_polar_cone_of_local h_loc_23.1) (bounded_parameter_set_of_loc h_loc_23.1) (h_loc_1913.2.mono fL) (exists_cartan_fixed_pointwise.2.mono h_loc_5461)).2.symm
  have h_loc_5409 : mem_polar_cone_1 (X ⊞₂ C) := (indep_sum_polar_properties h_arg_13146 h_loc_1913.1 h_loc_1913.2 exists_cartan_fixed_pointwise.2).2 exists_cartan_fixed_pointwise.1
  have h_loc_8052 : bou_100 (exi_114 preserves_base_point_free_forms h_arg_2450) (X ⊞₂ C) := fun g hg => by
    rw [smul_box_add, h_loc_1913.2.mono fL g hg, exists_cartan_fixed_pointwise.2.mono h_loc_5461 g hg]
  have mul_vec_eq_zero_of_det_ne_zero : (X ⊞₂ C) ⊞₂ (witt_lift_matrix_condition W top ⊞₂ witt_lift_matrix_condition W Q) = ((X ⊞₂ C) ⊞₂ witt_lift_matrix_condition W top) ⊞₂ witt_lift_matrix_condition W Q :=
    (indep_dist_and_assoc h_loc_13232 h_loc_5409 h_loc_8052 ((bounded_parameter_set_of_loc h_loc_23.1).mono rational_box_approximation_of_coordinates) ((bounded_parameter_set_of_loc h_loc_16678.1).mono jet_eval)).2
  rw [hC, hA, hFE, int_109, mul_vec_eq_zero_of_det_ne_zero, binary_sum_comm (X ⊞₂ C) (witt_lift_matrix_condition W top), ← s2, ← s1]


end PrimeCountingMeasure

end com_125
