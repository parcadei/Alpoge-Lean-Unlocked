module

public import P.ReductionOfIntervalQuotients_M29795
public import P.FinsetSumCharacterCongr_M94857

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def nonnegative_scale_weight (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then window_indicator η l else 0
def finite_real_weight (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, window_indicator η l

theorem measurable_bounded_zero : measurable_bounded_on_fundamental_interval p 0 := measurable_bounded_on_fundamental_interval.const 0
theorem measurable_bounded_one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
theorem measurable_bounded_weighted_sum {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, measurable_bounded_on_fundamental_interval p (γ i)) :
    measurable_bounded_on_fundamental_interval p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (measurable_bounded_on_fundamental_interval p) (fun _ _ => measurable_bounded_on_fundamental_interval.add) measurable_bounded_zero h
theorem measurable_bounded_low (l : ℝ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (nonnegative_scale_weight η l j i) := by
  unfold nonnegative_scale_weight
  split_ifs
  exacts [window_indicator_measurable_bounded_1 η l, measurable_bounded_zero]
theorem fundamental_interval_measurable_bound : measurable_bounded_on_fundamental_interval p (finite_real_weight η Λ) :=
  measurable_bounded_one.fg_adjoin_and_is_transcendence_basis (measurable_bounded_weighted_sum (p := p) fun l _ => window_indicator_measurable_bounded_1 η l).1
theorem window_indicator_mul_self (l μ : ℝ) : window_indicator η l μ * window_indicator η l μ = window_indicator η l μ := by
  by_cases h : μ ∈ exists_group_factorization η l <;> simp [window_indicator, h]
theorem window_mul_remainder_zero {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : window_indicator η l μ * finite_real_weight η Λ μ = 0 := by
  by_cases h : μ ∈ exists_group_factorization η l
  · simpa [window_indicator, finite_real_weight, h, tsub_eq_zero_iff_le] using
      Finset.single_le_sum (f := (window_indicator η · μ)) (fun _ _ => zero_le) hl
  · simp [window_indicator, h]
section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l')
include hd
theorem window_index_unique {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ exists_group_factorization η l)
    (hμ' : μ ∈ exists_group_factorization η l') : l = l' :=
  le_antisymm (not_lt.1 fun e => lt_asymm (hμ'.2.trans_le (hd l' hl' l hl e)) hμ.1)
    (not_lt.1 fun e => lt_asymm (hμ.2.trans_le (hd l hl l' hl' e)) hμ'.1)
theorem window_mul_eq_zero {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) :
    window_indicator η l μ * window_indicator η l' μ = 0 := by
  by_cases h : μ ∈ exists_group_factorization η l
  · have h' : μ ∉ exists_group_factorization η l' := fun h' => e (window_index_unique hd hl hl' h h')
    simp [window_indicator, h']
  · simp [window_indicator, h]
theorem sum_windows_add_remainder : ∑ l ∈ Λ, window_indicator η l + finite_real_weight η Λ = 1 :=
  add_tsub_cancel_of_le fun μ => by
    by_cases hex : ∃ l ∈ Λ, μ ∈ exists_group_factorization η l
    · obtain ⟨l, hl, hμ⟩ := hex
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
        simpa [window_indicator, hμ] using window_mul_eq_zero hd hl hl' e.symm μ]
      simp [window_indicator, hμ]
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun l hl => by
        simpa [window_indicator] using fun h => hex ⟨l, hl, h⟩]
      exact zero_le
end Disjoint

theorem siegel_uniformization_digits {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) : siegel_uniformization_1 fun ω (q : σ × Fin n) => admissible_ray_of_local_bounds p q.2 (E q.1 ω) :=
  hE.comp (uniform_fibers_of_equiv (((Equiv.refl σ).arrowCongr (.ofBijective _ (residue_digits_bijective n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
def residue_lift_set (E : characteristic_locus → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) ∧ y = residue_profile_mem D n γ E}

theorem cutoff_reduction_eq_constant_residue_profile : cutoff_reduction D n η Λ = residue_profile_mem D n fun _ => finite_real_weight η Λ := rfl
theorem residue_profile_congr {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : characteristic_locus → ZMod (p ^ n)) :
    residue_profile_mem D n γ E = residue_profile_mem D n γ' E :=
  finset_sum_character_congr_1 fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
include hE
theorem residue_profile_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (c : ℝ≥0) :
    residue_profile_mem D n (c • γ) E = c • residue_profile_mem D n γ E :=
  (residue_profile_add_smul h h c hE).2.1
theorem residue_profile_zero : residue_profile_mem D n 0 E = 0 := by
  simpa [MetricCone.nnreal_zero_smul] using residue_profile_smul (D := D) hE (fun _ => measurable_bounded_zero) 0
theorem residue_lift_pairing_cone : AdditivePairingCone (residue_lift_set D E) := by
  obtain ⟨𝒦, h_loc_5357, mem, -⟩ :=
    D.flat (E := fun i : Fin n => admissible_ray_of_local_bounds p i ∘ E)
      (hE.comp (uniform_fibers_of_equiv (.ofBijective _ (residue_digits_bijective n))))
  refine h_loc_5357.add_102 ⟨⟨0, fun _ => measurable_bounded_zero, (residue_profile_zero hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (residue_profile_smul hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (residue_profile_add_smul hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact h_loc_5357.finset_sum_mem_cone fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem sum_residue_profile {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, measurable_bounded_on_fundamental_interval p (γ q i)) :
    prime_power_fiber_scaling_finset_sum s (fun q => residue_profile_mem D n (γ q) E) = residue_profile_mem D n (∑ q ∈ s, γ q) E := by
  classical
  have hf := residue_lift_pairing_cone (D := D) hE
  induction s using Finset.induction_on with
  | empty => simpa using (residue_profile_zero (D := D) hE).symm
  | insert a s ha ih =>
    have hs : ∀ i, measurable_bounded_on_fundamental_interval p ((∑ q ∈ s, γ q) i) := fun i => by
      rw [Finset.sum_apply]; exact measurable_bounded_weighted_sum fun q _ => h q i
    rw [uniformized_polar_family_bound hf ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((residue_profile_add_smul (h a) hs 0 hE).1).symm
theorem window_pairing_eq_sum_integrals {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (residue_profile_mem D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((window_indicator η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(residue_profile_add_smul (D := D) (fun i => measurable_bounded_low l j i) hγ 0 hE).2.2,
    ← Finset.sum_subset (Finset.range_mono hj)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [nonnegative_scale_weight, Finset.mem_range.1 hi]
  · intro i _ hi
    simp [nonnegative_scale_weight, Finset.mem_range.not.1 hi]
omit hE in
theorem window_indicator_moments {l : ℝ} (h : HomogeneousEliminationData p η l) : ∫ μ, (window_indicator η l μ : ℝ) ∂D.m = det_scaled_evaluations_eq_smul η := by
  rw [D.measure_eq_real_line (le_trans (by norm_num) h.meromorphic_data)]
  exact h.window_indicator_moments.1
theorem valuation_pairing_eq_scaled_coeff {l : ℝ} (h : HomogeneousEliminationData p η l) {j : ℕ} (hj : j ≤ n) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (witt_lift_matrix_condition W E) = j * det_scaled_evaluations_eq_smul η := by
  rw [← residue_profile_one (D := D) hE, window_pairing_eq_sum_integrals (D := D) hE hj fun _ => measurable_bounded_one]
  simp [window_indicator_moments h]
theorem residue_profile_pairing_eq {l : ℝ} (h : HomogeneousEliminationData p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (residue_profile_mem D n (nonnegative_scale_weight η l j') E) = j * det_scaled_evaluations_eq_smul η := by
  rw [window_pairing_eq_sum_integrals (D := D) hE (hj.trans hj') fun i => measurable_bounded_low l j' i,
    Finset.sum_eq_card_nsmul (b := det_scaled_evaluations_eq_smul η) fun i hi => ?_]
  · simp
  simp only [nonnegative_scale_weight, if_pos ((Finset.mem_range.1 hi).trans_le hj), window_indicator_mul_self, window_indicator_moments h]
theorem cutoff_pairing_zero {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (cutoff_reduction D n η Λ E) = 0 := by
  rw [cutoff_reduction_eq_constant_residue_profile, window_pairing_eq_sum_integrals (D := D) hE hj fun _ => fundamental_interval_measurable_bound]
  simp [window_mul_remainder_zero hl]
theorem distinct_residue_profiles_orthogonal (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (residue_profile_mem D n (nonnegative_scale_weight η l' j') E) = 0 := by
  rw [window_pairing_eq_sum_integrals (D := D) hE hj fun i => measurable_bounded_low l' j' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold nonnegative_scale_weight
  split_ifs <;> simp [window_mul_eq_zero hd hl hl' e]
theorem sum_scaled_components_add_cutoff (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun l : Λ => residue_profile_mem D n (nonnegative_scale_weight η l n) E) ⊞₂ cutoff_reduction D n η Λ E = witt_lift_matrix_condition W E := by
  rw [sum_residue_profile (D := D) hE _ fun q : Λ => measurable_bounded_low (η := η) q n, cutoff_reduction_eq_constant_residue_profile,
    ← (residue_profile_add_smul (D := D) ?_ (fun _ => fundamental_interval_measurable_bound) 0 hE).1, ← residue_profile_one (D := D) hE]
  · refine residue_profile_congr (fun i hi => ?_) E
    simp only [Pi.add_apply, Finset.sum_apply, nonnegative_scale_weight, if_pos hi, Finset.sum_coe_sort Λ (window_indicator η)]
    exact sum_windows_add_remainder hd
  · exact fun i => by rw [Finset.sum_apply]; exact measurable_bounded_weighted_sum fun q _ => measurable_bounded_low _ _ _
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
