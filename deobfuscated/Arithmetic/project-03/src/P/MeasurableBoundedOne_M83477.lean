module

public import P.ReductionOfIntervalQuotients_M89986
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def nonnegative_scale_weight (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then window_indicator η l else 0
def finite_real_weight (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, window_indicator η l

theorem measurable_bounded_zero : measurable_bounded_on_fundamental_interval p 0 := measurable_bounded_on_fundamental_interval.const 0
theorem measurable_bounded_one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
theorem measurable_bounded_weighted_sum {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, measurable_bounded_on_fundamental_interval p (γ i)) :
    measurable_bounded_on_fundamental_interval p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => measurable_bounded_on_fundamental_interval.add) measurable_bounded_zero h
theorem measurable_bounded_low (l : ℝ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (nonnegative_scale_weight η l j i) := by
  unfold nonnegative_scale_weight
  split_ifs
  exacts [window_indicator_measurable_bounded_1 η l, measurable_bounded_zero]
theorem fundamental_interval_measurable_bound : measurable_bounded_on_fundamental_interval p (finite_real_weight η Λ) :=
  measurable_bounded_one.fg_adjoin_and_is_transcendence_basis (measurable_bounded_weighted_sum (p := p) fun l _ => window_indicator_measurable_bounded_1 η l).1

theorem window_indicator_mul_self (l μ : ℝ) : window_indicator η l μ * window_indicator η l μ = window_indicator η l μ := by
  by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
theorem window_mul_remainder_zero {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : window_indicator η l μ * finite_real_weight η Λ μ = 0 := by
  by_cases hμ : μ ∈ exists_group_factorization η l
  · have : window_indicator η l μ ≤ ∑ l ∈ Λ, window_indicator η l μ :=
      Finset.single_le_sum (f := (window_indicator η · μ)) (fun _ _ => zero_le) hl
    rw [window_indicator, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [finite_real_weight, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [window_indicator, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l')
include hd
theorem window_index_unique {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ exists_group_factorization η l) (hμ' : μ ∈ exists_group_factorization η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem window_mul_eq_zero {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : window_indicator η l μ * window_indicator η l' μ = 0 := by
  by_cases hμ : μ ∈ exists_group_factorization η l
  · rw [window_indicator, window_indicator, Set.indicator_of_notMem fun hμ' => e (window_index_unique hd hl hl' hμ hμ'), mul_zero]
  · rw [window_indicator, Set.indicator_of_notMem hμ, zero_mul]
theorem sum_windows_add_remainder : ∑ l ∈ Λ, window_indicator η l + finite_real_weight η Λ = 1 := by
  funext μ
  rw [finite_real_weight, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ exists_group_factorization η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (window_indicator η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (window_index_unique hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (window_indicator η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem siegel_uniformization_digits {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) : siegel_uniformization_1 fun ω (q : σ × Fin n) => admissible_ray_of_local_bounds p q.2 (E q.1 ω) :=
  hE.comp (uniform_fibers_of_equiv ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (residue_digits_bijective (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def residue_lift_set (E : characteristic_locus → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) ∧ y = residue_profile_mem D n γ E}

theorem cutoff_reduction_eq_constant_residue_profile : cutoff_reduction D n η Λ = residue_profile_mem D n fun _ => finite_real_weight η Λ := rfl
theorem residue_profile_congr {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : characteristic_locus → ZMod (p ^ n)) :
    residue_profile_mem D n γ E = residue_profile_mem D n γ' E := finset_sum_character_congr_1 fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
include hE
theorem residue_profile_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (c : ℝ≥0) :
    residue_profile_mem D n (c • γ) E = c • residue_profile_mem D n γ E := (residue_profile_add_smul h h c hE).2.1
theorem residue_profile_zero : residue_profile_mem D n 0 E = 0 := by
  simpa using residue_profile_smul (D := D) hE (γ := 0) (fun _ => measurable_bounded_zero) 0

theorem residue_lift_pairing_cone : AdditivePairingCone (residue_lift_set D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => admissible_ray_of_local_bounds p i ∘ E)
    (hE.comp (uniform_fibers_of_equiv (Equiv.ofBijective _ (residue_digits_bijective (p := p) n))))
  refine flat.add_102 ⟨⟨0, fun _ => measurable_bounded_zero, (residue_profile_zero hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (residue_profile_smul hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (residue_profile_add_smul hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.finset_sum_mem_cone fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem sum_residue_profile {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, measurable_bounded_on_fundamental_interval p (γ q i)) :
    prime_power_fiber_scaling_finset_sum s (fun q => residue_profile_mem D n (γ q) E) = residue_profile_mem D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_character_empty, Finset.sum_empty, residue_profile_zero hE]
  | insert a s ha ih =>
    rw [uniformized_polar_family_bound (residue_lift_pairing_cone hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (residue_profile_add_smul (h a) (fun i => Finset.sum_apply i s γ ▸ measurable_bounded_weighted_sum fun q _ => h q i) 1 hE).1]

theorem window_pairing_eq_sum_integrals {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (residue_profile_mem D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((window_indicator η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(residue_profile_add_smul (measurable_bounded_low l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [nonnegative_scale_weight, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [nonnegative_scale_weight, Finset.mem_range.1 hi]

omit hE in
theorem window_indicator_moments {l : ℝ} (h : HomogeneousEliminationData p η l) : ∫ μ, (window_indicator η l μ : ℝ) ∂D.m = det_scaled_evaluations_eq_smul η := by
  rw [D.measure_eq_real_line (le_trans (by norm_num) h.meromorphic_data), h.window_indicator_moments.1]

theorem valuation_pairing_eq_scaled_coeff {l : ℝ} (h : HomogeneousEliminationData p η l) {j : ℕ} (hj : j ≤ n) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (witt_lift_matrix_condition W E) = j * det_scaled_evaluations_eq_smul η := by
  rw [← residue_profile_one (D := D) hE, window_pairing_eq_sum_integrals hE hj fun _ => measurable_bounded_one]
  simp [window_indicator_moments h]
theorem residue_profile_pairing_eq {l : ℝ} (h : HomogeneousEliminationData p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (residue_profile_mem D n (nonnegative_scale_weight η l j') E) = j * det_scaled_evaluations_eq_smul η := by
  rw [window_pairing_eq_sum_integrals hE (hj.trans hj') (measurable_bounded_low l j'), Finset.sum_congr rfl fun i hi => by
    rw [nonnegative_scale_weight, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [window_indicator_mul_self, window_indicator_moments h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem cutoff_pairing_zero {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (cutoff_reduction D n η Λ E) = 0 := by
  rw [cutoff_reduction_eq_constant_residue_profile, window_pairing_eq_sum_integrals hE hj fun _ => fundamental_interval_measurable_bound]
  simp [window_mul_remainder_zero hl]
theorem distinct_residue_profiles_orthogonal (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) (residue_profile_mem D n (nonnegative_scale_weight η l' j') E) = 0 := by
  rw [window_pairing_eq_sum_integrals hE hj (measurable_bounded_low l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold nonnegative_scale_weight
  split_ifs <;> simp [window_mul_eq_zero hd hl hl' e]

theorem sum_scaled_components_add_cutoff (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun l : Λ => residue_profile_mem D n (nonnegative_scale_weight η l n) E) ⊞₂ cutoff_reduction D n η Λ E = witt_lift_matrix_condition W E := by
  rw [sum_residue_profile hE _ fun (l : Λ) => measurable_bounded_low l n, cutoff_reduction_eq_constant_residue_profile, ← (residue_profile_add_smul (fun i => Finset.sum_apply i _
    (fun l : Λ => nonnegative_scale_weight η l n) ▸ measurable_bounded_weighted_sum fun l _ => measurable_bounded_low l n i) (fun _ => fundamental_interval_measurable_bound) 1 hE).1,
    ← residue_profile_one (D := D) hE]
  refine residue_profile_congr (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← sum_windows_add_remainder hd, ← Finset.sum_coe_sort Λ]
  simp only [nonnegative_scale_weight, ite_eq_left hi]

end Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
