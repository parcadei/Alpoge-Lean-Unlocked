module

public import P.AdditivePairingLaws_M09151
public import P.DivEqIffInterval_M91186

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open Real

variable {G : Type*} [Group G] [Fintype G]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

def option_extend_zero {K : Type} (g : K → ℕ → ℝ) : Option K → ℕ → ℝ
  | none => fun _ => 0
  | some t => g t

noncomputable def polynomial_representation_bound (preserves_product_and_polynomial : ℕ → Type) (g : ∀ n, preserves_product_and_polynomial n → ℕ → ℝ) (ρ : ∀ n, F → Option (preserves_product_and_polynomial n)) :
    G → ℕ → ℕ → ℕ → ℝ :=
  fun _ _ n j => (Fintype.card F : ℝ)⁻¹ * ∑ y, option_extend_zero (g n) (ρ n y) j

open scoped Classical in
noncomputable def localized_weight_function (η : ℝ) (preserves_product_and_polynomial : ℕ → Type) (g : ∀ n, preserves_product_and_polynomial n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (preserves_product_and_polynomial n)) (scaled_pair_sum : ι → G) (num start : ι → ℕ) (i : ι) (y : F) : G → ℝ → ℝ :=
  fun τ u => if scaled_pair_sum i = τ then distance_sq_extrapolation_bound η (option_extend_zero (g (num i)) (ρ (num i) y)) (start i) u else 0

theorem extrapolation_smul_sum {Y : Type} [Fintype Y] (η : ℝ) (ψ : Y → ℕ → ℝ) (c : ℝ) (s : ℕ) (u : ℝ) :
    c * ∑ y, distance_sq_extrapolation_bound η (ψ y) s u = distance_sq_extrapolation_bound η (fun j => c * ∑ y, ψ y j) s u := by
  unfold distance_sq_extrapolation_bound
  split_ifs <;> simp

theorem indexed_kernel_reindex (η : ℝ) (preserves_product_and_polynomial : ℕ → Type) (g : ∀ n, preserves_product_and_polynomial n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (preserves_product_and_polynomial n)) (scaled_pair_sum : ι → G) (num start : ι → ℕ) (i : ι) :
    marginal_observable (localized_weight_function η preserves_product_and_polynomial g ρ scaled_pair_sum num start i) =
      indexed_sum_kernel η (polynomial_representation_bound (G := G) preserves_product_and_polynomial g ρ) scaled_pair_sum num start i := by
  classical
  funext τ u
  simp only [marginal_observable, localized_weight_function, indexed_sum_kernel, polynomial_representation_bound, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  split_ifs
  · exact extrapolation_smul_sum η _ _ _ _
  · simp

theorem scaled_interval_sum_reindex_1 (η : ℝ) (preserves_product_and_polynomial : ℕ → Type) (g : ∀ n, preserves_product_and_polynomial n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (preserves_product_and_polynomial n)) (scaled_pair_sum : ι → G) (num start : ι → ℕ) :
    ∑ i, marginal_observable (localized_weight_function η preserves_product_and_polynomial g ρ scaled_pair_sum num start i) =
      scaled_interval_sum η (polynomial_representation_bound (G := G) preserves_product_and_polynomial g ρ) scaled_pair_sum num start := by
  rw [scaled_interval_sum_eq_sum_kernel]
  exact Finset.sum_congr rfl fun i _ => indexed_kernel_reindex η preserves_product_and_polynomial g ρ scaled_pair_sum num start i

theorem kernel_support_of_cutoff (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {η β : ℝ} (hη : 0 < η)
    (hβ : β ≤ Real.log 2) (preserves_product_and_polynomial : ℕ → Type) (g : ∀ n, preserves_product_and_polynomial n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (preserves_product_and_polynomial n)) (hg0 : ∀ n t (j : ℕ), β < ((j : ℝ) + 1) * η → g n t j = 0)
    (hgb : ∀ n t j, |g n t j| ≤ n) (scaled_pair_sum : ι → G) (num start : ι → ℕ) (e : ι → F)
    (he : Function.Injective e) :
    pair_integral (fun norm_bound_operator_action => ExtendedRiemannHypothesis_1.shifted_function_average sh K0 T
        (paired_integrand e (localized_weight_function η preserves_product_and_polynomial g ρ scaled_pair_sum num start) norm_bound_operator_action)) =
      ExtendedRiemannHypothesis_1.shifted_function_average sh K0 T (scaled_interval_sum η (polynomial_representation_bound (G := G) preserves_product_and_polynomial g ρ) scaled_pair_sum num start) := by
  classical
  have h_loc_14791 : ∀ n (o : Option (preserves_product_and_polynomial n)) (j : ℕ), β < ((j : ℝ) + 1) * η → option_extend_zero (g n) o j = 0 := by
    intro n o j hj
    cases o with
    | none => rfl
    | some t => exact hg0 n t j hj
  have h_loc_1861 : ∀ n (o : Option (preserves_product_and_polynomial n)) (j : ℕ), |option_extend_zero (g n) o j| ≤ n := by
    intro n o j
    cases o with
    | none => simp [option_extend_zero]
    | some t => exact hgb n t j
  have hX : ∀ i y, SublatticeShiftAndTailConditions (localized_weight_function η preserves_product_and_polynomial g ρ scaled_pair_sum num start i y) := by
    intro i y τ
    refine ⟨?_, num i, fun u => ?_⟩
    · unfold localized_weight_function
      split_ifs
      · exact measurable_distance_extrapolation _ _ _
      · exact measurable_const
    · unfold localized_weight_function
      split_ifs
      · exact abs_extrapolation_le_sum (Nat.cast_nonneg _) (h_loc_1861 _ _) _ _
      · simp
  have hA : ∀ i, ∃ A : ℝ, ∀ y τ v, localized_weight_function η preserves_product_and_polynomial g ρ scaled_pair_sum num start i y τ v ≠ 0 →
      A ≤ v ∧ v < A + β := by
    intro i
    refine ⟨(start i : ℝ) * η, fun y τ v wed_100 => ?_⟩
    unfold localized_weight_function at wed_100
    split_ifs at wed_100
    · exact mem_window_of_weight_ne_zero hη (h_loc_14791 _ _) wed_100
    · exact absurd rfl wed_100
  rw [← scaled_interval_sum_reindex_1]
  exact pairing_of_narrow_support sh K0 T e he _ hX hβ hA

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
