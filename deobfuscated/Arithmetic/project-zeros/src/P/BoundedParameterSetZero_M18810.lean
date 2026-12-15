module
public import P.IndepProjectiveWeightBound_M73815
public import P.UniformizationRowSum_M52907
public import P.FinsetSumMemCone_M67075
public import P.FiltrationEqSumIncrements_M96553
public import P.DistLeOfRareResidueError_M99724
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumCharacterCongr_M81169
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DistLeOfRareResidueError_M07926
public import P.RealPlaceFactorCongr_M90316

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ResidueAverages

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem bounded_parameter_set_zero {Γ : Type} (Y : characteristic_locus → Γ) : bou_100 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.nnreal_zero_smul]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.nnreal_zero_smul]

omit [W.IsDense] in
private theorem bounded_parameter_finset_sum_1 {Γ : Type} {Y : characteristic_locus → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, bou_100 Y (u i)) : bou_100 Y (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have hl : ∀ i ∈ s.toList, bou_100 Y (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact bounded_parameter_set_zero Y
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ModularMeasures.exists_uniform_witt_bound_1 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem sign_order_of_weights_valid {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) :
    sign_order_condition_1 n (sign_order_of_weights_1 r a b) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨(r - (i : ℕ)) • B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · simp only [sign_order_of_weights_1, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hB m μ) _) (hB' m μ)
  · simp only [sign_order_of_weights_1, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hd m μ) _) (hd' m μ)
  · simp only [sign_order_of_weights_1, hz m hm, hz' m hm, _root_.smul_zero, add_zero]

private theorem measurable_component {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (j : ℕ) : measurable_bounded_on_fundamental_interval p (a j) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm j, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB j μ⟩⟩

private theorem measurable_fin_combination {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) (j : ℕ)
    (i : Fin (r + 1)) : measurable_bounded_on_fundamental_interval p (indexed_majorant r (a j) (b j) i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, -, -⟩ := hb
  refine ⟨((hm j).const_smul _).add (hm' j), ⟨(r - (i : ℕ)) • B + B', ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  simp only [indexed_majorant, Pi.add_apply, Pi.smul_apply]
  exact add_le_add (nsmul_le_nsmul_right (hB j μ) _) (hB' j μ)

private theorem digit_observable_of_lt {j k : ℕ} (hjk : j < k) (analytic_bound_of_normalizer_reduction : k ≤ n) :
    observable_relation (residue_digit_family_1 Z j) (reduce_coordinates k fun α ω => Z ω α) := by
  intro ω ω' h
  funext α
  have h1 := congrFun h α
  simp only [residue_digit_family_1]
  rw [← ray_truncate_of_lt hjk analytic_bound_of_normalizer_reduction (Z ω α), ← ray_truncate_of_lt hjk analytic_bound_of_normalizer_reduction (Z ω' α)]
  exact congrArg (admissible_ray_of_local_bounds p j) h1

private theorem uniform_residue_digit (int_109 : siegel_uniformization_1 Z) {k : ℕ} (hk : k < n) : siegel_uniformization_1 (residue_digit_family_1 Z k) := by
  have hG := PrimeLocalAnalysis.siegel_uniformization_digits (E := fun α ω => Z ω α) int_109
  let f : (Fin (r + 1) × Fin n → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
    { toFun := fun x α => x (α, ⟨k, hk⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun a => y a.1, rfl⟩
  exact hG.comp (prime_condition_of_surjective f hf)

private theorem digit_observable_of_extension (int_109 : siegel_uniformization_1 Z) {Δ : Type} {Z' : characteristic_locus → Δ} (h_loc_13163 : Indep Z Z') {k : ℕ} (hk : k < n) :
    Indep (residue_digit_family_1 Z k) (exi_114 Z' (reduce_coordinates k fun α ω => Z ω α)) := by
  have h_le_1965 := indep_reduced_upper_digits (E := fun α ω => Z ω α) int_109 (i := k) hk.le
  have hf1 : observable_relation (residue_digit_family_1 Z k) (upper_digits k fun α ω => Z ω α) := by
    intro ω ω' h
    funext α
    exact congrFun h ⟨(α, ⟨k, hk⟩), le_rfl⟩
  have hi1 : Indep (residue_digit_family_1 Z k) (reduce_coordinates k fun α ω => Z ω α) :=
    h_le_1965.symm.mono hf1 (FiniteMeasureModels.random_variable_relation_refl _)
  have h_ne_zero_828 : observable_relation (exi_114 (residue_digit_family_1 Z k) (reduce_coordinates k fun α ω => Z ω α)) Z := by
    intro ω ω' h
    exact Prod.ext (funext fun α => congrArg (admissible_ray_of_local_bounds p k) (congrFun h α))
      (funext fun α => congrArg (dist_le_of_rare_residue_error p k) (congrFun h α))
  have norm_inv_two_mul_i_le_one : Indep Z' (exi_114 (residue_digit_family_1 Z k) (reduce_coordinates k fun α ω => Z ω α)) :=
    h_loc_13163.symm.mono (FiniteMeasureModels.random_variable_relation_refl _) h_ne_zero_828
  exact (Indep.indep_pair_reassoc norm_inv_two_mul_i_le_one hi1).2

include S in
private theorem projective_weight_family_bound (hW : com_125.pri_102) (int_109 : siegel_uniformization_1 Z) {Δ : Type} {Z' : characteristic_locus → Δ}
    (h_loc_13163 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, com_125.nonnegative_function_family_bound n (ω v)) (hc : ∀ v, com_125.nonnegative_function_family_bound n (c v))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) (s : OnePoint (ZMod p)) (k : ℕ) :
    k ≤ n → ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, bou_100 Z' (y v)) →
      isi_100 (real_place_factor p N (fun v => prime_power_fiber_scaling_finset_sum (Finset.range k) (fun j =>
              marked_fiber_transform D (indexed_majorant r (ω v j) (c v j)) (residue_digit_family_1 Z j) (ℓ v)) ⊞₂ y v) s) ^ 2 ≤
        ∑ j ∈ Finset.range k, projective_family_weight_1 p r N ω c j + isi_100 (real_place_factor p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro _ y _
    simp [prime_power_fiber_scaling_finset_sum, zero_box_add_1]
  | succ k ih =>
    intro hk y hy
    have analytic_bound_of_normalizer_reduction : k < n := hk
    have hsplit : ∀ v ∈ N,
        prime_power_fiber_scaling_finset_sum (Finset.range (k + 1)) (fun j => marked_fiber_transform D (indexed_majorant r (ω v j) (c v j)) (residue_digit_family_1 Z j) (ℓ v)) ⊞₂ y v =
          marked_fiber_transform D (indexed_majorant r (ω v k) (c v k)) (residue_digit_family_1 Z k) (ℓ v) ⊞₂
            (prime_power_fiber_scaling_finset_sum (Finset.range k) (fun j => marked_fiber_transform D (indexed_majorant r (ω v j) (c v j)) (residue_digit_family_1 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v wed_100
      obtain ⟨𝒦, h_loc_5357, hmem, h_loc_758⟩ := exists_marked_fiber_set (D := D) int_109 (ℓ v)
      have hP : ∀ j < n, marked_fiber_transform D (indexed_majorant r (ω v j) (c v j)) (residue_digit_family_1 Z j) (ℓ v) ∈ 𝒦 :=
        fun j hj => hmem _ (measurable_fin_combination (hω v) (hc v) j) j hj
      have hB : prime_power_fiber_scaling_finset_sum (Finset.range k) (fun j => marked_fiber_transform D (indexed_majorant r (ω v j) (c v j)) (residue_digit_family_1 Z j) (ℓ v)) ∈ 𝒦 :=
        h_loc_5357.finset_sum_mem_cone fun j hj => hP j (by simp at hj; omega)
      rw [PrimeAverages.character_sum_range_succ h_loc_5357 (fun j hj => hP j (by omega)), binary_sum_comm (prime_power_fiber_scaling_finset_sum _ _)]
      have h := (polar_cone_of_indep h_loc_13163 (h_loc_758 _ (hP k analytic_bound_of_normalizer_reduction)).1 (h_loc_758 _ hB).1
        (h_loc_758 _ (h_loc_5357.box _ (hP k analytic_bound_of_normalizer_reduction) _ hB)).1 (h_loc_758 _ (hP k analytic_bound_of_normalizer_reduction)).2 (h_loc_758 _ hB).2
        (bounded_parameter_set_zero Z') (hy v wed_100)).2.2
      rw [box_zero_eq_top, zero_box_add_1] at h
      exact h.symm
    have h_mem_514 : ∀ v ∈ N, bou_100 (exi_114 Z' (reduce_coordinates k fun α ω => Z ω α))
        (prime_power_fiber_scaling_finset_sum (Finset.range k) (fun j => marked_fiber_transform D (indexed_majorant r (ω v j) (c v j)) (residue_digit_family_1 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v wed_100
      refine ModularMeasures.exists_uniform_witt_bound_1 (bounded_parameter_finset_sum_1 _ _ fun j hj => ?_)
        ((hy v wed_100).mono (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _))
      have hj' := Finset.mem_range.mp hj
      exact (((marked_fiber_transform_bounded (D := D) (uniform_residue_digit int_109 (by omega)) (measurable_fin_combination (hω v) (hc v) j)
        (ℓ v)).2.mono (digit_observable_of_lt hj' analytic_bound_of_normalizer_reduction.le))).mono (FiniteMeasureModels.coordinate_pair_relation _ _)
    have h_loc_18474 := projective_subset_weight_bound (D := D) hW S (uniform_residue_digit int_109 analytic_bound_of_normalizer_reduction) (digit_observable_of_extension int_109 h_loc_13163 analytic_bound_of_normalizer_reduction) N
      (fun v => ω v k) (fun v => c v k) (fun v => measurable_component (hω v) k) (fun v => measurable_component (hc v) k)
      ℓ hℓ h_mem_514 s
    have hb : projective_family_weight_1 p r N (fun v => com_125.Cone.pri_103 1 (ω v k)) (fun v => com_125.Cone.pri_103 1 (c v k)) 0 =
        projective_family_weight_1 p r N ω c k := by
      simp [projective_family_weight_1, com_125.Cone.fin_112, com_125.Cone.pri_103]
    have h_loc_17198 := ih analytic_bound_of_normalizer_reduction.le hy
    rw [real_place_factor_congr_1 hsplit s, Finset.sum_range_succ]
    linarith

theorem prime_measure_family_estimate (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {Δ : Type} {Z' : characteristic_locus → Δ}
    (h_loc_13163 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, com_125.nonnegative_function_family_bound n (ω v)) (hc : ∀ v, com_125.nonnegative_function_family_bound n (c v))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => optional_residue_weight S n (sign_order_of_weights_1 r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      ∑ j ∈ Finset.range n, projective_family_weight_1 p r N ω c j + isi_100 (real_place_factor p N y s) ^ 2 := by
  have h1 := sign_order_family_estimate (D := D) S int_109 h_loc_13163 N (fun v => sign_order_of_weights_1 r (ω v) (c v))
    (fun v => sign_order_of_weights_valid (hω v) (hc v)) ℓ hy s
  exact (pow_le_pow_left₀ (matrix_norm_nonneg _) h1 2).trans
    (projective_weight_family_bound (D := D) S hW int_109 h_loc_13163 N ω c hω hc ℓ hℓ s n le_rfl hy)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
