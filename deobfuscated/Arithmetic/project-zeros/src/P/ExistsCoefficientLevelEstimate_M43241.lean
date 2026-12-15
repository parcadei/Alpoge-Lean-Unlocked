module
public import P.BoxGluingCoordinate_M27275
public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.MapFieldElement_M13273

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

section h_arg_5359

variable {p : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)}

private theorem weighted_condition_zero (N : Sig_100 Ω) : N.weighted_witt_matrix_condition 0 := (N.adj_100.filtration_split_iff 0).2 (by simp)

private theorem local_approximation_smul_1 {N : Sig_100 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.local_approximation_bound p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.local_approximation_bound p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using Sig_100.local_approximation_bound.prime_condition_of_weighted_matrix (N := N) (p := p) (D := D) (weighted_condition_zero N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [Mri_100.smul_step_bounds ha, Mri_100.smul_step_bounds ha, e]
    exact h1

private theorem signed_level_smul_2 {N : Sig_100 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : signed_level_condition N p y) (a : ℝ≥0) :
    signed_level_condition N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => local_approximation_smul_1 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

private theorem signed_level_sum {N : Sig_100 Ω} {σ : Type} (s : Finset σ) (u : σ → Ω.F)
    (hu : ∀ i, signed_level_condition N p fun _ (_ : Unit) => u i) : signed_level_condition N p fun _ (_ : Unit) => prime_power_fiber_scaling_finset_sum s u := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => exact signed_level_condition.prime_condition_of_weighted_matrix fun _ _ => weighted_condition_zero _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hu i).box ih

private theorem signed_cone_map_sum {M : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp [Fin_101.cone_map_zero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, Fin_101.map_binary_sum, ih]

private theorem gram_eval_sum_smul {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : characteristic_locus) :
    PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PrimeLocalAnalysis.form_add_period, PrimeLocalAnalysis.gram_form_smul]
    simp only [ih]

private def coordinate_weighted_polynomial (p r m : ℕ) (α : Fin (r + 1)) : weighted_polynomial_submodule_of_lattice_pairs p m :=
  ∑ l : Fin (r + 1), scalar_step_matrix r (1 : ZMod (p ^ (m + 1))) α l • (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)

private theorem coordinate_weight_self (r m : ℕ) (α : Fin (r + 1)) : coordinate_weighted_polynomial p r m α (α : ℕ) = 1 := by
  unfold coordinate_weighted_polynomial
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [scalar_step_matrix, lie_preservation_equations]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [lie_preservation_equations, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem coordinate_weight_absolute_condition (r m : ℕ) (α : Fin (r + 1)) : matrix_absolute_value_condition_1 (coordinate_weighted_polynomial p r m α) := by
  rw [primitive_iff_reduction_ne_zero]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduce_finsupp_mod_prime, Finsupp.mapRange_apply, coordinate_weight_self, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [admissible_ray_of_local_bounds] at h1

private theorem coordinate_eval_eq_valuation (ι : ℕ ↪ ℕ) (r m : ℕ) (α : Fin (r + 1)) :
    (fun ω => exists_unique_power_series_lift ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) α) =
      exists_valuation_comparison_family ι (coordinate_weighted_polynomial p r m α) := by
  funext ω
  simp only [exists_valuation_comparison_family, coordinate_weighted_polynomial, gram_eval_sum_smul, exists_unique_power_series_lift, Matrix.mulVec, dotProduct, Int.cast_one]

private theorem coefficient_step_sub_smul {r : ℕ} {U : Set ℝ} (hUI : U ⊆ ima_100 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    com_125.mat_100 p (eq_zero_of_forall_lie_eq_zero c U α j - eq_zero_of_forall_lie_eq_zero c U α (j + 1)) = (c α j - c α (j + 1)) • recursive_weight_bound U := by
  funext μ
  simp only [com_125.mat_100, eq_zero_of_forall_lie_eq_zero, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [Ari_102.Pri_101.recursive_weight_bound, hμ]

end h_arg_5359

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

theorem exists_coefficient_level_estimate (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition (m + 1) c) :
    ∃ y : Ω.F, (∀ k, signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => y) ∧
      induced_element_map hφ y = theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) 1 := by
  classical
  have hγ : InseparableResidueComparison p (recursive_weight_bound U) := residue_comparison_of_measurable_subset hU.measurableSet hUI
  refine ⟨prime_power_fiber_scaling_finset_sum Finset.univ fun α : Fin (r + 1) => prime_power_fiber_scaling_finset_sum (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (homogeneous_gluing_base_change (coordinate_weighted_polynomial p r m α) (j + 1)), fun k => ?_, ?_⟩
  · exact signed_level_sum _ _ fun α => signed_level_sum _ _ fun j =>
      signed_level_smul_2 (box_gluing_coordinate X k (coordinate_weighted_polynomial p r m α) (j + 1)) _
  · show Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) _ = _
    rw [signed_cone_map_sum]
    unfold theta_signed_value com_125.Cone.homogeneous_mem_span_of_degree_gt
    congr 1
    funext α
    rw [signed_cone_map_sum]
    unfold com_125.sum_filtration_increments prime_power_fiber_scaling_finset_sum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (homogeneous_gluing_base_change (coordinate_weighted_polynomial p r m α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : matrix_absolute_value_condition_1 (coordinate_weighted_polynomial p r m α) := coordinate_weight_absolute_condition r m α
    have hE := coordinate_eval_eq_valuation (p := p) ι r m α
    rw [Fin_101.map_cone_smul, hX (homogeneous_gluing_base_change (coordinate_weighted_polynomial p r m α) (j + 1)) (Or.inl hN), S.submodule_constructions_eq_of_fg hN, S.gluing_component_eq_comparison hγ hu hj',
      coefficient_step_sub_smul hUI, ← S.eisenstein_series_scale hγ _ hj' (uniformization_of_residue_condition (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
