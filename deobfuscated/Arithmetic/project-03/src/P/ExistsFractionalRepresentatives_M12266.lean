module

public import P.LimitModelAffineTransfer_M50273
public import P.LocalDerivationDefectLe_M51411

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : Mri_100.compatible_ring_filtrations α α') {ϱ : ℕ}

def frobenius_iterate_weight (ϱ f : ℕ) (x : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) M) (i : ℕ) : ℝ :=
  finite_step_measure (fun n => (core_of_compatible_pair p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) (core_of_compatible_pair p h (f + i) 0 ϱ) x)

theorem exists_fractional_representatives {I : Type} [Fintype I] {e c : weighted_atlas_transform.CoreHypotheses M} {Γ Γ₀ Γ₁ : Set ℝ} (C : AnalyticLocalSection e α α' ϱ Γ I)
    (h₁ : Mri_100.weighted_witt_matrix_condition e.z e.z' α) (h₂ : Mri_100.weighted_witt_matrix_condition e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : CutoffFiltrationCompatibility e c fun m => core_of_compatible_pair p h (f + i) (τ m) ϱ) {X : SaturatedSiegelFamilyData M}
    (hX : X.polynomial_measure_principle) (hXe : ∀ u : M.toint_102.admissible_endomorphisms, (∀ S, Mri_100.filtration_pair_compatible_1 e.z e.z' S → S.transform_submodule u ≤ S) →
      ∀ q, (X.b q).transform_submodule u ≤ X.b q)
    (g₀ : eq_zero_of_grid_vanishing (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, eq_zero_of_grid_vanishing (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : eq_zero_of_grid_vanishing (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.rank_preserving_evaluation_bound Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.rank_preserving_evaluation_bound Γ₁ δ₁)) ≤ β) :
    Con_101.is_term_conditional_prod (IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i') (0 : K) (core_of_compatible_pair p h (f + i') 0 ϱ) (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))
      ((core_of_compatible_pair p h (f + i') 0 ϱ).submodule_value_eq_limit Unit (IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (frobenius_iterate_weight h ϱ f (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) i' - frobenius_iterate_weight h ϱ f (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have invariant_eq_prod_one_sub_sq := (prime_power_grid_subset p f i₀).trans g₀
  have hx := C.abs_floor_prime_power_mul_le (p := p) f
  have left_representation := C.floor_prime_power_shift h h₁ h₂ f i₀ (g₀.trans s₀)
  have sum_coeff_smul_monomial_eq_aeval := C.floor_prime_power_shift h h₁ h₂ f i' g'
  have h_loc_1109 := C.limit_model_shifted_floor h h₁ h₂ f zero (invariant_eq_prod_one_sub_sq.trans s₀)
  have rep := C.diagonal_submodule_limit hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.limit_model_shifted_floor h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, h_arg_11164⟩ := C.exists_submodule_limit_model_2 fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + filtered_sign_index (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have mab_100 : Con_101.is_term_conditional_prod (IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) d (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))
      (IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX)) ≤ 4 * val (C.E (C.rank_preserving_evaluation_bound Γ₀ δ₀)) := by
    rw [matrix_action_at_zero, matrix_action_at_zero]
    refine C.filtration_eq_of_compl_steps h_arg_11164 rep (fun k hk => ?_) _ (by rw [det_projective_point_matrix]; exact one_ne_zero)
    rw [← C.floor_mul_add_eq_filtered_sign hN (pos i) (hτ _) invariant_eq_prod_one_sub_sq hδ₀ hk]
    congr 1
    push_cast; ring
  have local_derivation_defect_le : C.reindexed_fiber_set C.m (C.central_projection (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f) (X.exists_glued_residue_data (projective_point_matrix (0 : K)) _)) :=
    OrthogonalIdempotentDecomposition_1.reindexed_fiber_mem fun m => glued_residue_uniform_bounds X (by rw [C.sum_compl_coordinates_mul_nonneg, Set.inter_self])
      (fun q => uniform_test_bounds_iff.2 (hXe _ (C.the_104 m) q)) _ _
  have core := C.constant_on_fibers_off_finset (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) local_derivation_defect_le
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + filtered_sign_index (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.multiplicity_eq_outside_exceptional_set hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.multiplicity_eq_outside_exceptional_set hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (core_of_compatible_pair p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(h_loc_1109 n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← OrthogonalIdempotentDecomposition_1.limit_model_affine_transfer p hx f i₀ hX (fun k => filtered_sign_index_bounds (pos _) le_rfl _) left_representation,
    ← OrthogonalIdempotentDecomposition_1.limit_model_affine_transfer p hx f i' hX (fun k => filtered_sign_index_bounds (pos _) le_rfl _) sum_coeff_smul_monomial_eq_aeval,
    ← OrthogonalIdempotentDecomposition_1.limit_model_affine_transfer p hx f i hX (fun k => filtered_sign_index_bounds (pos _) (hτ _).1 _) h_arg_11164, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [sum_coeff_smul_monomial_eq_aeval.submodule_value_eq_limit, frobenius_iterate_weight, frobenius_iterate_weight]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (Con_101.symm_rel_triangle _ _ _).trans ((add_le_add core ((C.controlled_product_transfer_le _ _ _).trans mab_100)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem exists_compatible_endomorphism (ϱ f : ℕ) {X : SaturatedSiegelFamilyData M} (hX : X.polynomial_measure_principle) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : weighted_atlas_transform.CoreHypotheses M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toint_102.admissible_endomorphisms, (∀ S, Mri_100.filtration_pair_compatible_1 e.z e.z' S → S.transform_submodule u ≤ S) → ∀ q, (X.b q).transform_submodule u ≤ X.b q) →
      Mri_100.weighted_witt_matrix_condition e.z e.z' α → Mri_100.weighted_witt_matrix_condition e.z e.z' α' → CutoffFiltrationCompatibility e c (fun m => core_of_compatible_pair p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        Con_101.is_term_conditional_prod (IterateGrowthBounds.iterate_eq_of_filtration_agreement j' (0 : K) (core_of_compatible_pair p h j' 0 ϱ) (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))
          ((core_of_compatible_pair p h j' 0 ϱ).submodule_value_eq_limit Unit (IterateGrowthBounds.iterate_eq_of_filtration_agreement j (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (frobenius_iterate_weight h ϱ f (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => positive_part_sub_le_log_ratio _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, frobenius_iterate_weight h ϱ f (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := exists_uniform_section_delta α α' ϱ (finite_grid_inter_interval (prime_pow_pos p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := eventually_two_div_prime_pow_le p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, eq_zero_of_grid_vanishing (p ^ (f + i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => finite_grid_inter_interval (prime_pow_pos p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := exists_uniform_section_delta α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := eventually_two_div_prime_pow_le p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := exists_siegel_combination_matrix p h ϱ e h₁ h₂ (Γ := eq_zero_of_grid_vanishing (p ^ (f + i')) 0 ∪ (eq_zero_of_grid_vanishing (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, eq_zero_of_grid_vanishing (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (finite_grid_inter_interval (prime_pow_pos p _) _ _ _).union ((finite_grid_inter_interval (prime_pow_pos p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := eq_zero_of_grid_vanishing (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := eq_zero_of_grid_vanishing (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, eq_zero_of_grid_vanishing (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := eq_zero_of_grid_vanishing (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := eq_zero_of_grid_vanishing (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, eq_zero_of_grid_vanishing (p ^ (f + i)) (τ m)))
  refine (exists_fractional_representatives h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => eq_zero_of_grid_vanishing (p ^ (f + i)) (τ m)) (abs_le.1 (C.nat_abs_le_level_bound k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
