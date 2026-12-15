module

public import P.LimitModelAffineTransfer_M50273
public import P.LocalDerivationDefectLe_M51411

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {α α' : M.F} (h : Mri_100.compatible_ring_filtrations α α') {ϱ : ℕ}

def frobenius_iterate_weight (ϱ f : ℕ) (x : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) M) (i : ℕ) : ℝ :=
  finite_step_measure (fun n => (core_of_compatible_pair p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) (core_of_compatible_pair p h (f + i) 0 ϱ) x)

theorem exists_fractional_representatives {I : Type} [Fintype I] {e c : weighted_atlas_transform.CoreHypotheses M} {Γ Γ₀ Γ₁ : Set ℝ}
    (C : AnalyticLocalSection e α α' ϱ Γ I) (h₁ : Mri_100.weighted_witt_matrix_condition e.z e.z' α) (h₂ : Mri_100.weighted_witt_matrix_condition e.z e.z' α')
    {f i₀ i i' : ℕ} {τ : ℤ → ℝ} (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1)
    (hc : CutoffFiltrationCompatibility e c fun m => core_of_compatible_pair p h (f + i) (τ m) ϱ) {X : SaturatedSiegelFamilyData M} (hX : X.polynomial_measure_principle)
    (hXe : ∀ u : M.toint_102.admissible_endomorphisms, (∀ S, Mri_100.filtration_pair_compatible_1 e.z e.z' S → S.transform_submodule u ≤ S) →
      ∀ q, (X.b q).transform_submodule u ≤ X.b q)
    (g₀ : eq_zero_of_grid_vanishing (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, eq_zero_of_grid_vanishing (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : eq_zero_of_grid_vanishing (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ}
    (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀) (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁)
    (b₀ : val (C.E (C.rank_preserving_evaluation_bound Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.rank_preserving_evaluation_bound Γ₁ δ₁)) ≤ β) :
    Con_101.is_term_conditional_prod (IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i') (0 : K) (core_of_compatible_pair p h (f + i') 0 ϱ) (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))
      ((core_of_compatible_pair p h (f + i') 0 ϱ).submodule_value_eq_limit Unit
        (IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (frobenius_iterate_weight h ϱ f (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) i' -
          frobenius_iterate_weight h ϱ f (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) i₀) := by
  have hN : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
  have hp : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have cast : ∀ n, (p : ℝ) ^ (f + n) = (p : ℝ) ^ f * ((p ^ n : ℕ) : ℝ) := fun n => by
    push_cast; ring
  let x : I → ℤ := fun k => ⌊(p : ℝ) ^ f * C.a k⌋
  let w₀ : I → ℤ := fun k => filtered_sign_index (p ^ i₀) 0 ((p : ℝ) ^ f * C.a k)
  let w : I → ℤ := fun k => filtered_sign_index (p ^ i) (τ (C.m k)) ((p : ℝ) ^ f * C.a k)
  let w' : I → ℤ := fun k => filtered_sign_index (p ^ i') 0 ((p : ℝ) ^ f * C.a k)
  have hx : ∀ k, |x k| ≤ (ϱ * p ^ f : ℕ) := C.abs_floor_prime_power_mul_le (p := p) f
  have hY : C.reindexed_fiber_set C.m (C.central_projection x (ϱ * p ^ f) (X.exists_glued_residue_data (projective_point_matrix (0 : K)) _)) :=
    OrthogonalIdempotentDecomposition_1.reindexed_fiber_mem fun n => glued_residue_uniform_bounds X (by rw [OrthogonalIdempotentDecomposition_1.sum_compl_coordinates_mul_nonneg, Set.inter_self])
      (fun q => uniform_test_bounds_iff.2 (hXe _ (C.the_104 n) q)) _ _
  have r' := C.floor_prime_power_shift h h₁ h₂ f i' g'
  obtain ⟨c₂, hc₂⟩ := C.exists_submodule_limit_model_2 fun k => (p ^ i : ℕ) * x k + w k
  have e₀ := OrthogonalIdempotentDecomposition_1.limit_model_affine_transfer p (w := w₀) hx f i₀ hX (fun k => filtered_sign_index_bounds (hp i₀) le_rfl _)
    (C.floor_prime_power_shift h h₁ h₂ f i₀ (g₀.trans s₀))
  have e' := OrthogonalIdempotentDecomposition_1.limit_model_affine_transfer p (w := w') hx f i' hX (fun k => filtered_sign_index_bounds (hp i') le_rfl _) r'
  have e₂ := OrthogonalIdempotentDecomposition_1.limit_model_affine_transfer p (w := w) hx f i hX (fun k => filtered_sign_index_bounds (hp i) (hτ _).1 _) hc₂
  have h_loc_16502 := C.diagonal_submodule_limit (f := fun m k => ⌊(p : ℝ) ^ (f + i) * C.a k + τ m⌋) hc fun k =>
      C.limit_model_shifted_floor h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  have mab_100 := C.filtration_eq_of_compl_steps hc₂ h_loc_16502 (fun k hk =>
      (C.floor_mul_add_eq_filtered_sign hN (hp i) (hτ _) ((prime_power_grid_subset p f i₀).trans g₀) hδ₀ hk).symm.trans
        (by congr 1; rw [cast]; ring)) (X.pull (backward_orbit K p i)) (γ := projective_point_matrix (0 : K))
    (by simp [det_projective_point_matrix])
  simp only [← matrix_action_at_zero p f i hX, e₂] at mab_100
  have h_loc_23039 : ∀ n : ℤ, (core_of_compatible_pair p h f 0 ϱ).z'.step n = C.E {k | n ≤ (-x) k} := fun n => by
    simpa [x, le_neg (a := n)] using (C.limit_model_shifted_floor h h₁ h₂ f (θ := 0) ⟨le_rfl, one_pos⟩
      ((prime_power_grid_subset p f i').trans g')).step_neg_eq_sublevel (-n)
  have core := C.constant_on_fibers_off_finset (w₀ := w₀) (w := w) (w' := w') hY
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg (x k)).trans_le (hx k))))
    (c' := fun k => (p ^ i' : ℕ) * x k + w' k)
    (fun k l e => by simp only [x] at e ⊢; simp only [e, add_le_add_iff_left])
    (C.multiplicity_eq_outside_exceptional_set hN (hp i) (hp i') (θ := τ) (θ' := fun _ => 0) (fun _ => ⟨le_rfl, one_pos⟩)
      (fun k => by rw [← cast]; exact g₁ k) hδ₁)
    (C.multiplicity_eq_outside_exceptional_set hN (hp i₀) (hp i) (Γ₀ := Γ₀) (θ := fun _ => 0) (θ' := τ) hτ
      (fun _ => by rw [← cast]; exact g₀) hδ₀)
  have hcard : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) =
      2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1 := by
    rw [Int.card_Icc]; norm_cast; omega
  rw [hcard] at core
  simp only [frobenius_iterate_weight, h_loc_23039]
  rw [r'.submodule_value_eq_limit, e', e₀]
  refine (Con_101.symm_rel_triangle _ _ _).trans
    ((add_le_add core ((C.controlled_product_transfer_le _ _ _).trans mab_100)).trans ?_)
  nlinarith [(by positivity : (0 : ℝ) ≤ (ϱ * p ^ f : ℕ))]

theorem exists_compatible_endomorphism (ϱ f : ℕ) {X : SaturatedSiegelFamilyData M} (hX : X.polynomial_measure_principle) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : weighted_atlas_transform.CoreHypotheses M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toint_102.admissible_endomorphisms, (∀ S, Mri_100.filtration_pair_compatible_1 e.z e.z' S → S.transform_submodule u ≤ S) →
        ∀ q, (X.b q).transform_submodule u ≤ X.b q) →
      Mri_100.weighted_witt_matrix_condition e.z e.z' α → Mri_100.weighted_witt_matrix_condition e.z e.z' α' → CutoffFiltrationCompatibility e c (fun m => core_of_compatible_pair p h j (τ m) ϱ) →
        ∀ᶠ j' in atTop,
        Con_101.is_term_conditional_prod (IterateGrowthBounds.iterate_eq_of_filtration_agreement j' (0 : K) (core_of_compatible_pair p h j' 0 ϱ) (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))
          ((core_of_compatible_pair p h j' 0 ϱ).submodule_value_eq_limit Unit (IterateGrowthBounds.iterate_eq_of_filtration_agreement j (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))) ≤
            η := by
  have h_loc_9582 : 0 < η / 8 := by positivity
  obtain ⟨i₀, hi₀⟩ := (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop
    (f := frobenius_iterate_weight h ϱ f (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX)) fun i => by
      unfold frobenius_iterate_weight finite_step_measure; exact Finset.sum_nonneg fun n _ => CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _)
    (sub_lt_self _ h_loc_9582)).exists
  have ev := eventually_lt_of_limsup_lt (f := atTop) (lt_add_of_pos_right _ h_loc_9582)
    (isBoundedUnder_of (u := frobenius_iterate_weight h ϱ f (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX))
      ⟨_, fun i => positive_part_sub_le_log_ratio _ _ _⟩)
  obtain ⟨β, hβ, h_le_2881⟩ := exists_pos_mul_lt (half_pos hη) (8 + 16 * (2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1))
  have h_loc_2772 := finite_grid_inter_interval (prime_pow_pos p (f + i₀)) 0 (-(ϱ : ℝ)) (ϱ + 1)
  obtain ⟨δ₀, hδ₀, hb₀⟩ := exists_uniform_section_delta α α' ϱ h_loc_2772 hβ
  obtain ⟨i₁, hi₁⟩ := eventually_two_div_prime_pow_le p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ : ∃ i, j = f + i := ⟨j - f, by omega⟩
  obtain ⟨Γ₁, integrable_point_shift_base, g₁⟩ : ∃ Γ₁ : Set ℝ, (Γ₁ ∩ Set.Icc (-(ϱ : ℝ)) (ϱ + 1)).Finite ∧
      ∀ m : ℤ, |m| ≤ e.R → eq_zero_of_grid_vanishing ((p : ℝ) ^ (f + i)) (τ m) ⊆ Γ₁ :=
    ⟨⋃ m ∈ Finset.Icc (-(e.R : ℤ)) e.R, eq_zero_of_grid_vanishing ((p : ℝ) ^ (f + i)) (τ m), by
      rw [Set.iUnion₂_inter]
      exact (Finset.finite_toSet _).biUnion fun m _ => finite_grid_inter_interval (prime_pow_pos p _) _ _ _,
      fun m hm => Set.subset_iUnion₂_of_subset m (Finset.mem_Icc.2 (abs_le.1 hm)) subset_rfl⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := exists_uniform_section_delta α α' ϱ integrable_point_shift_base hβ
  obtain ⟨i₂, hi₂⟩ := eventually_two_div_prime_pow_le p hδ₁
  filter_upwards [eventually_ge_atTop (f + max i₂ i₀), (tendsto_sub_atTop_nat f).eventually ev]
    with j' hj' hu'
  obtain ⟨i', rfl⟩ : ∃ i', j' = f + i' := ⟨j' - f, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hu'
  obtain ⟨I, _, ⟨C⟩⟩ := exists_siegel_combination_matrix p h ϱ e h₁ h₂ (Γ := eq_zero_of_grid_vanishing ((p : ℝ) ^ (f + i')) 0 ∪
    eq_zero_of_grid_vanishing ((p : ℝ) ^ (f + i₀)) 0 ∪ Γ₁) (.subset (by
      simp only [Set.union_inter_distrib_right]
      exact ((finite_grid_inter_interval (prime_pow_pos p _) 0 _ _).union h_loc_2772).union integrable_point_shift_base)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (by linarith))))
  refine (exists_fractional_representatives h C h₁ h₂ hτ hc hX hXe subset_rfl (fun k => g₁ _ (C.nat_abs_le_level_bound k))
    (fun _ ht => .inl (.inl ht)) (fun _ ht => .inl (.inr ht)) (fun _ ht => .inr ht)
    (hi₁ i (by omega)) (hi₂ i' (by omega)) (hb₀ e _ I C fun _ ht => .inl (.inr ht))
    (hb₁ e _ I C fun _ ht => .inr ht)).trans ?_
  linarith
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
