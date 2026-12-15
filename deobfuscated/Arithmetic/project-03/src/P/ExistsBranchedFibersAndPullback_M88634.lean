module

public import P.FinitePolynomialSystemEstimate_M53960

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace ProjectiveResidueMatrices
open weighted_atlas_transform weighted_atlas_transform.ProjectiveResidueMatrices int_102.Sub Fin_101 polynomial_data_over_field MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : GaloisEquivariantPlaneData p M) {n : ℕ}

theorem energy_le_direct_sum_value : P.E n ≤ value_direct_sum_ge_log_card P n 0 := fun _ hx =>
  ⟨hx, (mem_coordinate_product_iff _ _).2 fun m => by simpa using ((mem_filtered_space_iff P).1 hx).1 m⟩

theorem vanish_of_initial_coordinate_zero {x : Mat_100 n → M.W} (hx : x ∈ (value_direct_sum_ge_log_card P n (n + 1)).1) {m : Mat_100 n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (mem_coordinate_product_iff _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (mem_bot_of_empty_variables.1 this) ()

theorem initial_quotient_eq_bot : value_direct_sum_ge_log_card P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => mem_bot_of_empty_variables.2 <| funext fun m =>
  vanish_of_initial_coordinate_zero P hx (by have := permuted_exponent_sum 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem comp_up_mem_rational_adjoint {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : Mat_100 (n + 1) → M.W} (hx : x ∈ (rational_adjoint_subspace g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (rational_adjoint_subspace g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := arithmetic_comp_up hinv h₀
  rw [adjoint_action_inv_cancel hg] at e
  refine ⟨y ∘ up 1, (mem_coordinate_product_iff _ _).2 fun m => ?_, ?_⟩
  · simpa [up_apply_1] using (mem_coordinate_product_iff _ _).1 hy (up 1 m)
  · rw [e, matrix_action_comp_1, ← induced_adjoint_matrix_mul, Matrix.nonsing_inv_mul g hg.isUnit, induced_adjoint_matrix_one, one_matrix_action]

theorem successive_quotient_rank_le : eta_100 (value_direct_sum_ge_log_card P (n + 1) (n + 2)) ≤ eta_100 (P.E n) := by
  have ker : value_direct_sum_ge_log_card P (n + 1) (n + 2) ⊓ exi_108 (complexity_select_option K (up 0)) (⊥ : M.Sub (Mat_100 n)) = ⊥ :=
    le_bot_iff.1 fun x hx => mem_bot_of_empty_variables.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact vanish_of_initial_coordinate_zero P hx.1 hm
      · obtain ⟨m', rfl⟩ := exists_scaled_weights_with_log_bound hm
        exact congrFun (mem_bot_of_empty_variables.1 (mem_selection_preimage_iff.1 hx.2)) m'
  rw [weight_eq_map_add_inf_ker (complexity_select_option K (up 0 : Mat_100 n → _)), ker, bottom_weight_eq_zero, add_zero]
  refine ratio_multiplier_mono fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map_reindex_iff.1 hy
  refine (mem_filtered_space_iff P).2 ⟨fun m => ?_, fun j a => comp_up_mem_rational_adjoint (projective_representative_apply j a) (projective_representative_translation j a)
    (((mem_filtered_space_iff P).1 hx.1).2 j a) fun _ => vanish_of_initial_coordinate_zero P hx⟩
  have hm : m.1 0 < n + 1 := by have := permuted_exponent_sum 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [up_apply_1, hm, ← sub_sub] using (mem_coordinate_product_iff _ _).1 hx.2 (up 0 m)

def flat_condition_transpose {k : ℕ} (D : Data_1 M k) : Data_1 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  exists_uniform_weight_relation v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.exists_uniform_weight_relation h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def exists_branched_fibers_and_pullback : Data_1 M (prime_field_projective_points p K).card := flat_condition_transpose (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p P.H) ((p + 1) * P.c.R))

theorem lifted_projective_value_at_infinity : (exists_branched_fibers_and_pullback P).exi_107.exi_113 (1, 0) = filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  simpa [filtered_interpolant, field_range_le_of_ratios_generate] using matrix_action_on_pair _ (exists_branched_fibers_and_pullback P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem pullback_valuation_bound_eq : (exists_branched_fibers_and_pullback P).arithmetic_compatibility_of_three_comparisons = (p + 1) * ((p + 1) * P.c.R) := projective_valuation_bound (lift_projective_values p P.H) ((p + 1) * P.c.R)

theorem exists_branched_fiber_coordinate (v : Fin (prime_field_projective_points p K).card) :
    ∃ j, ∃ c : K, projective_line_matrix K j 0 = c • (exists_branched_fibers_and_pullback P).g v 0 ∧ (exists_branched_fibers_and_pullback P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := exists_projective_rep_and_value (bounded_projective_filtration P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [exists_branched_fibers_and_pullback, flat_condition_transpose]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [projective_line_matrix, projective_point_matrix, exists_intermediate_field_with_indep_generators, Algebra.algebraMap_eq_smul_one]

theorem box_siegel_filtration_estimate {i : ℕ} (hi : i ≤ n) {x : Mat_100 n → M.W} (hx : x ∈ (value_direct_sum_ge_log_card P n i).1) {π}
    (hπ : HomogeneousMetricData P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (exists_ring_maps_with_nilpotent_images (exists_branched_fibers_and_pullback P) (box_siegel_family_1 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine mem_valuation_refinement _ ((mem_coordinate_product_iff _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := exists_branched_fiber_coordinate P v
  obtain ⟨y, -, rfl⟩ := ((mem_filtered_space_iff P).1 hx.1).2 j 0
  refine generation_bound_mono ((exists_branched_fibers_and_pullback P).det v) hg
    (fun r r' h => Mri_100.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (mem_coordinate_product_iff _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := slice_first_coordinate (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (slice_coordinate_eq_sub (Equiv.swap 1 2) _ r).trans (by omega)
    have := adjoint_action_preserves_kernel P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [int_102.arithmetic_action_map]
    exact funext fun r => congrArg π (congrFun ((projective_representative_condition j).symmetric_power_action_slice (Nat.sub_le n i) y).symm r)

theorem box_siegel_successor_estimate {i : ℕ} (hi : i ≤ n) : eta_100 (value_direct_sum_ge_log_card P n i) ≤ eta_100 (value_direct_sum_ge_log_card P n (i + 1)) +
    eta_100 (exists_ring_maps_with_nilpotent_images (exists_branched_fibers_and_pullback P) (box_siegel_family_1 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := bounded_lie_equations P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (slice_coordinate_eq_sub (finRotate 3) _ r).trans (by omega)
  refine (measure_le_transformed_measure (complexity_select_option K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := exists_ring_maps_with_nilpotent_images (exists_branched_fibers_and_pullback P) (box_siegel_family_1 P.c (P.c.R - i)) i (n - i + 1))
    (Z := deriv_eq_sum_of_weighted_sum fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (ratio_multiplier_mono fun x hx => ⟨hx.1.1, (mem_coordinate_product_iff _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := mem_map_reindex_iff.1 hy
    refine mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, box_siegel_filtration_estimate P hi hx hπ, fun r => _ - π _, (mem_coordinate_product_iff _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (mem_coordinate_product_iff _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := algebraic_interpolation_bound (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (mem_coordinate_product_iff _ _).1 (mem_selection_preimage_iff.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (mem_coordinate_product_iff _ _).1 hx.1.2 m

theorem integral_filtration_at_infty :
    is_bounded_integral_filtration (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← lifted_projective_value_at_infinity, ← pullback_valuation_bound_eq]
  exact (exists_branched_fibers_and_pullback P).integral_filtration_at_infty (by simp)

theorem reindexed_weighted_step_bound (i r : ℕ) :
    box_siegel_family_1 P.c (P.c.R - i) ⊓ ((exists_branched_fibers_and_pullback P).exi_107.exi_113 (1, 0)).step ((exists_branched_fibers_and_pullback P).arithmetic_compatibility_of_three_comparisons - ((prime_field_projective_points p K).card * i + r : ℕ)) ≤
      P.reindexed_weighted_element.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [pullback_valuation_bound_eq, lifted_projective_value_at_infinity, card_prime_projective_line]
  refine le_trans (inf_le_inf_left _ (Mri_100.anti _ (le_of_eq ?_))) ((box_inf_step_le_shifted_step P.c (integral_filtration_at_infty P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (Mri_100.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem rank_le_shifted_rank (n : ℕ) : eta_100 (P.E n) ≤ eta_100 (value_direct_sum_ge_log_card P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), eta_100 (P.reindexed_weighted_element.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    box_siegel_family_1 P.c (P.c.R - i) ⊓ ((exists_branched_fibers_and_pullback P).exi_107.exi_113 (1, 0)).step ((exists_branched_fibers_and_pullback P).arithmetic_compatibility_of_three_comparisons - ((prime_field_projective_points p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, eta_100 (P.E n) ≤ eta_100 (value_direct_sum_ge_log_card P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), eta_100 (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using ratio_multiplier_mono (energy_le_direct_sum_value P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), box_siegel_successor_estimate P (n := n) (i := N) (by omega),
        refinement_measure_le_sum (exists_branched_fibers_and_pullback P) (box_siegel_family_1 P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => eta_100 (Y i r)]
  refine Finset.sum_le_sum fun d _ => summed_ratio_bound P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using reindexed_weighted_step_bound P i (d - i)

end ProjectiveResidueMatrices
end Ari_102.PrimeLocalAnalysis
