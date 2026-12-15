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
private theorem adjoint_span_coord_le (m : Mat_100 n) (k : Fin 3) : m.1 k ≤ n := by
  have h := eq_sum_coefficient_images m
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> omega
private theorem constant_coefficient_mem_shifted_step {i : ℕ} {x : Mat_100 n → M.W} : x ∈ (value_direct_sum_ge_log_card P n i).1 ↔ x ∈ (P.E n).1 ∧
    ∀ m : Mat_100 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)).1 := by
  rw [value_direct_sum_ge_log_card, int_102.Sub.inf_val, Submodule.mem_inf, mem_coordinate_product_iff]

theorem energy_le_direct_sum_value : P.E n ≤ value_direct_sum_ge_log_card P n 0 := fun x hx =>
  (constant_coefficient_mem_shifted_step P).2 ⟨hx, fun m => by simpa using ((mem_filtered_space_iff P).1 hx).1 m⟩
theorem vanish_of_initial_coordinate_zero {x : Mat_100 n → M.W} (hx : x ∈ (value_direct_sum_ge_log_card P n (n + 1)).1) {m : Mat_100 n} (hm : m.1 0 = 0) :
    x m = 0 := by
  simpa [hm, P.c.int.2.2, funext_iff] using ((constant_coefficient_mem_shifted_step P).1 hx).2 m
theorem initial_quotient_eq_bot : value_direct_sum_ge_log_card P 0 1 = ⊥ := eq_bot_iff.2 fun _ hx => (Submodule.mem_bot K).2 <| funext fun m =>
    vanish_of_initial_coordinate_zero P hx (Nat.le_zero.1 (adjoint_span_coord_le m 0))
theorem comp_up_mem_rational_adjoint {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : Mat_100 (n + 1) → M.W} (hx : x ∈ (rational_adjoint_subspace g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (rational_adjoint_subspace g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k => by
    simpa [Matrix.mul_apply, h₁, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) k
  have hq := arithmetic_comp_up hinv h₀
  rw [adjoint_action_inv_cancel hg] at hq
  refine ⟨y ∘ up 1, (mem_coordinate_product_iff _ _).2 fun m => ?_, ?_⟩
  · simpa [up_apply_1] using (mem_coordinate_product_iff _ _).1 hy (up 1 m)
  · rw [hq, matrix_action_comp_1, ← induced_adjoint_matrix_mul, Matrix.nonsing_inv_mul g hg.isUnit, induced_adjoint_matrix_one, one_matrix_action]
theorem successive_quotient_rank_le : eta_100 (value_direct_sum_ge_log_card P (n + 1) (n + 2)) ≤ eta_100 (P.E n) := by
  have exists_det_difference_representation : value_direct_sum_ge_log_card P (n + 1) (n + 2) ⊓ int_102.Sub.exi_108 (complexity_select_option K (up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (funext fun m => ?_)
    obtain ⟨hA, h0⟩ := Submodule.mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact vanish_of_initial_coordinate_zero P hA hm
    · obtain ⟨m', rfl⟩ := exists_scaled_weights_with_log_bound hm
      exact congrFun ((action_select_eq_comp _ x).symm.trans ((Submodule.mem_bot K).1 h0)) m'
  have hle : (value_direct_sum_ge_log_card P (n + 1) (n + 2)).map (complexity_select_option K (up (n := n) 0)) ≤ P.E n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [action_select_eq_comp]
    obtain ⟨hE, hc⟩ := (constant_coefficient_mem_shifted_step P).1 hx
    refine (mem_filtered_space_iff P).2 ⟨fun m => ?_, fun j a => comp_up_mem_rational_adjoint (projective_representative_apply j a) (projective_representative_translation j a)
      (((mem_filtered_space_iff P).1 hE).2 j a) fun _ => vanish_of_initial_coordinate_zero P hx⟩
    have := adjoint_span_coord_le m 0
    simpa [up_apply_1, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (up 0 m)
  rw [weight_eq_map_add_inf_ker (complexity_select_option K (up (n := n) 0)) _, exists_det_difference_representation, bottom_weight_eq_zero, add_zero]
  exact subspace_measure_strict_mono.monotone hle

def flat_condition_transpose {k : ℕ} (D : Data_1 M k) : Data_1 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa [Matrix.det_mul, Matrix.det_fin_two_of] using D.det v
  exists_uniform_weight_relation v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.exists_uniform_weight_relation h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def exists_branched_fibers_and_pullback : Data_1 M (prime_field_projective_points p K).card := flat_condition_transpose (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p P.H) ((p + 1) * P.c.R))
theorem lifted_projective_value_at_infinity : (exists_branched_fibers_and_pullback P).exi_107.exi_113 (1, 0) = filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [exists_branched_fibers_and_pullback, filtered_interpolant, matrix_action_on_pair _ (flat_condition_transpose _) !![1, 0; 0, -1] (by simp [Matrix.det_fin_two_of]) (fun _ => rfl) rfl]
  simp [field_range_le_of_ratios_generate]
theorem pullback_valuation_bound_eq : (exists_branched_fibers_and_pullback P).arithmetic_compatibility_of_three_comparisons = (p + 1) * ((p + 1) * P.c.R) := projective_valuation_bound (M := M) (lift_projective_values p P.H) _
theorem exists_branched_fiber_coordinate (v : Fin (prime_field_projective_points p K).card) :
    ∃ j, ∃ c : K, projective_line_matrix K j 0 = c • (exists_branched_fibers_and_pullback P).g v 0 ∧ (exists_branched_fibers_and_pullback P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := exists_projective_rep_and_value (K := K) (bounded_projective_filtration P) v
  have hg' : (exists_branched_fibers_and_pullback P).g v = projective_point_matrix (exists_intermediate_field_with_indep_generators p t) * !![1, 0; 0, -1] := by rw [← hg]; rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']; ext k; fin_cases k <;> simp [projective_line_matrix, projective_point_matrix, exists_intermediate_field_with_indep_generators], hz⟩
  | coe s => exact ⟨1, by rw [hg']; ext k; fin_cases k <;> simp [projective_line_matrix, projective_point_matrix, exists_intermediate_field_with_indep_generators, Algebra.algebraMap_eq_smul_one], hz⟩
theorem box_siegel_filtration_estimate {i : ℕ} (hi : i ≤ n) {x : Mat_100 n → M.W} (hx : x ∈ (value_direct_sum_ge_log_card P n i).1) {π}
    (hπ : HomogeneousMetricData P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (exists_ring_maps_with_nilpotent_images (exists_branched_fibers_and_pullback P) (box_siegel_family_1 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  have hd := Nat.sub_le n i
  refine mem_valuation_refinement (exists_branched_fibers_and_pullback P) ((mem_coordinate_product_iff _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, a, ha, hz⟩ := exists_branched_fiber_coordinate P v
  rw [hz, show (exists_branched_fibers_and_pullback P).R v = (p + 1) * P.c.R from rfl]
  refine generation_bound_mono ((exists_branched_fibers_and_pullback P).det v) ha (fun _ _ hab => (P.H j).anti (by gcongr)) (n - i + 1) ?_
  set y := arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0)⁻¹ n) x
  have hxy : arithmeticAction_1 M.W (induced_adjoint_matrix (projective_representative (K := K) p j 0) n) y = x := by
    rw [matrix_action_comp_1, ← induced_adjoint_matrix_mul, Matrix.nonsing_inv_mul _ (projective_representative_apply j 0).isUnit, induced_adjoint_matrix_one, one_matrix_action]
  have hs := (projective_representative_condition (K := K) j).symmetric_power_action_slice hd y
  rw [hxy] at hs
  refine ⟨fun r => π (y (slice (Equiv.swap 1 2) hd r)), (mem_coordinate_product_iff _ _).2 fun r => ?_, ?_⟩
  · have h2 := slice_coordinate_eq_sub (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    have h0 := slice_first_coordinate (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    rw [Equiv.swap_apply_right, Nat.sub_sub_self hi] at h2
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl] at h0
    have h := adjoint_action_preserves_kernel P (j := j) (y := y) (m := slice (Equiv.swap 1 2) hd r) (by rwa [h2, hxy]) (by rwa [h2])
    rwa [h2, h0] at h
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [binary_map_apply_eq_sum, map_sum]
theorem box_siegel_successor_estimate {i : ℕ} (hi : i ≤ n) : eta_100 (value_direct_sum_ge_log_card P n i) ≤ eta_100 (value_direct_sum_ge_log_card P n (i + 1)) +
    eta_100 (exists_ring_maps_with_nilpotent_images (exists_branched_fibers_and_pullback P) (box_siegel_family_1 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := bounded_lie_equations P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have int_109 : value_direct_sum_ge_log_card P n i ⊓ (deriv_eq_sum_of_weighted_sum fun _ : Fin (n - i + 1) =>
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).exi_108 (complexity_select_option K (slice (finRotate 3) hd)) ≤ value_direct_sum_ge_log_card P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [int_102.Sub.mem_matrix_preimage_iff, action_select_eq_comp, mem_coordinate_product_iff] at hz
    obtain ⟨hE, hm⟩ := (constant_coefficient_mem_shifted_step P).1 hc
    refine (constant_coefficient_mem_shifted_step P).2 ⟨hE, fun m => ?_⟩
    by_cases h : m.1 0 = i
    · have := adjoint_span_coord_le m 0
      obtain ⟨r, rfl⟩ := algebraic_interpolation_bound (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]; omega)
      simpa [h] using hz r
    · simpa [show m.1 0 < i + 1 ↔ m.1 0 < i by omega] using hm m
  have hle : (value_direct_sum_ge_log_card P n i).map (complexity_select_option K (slice (finRotate 3) hd)) ≤ exists_ring_maps_with_nilpotent_images (exists_branched_fibers_and_pullback P) (box_siegel_family_1 P.c (P.c.R - i)) i (n - i + 1) ⊔
        deriv_eq_sum_of_weighted_sum fun _ : Fin (n - i + 1) => P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [action_select_eq_comp]
    refine Submodule.mem_sup.2 ⟨_, box_siegel_filtration_estimate P hi hx hπ, _, (mem_coordinate_product_iff _ _).2 fun r => ?_,
      funext fun r => add_sub_cancel _ _⟩
    have h2 : (slice (finRotate 3) hd r).1 0 = i := by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using slice_coordinate_eq_sub (finRotate 3) hd r
    exact_mod_cast hπ.sub _ (by simpa [h2] using ((constant_coefficient_mem_shifted_step P).1 hx).2 (slice (finRotate 3) hd r))
  exact (measure_le_transformed_measure _ hle).trans (add_le_add_left (subspace_measure_strict_mono.monotone int_109) _)
theorem integral_filtration_at_infty :
    is_bounded_integral_filtration (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p P.H) ((p + 1) * P.c.R)).integral_filtration_at_infty (p := field_range_le_of_ratios_generate OnePoint.infty) (by simp [field_range_le_of_ratios_generate])
  rwa [projective_valuation_bound] at h
theorem reindexed_weighted_step_bound (i r : ℕ) :
    box_siegel_family_1 P.c (P.c.R - i) ⊓ ((exists_branched_fibers_and_pullback P).exi_107.exi_113 (1, 0)).step ((exists_branched_fibers_and_pullback P).arithmetic_compatibility_of_three_comparisons - ((prime_field_projective_points p K).card * i + r : ℕ)) ≤
      P.reindexed_weighted_element.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  have h := box_inf_step_le_shifted_step P.c (integral_filtration_at_infty P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))
  rw [lifted_projective_value_at_infinity, pullback_valuation_bound_eq, card_prime_projective_line, GaloisEquivariantPlaneData.reindexed_weighted_element]
  convert h using 3 <;> push_cast <;> ring
omit [Fact p.Prime] [Algebra (ZMod p) K] [Infinite K] in
private theorem sum_triangle_by_degree (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1), f i r =
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), f i (d - i) := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = n - i + 1 by simp at hi; omega]
theorem rank_le_shifted_rank (n : ℕ) : eta_100 (P.E n) ≤ eta_100 (value_direct_sum_ge_log_card P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), eta_100 (P.reindexed_weighted_element.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  have h_mem_1115 : ∀ k ≤ n + 1, eta_100 (P.E n) ≤ eta_100 (value_direct_sum_ge_log_card P n k) +
      ∑ i ∈ Finset.range k, eta_100 (exists_ring_maps_with_nilpotent_images (exists_branched_fibers_and_pullback P) (box_siegel_family_1 P.c (P.c.R - i)) i (n - i + 1)) := fun k hk => by
    induction k with
    | zero => simpa using subspace_measure_strict_mono.monotone (energy_le_direct_sum_value P)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), box_siegel_successor_estimate P (n := n) (i := k) (by omega)]
  refine (h_mem_1115 (n + 1) le_rfl).trans (add_le_add le_rfl <|
    (Finset.sum_le_sum fun i _ => refinement_measure_le_sum (exists_branched_fibers_and_pullback P) _ i (p := (1, 0)) (by simp) _).trans ?_)
  rw [sum_triangle_by_degree]
  refine Finset.sum_le_sum fun d _ => summed_ratio_bound P.c (d + 1) (fun i hi => ?_) fun _ => inf_le_left
  simpa [show i + (d - i) = d by omega] using reindexed_weighted_step_bound P i (d - i)
end ProjectiveResidueMatrices
end Ari_102.PrimeLocalAnalysis
