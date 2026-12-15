module
public import P.SumSqNormInnerMatrixMulVecEq_M87281

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem finset_sum_character_congr_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (s : Finset σ) {u u' : σ → X}
    (h : ∀ i ∈ s, u i = u' i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s u' := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

def indexed_integral_value (v : ℕ → characteristic_locus → ℤ) (h j : ℕ) : characteristic_locus → ℤ := if j < h then exists_uniform_adjoint_residual_bound (L.X j) else v j

def split_augmented_family (v : ℕ → characteristic_locus → ℤ) (r : ℕ) (x : characteristic_locus → ℤ) : Option (Fin r ⊕ Fin (L.n - r)) → characteristic_locus → ℤ :=
  fun α => α.elim x fun β => L.indexed_integral_value v r (L.insert_pivot_index r (some β))

theorem indexed_value_restrict (v : ℕ → characteristic_locus → ℤ) {r : ℕ} (hr : r < L.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ L.n) : L.split_augmented_family v r (L.indexed_integral_value v h r) (L.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) = L.indexed_integral_value v h j := by
  unfold sum_sq_norm_inner_matrix_mul_vec_eq
  split_ifs with a1 a2 a3
  · simp only [split_augmented_family, Option.elim, insert_pivot_index, indexed_integral_value, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show L.indexed_integral_value v r (r + 1 + (j - r - 1)) = L.indexed_integral_value v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold indexed_integral_value
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

theorem tower_approximation_of_size_bounds (w : FlatUltrafilterModel) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} (t : Tow_100 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀) (v : ℕ → characteristic_locus → ℤ) (coordinate_lift_mul_vec : ℕ → ℕ) [∀ j, NeZero (coordinate_lift_mul_vec j)]
    (ExtendedLieSubalgebraData : ∀ r k, w.EquivariantApproximation sc.ω (L.MonotoneOrbitBounds k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (lift_paired_indices : ∀ r k, w.EquivariantApproximation sc.ω (coordinate_lift_mul_vec k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < L.n, siegel_uniformization_1 (derivation_residue_set (coordinate_lift_mul_vec j) (v j))) (hiv : ∀ j < L.n, exists_uniform_adjoint_residual_bound (derivation_residue_set (coordinate_lift_mul_vec j) (v j)) = v j)
    (h_arg_3960 : ∀ k < L.n, ∀ x x' : w.A.M.F, w.galois_approximation_condition sc (L.chain_weight_family t k) (L.split_augmented_family v k (exists_uniform_adjoint_residual_bound (L.X k))) x →
      w.galois_approximation_condition sc (L.chain_weight_family t k) (L.split_augmented_family v k (v k)) x' →
      dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (lift_paired_indices (L.n - k) k).Y (derivation_residue_set (coordinate_lift_mul_vec k) (v k))))
        ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) ≤ L.n * g.β / sc.T := by
  classical
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  rcases Nat.eq_zero_or_pos L.n with form_nonneg_of_mem | hnpos
  · simp [point_x_coord, form_nonneg_of_mem, prime_power_fiber_scaling_finset_sum]
  let q : ℕ ⊕ ℕ → ℕ := Sum.elim L.MonotoneOrbitBounds coordinate_lift_mul_vec
  haveI : ∀ i, NeZero (q i) := fun i => by cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let CommutingMultiplicative : ∀ i, w.EquivariantApproximation sc.ω (q i) sc.n (t.trunc (L.n - Sum.elim id id i)).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl j => ExtendedLieSubalgebraData (L.n - j) j
    | .inr j => lift_paired_indices (L.n - j) j
  let compatible_residues : ∀ i, characteristic_locus → ZMod (q i) := fun i =>
    match i with
    | .inl j => L.X j
    | .inr j => derivation_residue_set (coordinate_lift_mul_vec j) (v j)
  let Q : ℕ → w.A.M.F := fun h =>
    prime_power_fiber_scaling_finset_sum ((Finset.range h).disjSum (Finset.Ico h L.n)) fun i => (CommutingMultiplicative i).Y (compatible_residues i)
  have h_loc_24803 : ∀ r (hr : r < L.n) h, r ≤ h → h ≤ r + 1 →
      w.galois_approximation_condition sc (L.chain_weight_family t r) (L.split_augmented_family v r (L.indexed_integral_value v h r)) (Q h) := by
    intro r hr h h1 h2
    refine L.ultrascale_depth_estimate w t hr hF.scale_error_le_fourth_pow _ (Sum.elim id id) ?_ ?_ ?_ q CommutingMultiplicative compatible_residues ?_ _ ?_ hF.parameter_pos_2 hF.share
      hF.residue_condition_2 hF.one_le_power hF.prime_residue_compatibility_2 hN hF.prime_power_condition
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (i | i) hi (j | j) hj hij <;>
        simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij ⊢ <;> omega
    · intro j hj
      by_cases h_loc_23651 : j < h
      · exact ⟨.inl j, by simp [Finset.inl_mem_disjSum, h_loc_23651], rfl⟩
      · exact ⟨.inr j, by simp [Finset.inr_mem_disjSum]; omega, rfl⟩
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact L.siegel_uniformization_coordinate_2 (by omega)
      · exact hu j (by omega)
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show Sum.elim id id (Sum.inl j : ℕ ⊕ ℕ) = j from rfl, L.indexed_value_restrict v hr h1 h2 (by omega)]
        simp only [indexed_integral_value, if_pos (show j < h by omega)]
        rfl
      · rw [show Sum.elim id id (Sum.inr j : ℕ ⊕ ℕ) = j from rfl, L.indexed_value_restrict v hr h1 h2 (by omega)]
        simp only [indexed_integral_value, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have affine_coordinate_relation : w.galois_approximation_condition sc (L.chain_weight_family t (L.n - 1)) (L.split_augmented_family v (L.n - 1) (L.indexed_integral_value v L.n (L.n - 1)))
      (L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData) := by
    have hr : L.n - 1 < L.n := by omega
    exact L.ultrascale_depth_estimate w t hr hF.scale_error_le_fourth_pow (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) L.MonotoneOrbitBounds (fun j => ExtendedLieSubalgebraData (L.n - j) j) L.X
      (fun j hj => L.siegel_uniformization_coordinate_2 (Finset.mem_range.1 hj)) (L.split_augmented_family v (L.n - 1) (L.indexed_integral_value v L.n (L.n - 1)))
      (fun j hj => by
        rw [show id j = j from rfl, L.indexed_value_restrict v hr (by omega) (by omega) (Finset.mem_range.1 hj).le]
        simp only [indexed_integral_value, if_pos (Finset.mem_range.1 hj)])
      hF.parameter_pos_2 hF.share hF.residue_condition_2 hF.one_le_power hF.prime_residue_compatibility_2 hN hF.prime_power_condition
  let B : w.A.M.F := prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (lift_paired_indices (L.n - k) k).Y (derivation_residue_set (coordinate_lift_mul_vec k) (v k))
  have h_loc_13198 : w.galois_approximation_condition sc (L.chain_weight_family t 0) (L.split_augmented_family v 0 (L.indexed_integral_value v 0 0)) B := by
    have hr : 0 < L.n := hnpos
    exact L.ultrascale_depth_estimate w t hr hF.scale_error_le_fourth_pow (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) coordinate_lift_mul_vec (fun j => lift_paired_indices (L.n - j) j)
      (fun j => derivation_residue_set (coordinate_lift_mul_vec j) (v j)) (fun j hj => hu j (Finset.mem_range.1 hj)) (L.split_augmented_family v 0 (L.indexed_integral_value v 0 0))
      (fun j hj => by
        rw [show id j = j from rfl, L.indexed_value_restrict v hr le_rfl (by omega) (Finset.mem_range.1 hj).le]
        simp only [indexed_integral_value, if_neg (Nat.not_lt_zero j)]
        exact (hiv j (Finset.mem_range.1 hj)).symm)
      hF.parameter_pos_2 hF.share hF.residue_condition_2 hF.one_le_power hF.prime_residue_compatibility_2 hN hF.prime_power_condition
  let P : ℕ → w.A.M.F := fun h =>
    if h = 0 then B else if h = L.n then L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData else Q h
  let f : ℕ → (w.A.X L.q₀) := fun h => (w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • P h)
  have step : ∀ k < L.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.galois_approximation_condition sc (L.chain_weight_family t k) (L.split_augmented_family v k (exists_uniform_adjoint_residual_bound (L.X k))) (P (k + 1)) := by
      have e1 : exists_uniform_adjoint_residual_bound (L.X k) = L.indexed_integral_value v (k + 1) k := by simp [indexed_integral_value]
      rw [e1]
      by_cases analytic_bound_of_normalizer_reduction : k + 1 = L.n
      · have hP : P (k + 1) = L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData := by
          simp [P, analytic_bound_of_normalizer_reduction, show L.n ≠ 0 by omega]
        rw [hP]
        have hk' : k = L.n - 1 := by omega
        subst hk'
        rw [analytic_bound_of_normalizer_reduction]
        exact affine_coordinate_relation
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, analytic_bound_of_normalizer_reduction]
        rw [hP]
        exact h_loc_24803 k hk (k + 1) (by omega) le_rfl
    have hx' : w.galois_approximation_condition sc (L.chain_weight_family t k) (L.split_augmented_family v k (v k)) (P k) := by
      have e1 : v k = L.indexed_integral_value v k k := by simp [indexed_integral_value]
      rw [e1]
      by_cases matrix_comparison_of_local_data : k = 0
      · subst matrix_comparison_of_local_data
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact h_loc_13198
      · have hP : P k = Q k := by simp [P, matrix_comparison_of_local_data, show k ≠ L.n by omega]
        rw [hP]
        exact h_loc_24803 k hk k le_rfl (by omega)
    exact h_arg_3960 k hk (P (k + 1)) (P k) hx hx'
  have valuation_sub_le_of_successive_bounds := dist_le_range_sum_dist f L.n
  have hsum : ∑ i ∈ Finset.range L.n, dist (f i) (f (i + 1)) ≤ L.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range L.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = L.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • B) := by simp [f, P]
  have hn : f L.n = (w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData) := by
    simp [f, P, show L.n ≠ 0 by omega]
  show dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact valuation_sub_le_of_successive_bounds.trans hsum

end PrimeBoundParameters
end com_125
