module

public import P.TraceDualEmbeddingOrthogonality_M31701
public import P.MarkedCoordinateWeight_M75602

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteNorm
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem based_comparison_of_equal_weights (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    BasedComparisonFamily T (marked_coordinate_weight S q c T) := by
  obtain ⟨u₀, h_mem_1062⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ h_mem_1062).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ h_mem_1062).symm
  have h' : BasedComparisonFamily T (etale_solution_iff q G) := h ▸ BasedComparisonFamily.integral_comparison_linear_combination q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem tensor_power_configuration (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : exists_uniform_valuation_bound_of_is_algebraic n (marked_coordinate_weight S q c T) z =
    marked_coordinate_weight S q (fun v a i => c v (a i)) (exists_uniform_valuation_bound_of_is_algebraic n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [marked_coordinate_weight, exists_uniform_valuation_bound_of_is_algebraic, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem coordinate_values_eq_of_nonvanishing (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : exists_uniform_valuation_bound_of_is_algebraic n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v wed_100 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v wed_100

variable (F : MonotoneTensorFunctional P)

theorem marked_tensor_size_le (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (canonical_tensor_functional F y).weighted_tensor_size (marked_coordinate_weight S q c T) (fun v a => wt v a.1) ≤ (canonical_tensor_functional F y).weighted_tensor_size T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine BoundedTensorFunctional.weighted_fiber_support_transfer _ ((based_comparison_of_equal_weights hS hc q).local_factor_congruence h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : BasedComparisonFamily (weighted_sum_on_count_fibre (fun _ a => a) (marked_coordinate_weight S q c T) n τ)
      (marked_coordinate_weight S q (fun v a i => c v (a i)) (mat_100 T wt n b)) := by
    refine based_comparison_of_support (fun v a => has_multiplicities a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (multiplicities_and_nonvanishing hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).trace_dual_embedding_orthogonality fun a => wt v a.1
    rw [abs_eq_of_prime_dvd, ite_eq_left hz, tensor_power_configuration]
    simp only [marked_coordinate_weight, mat_100, hz', implies_true, ite_true]
  have h_loc_11894 : mat_100 T wt n b ≠ 0 := fun h1 => hres.local_factor_congruence hτ (by
    funext z
    simp only [h1, marked_coordinate_weight, Pi.zero_apply, ite_self])
  have h1 := (canonical_tensor_functional F y).weighted_tensor_size_shift h0 wt h_loc_11894
  have h2 := (F.exists_residue_specialization hres y).trans (F.tensor_value_of_common_color (mat_100 T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => coordinate_values_eq_of_nonvanishing hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : weighted_degree_sum (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [section_value_1] at h1 ⊢
  linarith

end Ari_102.FiniteConfigurations.FiniteNorm
