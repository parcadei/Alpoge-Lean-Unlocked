module

public import P.TraceDualEmbeddingOrthogonality_M31701
public import P.MarkedCoordinateWeight_M75602

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteNorm
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem based_comparison_of_equal_weights (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    BasedComparisonFamily T (marked_coordinate_weight S q c T) := by
  obtain ⟨u₀, h_mem_1062⟩ := hS
  obtain ⟨A, hA⟩ := BasedComparisonFamily.integral_comparison_linear_combination q (fun _ _ => (1 : ℚ)) fun m x =>
    if ∀ u ∈ S, c u (x u) = m then T x else 0
  refine ⟨A, fun x => Eq.trans ?_ (hA x)⟩
  dsimp only
  rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => by
    rw [ite_eq_right fun h => hm (h u₀ h_mem_1062).symm, mul_zero]) (by simp), one_mul]
  by_cases h0 : T x = 0
  · simp [h0]
  · exact (ite_eq_left fun u hu => hc x h0 u hu u₀ h_mem_1062).symm

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem tensor_power_configuration (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : exists_uniform_valuation_bound_of_is_algebraic n (marked_coordinate_weight S q c T) z =
    marked_coordinate_weight S q (fun v a i => c v (a i)) (exists_uniform_valuation_bound_of_is_algebraic n T)
      fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, marked_coordinate_weight, Fintype.prod_ite_zero, funext_iff]
  congr 1
  exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩

variable (F : MonotoneTensorFunctional P)

theorem marked_tensor_size_le (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (canonical_tensor_functional F y).weighted_tensor_size (marked_coordinate_weight S q c T) (fun v a => wt v a.1) ≤ (canonical_tensor_functional F y).weighted_tensor_size T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  obtain ⟨u₀, h_mem_1062⟩ := hS
  have eva_108 : marked_coordinate_weight S q c T ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine Function.ne_iff.2 ⟨fun v => (x v, c u₀ (x u₀)), ?_⟩
    simpa [marked_coordinate_weight] using And.intro (fun u hu => hc x hx u hu u₀ h_mem_1062) hx
  refine BoundedTensorFunctional.weighted_fiber_support_transfer _ eva_108 _ fun n τ hP => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l.1 * τ v l
  let c' : ∀ v, (Fin n → X v) → Fin n → M := fun v a i => c v (a i)
  have key : ∀ z, (∀ v, has_multiplicities (z v) (τ v)) → weighted_sum_on_count_fibre (fun _ a => a) (marked_coordinate_weight S q c T) n τ z =
      marked_coordinate_weight S q c' (mat_100 T wt n b) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
    intro z hz
    have h_loc_11894 : mat_100 T wt n b (fun v i => (z v i).1) = exists_uniform_valuation_bound_of_is_algebraic n T (fun v i => (z v i).1) :=
      ite_eq_left fun v => (hz v).trace_dual_embedding_orthogonality fun l => wt v l.1
    rw [abs_eq_of_prime_dvd, ite_eq_left hz, tensor_power_configuration]
    simp only [marked_coordinate_weight, h_loc_11894, c']
  have hres : BasedComparisonFamily (weighted_sum_on_count_fibre (fun _ a => a) (marked_coordinate_weight S q c T) n τ) (marked_coordinate_weight S q c' (mat_100 T wt n b)) :=
    based_comparison_of_support (fun v a => has_multiplicities a (τ v)) (fun v a => (fun i => (a i).1, fun i => (a i).2))
      key fun z h => (multiplicities_and_nonvanishing h).1
  have h_ne_zero_1098 : mat_100 T wt n b ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hP
    intro h
    rw [key z (multiplicities_and_nonvanishing hz).1] at hz
    simp [marked_coordinate_weight, h] at hz
  have hc' : ∀ x, mat_100 T wt n b x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c' u (x u) = c' v (x v) := by
    intro x hx u hu v wed_100
    have : exists_uniform_valuation_bound_of_is_algebraic n T x ≠ 0 := fun h => hx (by simp [mat_100, h])
    funext i
    exact hc _ (prod_ne_zero_iff.1 this i (mem_univ _)) u hu v wed_100
  have h2 := F.tensor_value_of_common_color (mat_100 T wt n b) y S ⟨u₀, h_mem_1062⟩ c' hc' q
  change F.val (is_term_eval_section (marked_coordinate_weight S q c' (mat_100 T wt n b)) y) ≤ _ at h2
  have h3 := BoundedTensorFunctional.weighted_tensor_size_shift (canonical_tensor_functional F y) h0 wt h_ne_zero_1098
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  change F.val (is_term_eval_section _ y) + ∑ v, b v ≤ _
  change F.val (is_term_eval_section _ y) + ∑ v, b v ≤ _ at h3
  linarith [F.exists_residue_specialization hres y]

end Ari_102.FiniteConfigurations.FiniteNorm
