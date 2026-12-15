module
public import P.ExistsChainApproximationExponent_M26867
public import P.DistLeOfApproxMinimizers_M50889

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem ValuativeRankOneBounds.concatenate_intervals_bound_1 {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {n : ℕ} (hf : ∀ i, S.f i ≤ n) : nonnegative_function_family_bound n S.concatenate_intervals := by
  refine ⟨fun m => ?_, ⟨g.K, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold ValuativeRankOneBounds.concatenate_intervals
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioc).const_mul _
    · exact measurable_const
  · unfold ValuativeRankOneBounds.concatenate_intervals
    calc _ ≤ ∑ _i ∈ Finset.range g.K, (1 : ℝ≥0) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · calc S.φ i * (g.tendsto_centered_value_log i).indicator 1 μ ≤ 1 * 1 :=
                mul_le_mul' (S.pointwise_le i) (Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
              _ = 1 := one_mul 1
          · exact zero_le_one
      _ = g.K := by simp
  · unfold ValuativeRankOneBounds.concatenate_intervals
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : m + 1 < S.f i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · funext μ
    unfold ValuativeRankOneBounds.concatenate_intervals
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [if_neg (by omega)]

variable {g : FiniteSetWithZeroAndFinset} {Lp : ℕ}

theorem Tow_100.trunc_concatenate_intervals_bound (t : Tow_100 g Lp) {r n : ℕ} (hr : r ≤ n) : nonnegative_function_family_bound n (t.trunc r).concatenate_intervals :=
  (t.trunc r).concatenate_intervals_bound_1 fun i => (t.trunc_index_le r i).trans hr

theorem Tow_100.concatenate_trunc_zero (t : Tow_100 g Lp) : (t.trunc 0).concatenate_intervals = 0 := by
  funext m μ
  unfold ValuativeRankOneBounds.concatenate_intervals
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t.trunc_zero_apply i, if_neg (by omega)]

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

def sum_sq_norm_inner_matrix_mul_vec_eq (r : ℕ) (hr : r < L.n) (j : ℕ) : Option (Fin r ⊕ Fin (L.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < L.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨L.n - r - 1, by omega⟩)

theorem insert_pivot_index_inverse {r : ℕ} (hr : r < L.n) {j : ℕ} (hj : j ≤ L.n) : L.insert_pivot_index r (L.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) = j := by
  unfold sum_sq_norm_inner_matrix_mul_vec_eq
  split_ifs with h1 h2 h3 <;> simp [insert_pivot_index] <;> omega

theorem weight_family_at_factorial (t : Tow_100 g Lp) {r : ℕ} (hr : r < L.n) (j : ℕ) :
    L.chain_weight_family t r (L.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) = (t.trunc (L.n - j)).concatenate_intervals := by
  unfold chain_weight_family
  by_cases hj : j ≤ L.n
  · rw [L.insert_pivot_index_inverse hr hj]
  · have h : L.insert_pivot_index r (L.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) = L.n := by
      unfold sum_sq_norm_inner_matrix_mul_vec_eq
      split_ifs with h1 h2 h3 <;> simp [insert_pivot_index] <;> omega
    rw [h, Nat.sub_self, show L.n - j = 0 by omega]

theorem factorial_exp_bound_inj {r : ℕ} (hr : r < L.n) {i j : ℕ} (hi : i ≤ L.n) (hj : j ≤ L.n) (h : L.sum_sq_norm_inner_matrix_mul_vec_eq r hr i = L.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) :
    i = j := by
  rw [← L.insert_pivot_index_inverse hr hi, ← L.insert_pivot_index_inverse hr hj, h]

theorem delete_insert_pivot {r : ℕ} (hr : r < L.n) (α : Option (Fin r ⊕ Fin (L.n - r))) (hα : L.insert_pivot_index r α < L.n) :
    L.sum_sq_norm_inner_matrix_mul_vec_eq r hr (L.insert_pivot_index r α) = α := by
  rcases α with _ | a | b
  · simp [insert_pivot_index, sum_sq_norm_inner_matrix_mul_vec_eq]
  · have := a.2
    simp [insert_pivot_index, sum_sq_norm_inner_matrix_mul_vec_eq, a.2]
  · have := b.2
    simp only [insert_pivot_index] at hα ⊢
    unfold sum_sq_norm_inner_matrix_mul_vec_eq
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem equivariant_approximation_cast {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {q : ℕ} [NeZero q] {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.EquivariantApproximation ω q n a R B e τ ε) :
    (cast (congrArg (fun b => w.EquivariantApproximation ω q n b R B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem ultrascale_depth_estimate (w : FlatUltrafilterModel) {sc : RationalUltrascale} (t : Tow_100 g Lp) {r : ℕ} (hr : r < L.n) (hn : L.n ≤ sc.n)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (hcd : ∀ i ∈ s, cd i < L.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → i = j) (hcov : ∀ j < L.n, ∃ i ∈ s, cd i = j)
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.EquivariantApproximation sc.ω (q i) sc.n (t.trunc (L.n - cd i)).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ i, characteristic_locus → ZMod (q i)) (int_109 : ∀ i ∈ s, siegel_uniformization_1 (Z i)) (V : Option (Fin r ⊕ Fin (L.n - r)) → characteristic_locus → ℤ)
    (hV : ∀ i ∈ s, V (L.sum_sq_norm_inner_matrix_mul_vec_eq r hr (cd i)) = exists_uniform_adjoint_residual_bound (Z i)) (he₀ : 0 < e₀)
    (hε : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10) (he : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_arg_3695 : Real.log (G₀ / e₀) ≤ sc.T) (hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.galois_approximation_condition sc (L.chain_weight_family t r) V (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega)
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (int_109 i₀ hi₀))
  let J' : ∀ i, w.EquivariantApproximation sc.ω (q i) sc.n (L.chain_weight_family t r (L.sum_sq_norm_inner_matrix_mul_vec_eq r hr (cd i))) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun b => w.EquivariantApproximation sc.ω (q i) sc.n b G₀ G₀ e₀ sc.τ ε₀) (L.weight_family_at_factorial t hr (cd i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => equivariant_approximation_cast (L.weight_family_at_factorial t hr (cd i)).symm (J i)
  have hcard : s.card ≤ L.n + 1 := by
    have : s.card ≤ (Finset.range L.n).card :=
      Finset.card_le_card_of_injOn cd (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hcd i hi)))
        fun i hi j hj h => hinj i hi j hj h
    rw [Finset.card_range] at this
    omega
  have h_inj_67 : ∀ i ∈ s, ∀ j ∈ s, L.sum_sq_norm_inner_matrix_mul_vec_eq r hr (cd i) = L.sum_sq_norm_inner_matrix_mul_vec_eq r hr (cd j) → i = j := fun i hi j hj h =>
    hinj i hi j hj (L.factorial_exp_bound_inj hr (hcd i hi).le (hcd j hj).le h)
  have ha0 : ∀ α, (∀ i ∈ s, L.sum_sq_norm_inner_matrix_mul_vec_eq r hr (cd i) ≠ α) → L.chain_weight_family t r α = 0 := by
    intro α hα
    by_cases h : L.insert_pivot_index r α < L.n
    · obtain ⟨i, hi, hci⟩ := hcov _ h
      exact absurd (by rw [hci, L.delete_insert_pivot hr α h]) (hα i hi)
    · unfold chain_weight_family
      rw [show L.n - L.insert_pivot_index r α = 0 by omega]
      exact t.concatenate_trunc_zero
  have ha : ∀ α, nonnegative_function_family_bound sc.n (L.chain_weight_family t r α) := fun α =>
    t.trunc_concatenate_intervals_bound ((Nat.sub_le _ _).trans hn)
  have key := w.injective_profile_estimate (sc := sc) s hcard (by omega) (fun i => L.sum_sq_norm_inner_matrix_mul_vec_eq r hr (cd i)) h_inj_67
    (L.chain_weight_family t r) ha0 ha J' hε₀ Z int_109 V hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ h_arg_3695
    (by push_cast; linarith) (by push_cast; linarith)
  simpa only [hY] using key

theorem siegel_uniformization_coordinate_2 {k : ℕ} (hk : k < L.n) : siegel_uniformization_1 (L.X k) := by
  have h1 := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω (k : Fin L.n) => L.X k ω)
    (E' := fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.admissible_parameter_pair j ω, L.hypersurface_coefficient_family j ω))) L.eventually_norm_sub_fderiv_le_second_variable
  exact (joint_iff_marginals_and_independence.1 h1).1 ⟨k, hk⟩

end PrimeBoundParameters
end com_125
