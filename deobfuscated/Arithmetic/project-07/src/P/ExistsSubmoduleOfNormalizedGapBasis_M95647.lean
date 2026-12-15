module

public import P.IntegrableOnPositiveRay_M56139
import P.SingularChartDiscriminantCriterion_M61121
import P.ResidueWeightEstimate_M45841
import P.OneLeValuationOfIntegralRatios_M33696

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102.ContinuousIntegration_2
open ProjectiveKobayashiChain ShiftedValuedLattice Con_101
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

private theorem controlled_tendsto_zero {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => is_term_conditional_prod (J n) M) atTop (𝓝 0) := by
  have h_subset_147 : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => rel_nonneg ..) (fun _ => relation_join_bound ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', h_arg_3478, val'⟩ := exists_lub_mem_of_bounded supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact val_mono (lub.1 hx)⟩
  obtain rfl := lub.unique h_arg_3478
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (controlled_product_nonneg_1 ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, mab_100, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(h_subset_147 hx).eventually_lt_const (half_pos hε)] with n hn
  rw [relative_value_eq_sub_of_le (le n)]
  linarith [valuation_sub_eq_relative_difference x (J n), rel_nonneg (J n) x]

variable (F G : ProjectiveKobayashiChain L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem exists_submodule_of_normalized_gap_basis : ∃ M : ProjectiveKobayashiChain L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.ana_100 G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.monotone_shift_1 (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [shift_zero_eq_value] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.monotone_shift_1 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [shift_zero_eq_value] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := exists_lub_mem_of_bounded (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.ana_100 G).pt, by rintro _ ⟨x, hx, rfl⟩; exact val_mono (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := base_shift_relation_on_positive (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((ShiftedValuedLattice.shift r).monotone (lub.1 (mem_range_self s)))

private theorem dist_sq_convex {M : ProjectiveKobayashiChain L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : ProjectiveKobayashiChain L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have exi_138 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos relation_term_weight start stop sum using fun n : ℕ =>
    exists_mesh_with_sum_bound (continuous_dist_term_sq F G H τ) (continuous_wedge_derivative F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => is_term_conditional_prod (concatenate_intervals F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine controlled_tendsto_zero (range_nonempty _) hM (fun n => concatenated_point_upper_bound F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [exi_138.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n nonproportional_of_distinct_unit_residues one
    obtain ⟨j, hj, mab_100⟩ := exists_nearby_grid_point (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (rel_antitone_right_1 _ (term_le_concatenate_intervals F G τ _ _ hj)).trans ((rel_term_le_abs_sub_mul_rank F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (mab_100.trans (relation_term_weight n)) cyclic_kernel_rank_nonneg
  have bound := ((limit_comparison_of_tendsto F G H τ).comp exi_138).add small
  refine le_of_forall_pos_le_add fun ε hε => dist_sq_le_of_eventually_le lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (wedge_derivative_difference_estimate F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem exists_chain_shift_lub : ∃ M : ProjectiveKobayashiChain L,
    IsLUB (range fun s => ShiftedValuedLattice.shift (τ * s) F.pt ⊓ ShiftedValuedLattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (exists_submodule_of_normalized_gap_basis F G hτ).imp fun _ hM => ⟨hM, dist_sq_convex F G hτ hM⟩

end Ari_102.ContinuousIntegration_2
