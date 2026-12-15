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

private theorem controlled_tendsto_zero {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M)
    {J : ℕ → L} (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => is_term_conditional_prod (J n) M) atTop (𝓝 0) := by
  let T : Set L := {y | y ≤ M ∧ Tendsto (fun n => rel y (J n)) atTop (𝓝 0)}
  have hST : S ⊆ T := fun x hx => ⟨hM.1 hx, h x hx⟩
  have hsup : SupClosed T := fun y hy z hz => ⟨sup_le hy.1 hz.1,
    squeeze_zero (fun _ => rel_nonneg _ _) (fun _ => relation_join_bound _ _ _)
      (by simpa using hy.2.add hz.2)⟩
  obtain ⟨b, hb, hvb⟩ := exists_lub_mem_of_bounded hsup.directedOn (ne.mono hST)
    ⟨val M, by rintro _ ⟨y, hy, rfl⟩; exact val_mono hy.1⟩
  obtain rfl : b = M := hb.unique ⟨fun y hy => hy.1, fun z hz => hM.2 fun x hx => hz (hST hx)⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy', -⟩ := hvb.exists_between (sub_lt_self (val b) (half_pos hε))
  refine (Metric.tendsto_atTop.1 hy.2 _ (half_pos hε)).imp fun N hN n hn => ?_
  have h1 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (rel_nonneg _ _), Con_101.rel] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (controlled_product_nonneg_1 _ _), relative_value_eq_sub_of_le (le n)]
  linarith [val_mono (inf_le_right : y ⊓ J n ≤ J n)]

variable (F G : ProjectiveKobayashiChain L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem exists_submodule_of_normalized_gap_basis : ∃ M : ProjectiveKobayashiChain L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  set R := range fun s => (term F G τ s).pt
  have height_linear_forms_le : F.pt ⊔ G.pt ∈ upperBounds R := by
    rintro _ ⟨s, rfl⟩
    simp only [term, galois_parameter_step_bound]
    rcases le_total 0 s with hs | hs
    · refine le_sup_of_le_right (inf_le_right.trans ?_)
      simpa [shift_zero_eq_value] using G.monotone_shift_1 (show -(1 - τ) * s ≤ 0 by nlinarith [hτ.2])
    · refine le_sup_of_le_left (inf_le_left.trans ?_)
      simpa [shift_zero_eq_value] using F.monotone_shift_1 (show τ * s ≤ 0 by nlinarith [hτ.1])
  have h0 : (term F G τ 0).pt ∈ R := ⟨0, rfl⟩
  obtain ⟨b, hb, -⟩ := exists_lub_mem_of_bounded (s := lowerBounds (upperBounds R))
    (SupClosed.directedOn fun y hy z hz u hu => sup_le (hy hu) (hz hu)) ⟨_, fun u hu => hu h0⟩
    ⟨val (F.pt ⊔ G.pt), by rintro _ ⟨y, hy, rfl⟩; exact val_mono (hy height_linear_forms_le)⟩
  have h_mem_1178 : IsLUB R b :=
    ⟨fun x hx => hb.1 fun u hu => hu hx, fun u hu => hb.2 fun y hy => hy hu⟩
  have hlo : (F.log_quadratic_bound G).pt ≤ b := by simpa [term, galois_parameter_step_bound, ShiftedValuedLattice.shift_zero_eq_value] using h_mem_1178.1 h0
  have hhi : b ≤ (F.ana_100 G).pt := by simpa using h_mem_1178.2 height_linear_forms_le
  obtain ⟨f₁, f₂⟩ := ProjectiveKobayashiChain.base_shift_relation_on_positive hlo hhi
  refine ⟨⟨b, fun s hs => h_mem_1178.2 ?_, f₁, f₂⟩, h_mem_1178⟩
  rintro _ ⟨t, rfl⟩
  exact ((term F G τ t).chain s hs).trans ((ShiftedValuedLattice.shift s).monotone (h_mem_1178.1 ⟨t, rfl⟩))

private theorem dist_sq_convex {M : ProjectiveKobayashiChain L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt)
    (H : ProjectiveKobayashiChain L) : dist H M ^ 2 ≤
      (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  choose a δ k hδ h_loc_11568 ha hb hsum using fun n : ℕ =>
    exists_mesh_with_sum_bound (a := -((n:ℝ) + 1)) (b := (n:ℝ) + 1) (ε := 1 / ((n:ℝ) + 1))
      (continuous_dist_term_sq F G H τ) (continuous_wedge_derivative F G H τ) (by linarith) hτ (by positivity)
  have hlim : Tendsto (fun n => is_term_conditional_prod (concatenate_intervals F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine controlled_tendsto_zero (range_nonempty _) hM
      (fun n => concatenated_point_upper_bound F G fun j _ => hM.1 ⟨_, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg _ _) ?_
      (by simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (rank L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have e1 : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    obtain ⟨j, hj, hj'⟩ := exists_nearby_grid_point (a := a n) (t := s) (k := k n) (hδ n)
      (by linarith [ha n, neg_abs_le s]) (by linarith [hb n, le_abs_self s])
    refine (rel_triangle_1 _ (term F G τ (a n + j * δ n)).pt _).trans ?_
    rw [ree_100 (term_le_concatenate_intervals F G τ (a n) (δ n) hj), add_zero]
    exact (rel_term_le_abs_sub_mul_rank F G hτ _ _).trans
      (mul_le_mul_of_nonneg_right (hj'.trans (h_loc_11568 n)) cyclic_kernel_rank_nonneg)
  have hc := ((limit_comparison_of_tendsto F G H τ).comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_pos_le_add fun η hη => dist_sq_le_of_eventually_le hlim H ?_
  filter_upwards [hc.eventually (gt_mem_nhds (add_lt_add_right hη _))] with n hn
  exact ((wedge_derivative_difference_estimate F G H hτ (a n) (hδ n).le (k n)).trans (hsum n)).trans hn.le

theorem exists_chain_shift_lub : ∃ M : ProjectiveKobayashiChain L,
    IsLUB (range fun s => ShiftedValuedLattice.shift (τ * s) F.pt ⊓ ShiftedValuedLattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  obtain ⟨M, hM⟩ := exists_submodule_of_normalized_gap_basis F G hτ
  exact ⟨M, by simpa only [term, galois_parameter_step_bound] using hM, dist_sq_convex F G hτ hM⟩

end Ari_102.ContinuousIntegration_2
