module

public import P.MonotoneTensorFunctionalComparison_M20778
public import P.EnergyGapLePerturbedNormSq_M16933

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

namespace Liouville

theorem exists_finite_marked_net {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) (π : double_block_equiv → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = double_block_index l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := (isCompact_closedBall (0 : double_block_equiv) 1).elim_nhds_subcover
    (fun x => Metric.ball x κ) fun x _ => Metric.ball_mem_nhds x hκ
  let S := t ∪ univ.image double_block_index
  let e : MarkedLabel → S := fun l => ⟨double_block_index l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p =>
    if h : ∃ c ∈ t, p ∈ Metric.ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ => rfl, fun p hp => ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ Metric.ball c κ := ⟨c, hc, hpc⟩
  simp only [h, ↓reduceDIte]
  exact ⟨(Metric.mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (polynomial_criterion_of_level_bounds _ h.choose_spec.1)⟩

theorem double_block_index_injective : Function.Injective double_block_index := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : double_block_equiv => (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [double_block_index] at h'

theorem cross_block_dist_sq (b c : Bool) : dist (double_block_index (0, b)) (double_block_index (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [double_block_index, Real.dist_eq]

variable {Λ : Type} {pos : Λ → double_block_equiv} {e : MarkedLabel → Λ}

def marked_pair_condition (e : MarkedLabel → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem double_block_pair_relation (he : ∀ l, pos (e l) = double_block_index l) (b c : Bool) :
    marked_pair_condition e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h => double_block_index_injective (by rw [← he l, ← he l', h])
  exact zero_ne_one (α := Fin 2) ((congrArg Prod.fst (inj (Prod.mk.inj h).1)).trans
    (congrArg Prod.fst (inj (Prod.mk.inj h).2)).symm)

theorem sum_pair_dist_le_of_lipschitz (he : ∀ l, pos (e l) = double_block_index l) (f : MonotoneTensorFunctional Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, marked_pair_condition e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ s ^ 2 * 128 := fun b c => by
    have := pow_le_pow_left₀ (f.degree_nonneg_of_frame _ _) (h _ _ (double_block_pair_relation he b c)) 2
    rwa [mul_pow, he, he, cross_block_dist_sq] at this
  have hq := f.exists_hermitian_quadratic_potential (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.dist_comm_1 (e (1, true)) (e (0, false)), f.dist_comm_1 (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [hs, side true true, side false true, side false false, side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem label_weight_log_bound (f : MonotoneTensorFunctional Λ) (e : MarkedLabel → Λ) (Q : Type) [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (is_term_eval_section (marked_label_weight_1 Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have eva_108 : marked_label_weight_1 Q ≠ 0 := fun h => by simpa [marked_label_weight_1] using congrFun h fun _ => Classical.ofNonempty
  refine (f.mono _ (eval_section_eq_edge_sum (fun (i : Fin 2) b => (i, !b)) fun _ => Q) e
    (BasedComparisonFamily.sub' (fun _ q _ => q) fun z => by simp [marked_label_weight_1, eval_section_eq_edge_sum]) eva_108).trans_eq ?_
  rw [f.eval_section_eq_edge_sum, sum_mul]
  rfl

theorem marked_label_uniform_estimate (F : Flat) {ι : Type} (l : ι → IsCompatibleSplitIndex double_block_equiv) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1)
    {δ κ : ℝ} (hκ : 0 < κ) (h_le_6975 : ∀ i, 4 * (κ * (l i).compatible_split_index_weight) ≤ δ) :
    ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) (π : double_block_equiv → Λ),
      (∀ l, pos (e l) = double_block_index l) →
      (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.compatible_split_index_weight ≤ N →
        (∀ G : Flat, G.integral_growth_condition_1 → G.finsupp_integer_weight_compatibility → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : MonotoneTensorFunctional Λ, f.integral_growth_condition_1 → (∀ p q, marked_pair_condition e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (is_term_eval_section (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤
            f.val (is_term_eval_section (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (is_term_eval_section x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hr⟩ := exists_uniform_growth_exponent κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN wed_100 f hf hd => ?_⟩
  by_contra! hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨G, hG, h_loc_23757, h_loc_10308⟩ := hr Λ pos e he GrowthScale.finite_bound_of_height_and_encoding f hf hd h1.le
  have back : ∀ z : IsCompatibleSplitIndex double_block_equiv, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.has_real_bound M →
      G.val z ≤ f.val (is_term_eval_section z.T (π ∘ z.y)) + 2 * κ * M := fun z hz M hM => by
    have h4 : G.val z ≤ G.val (is_term_eval_section z.T (pos ∘ π ∘ z.y)) + κ * M :=
      G.functional_bound_of_perturbation (x := is_term_eval_section z.T (pos ∘ π ∘ z.y)) hM z.y hκ.le fun u => by
        rw [G.distance_eq_dist, dist_comm]; exact (hπ _ (hz u)).1
    have h5 : G.val (is_term_eval_section z.T (pos ∘ π ∘ z.y)) ≤ f.val (is_term_eval_section z.T (π ∘ z.y)) + κ * M :=
      h_loc_10308 (is_term_eval_section z.T (π ∘ z.y)) M hM fun u => (hπ _ (hz u)).2
    linarith
  have hvx := wed_100 G hG h_loc_23757 fun i => by
    have abv_100 : F.val (is_term_eval_section (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).compatible_split_index_weight :=
      F.functional_bound_of_perturbation (x := l i) (l i).polynomial_weight_bounded _ hκ.le fun u => by
        rw [F.distance_eq_dist]; exact (hπ _ (hl i u)).1
    linarith [back (l i) (hl i) _ (l i).polynomial_weight_bounded, h2 i, h_le_6975 i]
  obtain ⟨A, hA, hA'⟩ := x.polynomial_weight_bounded
  linarith [back x hx N ⟨A, hA, hA'.trans hN⟩]

end Liouville

end Ari_102
