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
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : double_block_equiv) 1) hκ
  set S : Finset double_block_equiv := ht.toFinset ∪ univ.image double_block_index
  let e : MarkedLabel → S := fun l => ⟨double_block_index l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have h_loc_19040 : ∀ p : double_block_equiv, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : double_block_equiv)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (polynomial_criterion_of_level_bounds hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using h_loc_19040
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem double_block_index_injective : Function.Injective double_block_index := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : double_block_equiv => p 0) h
  have h1 := congrArg (fun p : double_block_equiv => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [double_block_index]

theorem cross_block_dist_sq (b c : Bool) : dist (double_block_index (0, b)) (double_block_index (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [double_block_index, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → double_block_equiv} {e : MarkedLabel → Λ}

def marked_pair_condition (e : MarkedLabel → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem double_block_pair_relation (he : ∀ l, pos (e l) = double_block_index l) (b c : Bool) : marked_pair_condition e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => double_block_index_injective (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem sum_pair_dist_le_of_lipschitz (he : ∀ l, pos (e l) = double_block_index l) (f : MonotoneTensorFunctional Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, marked_pair_condition e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.degree_nonneg_of_frame ..) (h _ _ (double_block_pair_relation he b c)) 2
    rwa [mul_pow, he, he, cross_block_dist_sq, mul_comm] at h1
  have hq := f.exists_hermitian_quadratic_potential (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.dist_comm_1 (e (1, true)) (e (0, false)), f.dist_comm_1 (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem label_weight_log_bound (f : MonotoneTensorFunctional Λ) (e : MarkedLabel → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (is_term_eval_section (marked_label_weight_1 Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : BasedComparisonFamily (marked_label_weight_1 Q) (eval_section_eq_edge_sum (fun (i : Fin 2) b => ((i, !b) : MarkedLabel)) fun _ => Q) :=
    BasedComparisonFamily.sub' (fun _ x _ => x) fun _ => by simp [marked_label_weight_1, eval_section_eq_edge_sum]
  refine (f.exists_residue_specialization h e).trans_eq ?_
  rw [f.eval_section_eq_edge_sum, sum_mul]
  rfl

theorem marked_label_uniform_estimate (F : Flat) {ι : Type} (l : ι → IsCompatibleSplitIndex double_block_equiv) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (h_le_6975 : ∀ i, 4 * (κ * (l i).compatible_split_index_weight) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ)
      (π : double_block_equiv → Λ), (∀ l, pos (e l) = double_block_index l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.compatible_split_index_weight ≤ N →
        (∀ G : Flat, G.integral_growth_condition_1 → G.finsupp_integer_weight_compatibility → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : MonotoneTensorFunctional Λ, f.integral_growth_condition_1 → (∀ p q, marked_pair_condition e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (is_term_eval_section (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (is_term_eval_section (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (is_term_eval_section x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, h_loc_15107⟩ := exists_uniform_growth_exponent κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN wed_100 f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := h_loc_15107 Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : IsCompatibleSplitIndex double_block_equiv) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.compatible_split_index_weight ≤ M →
      G.val z ≤ f.val (is_term_eval_section z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.polynomial_weight_bounded.mono hM
    have a := hle (is_term_eval_section z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.functional_bound_of_perturbation (x := is_term_eval_section z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.distance_eq_dist, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (is_term_eval_section z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have h_loc_20603 : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (is_term_eval_section (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).compatible_split_index_weight :=
      F.functional_bound_of_perturbation (l i).polynomial_weight_bounded (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.distance_eq_dist]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, h_le_6975 i]
  linarith [wed_100 G hG hG' h_loc_20603, below x N hx hN]

end Liouville

end Ari_102
