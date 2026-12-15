module

public import P.SquareCornerBounds_M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace ContinuousMatrixMaps_1
variable {R : Type} [CommRing R] {M : CompleteStrictRank.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem symm_rel_triangle (A B C : M.toint_102.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.rel_triangle_1 A B C) (M.rel_triangle_1 C B A)

theorem eq_of_rel_add_rel_eq_zero {A B : M.toint_102.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)

scoped instance h_arg_3142 : EMetricSpace (M.toint_102.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [M.rel_self, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := symm_rel_triangle
  eq_of_edist_eq_zero := eq_of_rel_add_rel_eq_zero

theorem edist_eq_rel_add_rel (A B : M.toint_102.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem rel_le_edist (A B : M.toint_102.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem rel_le_edist_swap (A B : M.toint_102.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_rel_sum_tendsto_zero {α : Type*} {l : Filter α} {A : α → M.toint_102.Sub ι} {B : M.toint_102.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edist_eq_rel_add_rel]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem continuous_rel : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_triangle_1 _ q.1 _).trans (add_le_add le_rfl (M.rel_triangle_1 _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((rel_le_edist _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((rel_le_edist_swap _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuous_of_relative_contraction {f : M.toint_102.Sub ι → M.toint_102.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuous_of_rel_le {μ : Type} [Fintype μ] {f : M.toint_102.Sub ι → M.toint_102.Sub κ → M.toint_102.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

theorem continuous_matrix_map (t : Matrix κ ι R) : Continuous (int_102.Sub.map (M := M.toint_102) t) :=
  continuous_of_relative_contraction (M.rel_map_le t)
theorem continuous_matrix_preimage (t : Matrix κ ι R) : Continuous (int_102.Sub.exi_108 (M := M.toint_102) t) :=
  continuous_of_relative_contraction (M.rel_comap_le t)
theorem continuous_submodule_inf : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub ι => p.1 ⊓ p.2 :=
  continuous_of_rel_le M.relation_inf_le_add
theorem continuous_sup_1 : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub ι => p.1 ⊔ p.2 :=
  continuous_of_rel_le M.rel_sup_le_add
theorem continuous_sum_submodule : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub κ => p.1.sum_index_submodule p.2 :=
  continuous_of_rel_le fun A A' B B' => (M.relative_sum_index A A' B B').le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toint_102.Sub ι} {S S' : M.toint_102.Sub ι} {B : α → M.toint_102.Sub κ}
  {T : M.toint_102.Sub κ}
theorem tendsto_rel_zero_of_map (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_rel.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_matrix_map (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_matrix_map t).tendsto S).comp h
theorem tendsto_matrix_preimage (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).exi_108 t) l (𝓝 (T.exi_108 t)) := ((continuous_matrix_preimage t).tendsto T).comp h
theorem tendsto_inf_1 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (continuous_submodule_inf.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_sum_index_submodule (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).sum_index_submodule (B x)) l (𝓝 (S.sum_index_submodule T)) := by
  simpa only [Function.comp_def] using (continuous_sum_submodule.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto

theorem is_closed_submodule_le : IsClosed {p : M.toint_102.Sub ι × M.toint_102.Sub ι | p.1 ≤ p.2} := by
  have h : {p : M.toint_102.Sub ι × M.toint_102.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.ree_100, M.strict⟩
  rw [h]
  exact isClosed_eq continuous_rel continuous_const

private def tail_sup (u : ℕ → M.toint_102.Sub ι) (n : ℕ) : ℕ → M.toint_102.Sub ι
  | 0 => u n
  | k + 1 => tail_sup u n k ⊔ u (k + 1 + n)

private theorem shift_le_window_bound (u : ℕ → M.toint_102.Sub ι) (n k : ℕ) : u (k + n) ≤ tail_sup u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right

private theorem monotone_partial_join (u : ℕ → M.toint_102.Sub ι) (n : ℕ) : Monotone (tail_sup u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem partial_join_succ_le (u : ℕ → M.toint_102.Sub ι) (n k : ℕ) : tail_sup u (n + 1) k ≤ tail_sup u n (k + 1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [tail_sup, add_comm])).trans (shift_le_window_bound u n (0 + 1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega

private theorem partial_join_distance_le_sum (u : ℕ → M.toint_102.Sub ι) (n k : ℕ) :
    M.rel (tail_sup u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := by
  induction k with
  | zero => exact (M.rel_self _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.rel_triangle_1 _ (tail_sup u n k) _).trans (add_le_add ?_ ih)
    rw [tail_sup, M.rel_sup_left, Nat.add_right_comm]
    exact M.rel_antitone_right_1 _ (shift_le_window_bound u n k)

private theorem exists_tail_upper_bounds (u : ℕ → M.toint_102.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toint_102.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have hb : ∀ n k, M.rel (tail_sup u n k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := fun n k =>
    (partial_join_distance_le_sum u n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => M.complete.up (tail_sup u n) (monotone_partial_join u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle : ∀ n X c, (∀ k, M.rel (tail_sup u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (tail_sup u n k) + c) ?_ fun k =>
      (M.rel_triangle_1 _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.rel_monotone_left (partial_join_succ_le u n k) _).trans (hD n (k + 1)).le

theorem exists_limit_of_summable_edist (u : ℕ → M.toint_102.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => rel_le_edist_swap _ _)
  obtain ⟨D, hanti, hD⟩ := exists_tail_upper_bounds u h'
  have h_loc_14607 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have noe_100 : ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (M.rel_triangle_1 _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.rel_antitone_right_1 _ (hD n).1).trans ((rel_le_edist _ _).trans
      ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le noe_100))
  refine ⟨E, tendsto_iff_rel_sum_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add h_loc_14607) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.rel_monotone_left (hD n).1 _) (M.rel_monotone_left (M.strict (hE n)) _)

scoped instance complete_space_of_chain_completeness : CompleteSpace (M.toint_102.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => exists_limit_of_summable_edist u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end ContinuousMatrixMaps_1

end Ari_102
