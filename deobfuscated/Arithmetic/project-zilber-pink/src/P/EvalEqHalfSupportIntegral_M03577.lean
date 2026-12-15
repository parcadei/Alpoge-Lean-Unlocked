module

public import P.BaseEstimateOfNormTransform_M51174
public import P.WronskianBoundsOfGroupData_M01043

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_on_g : ConvexOn ℝ Set.univ fun y : V → double_block_equiv => F.g y := by
  convert (F.convex_on_evaluation (finite_product_integrality (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (Real.log_nonneg one_le_two)) using 2 with y
  simp [MonotoneTensorFunctional.g, div_eq_inv_mul]

private theorem g_add_const (y : V → double_block_equiv) (c : double_block_equiv) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.base_estimate_of_norm_transform (is_term_eval_section (finite_product_integrality (A := Bool) (univ : Finset V)) y) c)

private theorem g_union_range_bound {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → double_block_equiv} {y' : V' → double_block_equiv} {w : W → double_block_equiv} {z : Z → double_block_equiv}
    (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a => u a ∈ Set.range y
  let T := univ.filter fun a => u a ∈ Set.range y'
  obtain ⟨i⟩ := ‹Nonempty Z›
  obtain ⟨⟨v, wed_100⟩, hv'⟩ := hz (Set.mem_range_self i)
  refine le_trans (add_le_add (F.growth_subalgebra_mono_1 ?_) (F.growth_subalgebra_mono_1 ?_))
    ((F.weight_submodular u S T ⟨Sum.inl v, ?_⟩).trans (add_le_add (F.growth_subalgebra_mono_1 ?_) (F.growth_subalgebra_mono_1 ?_)))
  · rintro _ ⟨j, rfl⟩
    rcases hw (Set.mem_range_self j) with ⟨v, wed_100⟩ | ⟨v, wed_100⟩
    · exact ⟨⟨Sum.inl v, by simp [S, T, u]⟩, wed_100⟩
    · exact ⟨⟨Sum.inr v, by simp [S, T, u]⟩, wed_100⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨⟨v, wed_100⟩, hv'⟩ := hz (Set.mem_range_self j)
    refine ⟨⟨Sum.inl v, ?_⟩, wed_100⟩
    simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, wed_100 ▸ hv'⟩
  · simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, wed_100 ▸ hv'⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2

theorem g_le_of_range_subset_convex_hull {y : V → double_block_equiv} {y' : V' → double_block_equiv} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  refine (convexHull_min (s := Set.univ.pi fun _ : V => Set.range y') (fun x hx => ?_)
    ((F.convex_on_g).convex_le (F.g y')) (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2
  exact ⟨trivial, F.growth_subalgebra_mono_1 (Set.range_subset_iff.2 fun v => hx v trivial)⟩

theorem le_cyclic_dist_sum (n : ℕ) (v : ℕ → double_block_equiv) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤
      ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.growth_subalgebra_mono_1 (by rintro _ ⟨i, rfl⟩; exact ⟨0, by fin_cases i; rfl⟩)
    rw [F.dist_self_1] at h
    simp only [range_zero, sum_empty, dist_self, zero_add]
    linarith
  | succ n ih =>
    have h3 := F.twice_weight_le_perimeter (v 0) (v n) (v (n + 1))
    have hz : F.g ![v 0, v n] = dist (v 0) (v n) := F.distance_eq_dist _ _
    rw [F.distance_eq_dist, F.distance_eq_dist, F.distance_eq_dist] at h3
    have hs : F.g (fun i : Fin (n + 1 + 1) => v i) + F.g ![v 0, v n] ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.g_union_range_bound ?_ ?_
      · rintro _ ⟨i, rfl⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr ⟨2, by simp⟩
        | cast j => exact Or.inl ⟨j, by simp⟩
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨⟨0, by simp⟩, 0, by simp⟩
        · exact ⟨⟨Fin.last n, by simp⟩, 1, by simp⟩
    rw [sum_range_succ]
    linarith [dist_comm (v n) (v 0)]

private noncomputable def truncated_geometric_transform (y : V → double_block_equiv) (s : double_block_equiv) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem truncated_transform_le_twice_succ [Nonempty V] (y : V → double_block_equiv) (s : double_block_equiv) (n : ℕ) :
    F.truncated_geometric_transform y s (n + 2) + F.truncated_geometric_transform y s n ≤ 2 * F.truncated_geometric_transform y s (n + 1) := by
  have h : F.truncated_geometric_transform y s (n + 2) + F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) ≤
      F.truncated_geometric_transform y s (n + 1) + F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) := by
    refine F.g_union_range_bound (y := fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s)
      (w := fun p : V × Fin (n + 2 + 1) => y p.1 + (p.2 : ℝ) • s) ?_ ?_
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨(v, 0), by simp⟩
      | succ k => exact Or.inr ⟨(v, k), by simp [add_smul, add_assoc]⟩
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      exact ⟨⟨(v, j.succ), by simp [add_smul, add_assoc]⟩, (v, j.castSucc), by simp⟩
  have e1 : F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.truncated_geometric_transform y s (n + 1) :=
    F.g_add_const _ s
  have e2 : F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.truncated_geometric_transform y s n :=
    F.g_add_const _ s
  linarith

private theorem truncated_transform_affine_formula [Nonempty V] (y : V → double_block_equiv) (s : double_block_equiv) (n : ℕ) :
    F.truncated_geometric_transform y s n ≤ F.truncated_geometric_transform y s 0 + n * (F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0) := by
  suffices h : F.truncated_geometric_transform y s (n + 1) - F.truncated_geometric_transform y s n ≤ F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0 ∧
      F.truncated_geometric_transform y s n ≤ F.truncated_geometric_transform y s 0 + n * (F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0) from h.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h := F.truncated_transform_le_twice_succ y s n
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private theorem mul_norm_le_truncated_transform [Nonempty V] (y : V → double_block_equiv) (s : double_block_equiv) (n : ℕ) :
    n * ‖s‖ ≤ F.truncated_geometric_transform y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.dist_le_configuration_bound (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.distance_eq_dist] at h
  simp [dist_eq_norm, norm_smul] at h
  exact h

theorem add_norm_le_boolean_extension [Nonempty V] (y : V → double_block_equiv) (s : double_block_equiv) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.truncated_geometric_transform y s 0 := F.growth_subalgebra_mono_1 (by rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), by simp⟩)
  have h1 : F.truncated_geometric_transform y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
    refine F.growth_subalgebra_mono_1 ?_
    rintro _ ⟨⟨v, j⟩, rfl⟩
    fin_cases j
    · exact ⟨(v, false), by simp⟩
    · exact ⟨(v, true), by simp⟩
  have hs : ‖s‖ ≤ F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.truncated_geometric_transform y s 0 / (‖s‖ - (F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0)))
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith [F.mul_norm_le_truncated_transform y s n, F.truncated_transform_affine_formula y s n]
  linarith

theorem boolean_cube_bound {n : ℕ} (c : double_block_equiv) (s : Fin n → double_block_equiv) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => rw [univ_eq_empty, sum_empty]; exact F.g_nonneg_1 _
  | succ n ih =>
    calc ∑ i, ‖s i‖ = ‖s 0‖ + ∑ i : Fin n, ‖s i.succ‖ := Fin.sum_univ_succ _
      _ ≤ F.g (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) + ‖s 0‖ := by
        linarith [ih fun i => s i.succ]
      _ ≤ _ := F.add_norm_le_boolean_extension _ (s 0)
      _ ≤ _ := F.growth_subalgebra_mono_1 (by
        rintro _ ⟨⟨b, t⟩, rfl⟩
        refine ⟨(Fin.cons t b : Fin (n + 1) → Bool), ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        abel)

theorem midpoint_functional_le [Nonempty V] [Nonempty V'] (y : V → double_block_equiv) (y' : V' → double_block_equiv) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := (F.convex_on_g (V := V × V')).2 (Set.mem_univ fun p => y p.1)
    (Set.mem_univ fun p => y' p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : ((1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2) =
      fun p => midpoint ℝ (y p.1) (y' p.2) := by
    funext p
    simp [midpoint_eq_smul_add, smul_add]
  have h1 : F.g (fun p : V × V' => y p.1) ≤ F.g y :=
    F.growth_subalgebra_mono_1 (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : F.g (fun p : V × V' => y' p.2) ≤ F.g y' :=
    F.growth_subalgebra_mono_1 (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [e, smul_eq_mul] at h
  linarith

theorem functional_le_half_support_integral [Nonempty V] (y : V → double_block_equiv) : F.g y ≤ half_support_integral y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, hy, wed_100⟩ := exists_short_closed_polygon y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    simp [Fin.exists_iff, Nat.lt_succ_iff]
  rw [e] at hy
  linarith [F.g_le_of_range_subset_convex_hull hy, F.le_cyclic_dist_sum n v]

theorem eval_eq_half_support_integral [Nonempty V] (y : V → double_block_equiv) : F.g y = half_support_integral y := by
  refine le_antisymm (F.functional_le_half_support_integral y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, hs, hV⟩ := exists_symmetric_hull_approximation y (half_pos hε)
  have h2 := F.g_le_of_range_subset_convex_hull (Set.range_subset_iff.2 hs)
  have h4 := F.functional_le_half_support_integral fun v => -y v
  rw [half_support_integral_neg] at h4
  linarith [F.boolean_cube_bound c s, F.midpoint_functional_le y fun v => -y v]

end Flat

end Ari_102
