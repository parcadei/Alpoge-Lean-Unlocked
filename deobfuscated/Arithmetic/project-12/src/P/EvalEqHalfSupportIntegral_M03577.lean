module

public import P.BaseEstimateOfNormTransform_M51174
public import P.WronskianBoundsOfGroupData_M01043

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_on_g : ConvexOn ℝ Set.univ fun y : V → double_block_equiv => F.g y := by
  have h := (F.convex_on_evaluation (finite_product_integrality (A := Bool) (univ : Finset V))).smul (inv_nonneg.2 (Real.log_nonneg one_le_two))
  simpa only [MonotoneTensorFunctional.g, div_eq_inv_mul, smul_eq_mul] using h

private theorem g_add_const (y : V → double_block_equiv) (c : double_block_equiv) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.base_estimate_of_norm_transform (is_term_eval_section (finite_product_integrality (A := Bool) (univ : Finset V)) y) c)

private theorem g_union_range_bound {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {y : V → double_block_equiv} {y' : V' → double_block_equiv} {w : W → double_block_equiv} {z : Z → double_block_equiv} (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u : V ⊕ V' → double_block_equiv := Sum.elim y y'
  let S : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y
  let T : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y'
  have hS : ∀ a, a ∈ S ↔ u a ∈ Set.range y := fun a => mem_filter_univ a
  have hT : ∀ a, a ∈ T ↔ u a ∈ Set.range y' := fun a => mem_filter_univ a
  have h_exists_36 : ∀ c, ∃ a ∈ S ∩ T, u a = z c := fun c => by
    obtain ⟨⟨v, wed_100⟩, h'⟩ := hz (Set.mem_range_self c)
    exact ⟨.inl v, mem_inter.2 ⟨(hS _).2 ⟨v, rfl⟩, (hT _).2 (wed_100 ▸ h' :)⟩, wed_100⟩
  have eva_108 : (S ∩ T).Nonempty := (h_exists_36 (Classical.arbitrary Z)).imp fun _ h => h.1
  have h1 : F.g w ≤ F.g fun a : (S ∪ T : Finset _) => u a := F.growth_subalgebra_mono_1 fun p hp => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hw hp
    · exact ⟨⟨.inl v, mem_union_left _ ((hS _).2 ⟨v, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨.inr v, mem_union_right _ ((hT _).2 ⟨v, rfl⟩)⟩, rfl⟩
  have h2 : F.g z ≤ F.g fun a : (S ∩ T : Finset _) => u a := F.growth_subalgebra_mono_1 <| Set.range_subset_iff.2 fun c => by
    obtain ⟨a, ha, h⟩ := h_exists_36 c
    exact ⟨⟨a, ha⟩, h⟩
  have h3 : (F.g fun a : S => u a) ≤ F.g y := F.growth_subalgebra_mono_1 <| Set.range_subset_iff.2 fun a => (hS _).1 a.2
  have h4 : (F.g fun a : T => u a) ≤ F.g y' := F.growth_subalgebra_mono_1 <| Set.range_subset_iff.2 fun a => (hT _).1 a.2
  linarith [F.weight_submodular u S T eva_108]

theorem g_le_of_range_subset_convex_hull {y : V → double_block_equiv} {y' : V' → double_block_equiv} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  have hconv : Convex ℝ {z ∈ (Set.univ : Set (V → double_block_equiv)) | F.g z ≤ F.g y'} := F.convex_on_g.convex_le _
  have hsub : (Set.univ.pi fun _ : V => Set.range y') ⊆ {z ∈ (Set.univ : Set (V → double_block_equiv)) | F.g z ≤ F.g y'} :=
    fun z hz => ⟨trivial, F.growth_subalgebra_mono_1 (Set.range_subset_iff.2 fun v => hz v trivial)⟩
  exact (convexHull_min hsub hconv (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2

theorem le_cyclic_dist_sum (n : ℕ) (v : ℕ → double_block_equiv) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤ ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.growth_subalgebra_mono_1 (Set.range_subset_iff.2 fun i => ⟨0, by rw [Fin.fin_one_eq_zero i]; rfl⟩)
    rw [F.dist_self_1] at h
    rw [sum_range_zero, dist_self]
    linarith
  | succ n ih =>
    have h_loc_1676 : F.g (fun i : Fin (n + 1 + 1) => v i) + F.d (v 0) (v n) ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.g_union_range_bound (Set.range_subset_iff.2 fun i => ?_) (Set.range_subset_iff.2 fun i => ?_)
      · induction i using Fin.lastCases with
        | last => exact .inr ⟨2, rfl⟩
        | cast i => exact .inl ⟨i, rfl⟩
      · fin_cases i
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨Fin.last n, rfl⟩, ⟨1, rfl⟩⟩
    have h_loc_16003 := F.twice_weight_le_perimeter (v 0) (v n) (v (n + 1))
    simp only [F.distance_eq_dist] at h_loc_1676 h_loc_16003
    rw [sum_range_succ]
    linarith [dist_comm (v 0) (v n)]

private noncomputable def truncated_geometric_transform (y : V → double_block_equiv) (s : double_block_equiv) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem truncated_transform_le_twice_succ [Nonempty V] (y : V → double_block_equiv) (s : double_block_equiv) (n : ℕ) :
    F.truncated_geometric_transform y s (n + 2) + F.truncated_geometric_transform y s n ≤ 2 * F.truncated_geometric_transform y s (n + 1) := by
  have exists_square_parameter_configuration : ∀ (v : V) (j : ℕ), y v + (j : ℝ) • s + s = y v + ((j + 1 : ℕ) : ℝ) • s := fun v j => by
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have h := F.g_union_range_bound (y := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s)
    (y' := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s + s)
    (w := fun p : V × Fin (n + 3) => y p.1 + (p.2 : ℝ) • s)
    (z := fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      induction j using Fin.cases with
      | zero => exact .inl ⟨(v, 0), rfl⟩
      | succ j => exact .inr ⟨(v, j), exists_square_parameter_configuration v j⟩)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => ⟨⟨(v, j.succ), (exists_square_parameter_configuration v j).symm⟩, ⟨(v, j.castSucc), rfl⟩⟩)
  rw [F.g_add_const, F.g_add_const] at h
  rw [two_mul]
  exact h

private theorem truncated_transform_affine_formula [Nonempty V] (y : V → double_block_equiv) (s : double_block_equiv) (n : ℕ) :
    F.truncated_geometric_transform y s n ≤ F.truncated_geometric_transform y s 0 + n * (F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0) := by
  have h_loc_1503 : ∀ k, F.truncated_geometric_transform y s (k + 1) - F.truncated_geometric_transform y s k ≤ F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith [F.truncated_transform_le_twice_succ y s k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [h_loc_1503 n]

private theorem mul_norm_le_truncated_transform [Nonempty V] (y : V → double_block_equiv) (s : double_block_equiv) (n : ℕ) : n * ‖s‖ ≤ F.truncated_geometric_transform y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.dist_le_configuration_bound (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.distance_eq_dist] at h
  simpa [norm_smul, truncated_geometric_transform] using h

theorem add_norm_le_boolean_extension [Nonempty V] (y : V → double_block_equiv) (s : double_block_equiv) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.truncated_geometric_transform y s 0 := F.growth_subalgebra_mono_1 (Set.range_subset_iff.2 fun v => ⟨(v, 0), by simp⟩)
  have h1 : F.truncated_geometric_transform y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 :=
    F.growth_subalgebra_mono_1 <| Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      fin_cases j
      · exact ⟨(v, false), by simp⟩
      · exact ⟨(v, true), by simp⟩
  have h_le_7000 : ‖s‖ ≤ F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0 := by
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.truncated_geometric_transform y s 0 / (‖s‖ - (F.truncated_geometric_transform y s 1 - F.truncated_geometric_transform y s 0)))
    rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hlt))] at hn
    linarith [F.mul_norm_le_truncated_transform y s n, F.truncated_transform_affine_formula y s n]
  linarith

theorem boolean_cube_bound {n : ℕ} (c : double_block_equiv) (s : Fin n → double_block_equiv) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => simpa using F.g_nonneg_1 _
  | succ n ih =>
    have log_height_add_le_of_finrank_le := F.add_norm_le_boolean_extension (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) (s 0)
    rw [Fin.sum_univ_succ, add_comm]
    refine (add_le_add_left (ih fun i => s i.succ) _).trans (log_height_add_le_of_finrank_le.trans (F.growth_subalgebra_mono_1 ?_))
    rintro _ ⟨⟨b, b₀⟩, rfl⟩
    refine ⟨Fin.cons b₀ b, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel

theorem midpoint_functional_le [Nonempty V] [Nonempty V'] (y : V → double_block_equiv) (y' : V' → double_block_equiv) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := F.convex_on_g.2 (Set.mem_univ fun p : V × V' => y p.1) (Set.mem_univ fun p : V × V' => y' p.2)
    one_half_pos.le one_half_pos.le (add_halves 1)
  have e : (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) =
      (1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2 := by
    funext p
    simp [midpoint_eq_smul_add]
  have h1 : (F.g fun p : V × V' => y p.1) ≤ F.g y := F.growth_subalgebra_mono_1 (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : (F.g fun p : V × V' => y' p.2) ≤ F.g y' := F.growth_subalgebra_mono_1 (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [smul_eq_mul] at h
  rw [e]
  linarith

theorem functional_le_half_support_integral [Nonempty V] (y : V → double_block_equiv) : F.g y ≤ half_support_integral y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, h1, h2⟩ := exists_short_closed_polygon y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, Nat.le_of_lt_succ i.2, h⟩⟩
  linarith [F.g_le_of_range_subset_convex_hull (e ▸ h1), F.le_cyclic_dist_sum n v]

theorem eval_eq_half_support_integral [Nonempty V] (y : V → double_block_equiv) : F.g y = half_support_integral y := by
  refine le_antisymm (F.functional_le_half_support_integral y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, h1, h2⟩ := exists_symmetric_hull_approximation y (half_pos hε)
  have h3 := F.g_le_of_range_subset_convex_hull (y := fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0))
    (Set.range_subset_iff.2 h1)
  linarith [F.boolean_cube_bound c s, F.midpoint_functional_le y fun v => -y v, F.functional_le_half_support_integral fun v => -y v, half_support_integral_neg y]

end Flat

end Ari_102
