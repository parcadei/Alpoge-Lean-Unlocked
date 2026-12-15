module

public import P.DerivationFrameBaseChange_M84759
public import P.ExistsKernelVectorOrBoundedMultiplier_M36728

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {I I' J : Finset indexed_three_by_three_matrix} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset indexed_three_by_three_matrix) (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (homogeneous_zero_of_linear_tests 1 (fun k => (configuration_valuation_transfer I j (b k).c).up (-(b k).h)) (fun i => (configuration_valuation_transfer I j (a i).c).up (a i).h)
    m).ex F 1

theorem filter_le_at_top : (bounded_polynomial_field_transfer : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem mul_up_of_intertwines {A B : Type} (e : Moc_101 A) (f : Moc_101 B) (c : ℝ) :
    (e.mul f).up c = (e.up c).mul f := by
  simp only [Moc_101.mul, Moc_101.up]; congr 1; ring

private theorem le_of_forall_one_lt_mul {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have ht : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 v) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

private theorem tendsto_configuration_transfer (I' : Finset indexed_three_by_three_matrix) {b : κ → Tag (configuration_space indexed_three_by_three_matrix)}
    {a : ι → Tag (configuration_space indexed_three_by_three_matrix)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) bounded_polynomial_field_transfer (𝓝 v)) :
    Tendsto (fun j => (homogeneous_zero_of_linear_tests 1
      (fun k : κ × Unit => ((configuration_valuation_transfer I j (b k.1).c).mul (configuration_valuation_transfer I' j .exists_bounded_local_ideal_expansion)).up (-(b k.1).h))
      (fun i : ι × Unit => ((configuration_valuation_transfer I j (a i.1).c).mul (configuration_valuation_transfer I' j .exists_bounded_local_ideal_expansion)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) bounded_polynomial_field_transfer (𝓝 v) := by
  have weighted_product_pos_and_bound : ∀ {A : Type} (e : Moc_101 A), 0 ≤ e.inv_product_pos_and_le_inv_mul_pow := fun e => Real.iSup_nonneg fun _ => norm_nonneg _
  have s0 : ∀ j, 0 ≤ ∑ k, (configuration_valuation_transfer I j (b k).c).inv_product_pos_and_le_inv_mul_pow := fun j => sum_nonneg fun _ _ => weighted_product_pos_and_bound _
  have s1 : ∀ j, 0 ≤ ∑ i, (configuration_valuation_transfer I j (a i).c).inv_product_pos_and_le_inv_mul_pow := fun j => sum_nonneg fun _ _ => weighted_product_pos_and_bound _
  have hR := ((tendsto_finsetSum univ fun k _ => valuation_cover_tendsto_zero I (b k).c).add
    (tendsto_finsetSum univ fun i _ => valuation_cover_tendsto_zero I (a i).c)).mono_left filter_le_at_top
  have height_linear_forms_le : Tendsto (fun j => val F I b a m j * Real.exp (7 * (∑ k, (configuration_valuation_transfer I j (b k).c).inv_product_pos_and_le_inv_mul_pow +
      ∑ i, (configuration_valuation_transfer I j (a i).c).inv_product_pos_and_le_inv_mul_pow) * (Real.log (Fintype.card (ι × Unit)) +
      Real.log (Fintype.card (κ × Unit))) / 1)) bounded_polynomial_field_transfer (𝓝 v) := by
    simpa using h.mul ((Real.continuous_exp.tendsto _).comp (((hR.const_mul 7).mul_const
      (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1))
  simp only [mul_up_of_intertwines]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h height_linear_forms_le ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono filter_le_at_top] with j hj
    have := CMFieldProperties_1.nonempty_blowup_comparison (le_of_max_le_left hj)
    have := CMFieldProperties_1.nonempty_blowup_comparison (le_of_max_le_right hj)
    obtain ⟨h1, h2⟩ := local_valuation_matrix_estimate F one_pos (fun k => (configuration_valuation_transfer I j (b k).c).up (-(b k).h))
      (fun i => (configuration_valuation_transfer I j (a i).c).up (a i).h) m (fun _ : Unit => Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I' j))
      (fun _ => Moc_101.finite_family_of_curried_bounds _) (1 : Matrix Unit Unit ℚ) (add_nonneg (s0 j) (s1 j))
      (fun k => (single_le_sum (f := fun k => (configuration_valuation_transfer I j (b k).c).inv_product_pos_and_le_inv_mul_pow) (fun k _ => weighted_product_pos_and_bound _)
        (mem_univ k)).trans (le_add_of_nonneg_right (s1 j)))
      (fun i => (single_le_sum (f := fun i => (configuration_valuation_transfer I j (a i).c).inv_product_pos_and_le_inv_mul_pow) (fun i _ => weighted_product_pos_and_bound _)
        (mem_univ i)).trans (le_add_of_nonneg_left (s0 j)))
      (fun _ => (finite_family_cover_eq_zero _).trans_le (add_nonneg (s0 j) (s1 j)))
      (fun _ => (finite_family_cover_eq_zero _).trans_le (add_nonneg (s0 j) (s1 j)))
    rw [unit_trace_pairing_eq, uniform_trace_estimate_1 F zero_le_one, mul_one] at h1 h2
    first
    | exact h1.trans (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun k => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul configuration_integral_poly_data.2)
        (fun i => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul configuration_integral_poly_data.2) _) one_pos)
    | exact (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun k => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul configuration_integral_poly_data.1)
        (fun i => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul configuration_integral_poly_data.1) _) one_pos).trans h2

private theorem tendsto_disjoint_configuration (hd : Disjoint I I') {b : κ → Tag (configuration_space indexed_three_by_three_matrix)} {a : ι → Tag (configuration_space indexed_three_by_three_matrix)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, configuration_constraint I (b k).c) (ha : ∀ i, configuration_constraint I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) bounded_polynomial_field_transfer (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) bounded_polynomial_field_transfer (𝓝 v')) : v' = v := by
  have hc := fun {η : ℝ} (hη : 1 < η) => disjoint_configuration_matrix_bound F hd
    (fun k : κ × Unit => ⟨((b k.1).c, .exists_bounded_local_ideal_expansion), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .exists_bounded_local_ideal_expansion), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m 1)
    (fun k => ⟨hb k.1, configuration_constraint_local_ideal_expansion I'⟩) (fun i => ⟨ha i.1, configuration_constraint_local_ideal_expansion I'⟩) hη
  simp only [(add_zero_and_zero_add _).1] at hc
  have hq := tendsto_configuration_transfer I' h
  refine le_antisymm (le_of_forall_one_lt_mul fun η hη => ?_) (le_of_forall_one_lt_mul fun η hη => ?_)
  · exact le_of_tendsto_of_tendsto h' (hq.const_mul η)
      (((hc hη).filter_mono filter_le_at_top).mono fun j hj => hj.1)
  · exact le_of_tendsto_of_tendsto hq (h'.const_mul η)
      (((hc hη).filter_mono filter_le_at_top).mono fun j hj => hj.2)

set_option warn.classDefReducibility false in
open Classical in
def restrict_configuration (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : configuration_space indexed_three_by_three_matrix := if configuration_constraint I x then x else .exists_bounded_local_ideal_expansion

theorem restrict_configuration_satisfies_constraint (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : configuration_constraint I (restrict_configuration I x) := by
  unfold restrict_configuration; split_ifs with h
  exacts [h, configuration_constraint_local_ideal_expansion I]

theorem restrict_configuration_eq_self {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) : restrict_configuration I x = x := by
  simp [restrict_configuration, h]

structure FlatRankLimit (F : Flat) (I : Finset indexed_three_by_three_matrix) (r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (restrict_configuration I) ∘ b) (Tag.map (restrict_configuration I) ∘ a) m) bounded_polynomial_field_transfer (𝓝 (r.N b a m))

theorem exists_flat_rank_limit_with_scaling (F : Flat) (I : Finset indexed_three_by_three_matrix) : ∃ r, FlatRankLimit F I r ∧ r.MatrixNormScaling := by
  obtain ⟨r, hr, hs⟩ := eventually_trace_bounded F (bounded_polynomial_field_transfer : Ultrafilter ℕ) one_pos (fun c j => configuration_valuation_transfer I j (restrict_configuration I c))
    (fun c j => configuration_valuation_transfer I j (restrict_configuration I c)) (fun c => (valuation_cover_tendsto_zero I _).mono_left filter_le_at_top)
    (fun c => (valuation_cover_tendsto_zero I _).mono_left filter_le_at_top)
    fun c r => (configuration_transfer_bound F (restrict_configuration_satisfies_constraint I c) (restrict_configuration_satisfies_constraint I r) one_pos).imp fun B hB => filter_le_at_top hB
  exact ⟨r, ⟨fun b a m => (hr b a m).congr fun j => by simp [val, Tag.map]⟩, hs⟩

omit [Fintype ι] in
private theorem map_restrict_comp_eq_self {a : ι → Tag (configuration_space indexed_three_by_three_matrix)} (ha : ∀ i, configuration_constraint I (a i).c) :
    Tag.map (restrict_configuration I) ∘ a = a :=
  funext fun i => Tag.ext (restrict_configuration_eq_self (ha i)) rfl

theorem FlatRankLimit.tendsto_of_controlled_product {r} (h : FlatRankLimit F I r) {b : κ → Tag (configuration_space indexed_three_by_three_matrix)} {a : ι → Tag (configuration_space indexed_three_by_three_matrix)}
    (hb : ∀ k, configuration_constraint I (b k).c) (ha : ∀ i, configuration_constraint I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) bounded_polynomial_field_transfer (𝓝 (r.N b a m)) := by
  simpa only [map_restrict_comp_eq_self hb, map_restrict_comp_eq_self ha] using h.lim b a m

theorem FlatRankLimit.tendsto_flat_value {r} (h : FlatRankLimit F J r) (blo_104 : I ⊆ J) {b : κ → Tag (configuration_space indexed_three_by_three_matrix)}
    {a : ι → Tag (configuration_space indexed_three_by_three_matrix)} (hb : ∀ k, configuration_constraint I (b k).c) (ha : ∀ i, configuration_constraint I (a i).c)
    (m : Matrix κ ι ℚ) : Tendsto (val F I b a m) bounded_polynomial_field_transfer (𝓝 (r.N b a m)) := by
  obtain ⟨r', h', -⟩ := exists_flat_rank_limit_with_scaling F I
  have hu := h.tendsto_of_controlled_product (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => configuration_constraint.mono (hb k.1) blo_104) (fun i => configuration_constraint.mono (ha i.1) blo_104)
    (Matrix.kroneckerMap (· * ·) m 1)
  rw [← union_sdiff_of_subset blo_104] at hu
  have hk : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp
  have e : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m 1) = r.N b a m := by
    rw [hk]; exact FilteredMatrixGauge.exists_integral_reindexing r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← e, tendsto_disjoint_configuration disjoint_sdiff hb ha (h'.tendsto_of_controlled_product hb ha m) hu]
  exact h'.tendsto_of_controlled_product hb ha m

private theorem exists_stable_configuration_restriction (x : configuration_space indexed_three_by_three_matrix) :
    ∃ I x', configuration_constraint I x' ∧ ∀ J, I ⊆ J → restrict_configuration J x = x' := by
  by_cases h : ∃ I, configuration_constraint I x
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, x, hI, fun J blo_104 => restrict_configuration_eq_self (configuration_constraint.mono hI blo_104)⟩
  · exact ⟨∅, .exists_bounded_local_ideal_expansion, configuration_constraint_local_ideal_expansion ∅, fun J _ => by simp [restrict_configuration, show ¬configuration_constraint J x from fun blo_104 => h ⟨J, blo_104⟩]⟩

private theorem eventually_constant_matrix_norm {r : Finset indexed_three_by_three_matrix → FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)}
    (h : ∀ J, FlatRankLimit F J (r J)) (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose h_loc_6223 filtration_height_data hb antilinear_part_eq using fun k => exists_stable_configuration_restriction (b k).c
  choose Ia xa ha complex_linear_part_basis using fun i => exists_stable_configuration_restriction (a i).c
  let I₀ := univ.biUnion h_loc_6223 ∪ univ.biUnion Ia
  have exists_subst_hom_preserving_constant : ∀ k, h_loc_6223 k ⊆ I₀ := fun k =>
    (subset_biUnion_of_mem h_loc_6223 (mem_univ k)).trans subset_union_left
  have uniform_bound_self_adjoint_integral_matrix : ∀ i, Ia i ⊆ I₀ := fun i =>
    (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (configuration_space indexed_three_by_three_matrix) := fun k => ⟨filtration_height_data k, (b k).h⟩
  let a' : ι → Tag (configuration_space indexed_three_by_three_matrix) := fun i => ⟨xa i, (a i).h⟩
  have hb' : ∀ k, configuration_constraint I₀ (b' k).c := fun k => configuration_constraint.mono (hb k) (exists_subst_hom_preserving_constant k)
  have ha' : ∀ i, configuration_constraint I₀ (a' i).c := fun i => configuration_constraint.mono (ha i) (uniform_bound_self_adjoint_integral_matrix i)
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J blo_104 => ?_⟩⟩
  have l1 := (h J).lim b a m
  rw [show Tag.map (restrict_configuration J) ∘ b = b' from funext fun k => Tag.ext (antilinear_part_eq k J ((exists_subst_hom_preserving_constant k).trans blo_104)) rfl,
    show Tag.map (restrict_configuration J) ∘ a = a' from
      funext fun i => Tag.ext (complex_linear_part_basis i J ((uniform_bound_self_adjoint_integral_matrix i).trans blo_104)) rfl] at l1
  have exists_square_decomposition_of_quartic := (h J).tendsto_of_controlled_product (fun k => configuration_constraint.mono (hb' k) blo_104)
    (fun i => configuration_constraint.mono (ha' i) blo_104) m
  exact NNReal.coe_injective ((tendsto_nhds_unique l1 exists_square_decomposition_of_quartic).trans
    (tendsto_nhds_unique ((h J).tendsto_flat_value blo_104 hb' ha' m) ((h I₀).tendsto_of_controlled_product hb' ha' m)))

theorem exists_flat_preserving_scaling (F : Flat) : ∃ r, preserves_flat F r ∧ r.MatrixNormScaling := by
  choose r hr hs using exists_flat_rank_limit_with_scaling F
  let U := Ultrafilter.of (atTop : Filter (Finset indexed_three_by_three_matrix))
  have hU : (U : Filter (Finset indexed_three_by_three_matrix)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', hr'⟩ := FilteredMatrixGauge.exists_pointwise_approximation U r fun b a => by
    obtain ⟨v, wed_100⟩ := eventually_constant_matrix_norm hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (wed_100.filter_mono hU).mono fun J blo_104 => by simp [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, blo_104]⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix))
      (a : ι → Tag (configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ),
      ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    intro ι κ _ _ b a m
    obtain ⟨v, wed_100⟩ := eventually_constant_matrix_norm hr b a m
    have e := tendsto_nhds_unique (hr' b a m)
      (tendsto_const_nhds.congr' ((wed_100.filter_mono hU).mono fun J blo_104 => blo_104.symm))
    exact (wed_100.filter_mono hU).mono fun J blo_104 => blo_104.trans e.symm
  refine ⟨r', ?_, ⟨?_, ?_⟩⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, blo_104, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    rw [← e]; exact (hr J).tendsto_flat_value blo_104 hb ha m
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c

theorem transpose_preserves_flat {F F' : Flat} (hm : flat_compatible F F') {r} (h : preserves_flat F r) :
    preserves_flat F' r.flat_condition_transpose := by
  intro I ι κ _ _ b a m hb ha
  rw [FilteredMatrixGauge.dual_norm_eq_transpose]
  refine (h I (Tag.exi_106 ∘ a) (Tag.exi_106 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [ex_transpose hm]
  have transform_polynomial_pair : ∀ (e : Moc_101 (CMFieldProperties_1 I j)) c, (e.up c).flat_condition_transpose = e.flat_condition_transpose.up c := fun _ _ => rfl
  simp only [Function.comp, Tag.exi_106, neg_neg, transform_polynomial_pair]
  exact le_antisymm
    (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun i => valuation_transfer_equiv_transpose.2.up le_rfl) (fun k => valuation_transfer_equiv_transpose.2.up le_rfl) _)
      one_pos)
    (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun i => valuation_transfer_equiv_transpose.1.up le_rfl) (fun k => valuation_transfer_equiv_transpose.1.up le_rfl) _)
      one_pos)

end Ari_102.FiniteConfigurations.PeriodMatrix
