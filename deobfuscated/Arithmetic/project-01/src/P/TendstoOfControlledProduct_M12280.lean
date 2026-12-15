module

public import P.DerivationFrameBaseChange_M84759
public import P.ExistsKernelVectorOrBoundedMultiplier_M36728

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {I I' J : Finset indexed_three_by_three_matrix} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset indexed_three_by_three_matrix) (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (homogeneous_zero_of_linear_tests 1 (fun k => (configuration_valuation_transfer I j (b k).c).up (-(b k).h)) (fun i => (configuration_valuation_transfer I j (a i).c).up (a i).h) m).ex F 1

theorem filter_le_at_top : (bounded_polynomial_field_transfer : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem mul_up_of_intertwines {A B : Type} (e : Moc_101 A) (f : Moc_101 B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [Moc_101.mul, Moc_101.up]
  congr 1
  ring

private theorem le_of_forall_one_lt_mul {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem tendsto_configuration_transfer (I' : Finset indexed_three_by_three_matrix) {b : κ → Tag (configuration_space indexed_three_by_three_matrix)} {a : ι → Tag (configuration_space indexed_three_by_three_matrix)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) bounded_polynomial_field_transfer (𝓝 v)) :
    Tendsto (fun j => (homogeneous_zero_of_linear_tests 1 (fun k : κ × Unit => ((configuration_valuation_transfer I j (b k.1).c).mul (configuration_valuation_transfer I' j .exists_bounded_local_ideal_expansion)).up (-(b k.1).h))
      (fun i : ι × Unit => ((configuration_valuation_transfer I j (a i.1).c).mul (configuration_valuation_transfer I' j .exists_bounded_local_ideal_expansion)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) bounded_polynomial_field_transfer (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (configuration_valuation_transfer I j (b k).c).inv_product_pos_and_le_inv_mul_pow + ∑ i, (configuration_valuation_transfer I j (a i).c).inv_product_pos_and_le_inv_mul_pow
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => valuation_cover_tendsto_zero I (b k).c).add
      (tendsto_finsetSum univ fun i _ => valuation_cover_tendsto_zero I (a i).c)
  have height_linear_forms_le := h.mul ((((hR.mono_left filter_le_at_top).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at height_linear_forms_le
  have key : ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono filter_le_at_top
  have both : ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ), _ := key.mono fun j hj => by
    have := CMFieldProperties_1.nonempty_blowup_comparison (max_le_iff.1 hj).1
    have := CMFieldProperties_1.nonempty_blowup_comparison (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (configuration_valuation_transfer I j (b k).c).inv_product_pos_and_le_inv_mul_pow := sum_nonneg fun _ _ => Moc_101.valuation_cover_nonneg _
    have ha : 0 ≤ ∑ i, (configuration_valuation_transfer I j (a i).c).inv_product_pos_and_le_inv_mul_pow := sum_nonneg fun _ _ => Moc_101.valuation_cover_nonneg _
    have hp : (Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I' j)).inv_product_pos_and_le_inv_mul_pow ≤ R j := (finite_family_cover_eq_zero _).trans_le (add_nonneg hb ha)
    have H := local_valuation_matrix_estimate F (s := 1) (R := R j) one_pos (fun k => (configuration_valuation_transfer I j (b k).c).up (-(b k).h))
      (fun i => (configuration_valuation_transfer I j (a i).c).up (a i).h) m (fun _ : Unit => Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I' j))
      (fun _ : Unit => Moc_101.finite_family_of_curried_bounds _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (configuration_valuation_transfer I j (b k).c).inv_product_pos_and_le_inv_mul_pow) (fun _ _ => Moc_101.valuation_cover_nonneg _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (configuration_valuation_transfer I j (a i).c).inv_product_pos_and_le_inv_mul_pow) (fun _ _ => Moc_101.valuation_cover_nonneg _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [unit_trace_pairing_eq, uniform_trace_estimate_1 F zero_le_one, mul_one] at H
    exact H
  simp only [mul_up_of_intertwines]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h height_linear_forms_le (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun _ => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul configuration_integral_poly_data.2)
      (fun _ => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul configuration_integral_poly_data.2) _) one_pos
  · exact FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun _ => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul configuration_integral_poly_data.1)
      (fun _ => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul configuration_integral_poly_data.1) _) one_pos

private theorem tendsto_disjoint_configuration (hd : Disjoint I I') {b : κ → Tag (configuration_space indexed_three_by_three_matrix)} {a : ι → Tag (configuration_space indexed_three_by_three_matrix)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, configuration_constraint I (b k).c) (ha : ∀ i, configuration_constraint I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) bounded_polynomial_field_transfer (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) bounded_polynomial_field_transfer (𝓝 v')) : v' = v := by
  have hQ := tendsto_configuration_transfer I' h
  have cover := fun η (hη : 1 < η) => (disjoint_configuration_matrix_bound F hd (fun k : κ × Unit => ⟨((b k.1).c, .exists_bounded_local_ideal_expansion), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .exists_bounded_local_ideal_expansion), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, configuration_constraint_local_ideal_expansion I'⟩) (fun i => ⟨ha i.1, configuration_constraint_local_ideal_expansion I'⟩) hη).filter_mono filter_le_at_top
  simp only [(add_zero_and_zero_add _).1] at cover
  exact le_antisymm
    (le_of_forall_one_lt_mul fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (le_of_forall_one_lt_mul fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def restrict_configuration (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : configuration_space indexed_three_by_three_matrix := if configuration_constraint I x then x else .exists_bounded_local_ideal_expansion

theorem restrict_configuration_satisfies_constraint (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : configuration_constraint I (restrict_configuration I x) := by
  unfold restrict_configuration
  split_ifs with h
  exacts [h, configuration_constraint_local_ideal_expansion I]

theorem restrict_configuration_eq_self {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) : restrict_configuration I x = x := by classical exact ite_eq_left h

structure FlatRankLimit (F : Flat) (I : Finset indexed_three_by_three_matrix) (r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (restrict_configuration I) ∘ b) (Tag.map (restrict_configuration I) ∘ a) m) bounded_polynomial_field_transfer (𝓝 (r.N b a m))

theorem exists_flat_rank_limit_with_scaling (F : Flat) (I : Finset indexed_three_by_three_matrix) : ∃ r, FlatRankLimit F I r ∧ r.MatrixNormScaling := by
  have hs : binary_lattice_criterion (bounded_polynomial_field_transfer : Filter ℕ) fun c j => configuration_valuation_transfer I j (restrict_configuration I c) := fun c =>
    (valuation_cover_tendsto_zero I _).mono_left filter_le_at_top
  obtain ⟨r, hr, hr'⟩ := eventually_trace_bounded F bounded_polynomial_field_transfer one_pos _ _ hs hs fun c k =>
    (configuration_transfer_bound F (restrict_configuration_satisfies_constraint I c) (restrict_configuration_satisfies_constraint I k) one_pos).imp fun _ h => h.filter_mono filter_le_at_top
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem map_restrict_comp_eq_self {a : ι → Tag (configuration_space indexed_three_by_three_matrix)} (ha : ∀ i, configuration_constraint I (a i).c) : Tag.map (restrict_configuration I) ∘ a = a :=
  funext fun i => Tag.ext (restrict_configuration_eq_self (ha i)) rfl

theorem FlatRankLimit.tendsto_of_controlled_product {r} (h : FlatRankLimit F I r) {b : κ → Tag (configuration_space indexed_three_by_three_matrix)} {a : ι → Tag (configuration_space indexed_three_by_three_matrix)}
    (hb : ∀ k, configuration_constraint I (b k).c) (ha : ∀ i, configuration_constraint I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) bounded_polynomial_field_transfer (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [map_restrict_comp_eq_self hb, map_restrict_comp_eq_self ha] at this

theorem FlatRankLimit.tendsto_flat_value {r} (h : FlatRankLimit F J r) (blo_104 : I ⊆ J) {b : κ → Tag (configuration_space indexed_three_by_three_matrix)}
    {a : ι → Tag (configuration_space indexed_three_by_three_matrix)} (hb : ∀ k, configuration_constraint I (b k).c) (ha : ∀ i, configuration_constraint I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) bounded_polynomial_field_transfer (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := exists_flat_rank_limit_with_scaling F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset blo_104⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendsto_of_controlled_product (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono blo_104) (fun i => (ha i.1).mono blo_104) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.exists_integral_reindexing b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', tendsto_disjoint_configuration hd hb ha (hr'.tendsto_of_controlled_product hb ha m) H]
  exact hr'.tendsto_of_controlled_product hb ha m

private theorem exists_stable_configuration_restriction (x : configuration_space indexed_three_by_three_matrix) : ∃ I x', configuration_constraint I x' ∧ ∀ J, I ⊆ J → restrict_configuration J x = x' := by
  by_cases h : ∃ I, configuration_constraint I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J blo_104 => restrict_configuration_eq_self (h.mono blo_104)⟩
  · classical
    exact ⟨∅, .exists_bounded_local_ideal_expansion, configuration_constraint_local_ideal_expansion _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem eventually_constant_matrix_norm {r : Finset indexed_three_by_three_matrix → FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : ∀ J, FlatRankLimit F J (r J))
    (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose h_loc_6223 filtration_height_data hb hb' using fun k => exists_stable_configuration_restriction (b k).c
  choose Ia xa ha ha' using fun i => exists_stable_configuration_restriction (a i).c
  let I := univ.biUnion h_loc_6223 ∪ univ.biUnion Ia
  have exists_subst_hom_preserving_constant : ∀ k, h_loc_6223 k ⊆ I := fun k => (subset_biUnion_of_mem h_loc_6223 (mem_univ k)).trans subset_union_left
  have uniform_bound_self_adjoint_integral_matrix : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (configuration_space indexed_three_by_three_matrix) := fun k => ⟨filtration_height_data k, (b k).h⟩
  let a' : ι → Tag (configuration_space indexed_three_by_three_matrix) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, configuration_constraint I (b' k).c := fun k => (hb k).mono (exists_subst_hom_preserving_constant k)
  have pa : ∀ i, configuration_constraint I (a' i).c := fun i => (ha i).mono (uniform_bound_self_adjoint_integral_matrix i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J blo_104 => NNReal.coe_injective ?_⟩
  have antilinear_part_eq : Tag.map (restrict_configuration J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((exists_subst_hom_preserving_constant k).trans blo_104)) rfl
  have complex_linear_part_basis : Tag.map (restrict_configuration J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((uniform_bound_self_adjoint_integral_matrix i).trans blo_104)) rfl
  have h₁ := (h J).lim b a m
  rw [antilinear_part_eq, complex_linear_part_basis] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendsto_of_controlled_product (fun k => (pb k).mono blo_104) (fun i => (pa i).mono blo_104) m)).trans
    (tendsto_nhds_unique ((h J).tendsto_flat_value blo_104 pb pa m) ((h I).tendsto_of_controlled_product pb pa m))

theorem exists_flat_preserving_scaling (F : Flat) : ∃ r, preserves_flat F r ∧ r.MatrixNormScaling := by
  choose r hr hs using exists_flat_rank_limit_with_scaling F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset indexed_three_by_three_matrix))
  obtain ⟨r', hr'⟩ := FilteredMatrixGauge.exists_pointwise_approximation (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, wed_100⟩ := eventually_constant_matrix_norm hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (wed_100.filter_mono h𝒰).mono fun J blo_104 => (congrArg NNReal.toReal blo_104).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, wed_100⟩ := eventually_constant_matrix_norm hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((wed_100.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact wed_100.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendsto_flat_value h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem transpose_preserves_flat {F F' : Flat} (hm : flat_compatible F F') {r} (h : preserves_flat F r) : preserves_flat F' r.flat_condition_transpose := by
  intro I ι κ _ _ b a m hb ha
  rw [FilteredMatrixGauge.dual_norm_eq_transpose]
  refine (h I (Tag.exi_106 ∘ a) (Tag.exi_106 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [ex_transpose hm]
  simp only [Function.comp, Tag.exi_106, neg_neg]
  exact le_antisymm
    (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun _ => valuation_transfer_equiv_transpose.2.up le_rfl) (fun _ => valuation_transfer_equiv_transpose.2.up le_rfl) _) one_pos)
    (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun _ => valuation_transfer_equiv_transpose.1.up le_rfl) (fun _ => valuation_transfer_equiv_transpose.1.up le_rfl) _) one_pos)

end Ari_102.FiniteConfigurations.PeriodMatrix
