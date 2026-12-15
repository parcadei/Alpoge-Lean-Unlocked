module

public import P.Bounded_M58991
public import P.CompactChartDensityGluing_M21712

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

theorem Con_101.exists_val_approx_of_is_lub {L : Type*} [Lattice L] [Con_101 L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, wed_100⟩ := Con_101.exists_lub_mem_of_bounded dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => Con_101.val_mono (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := wed_100.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace Closed_1
variable {T : Closed_1}

structure UniformTestBounds (T : Closed_1) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.Bounded_1 n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  exists_uniform_valuation_bound_of_is_algebraic : ∀ n ∈ P, ∀ ϑ, T.exists_uniform_valuation_bound_of_is_algebraic ϑ n ∈ P
  ne : P.Nonempty

theorem origin_mem_unit_family : T.o ∈ T.L Unit := pow_unit_1 T.o ▸ T.mem_valuation_subring_of_is_integral_2 Unit
theorem base_mem_unit : T.o ∈ T.C Unit := T.matrix_card_le Unit origin_mem_unit_family

theorem Bounded_1.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.Bounded_1 n φ) (le : φ ≤ φ') : T.Bounded_1 n φ' :=
  ⟨(span_power_bound_antitone_1 le base_mem_unit).trans h.1, h.2.trans (span_power_bound_antitone_1 (neg_le_neg le) base_mem_unit)⟩

theorem chart_density_sub_bound {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S - T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' := by
  rw [← chart_density_sub hS hS', exists_common_coordinate_indexing, T.ree_100 h, ENNReal.toReal_zero, sub_zero]

theorem residue_weight_pair_of_open_set (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.exists_uniform_valuation_bound_of_is_algebraic (-s) x.pt.1 := by
  rw [T.matrix_family_identity, neg_neg]
  rfl

theorem AdmissibleSubobjectAction.compare_lubs_of_sequences {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.valuation_le_iff_inv_mul_mem_comap g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.valuation_le_iff_inv_mul_mem_comap g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.valuation_le_iff_inv_mul_mem_comap g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace UniformTestBounds
variable {P : Set (T.Sub Unit)} (h : T.UniformTestBounds P)
include h

theorem algebraic_over_adjoin {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, h_le_7118⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, h_arg_5014, hψ, h_loc_20390⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.Bounded_1 n ψ := fun n h₁ h₂ =>
    ⟨(span_power_bound_antitone_1 h_loc_20390 base_mem_unit).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (span_power_bound_antitone_1 (neg_le_neg hψ) base_mem_unit)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le h_le_7118⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have denominator_ne_zero_2 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, h_le_7118⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    Con_101.exists_val_approx_of_is_lub dir denominator_ne_zero_2 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := cone_condition_of_prime_windows n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (dist_sq_le_rel_sum x x' (bdd _ h_le_7118 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.ree_100 up, chart_density_sub_bound x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem segment_mem_closure {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    exists_iterate_stable_prime_subset x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := ProjectiveKobayashiChain.shifted_lattice_interpolation x x' hτ
  have mem : ∀ s : ℝ, (ShiftedValuedLattice.shift (τ * s) x.pt ⊓ ShiftedValuedLattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (residue_weight_pair_of_open_set (τ * s) x ▸ h.exists_uniform_valuation_bound_of_is_algebraic _ hx _) _ (residue_weight_pair_of_open_set (-(1 - τ) * s) x' ▸ h.exists_uniform_valuation_bound_of_is_algebraic _ hx' _)
  refine h.algebraic_over_adjoin (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, transform_mem_of_mem _ origin_mem_unit_family⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.monotone_shift_1 (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftedValuedLattice.shift_zero_eq_value] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.monotone_shift_1 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftedValuedLattice.shift_zero_eq_value] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem closure_nonempty_closed_convex : NonemptyClosedConvexSet (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, h_arg_13979⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', h_arg_3730⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendsto_interval_family h_arg_13979 h_arg_3730 tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.segment_mem_closure (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := cone_condition_of_prime_windows (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem mem_closure_chart_zero_locus {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toCommensurableSublatticeFamily.compact_chart_density_gluing x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toCommensurableSublatticeFamily.compact_chart_density_gluing x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftedValuedLattice.rank (T.L Unit) = 1 := Nat.cast_one
  have compact_chart_density_gluing : Tendsto (fun i => (a i).compact_chart_density_gluing) atTop (𝓝 0) := h0 ▸ (ProjectiveKobayashiChain.continuous_chart_density.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).compact_chart_density_gluing)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using compact_chart_density_gluing.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, ProjectiveKobayashiChain.dist_shift_sq, rank]
    simp
  · exact (residue_weight_pair_of_open_set _ _ ▸ h.exists_uniform_valuation_bound_of_is_algebraic _ (ha i) _ :)
  · change ((a i).shift (-(a i).compact_chart_density_gluing)).compact_chart_density_gluing = 0
    rw [ProjectiveKobayashiChain.density_shift, rank, mul_one, add_neg_cancel]
end UniformTestBounds

end Closed_1
end Ari_102
