module

public import P.Bounded_M58991
public import P.CompactChartDensityGluing_M21712

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

theorem Con_101.exists_val_approx_of_is_lub {L : Type*} [Lattice L] [Con_101 L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, wed_100⟩ :=
    exists_lub_mem_of_bounded dir ne ⟨val x, forall_mem_image.2 fun _ hn => val_mono (h.1 hn)⟩
  obtain rfl := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := wed_100.exists_between (sub_lt_self (val b) hε)
  exact ⟨n, hn, by linarith⟩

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

theorem Bounded_1.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.Bounded_1 n φ) (le : φ ≤ φ') :
    T.Bounded_1 n φ' :=
  ⟨(span_power_bound_antitone_1 le base_mem_unit).trans h.1, h.2.trans (span_power_bound_antitone_1 (neg_le_neg le) base_mem_unit)⟩

theorem chart_density_sub_bound {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι)
    (hS' : S' ∈ T.L ι) (h : S' ≤ S) :
    (T.rel S S').toReal = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S - T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' := by
  rw [CommensurableSublatticeFamily.density_sub_eq_relative_difference (N := T.toCommensurableSublatticeFamily) (⟨S, hS⟩ : T.L ι) ⟨S', hS'⟩, T.ree_100 h,
    ENNReal.toReal_zero, sub_zero]

theorem residue_weight_pair_of_open_set (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.exists_uniform_valuation_bound_of_is_algebraic (-s) x.pt.1 := by
  rw [T.matrix_family_identity, neg_neg]; rfl

theorem AdmissibleSubobjectAction.compare_lubs_of_sequences {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) (g : Γ) {I ι : Type} [Fintype ι]
    {f : I → T.Sub ι} {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι)
    (h : IsLUB (Set.range f) n) (h' : IsLUB (Set.range fun i => a.app g (f i)) n') :
    n' = a.app g n := by
  have hm := a.mem g⁻¹ n' hn'
  refine le_antisymm (h'.2 (forall_mem_range.2 fun i => (a.valuation_le_iff_inv_mul_mem_comap g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  have up : n ≤ a.app g⁻¹ n' := h.2 <| forall_mem_range.2 fun i => by
    rw [← a.valuation_le_iff_inv_mul_mem_comap g (hf i) hm, a.action_inv_cancel g hn']; exact h'.1 ⟨i, rfl⟩
  exact ((a.valuation_le_iff_inv_mul_mem_comap g hn hm).2 up).trans_eq (a.action_inv_cancel g hn')

namespace UniformTestBounds
variable {P : Set (T.Sub Unit)} (h : T.UniformTestBounds P)
include h

private theorem projective_sequence_ultrafilter_bound {n : T.Sub Unit} (hn : n ∈ P) : ∃ x : T.X, x.pt.1 = n :=
  let ⟨_, hb⟩ := h.bdd n hn
  cone_condition_of_prime_windows (h.mem n hn) hb

theorem algebraic_over_adjoin {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, hn₀, h_le_7118⟩ := ne
  obtain ⟨ψ, hψ⟩ := h.bdd n₀ hn₀
  set D : Set (T.L Unit) := {m | m.1 ∈ P ∧ m ≤ x.pt}
  have dir : DirectedOn (· ≤ ·) D := fun m hm m' hm' =>
    ⟨m ⊔ m', ⟨h.sup _ hm.1 _ hm'.1, sup_le hm.2 hm'.2⟩, le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := ⟨fun _ hm => hm.2, fun b hb =>
    lub b fun n hn le => hb (a := ⟨n, h.mem n hn⟩) ⟨hn, le⟩⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hR : 0 < |φ| + |ψ| + 1 := by positivity
  set R := |φ| + |ψ| + 1
  have bdd : ∀ z : T.X, n₀ ≤ z.pt.1 → z.pt.1 ≤ x.pt.1 → T.Bounded_1 z.pt.1 R := fun z lo hi =>
    ⟨(hψ.mono (by linarith [le_abs_self ψ, abs_nonneg φ])).1.trans lo,
      (hi.trans hφ).trans (span_power_bound_antitone_1 (by linarith [le_abs_self φ, abs_nonneg ψ]) base_mem_unit)⟩
  obtain ⟨m, hm, lt⟩ := Con_101.exists_val_approx_of_is_lub dir ⟨⟨n₀, h.mem n₀ hn₀⟩, hn₀, h_le_7118⟩ isLUB
    (div_pos (pow_pos hε 2) (mul_pos four_pos hR))
  obtain ⟨y, hy⟩ := h.projective_sequence_ultrafilter_bound (h.sup _ hm.1 _ hn₀)
  have le : y.pt.1 ≤ x.pt.1 := hy ▸ sup_le hm.2 h_le_7118
  have sq := dist_sq_le_rel_sum x y (bdd x h_le_7118 le_rfl) (bdd y (hy ▸ le_sup_right) le)
  rw [chart_density_sub_bound x.pt.2 y.pt.2 le, T.ree_100 le, ENNReal.toReal_zero, add_zero] at sq
  have my := Con_101.val_mono (show m ≤ y.pt from show m.1 ≤ y.pt.1 from hy ▸ le_sup_left)
  change _ ≤ 4 * R * (val x.pt - val y.pt) at sq
  have e : 4 * R * (ε ^ 2 / (4 * R)) = ε ^ 2 := by field_simp
  refine ⟨y, show y.pt.1 ∈ P from hy ▸ h.sup _ hm.1 _ hn₀,
    (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  nlinarith

theorem segment_mem_closure {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : exists_iterate_stable_prime_subset x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := ProjectiveKobayashiChain.shifted_lattice_interpolation x x' hτ
  have term : ∀ s, (ShiftedValuedLattice.shift (τ * s) x.pt ⊓ ShiftedValuedLattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P :=
    fun s => h.inf _ (residue_weight_pair_of_open_set (τ * s) x ▸ h.exists_uniform_valuation_bound_of_is_algebraic _ hx _) _
      (residue_weight_pair_of_open_set (-(1 - τ) * s) x' ▸ h.exists_uniform_valuation_bound_of_is_algebraic _ hx' _)
  have down : ∀ (z : T.X) {s : ℝ}, s ≤ 0 → ShiftedValuedLattice.shift s z.pt ≤ z.pt := fun z s hs =>
    (z.monotone_shift_1 hs).trans_eq (ShiftedValuedLattice.shift_zero_eq_value _)
  have up : (exists_iterate_stable_prime_subset x x' τ).pt ≤ x.pt ⊔ x'.pt := lub.2 <| forall_mem_range.2 fun s => by
    rcases le_total 0 s with hs | hs
    · exact inf_le_right.trans ((down x' (by nlinarith [hτ.2])).trans le_sup_right)
    · exact inf_le_left.trans ((down x (by nlinarith [hτ.1])).trans le_sup_left)
  have hM : (exists_iterate_stable_prime_subset x x' τ).pt.1 ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-max φ φ') T.o :=
    (show _ ≤ x.pt.1 ⊔ x'.pt.1 from up).trans <|
      sup_le (hφ.mono (le_max_left _ _)).2 (hφ'.mono (le_max_right _ _)).2
  exact h.algebraic_over_adjoin hM ⟨_, term 0, lub.1 ⟨0, rfl⟩⟩
    fun b hb => lub.2 (forall_mem_range.2 fun s => hb _ (term s) (lub.1 ⟨s, rfl⟩))

theorem closure_nonempty_closed_convex : NonemptyClosedConvexSet (closure {x : T.X | x.pt.1 ∈ P}) where
  closed := isClosed_closure
  convex y hy y' hy' τ hτ := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨z, hz, derivation_eq_on_transcendence_basis⟩ := Metric.mem_closure_iff.1 hy (ε / 3) (by positivity)
    obtain ⟨z', hz', h_loc_12571⟩ := Metric.mem_closure_iff.1 hy' (ε / 3) (by positivity)
    obtain ⟨w, hw, iterated_directional_deriv⟩ :=
      Metric.mem_closure_iff.1 (h.segment_mem_closure hz hz' hτ) (ε / 3) (by positivity)
    refine ⟨w, hw, (dist_triangle _ (exists_iterate_stable_prime_subset z z' τ) _).trans_lt ?_⟩
    have := dist_geodesic_le y y' z z' hτ
    have a₁ := mul_le_mul_of_nonneg_left derivation_eq_on_transcendence_basis.le (sub_nonneg.2 hτ.2)
    have a₂ := mul_le_mul_of_nonneg_left h_loc_12571.le hτ.1
    linarith
  ne := let ⟨y, hy⟩ := h.projective_sequence_ultrafilter_bound h.ne.some_mem
    ⟨y, subset_closure (show y.pt.1 ∈ P from hy ▸ h.ne.some_mem)⟩

theorem mem_closure_chart_zero_locus {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P})
    (h0 : T.toCommensurableSublatticeFamily.compact_chart_density_gluing x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toCommensurableSublatticeFamily.compact_chart_density_gluing x'.pt.1 = 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.1 hx ε hε
  have rank : ShiftedValuedLattice.rank (T.L Unit) = 1 := Nat.cast_one
  have compact_chart_density_gluing := ProjectiveKobayashiChain.density_shift (-y.compact_chart_density_gluing) y
  have sq := ProjectiveKobayashiChain.dist_shift_sq (-y.compact_chart_density_gluing) y x
  rw [rank, mul_one, add_neg_cancel] at compact_chart_density_gluing
  rw [rank, show x.compact_chart_density_gluing = 0 from h0, dist_comm, dist_comm y x] at sq
  refine ⟨y.shift (-y.compact_chart_density_gluing), ⟨(residue_weight_pair_of_open_set _ y ▸ h.exists_uniform_valuation_bound_of_is_algebraic _ hy _ :), compact_chart_density_gluing⟩, ?_⟩
  nlinarith [dist_nonneg (x := x) (y := y.shift (-y.compact_chart_density_gluing)), dist_nonneg (x := x) (y := y)]

end UniformTestBounds

end Closed_1
end Ari_102
