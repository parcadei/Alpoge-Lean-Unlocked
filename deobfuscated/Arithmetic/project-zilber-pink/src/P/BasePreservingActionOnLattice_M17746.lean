module
public import P.SublatticeShiftAndTailConditions_M25422
import P.CompactChartDensityGluing_M39052
import P.ExistsUniformValuationBoundOfIsAlgebra_M73292

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

theorem CommensurableSublatticeFamily.exists_divisor_specialization (N : CommensurableSublatticeFamily.{0} ℤ) (h : N.SublatticeShiftAndTailConditions) :
    ∃ T : Closed_1, Nonempty (N.OrderedFamilyIso T.toCommensurableSublatticeFamily) := by
  obtain ⟨r⟩ := weighted_tuple_condition.differential_cover_transform (M := N.toRelativeSubmoduleMeasure) (weighted_tuple_condition.valuation_coordinates_antitone (N := N))
  exact ⟨weighted_tuple_condition.ofl_100 r h, ⟨weighted_tuple_condition.symplectic_similitude_product_transport r h⟩⟩

namespace Closed_1
variable {C : Closed_1} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem scaled_power_eq_sup (φ : ℝ) : C.exists_uniform_valuation_bound_of_is_algebraic φ (C.o.pow ι) = C.toCommensurableSublatticeFamily.sublattice_at_level φ ι := C.matrix_family_identity φ ⟨_, C.mem_valuation_subring_of_is_integral_2 ι⟩
private theorem eq_of_sup_eq_all (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.exists_group_factorization φ S = C.exists_group_factorization φ S') : S = S' :=
  le_antisymm (le_of_forall_le_sup hS hS' fun φ => h φ ▸ le_sup_left) (le_of_forall_le_sup hS' hS fun φ => h φ ▸ le_sup_left)
private theorem translate_phase_shift (t φ : ℝ) (hS : S ∈ C.C ι) : C.exists_group_factorization φ (C.exists_uniform_valuation_bound_of_is_algebraic t S) = C.exists_uniform_valuation_bound_of_is_algebraic t (C.exists_group_factorization (φ - t) S) :=
  C.shift_sup_initial t φ S hS
private theorem origin_mem_unit : C.o ∈ C.C Unit := pow_unit_1 C.o ▸ origin_mem_unit_cone_1 (T := C) (ι := Unit)
private theorem factorization_fixes_origin {φ : ℝ} (h : 0 ≤ φ) : C.exists_group_factorization φ C.o = C.o :=
  sup_eq_left.2 ((C.ackermann_iterate_bound φ h _ (origin_mem_unit_cone_1 (ι := Unit))).trans (pow_unit_1 C.o).le)
end Closed_1

private theorem sup_pow_intertwining_eq {R : Type} [CommRing R] {M : int_102.{0} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (W : M.Sub Unit) :
    (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => U i ⊔ W) ⊔ W.pow ρ = int_102.Sub.is_unit_of_specialized_block_matrix v U ⊔ W.pow ρ := by
  have : (int_102.Sub.is_unit_of_specialized_block_matrix v fun _ => W) ≤ W.pow ρ := Finset.sup_le fun i _ => weighted_tuple_condition.gradient_le_pow _ _
  rw [weighted_tuple_condition.comparison_sup_specialization, sup_assoc, sup_eq_right.2 this]

namespace OrderedShiftAction
variable {T : Type} [Preorder T] (τ : OrderedShiftAction T)

private theorem BoundedLatticeFiltration.exists_endomorphism_eventually_congruent {τ : OrderedShiftAction T} (P : τ.BoundedLatticeFiltration) {C : Closed_1} (e : P.N.OrderedFamilyIso C.toCommensurableSublatticeFamily)
    (l : T) : ∃ V ∈ C.C Unit, ∀ φ, e.SubspaceCorrespondence (P.U l ⊔ P.N.sublattice_at_level φ Unit) (C.exists_group_factorization φ V) := by
  have hc : ∀ n : ℕ, e.SubspaceCorrespondence (P.U l ⊔ P.N.sublattice_at_level n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := fun n => ⟨_, rfl⟩
  have hp : ∀ φ, e.SubspaceCorrespondence (P.N.sublattice_at_level φ Unit) (C.exists_uniform_valuation_bound_of_is_algebraic φ (C.o.pow Unit)) := fun φ => by rw [Closed_1.scaled_power_eq_sup]; exact e.subspace_correspondence_at_level φ
  obtain ⟨V, hV, h_le_3214⟩ := C.limit _ (fun n => (hc n).pow_mul_mem_of_span_mul_le) fun n => (hc n).plane_interpolation_bound (by
    have := (hc (n + 1)).ana_100 (hp n)
    rwa [sup_assoc, sup_eq_right.2 (weighted_tuple_condition.sublattice_at_level_antitone (ι := Unit) (by simp))] at this)
  refine ⟨V, hV, fun φ => ?_⟩
  have hn := Nat.le_ceil φ
  have := (hc ⌈φ⌉₊).ana_100 (hp φ)
  rwa [sup_assoc, sup_eq_right.2 (weighted_tuple_condition.sublattice_at_level_antitone hn), ← h_le_3214, sup_assoc,
    sup_eq_right.2 (Closed_1.span_power_bound_antitone_1 hn Closed_1.origin_mem_unit_cone_1)] at this

theorem BoundedLatticeFiltration.exists_uniform_witt_bound_2 {τ : OrderedShiftAction T} (P : τ.BoundedLatticeFiltration) {C : Closed_1} (e : P.N.OrderedFamilyIso C.toCommensurableSublatticeFamily) :
    Nonempty τ.Real := by
  choose V hV h_loc_5380 using P.exists_endomorphism_eventually_congruent e
  have h_mem_156 : ∀ {l : T} {S : C.Sub Unit}, S ∈ C.C Unit → (∀ n : ℕ, e.SubspaceCorrespondence (P.U l ⊔ P.N.sublattice_at_level n Unit) (C.exists_group_factorization n S)) → V l = S :=
    fun hS h => Closed_1.eq_of_sup_eq_all (hV _) hS fun n => (h_loc_5380 _ n).plane_interpolation_bound (h n)
  refine ⟨{
    C := C
    U := V
    mem := hV
    mono := fun l l' hl => Closed_1.le_of_forall_le_sup (hV l) (hV l') fun n =>
      le_sup_left.trans ((h_loc_5380 l n).mono (h_loc_5380 l' n) (sup_le_sup_right (P.mono hl) _))
    shift_origin := h_mem_156 Closed_1.origin_mem_unit fun n => ?_
    map_shift := fun ϑ l => h_mem_156 (C.iterate_mem_ratio_closure _ _ (hV l)) fun n => ?_
    gen := e.gen (fun p => h_loc_5380 p.1 p.2) P.gen
    value := fun φ ρ κ _ _ v l => ?_ }⟩
  · have ho : P.U τ.o = P.N.sublattice_at_level 0 Unit := by
      rw [← P.shift_origin 0, neg_zero]
      exact le_antisymm (P.mono (τ.le_directional_difference 0 le_rfl _)) (P.mono (τ.eq_zero_of_disjoint_supports _))
    rw [Closed_1.factorization_fixes_origin n.cast_nonneg, ho, sup_eq_left.2 (weighted_tuple_condition.sublattice_at_level_antitone n.cast_nonneg), ← Closed_1.pow_unit_1 C.o,
      ← Closed_1.zero_stage_eq_self Closed_1.origin_mem_unit_cone_1, Closed_1.scaled_power_eq_sup]
    exact e.subspace_correspondence_at_level 0
  · have h1 : (P.N.shift ϑ Unit ⟨_, (h_loc_5380 l (n + ϑ)).1⟩).1 = P.U (τ.sh ϑ l) ⊔ P.N.sublattice_at_level (n + ϑ - ϑ) Unit :=
      P.shift ϑ (n + ϑ) l
    have h2 := C.matrix_family_identity (-ϑ) ⟨_, (h_loc_5380 l (n + ϑ)).pow_mul_mem_of_span_mul_le⟩
    rw [neg_neg] at h2
    have := (h_loc_5380 l (n + ϑ)).shift ϑ
    rwa [h1, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← Closed_1.translate_phase_shift _ _ (hV l)] at this
  · rw [← P.value φ v l]
    have key := CommensurableSublatticeFamily.OrderedFamilyIso.SubspaceCorrespondence.comparison_sup_specialization v (fun i => h_loc_5380 (l i) φ) (e.subspace_correspondence_at_level (ι := ρ) φ)
    simp only [Closed_1.exists_group_factorization] at key
    rw [← weighted_tuple_condition.sublattice_at_level_pow (N := P.N) (ι := ρ) φ, sup_pow_intertwining_eq, ← weighted_tuple_condition.sublattice_at_level_pow (N := C.toCommensurableSublatticeFamily) (ι := ρ) φ,
      ← Closed_1.scaled_power_eq_sup (ι := Unit), Closed_1.pow_unit_1 C.o, sup_pow_intertwining_eq] at key
    rw [Closed_1.exists_group_factorization, Closed_1.transform_pow φ Closed_1.origin_mem_unit, ← weighted_tuple_condition.sublattice_at_level_pow (N := P.N) (ι := ρ) φ]
    exact key.compact_chart_density_gluing

namespace Real
variable {τ} (R : τ.Real)

private theorem subspace_eq_of_antisymm {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem specialized_block_matrix_unit {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.exists_uniform_valuation_bound_of_is_algebraic (φ i) R.C.o) :
    (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.C.exists_group_factorization (φ i) (R.U (l i))) = int_102.Sub.is_unit_of_specialized_block_matrix (Matrix.fromCols v v) fun i => R.U (l' i) := by
  rw [weighted_tuple_condition.block_specialization_sup]
  simp only [Closed_1.exists_group_factorization, Closed_1.pow_unit_1, h₁, h₂]
  exact weighted_tuple_condition.comparison_sup_specialization v _ _

private theorem matrix_relation_of_equal_tests {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.U (l i)) = R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (Closed_1.tendsto_chart_density hl)
    ((Closed_1.tendsto_chart_density hl').congr fun φ => by rw [R.value, R.value, h])

end Real

theorem Real.base_preserving_action_on_lattice {τ : OrderedShiftAction T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.AdmissibleSubobjectAction Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hlo_148 : ∀ φ, R.U (τ.sh (-φ) τ.o) = R.C.exists_uniform_valuation_bound_of_is_algebraic φ R.C.o := fun φ => by rw [R.map_shift, R.shift_origin, neg_neg]
  have h_loc_101 : ∀ g φ, R.U (ψ g (τ.sh (-φ) τ.o)) = R.C.exists_uniform_valuation_bound_of_is_algebraic φ R.C.o := fun g φ => by
    rw [R.subspace_eq_of_antisymm (shift g _ _), R.map_shift, R.subspace_eq_of_antisymm (base g), R.shift_origin, neg_neg]
  obtain ⟨a, ha⟩ := R.C.base_preserving_action_on_lattice (fun p : T × ℝ => R.C.exists_group_factorization p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.subspace_eq_of_antisymm (one p.1)])
    (fun g h p => by simp only [R.subspace_eq_of_antisymm (mul g h p.1)])
    (fun g ρ κ _ _ v α wed_100 => by
      let l' : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.specialized_block_matrix_unit v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun j => ψ g (l' j))
        (fun _ => rfl) fun i => h_loc_101 g _
      have e₂ := R.specialized_block_matrix_unit v (fun i => (α i).1) (fun i => (α i).2) l' (fun _ => rfl) fun i => hlo_148 _
      have hw : ∀ (l : κ → T) (φ : κ → ℝ), (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.C.exists_group_factorization (φ i) (R.U (l i))) ∈ R.C.L ρ :=
        fun l φ => R.C.toCommensurableSublatticeFamily.matrix_image_mem wed_100 fun i => R.C.matrix_mem _ _ (R.mem _)
      show R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.C.exists_group_factorization (α i).2 (R.U (ψ g (α i).1))) = _
      rw [e₁, e₂]
      exact R.matrix_relation_of_equal_tests _ (e₁ ▸ hw _ _) (e₂ ▸ hw _ _) fun φ => val g φ _ l')
    ⟨(τ.o, 0), by simp only [R.shift_origin, Closed_1.factorization_fixes_origin le_rfl], fun g => by
      simp only [R.subspace_eq_of_antisymm (base g), R.shift_origin, Closed_1.factorization_fixes_origin le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by
      simp only [R.map_shift, neg_neg, Closed_1.translate_phase_shift _ _ (R.mem _), add_sub_cancel_right], fun g => by
      simp only [R.subspace_eq_of_antisymm (shift g _ _), R.map_shift, neg_neg, Closed_1.translate_phase_shift _ _ (R.mem _), add_sub_cancel_right]⟩
  refine ⟨a, fun g l => Closed_1.eq_of_sup_eq_all (a.mem g _ (R.mem l)) (R.mem _) fun n => ?_⟩
  rw [← ha g (l, n)]
  show _ = a.app g (R.U l ⊔ _)
  rw [a.sup g _ (R.mem l) _ (R.C.iterate_mem_ratio_closure _ _ Closed_1.origin_mem_unit_cone_1), a.scaled_power_eq_sup]
  rfl
end OrderedShiftAction

end Ari_102
