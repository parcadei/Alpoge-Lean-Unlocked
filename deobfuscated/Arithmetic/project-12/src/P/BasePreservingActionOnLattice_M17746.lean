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
    ∃ T : Closed_1, Nonempty (N.OrderedFamilyIso T.toCommensurableSublatticeFamily) :=
  (weighted_tuple_condition.differential_cover_transform weighted_tuple_condition.valuation_coordinates_antitone).elim fun r => ⟨weighted_tuple_condition.ofl_100 r h, ⟨weighted_tuple_condition.symplectic_similitude_product_transport r h⟩⟩

namespace Closed_1
variable {C : Closed_1} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem scaled_power_eq_sup (φ : ℝ) : C.exists_uniform_valuation_bound_of_is_algebraic φ (C.o.pow ι) = C.toCommensurableSublatticeFamily.sublattice_at_level φ ι := C.matrix_family_identity φ ⟨_, C.mem_valuation_subring_of_is_integral_2 ι⟩

private theorem eq_of_sup_eq_all (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.exists_group_factorization φ S = C.exists_group_factorization φ S') : S = S' :=
  le_antisymm (le_of_forall_le_sup hS hS' fun φ => h φ ▸ le_sup_left) (le_of_forall_le_sup hS' hS fun φ => h φ ▸ le_sup_left)

private theorem translate_phase_shift (t φ : ℝ) (hS : S ∈ C.C ι) : C.exists_group_factorization φ (C.exists_uniform_valuation_bound_of_is_algebraic t S) = C.exists_uniform_valuation_bound_of_is_algebraic t (C.exists_group_factorization (φ - t) S) :=
  C.shift_sup_initial t φ S hS

private theorem factorization_fixes_origin {φ : ℝ} (h : 0 ≤ φ) : C.exists_group_factorization φ C.o = C.o := by
  rw [exists_group_factorization, scaled_power_eq_sup, sup_eq_left]
  simpa only [weighted_tuple_condition.level_zero_sublattice_eq_power, int_102.Sub.pow_unit_1] using weighted_tuple_condition.sublattice_at_level_antitone (N := C.toCommensurableSublatticeFamily) (ι := Unit) h
end Closed_1

namespace OrderedShiftAction
variable {T : Type} [Preorder T] (τ : OrderedShiftAction T)

private theorem BoundedLatticeFiltration.exists_endomorphism_eventually_congruent {τ : OrderedShiftAction T} (P : τ.BoundedLatticeFiltration) {C : Closed_1} (e : P.N.OrderedFamilyIso C.toCommensurableSublatticeFamily) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.SubspaceCorrespondence (P.U l ⊔ P.N.sublattice_at_level φ Unit) (C.exists_group_factorization φ V) := by
  have self : ∀ φ : ℝ, e.SubspaceCorrespondence (P.U l ⊔ P.N.sublattice_at_level φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.SubspaceCorrespondence (P.U l ⊔ P.N.sublattice_at_level φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.exists_uniform_valuation_bound_of_is_algebraic φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').ana_100 (e.subspace_correspondence_at_level φ)
    rwa [sup_assoc, sup_eq_right.2 (weighted_tuple_condition.sublattice_at_level_antitone h), ← Closed_1.scaled_power_eq_sup] at this
  obtain ⟨V, hV, h_mem_156⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).pow_mul_mem_of_span_mul_le)
    fun n => (self n).plane_interpolation_bound (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← h_mem_156, sup_assoc, sup_eq_right.2 (Closed_1.span_power_bound_antitone_1 (Nat.le_ceil φ) Closed_1.origin_mem_unit_cone_1)] at this

theorem BoundedLatticeFiltration.exists_uniform_witt_bound_2 {τ : OrderedShiftAction T} (P : τ.BoundedLatticeFiltration) {C : Closed_1} (e : P.N.OrderedFamilyIso C.toCommensurableSublatticeFamily) :
    Nonempty τ.Real := by
  choose V mem hV using P.exists_endomorphism_eventually_congruent e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, shift_origin := ?_, map_shift := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact Closed_1.le_of_forall_le_sup (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← weighted_tuple_condition.level_zero_sublattice_eq_power, ← P.shift_origin, neg_zero]
      exact le_antisymm (P.mono (τ.le_directional_difference 0 le_rfl _)) (P.mono (τ.eq_zero_of_disjoint_supports _))
    refine Closed_1.eq_of_sup_eq_all (mem _) (int_102.Sub.pow_unit_1 C.o ▸ Closed_1.origin_mem_unit_cone_1) fun φ => (hV τ.o φ).plane_interpolation_bound ?_
    rw [ho, Closed_1.exists_group_factorization, Closed_1.scaled_power_eq_sup]
    simpa only [int_102.Sub.pow_unit_1] using e.subspace_correspondence_pow.ana_100 (e.subspace_correspondence_at_level (ι := Unit) φ)
  · refine Closed_1.eq_of_sup_eq_all (mem _) (C.iterate_mem_ratio_closure _ _ (mem l)) fun φ => (hV _ φ).plane_interpolation_bound ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.matrix_family_identity] at this
    rw [Closed_1.translate_phase_shift _ _ (mem l)]
    simpa only [neg_neg] using this
  · have height_parameter_estimate_1 : ∀ {M : int_102.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => U i ⊔ O) ⊔ O.pow ρ = int_102.Sub.is_unit_of_specialized_block_matrix v U ⊔ O.pow ρ := fun U O => by
      rw [weighted_tuple_condition.comparison_sup_specialization, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => weighted_tuple_condition.gradient_le_pow _ O))
    have := (CommensurableSublatticeFamily.OrderedFamilyIso.SubspaceCorrespondence.comparison_sup_specialization v (fun i => hV (l i) φ) (e.subspace_correspondence_at_level φ)).compact_chart_density_gluing
    simp only [Closed_1.exists_group_factorization, Closed_1.scaled_power_eq_sup] at this ⊢
    rw [← weighted_tuple_condition.sublattice_at_level_pow (ι := ρ), ← weighted_tuple_condition.sublattice_at_level_pow (ι := ρ), height_parameter_estimate_1, height_parameter_estimate_1, weighted_tuple_condition.sublattice_at_level_pow, weighted_tuple_condition.sublattice_at_level_pow] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem subspace_eq_of_antisymm {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem specialized_block_matrix_unit {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.exists_uniform_valuation_bound_of_is_algebraic (φ i) R.C.o) :
    (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.C.exists_group_factorization (φ i) (R.U (l i))) = int_102.Sub.is_unit_of_specialized_block_matrix (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [weighted_tuple_condition.block_specialization_sup, h₁, h₂, Closed_1.exists_group_factorization, weighted_tuple_condition.comparison_sup_specialization, int_102.Sub.pow_unit_1]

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
  have h_loc_20222 : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.exists_uniform_valuation_bound_of_is_algebraic t (R.U (ψ g l)) := fun g t l => by
    rw [R.subspace_eq_of_antisymm (shift g _ l), R.map_shift, neg_neg]
  have h_mem_156 : ∀ t φ l, R.C.exists_group_factorization (φ + t) (R.C.exists_uniform_valuation_bound_of_is_algebraic t (R.U l)) = R.C.exists_uniform_valuation_bound_of_is_algebraic t (R.C.exists_group_factorization φ (R.U l)) := fun t φ l => by
    rw [Closed_1.translate_phase_shift _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.base_preserving_action_on_lattice (fun p : T × ℝ => R.C.exists_group_factorization p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.subspace_eq_of_antisymm (one p.1)]) (fun g h p => by simp only [R.subspace_eq_of_antisymm (mul g h p.1)])
    (fun g ρ κ _ _ v α wed_100 => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.specialized_block_matrix_unit v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.map_shift, neg_neg, R.shift_origin]
      have e₂ := R.specialized_block_matrix_unit v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, h_loc_20222, R.subspace_eq_of_antisymm (base g), R.shift_origin]
      rw [e₁, e₂]
      exact R.matrix_relation_of_equal_tests _ (e₂ ▸ R.C.toCommensurableSublatticeFamily.matrix_image_mem wed_100 fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toCommensurableSublatticeFamily.matrix_image_mem wed_100 fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.shift_origin, Closed_1.factorization_fixes_origin le_rfl], fun g => by
      simp only [R.subspace_eq_of_antisymm (base g), R.shift_origin, Closed_1.factorization_fixes_origin le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.map_shift, neg_neg, h_mem_156], fun g => by simp only [h_loc_20222, h_mem_156]⟩
  refine ⟨a, fun g l => Closed_1.eq_of_sup_eq_all (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), Closed_1.exists_group_factorization, Closed_1.exists_group_factorization, a.sup g _ (R.mem l) _ (R.C.iterate_mem_ratio_closure _ _ Closed_1.origin_mem_unit_cone_1),
    a.exists_uniform_valuation_bound_of_is_algebraic g _ _ Closed_1.origin_mem_unit_cone_1, a.o]
end OrderedShiftAction

end Ari_102
