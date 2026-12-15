module
public import P.SublatticeTransformVal_M11735

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SubmoduleMeasure
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_99 : SubmoduleRankComparison T ω f} {B : PairedPrincipalPartBases T ω f}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem statistic_pow_eq (κ : Type) [Fintype κ] : h_ne_99.J κ ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) = B.u κ := h_ne_99.basis_power_image B κ

theorem submodule_image_map (t : Matrix κ ι ℤ) (A : h_ne_99.Q.toint_102.Sub ι) :
    h_ne_99.J κ (A.map t) = (h_ne_99.J ι A).map (derivation_frame_base_change ω (toPol_101 t)) := h_ne_99.map_symplectic_matrix_1 t A

theorem coordinate_embedding_map (t : Matrix κ ι ℤ) (A : h_ne_99.Q.toint_102.Sub κ) :
    h_ne_99.J ι (A.exi_108 t) = (h_ne_99.J κ A).exi_108 (derivation_frame_base_change ω (toPol_101 t)) := h_ne_99.integer_matrix_action_2 t A

theorem frame_scale_commute {A : h_ne_99.Q.toint_102.Sub κ} (hA : h_ne_99.J κ A ∈ T.C (κ × D)) (r : ℝ) :
    h_ne_99.J κ (add_mul_mul_le_pow h_ne_99 r A) = T.exists_uniform_valuation_bound_of_is_algebraic r (h_ne_99.J κ A) := by
  classical
  exact h_ne_99.expand_contract_indexed_submodule (indexed_submodule_condition_scale hA (h_ne_99.indexed_submodule_image_1 A) r)

theorem frame_base_change_bound_1 (t : Matrix κ ι ℤ) : B.u ι ≤ (B.u κ).exi_108 (derivation_frame_base_change ω (toPol_101 t)) :=
  int_102.Sub.map_le_iff_le_comap_2.1 (B.op (toPol_101 t))

theorem bot_mem_coordinate_sublattice : (⊥ : h_ne_99.Q.toint_102.Sub κ) ∈ coordinate_sublattice_2 h_ne_99 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [h_ne_99.indexed_image_bot]
  exacts [T.bot_mem' _, PairedPrincipalPartBases.generated_algebra_bot B]

theorem map_mem_coordinate_sublattice (t : Matrix κ ι ℤ) : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B ι, S.map t ∈ coordinate_sublattice_2 h_ne_99 B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [submodule_image_map]
  exacts [T.matrix_mem_1 _ _ hS.1, PairedPrincipalPartBases.GeneratedFunctionAlgebra.frobenius_descent_of_stable B hS.2 (toPol_101 t)]

theorem inf_matrix_pullback_mem (t : Matrix κ ι ℤ) : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B ι, ∀ S' ∈ coordinate_sublattice_2 h_ne_99 B κ, S ⊓ S'.exi_108 t ∈ coordinate_sublattice_2 h_ne_99 B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_ne_99.matrix_operator_inf, coordinate_embedding_map]
  exacts [T.subspace_correspondence_inf_matrix _ _ hS.1 _ hS'.1, PairedPrincipalPartBases.GeneratedFunctionAlgebra.mono B hS.2 inf_le_left]

theorem rel_base_ne_top (hf : 0 < f) : ∀ A ∈ coordinate_sublattice_1 h_ne_99 B κ,
    h_ne_99.Q.rel A ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) ≠ ∞ ∧ h_ne_99.Q.rel ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) A ≠ ∞ := by
  intro A hA
  rw [h_ne_99.relative_finite_iff_image hf, h_ne_99.relative_finite_iff_image hf, statistic_pow_eq]
  exact ⟨B.rel_ne_top_of_generated hA.1.2, hA.2⟩

theorem inf_comap_mem_coordinate_sublattice (t : Matrix κ ι ℤ) : ∀ A ∈ coordinate_sublattice_1 h_ne_99 B ι, ∀ A' ∈ coordinate_sublattice_1 h_ne_99 B κ, A ⊓ A'.exi_108 t ∈ coordinate_sublattice_1 h_ne_99 B ι := by
  intro A hA A' hA'
  refine ⟨inf_matrix_pullback_mem t A hA.1 A' hA'.1, ?_⟩
  rw [h_ne_99.matrix_operator_inf, coordinate_embedding_map]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (rel_inf_le _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((rel_mono_left (frame_base_change_bound_1 t) _).trans (RelativeSubmoduleMeasure.rel_comap_le _ _ _ _))

theorem map_sup_mem_coordinate_sublattice_1 (t : Matrix κ ι ℤ) : ∀ A ∈ coordinate_sublattice_1 h_ne_99 B ι, ∀ A' ∈ coordinate_sublattice_1 h_ne_99 B κ, A.map t ⊔ A' ∈ coordinate_sublattice_1 h_ne_99 B κ := by
  intro A hA A' hA'
  refine ⟨(coordinate_sublattice_2 h_ne_99 B κ).sup_mem (map_mem_coordinate_sublattice t A hA.1) hA'.1, ?_⟩
  rw [h_ne_99.matrix_subspace_map_sup]
  exact ne_top_of_le_ne_top hA'.2 (rel_antitone_right _ le_sup_right)

theorem map_comap_mem_of_right_inverse [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ coordinate_sublattice_1 h_ne_99 B ι, A.map t ∈ coordinate_sublattice_1 h_ne_99 B κ) ∧ ∀ A ∈ coordinate_sublattice_1 h_ne_99 B ι, A.exi_108 s ∈ coordinate_sublattice_1 h_ne_99 B κ := by
  refine ⟨fun A hA => ⟨map_mem_coordinate_sublattice t A hA.1, ?_⟩, fun A hA => ⟨?_, ?_⟩⟩
  · have hle : (h_ne_99.is_unit_of_not_dvd_1 B).pow κ ≤ ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι).map t := by
      calc (h_ne_99.is_unit_of_not_dvd_1 B).pow κ = ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ).map (t * s) := by rw [h, int_102.Sub.map_one_1]
        _ = (((h_ne_99.is_unit_of_not_dvd_1 B).pow κ).map s).map t := (int_102.Sub.ring_map_comp_compatible _ _ _).symm
        _ ≤ ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι).map t := int_102.Sub.map_monomial_1 _ (by
          rw [← (h_ne_99.J ι).le_iff_le, submodule_image_map, statistic_pow_eq, statistic_pow_eq]
          exact B.op (toPol_101 s))
    have h1 := rel_mono_left ((h_ne_99.J κ).monotone hle) (h_ne_99.J κ (A.map t))
    rw [statistic_pow_eq, submodule_image_map, submodule_image_map, statistic_pow_eq] at h1
    rw [submodule_image_map]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (RelativeSubmoduleMeasure.rel_map_le _ _ _ _))
  · rw [matrix_image_of_right_inverse h]
    exact map_mem_coordinate_sublattice t _ (inf_matrix_pullback_mem _ A hA.1 ⊥ bot_mem_coordinate_sublattice)
  · rw [coordinate_embedding_map]
    exact ne_top_of_le_ne_top hA.2 ((rel_mono_left (frame_base_change_bound_1 s) _).trans (RelativeSubmoduleMeasure.rel_comap_le _ _ _ _))

theorem coordinate_lattice_le_completion (κ : Type) [Fintype κ] : coordinate_sublattice_1 h_ne_99 B κ ≤ coordinate_sublattice_2 h_ne_99 B κ := fun _ hA => hA.1

theorem scale_le_self_of_nonneg (t : ℝ) (ht : 0 ≤ t) : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B κ, add_mul_mul_le_pow h_ne_99 t S ≤ S := by
  intro S hS
  rw [← (h_ne_99.J κ).le_iff_le, submodule_invariant_scale hS]
  exact T.ackermann_iterate_bound t ht _ hS.1

theorem scale_sup_shift (t φ : ℝ) : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B κ, add_mul_mul_le_pow h_ne_99 t S ⊔ add_mul_mul_le_pow h_ne_99 φ ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) =
    add_mul_mul_le_pow h_ne_99 t (S ⊔ add_mul_mul_le_pow h_ne_99 (φ - t) ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ)) := by
  intro S hS
  have ho := unit_pow_mem_coordinate_sublattice (h_ne_99 := h_ne_99) (B := B) κ
  have hs : S ⊔ add_mul_mul_le_pow h_ne_99 (φ - t) ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) ∈ coordinate_sublattice_2 h_ne_99 B κ := (coordinate_sublattice_2 h_ne_99 B κ).sup_mem hS (scaled_matrix_mem ho _)
  apply (h_ne_99.J κ).injective
  rw [h_ne_99.matrix_subspace_map_sup, submodule_invariant_scale hS, submodule_invariant_scale ho, submodule_invariant_scale hs, h_ne_99.matrix_subspace_map_sup, submodule_invariant_scale ho, statistic_pow_eq,
    Closed_1.transform_sup _ hS.1 (T.iterate_mem_ratio_closure _ _ B.mem_adjoin_and_derivation), ← Closed_1.matrix_pow_prod_add_single _ _ B.mem_adjoin_and_derivation, add_sub_cancel]

theorem sup_scaled_base_mem_lattice (φ : ℝ) : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B κ, S ⊔ add_mul_mul_le_pow h_ne_99 φ ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) ∈ coordinate_sublattice_1 h_ne_99 B κ := by
  intro S hS
  refine ⟨(coordinate_sublattice_2 h_ne_99 B κ).sup_mem hS (scaled_matrix_mem (unit_pow_mem_coordinate_sublattice κ) _), ?_⟩
  rw [h_ne_99.matrix_subspace_map_sup, shift_unit_pow]
  exact ne_top_of_le_ne_top (relative_power_ne_top φ) (rel_antitone_right _ le_sup_right)

theorem scale_sup (r : ℝ) {A A' : h_ne_99.Q.toint_102.Sub κ} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B κ) (hA' : A' ∈ coordinate_sublattice_2 h_ne_99 B κ) :
    add_mul_mul_le_pow h_ne_99 r (A ⊔ A') = add_mul_mul_le_pow h_ne_99 r A ⊔ add_mul_mul_le_pow h_ne_99 r A' := by
  apply (h_ne_99.J κ).injective
  rw [submodule_invariant_scale ((coordinate_sublattice_2 h_ne_99 B κ).sup_mem hA hA'), h_ne_99.matrix_subspace_map_sup, h_ne_99.matrix_subspace_map_sup, submodule_invariant_scale hA, submodule_invariant_scale hA', Closed_1.transform_sup _ hA.1 hA'.1]

theorem transform_map (r : ℝ) (t : Matrix κ ι ℤ) {A : h_ne_99.Q.toint_102.Sub ι} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B ι) :
    add_mul_mul_le_pow h_ne_99 r (A.map t) = (add_mul_mul_le_pow h_ne_99 r A).map t := by
  apply (h_ne_99.J κ).injective
  rw [submodule_invariant_scale (map_mem_coordinate_sublattice t A hA), submodule_image_map, submodule_image_map, submodule_invariant_scale hA, Closed_1.map_end_pow_apply _ _ hA.1]

theorem reduction_inf_comap (r : ℝ) (t : Matrix κ ι ℤ) {A : h_ne_99.Q.toint_102.Sub ι} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B ι)
    {A' : h_ne_99.Q.toint_102.Sub κ} (hA' : A' ∈ coordinate_sublattice_2 h_ne_99 B κ) :
    add_mul_mul_le_pow h_ne_99 r (A ⊓ A'.exi_108 t) = add_mul_mul_le_pow h_ne_99 r A ⊓ (add_mul_mul_le_pow h_ne_99 r A').exi_108 t := by
  apply (h_ne_99.J ι).injective
  rw [submodule_invariant_scale (inf_matrix_pullback_mem t A hA A' hA'), h_ne_99.matrix_operator_inf, h_ne_99.matrix_operator_inf, coordinate_embedding_map, coordinate_embedding_map, submodule_invariant_scale hA, submodule_invariant_scale hA',
    Closed_1.scale_inf_comap _ _ hA.1 hA'.1]

theorem scale_bot (r : ℝ) : add_mul_mul_le_pow h_ne_99 r (⊥ : h_ne_99.Q.toint_102.Sub κ) = ⊥ := by
  apply (h_ne_99.J κ).injective
  rw [frame_scale_commute (by rw [h_ne_99.indexed_image_bot]; exact T.bot_mem' _), h_ne_99.indexed_image_bot, Closed_1.transform_bot_1]

theorem scale_comap_of_left_inverse [DecidableEq ι] [DecidableEq κ] (r : ℝ) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : t * s = 1) {A : h_ne_99.Q.toint_102.Sub ι} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B ι) :
    add_mul_mul_le_pow h_ne_99 r (A.exi_108 s) = (add_mul_mul_le_pow h_ne_99 r A).exi_108 s := by
  rw [matrix_image_of_right_inverse h, matrix_image_of_right_inverse h, transform_map r t (inf_matrix_pullback_mem _ A hA ⊥ bot_mem_coordinate_sublattice),
    reduction_inf_comap r _ hA bot_mem_coordinate_sublattice, scale_bot]

theorem scale_direct_sum (r : ℝ) {A : h_ne_99.Q.toint_102.Sub ι} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B ι) {A' : h_ne_99.Q.toint_102.Sub κ}
    (hA' : A' ∈ coordinate_sublattice_2 h_ne_99 B κ) : add_mul_mul_le_pow h_ne_99 r (A.sum_index_submodule A') = (add_mul_mul_le_pow h_ne_99 r A).sum_index_submodule (add_mul_mul_le_pow h_ne_99 r A') := by
  classical
  have hC : h_ne_99.J (ι ⊕ κ) (A.sum_index_submodule A') ∈ T.C ((ι ⊕ κ) × D) := by
    rw [h_ne_99.subobject_comparison]
    exact T.matrix_mem_1 _ _ (T.matrix_mem_closed _ hA.1 _ hA'.1)
  apply (h_ne_99.J (ι ⊕ κ)).injective
  rw [frame_scale_commute hC, h_ne_99.subobject_comparison, h_ne_99.subobject_comparison, submodule_invariant_scale hA, submodule_invariant_scale hA',
    Closed_1.map_end_pow_apply _ _ (T.matrix_mem_closed _ hA.1 _ hA'.1), Closed_1.scale_sum_index _ hA.1 hA'.1]

theorem coordinate_shift_add (s t : ℝ) (κ : Type) [Fintype κ] (A : coordinate_sublattice_1 h_ne_99 B κ) :
    coordinate_sublattice_order_iso h_ne_99 B (s + t) κ A = coordinate_sublattice_order_iso h_ne_99 B s κ (coordinate_sublattice_order_iso h_ne_99 B t κ A) := by
  apply Subtype.ext
  rw [sublattice_transform_val, sublattice_transform_val, sublattice_transform_val, neg_add, transform_add _ _ A.2.1]

theorem rel_coordinate_shift (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (A A' : coordinate_sublattice_1 h_ne_99 B κ) :
    h_ne_99.Q.rel (coordinate_sublattice_order_iso h_ne_99 B s κ A).1 (coordinate_sublattice_order_iso h_ne_99 B s κ A').1 = h_ne_99.Q.rel A.1 A'.1 := by
  rw [sublattice_transform_val, sublattice_transform_val, h_ne_99.subspace_comparison_of_norm_scaling hf, h_ne_99.subspace_comparison_of_norm_scaling hf, submodule_invariant_scale A.2.1, submodule_invariant_scale A'.2.1,
    Closed_1.rel_transform_eq _ A.2.1.1 A'.2.1.1]

theorem base_le_shift_and_rel (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (hs : 0 ≤ s) :
    (h_ne_99.is_unit_of_not_dvd_1 B).pow κ ≤ (coordinate_sublattice_order_iso h_ne_99 B s κ ⟨_, unit_pow_mem_sublattice κ⟩).1 ∧
    h_ne_99.Q.rel (coordinate_sublattice_order_iso h_ne_99 B s κ ⟨_, unit_pow_mem_sublattice κ⟩).1 ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  rw [sublattice_transform_val]
  have hm : T.exists_uniform_valuation_bound_of_is_algebraic (-s) (B.u κ) ∈ T.C (κ × D) := T.iterate_mem_ratio_closure _ _ B.mem_adjoin_and_derivation
  have e : B.u κ = T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic (-s) (B.u κ)) := by
    rw [← Closed_1.matrix_pow_prod_add_single _ _ B.mem_adjoin_and_derivation, add_neg_cancel, Closed_1.zero_stage_eq_self B.mem_adjoin_and_derivation]
  refine ⟨?_, ?_⟩
  · rw [← (h_ne_99.J κ).le_iff_le, shift_unit_pow, statistic_pow_eq]
    calc B.u κ = T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic (-s) (B.u κ)) := e
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-s) (B.u κ) := T.ackermann_iterate_bound s hs _ hm
  · rw [h_ne_99.subspace_comparison_of_norm_scaling hf, shift_unit_pow, statistic_pow_eq]
    have e2 : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-s) (B.u κ)) (B.u κ) = T.rel (B.u κ) (T.exists_uniform_valuation_bound_of_is_algebraic s (B.u κ)) := by
      rw [← Closed_1.rel_transform_eq s hm B.mem_adjoin_and_derivation, ← e]
    rw [e2, (B.pure κ).rel_transform_eq hs, B.rk]
    have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    rw [show s * ((f : ℝ) * (Fintype.card κ : ℝ)) = (f : ℝ) * (s * Fintype.card κ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

end SubmoduleMeasure

end com_125.Field
