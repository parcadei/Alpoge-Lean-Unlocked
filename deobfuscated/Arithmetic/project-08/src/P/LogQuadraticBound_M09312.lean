module

public import P.PowUnit_M38715
import P.ValuationMonomialLtComparison_M68443
import P.LieRepresentationOfAdjointGeneration_M35296

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 valuation_descent
set_option warn.classDefReducibility false
universe u

namespace Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convex_on_rank_profile (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.exists_monic_annihilator_of_commute S) :=
  valuation_descent.convex_on_rank_profile hS ho
private theorem PrincipalPartBasis.measure_span_eq (h : T.PrincipalPartBasis S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.exi_111 S) :=
  (rel_shift_eq h hφ).trans (principal_part_measure_formula h hφ)
private theorem rel_100 (S : T.Sub ι) : 0 ≤ T.exi_111 S := ENNReal.toReal_nonneg
private theorem principal_part_basis_of_linear (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ} (h : ∀ φ, 0 ≤ φ → T.exists_monic_annihilator_of_commute S φ = φ * r) :
    T.PrincipalPartBasis S := by
  have hr : lie_representation_of_adjoint_generation T S = r := tendsto_nhds_unique (tendsto_annihilator_ratio hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) := le_inf (T.ackermann_iterate_bound t ht S hS) ((transform_le_transform_iff t hS origin_mem_unit_cone_1).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.rel_inf_right, measure_scaled_span hS ho ht, ← relation_eq_lintegral ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
theorem nonneg_separator_eq_mul (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.PrincipalPartBasis S ↔ ∀ φ, 0 ≤ φ → T.exists_monic_annihilator_of_commute S φ = φ * T.exi_111 S :=
  ⟨fun h φ hφ => by rw [exists_monic_annihilator_of_commute, h.measure_span_eq hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (rel_100 S))],
    principal_part_basis_of_linear hS ho⟩
theorem principal_part_basis_pow : T.PrincipalPartBasis (T.o.pow ι) ∧ T.exi_111 (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨origin_mem_unit_cone_1, le_rfl, fun t ht => inf_eq_right.2 (T.ackermann_iterate_bound t ht _ origin_mem_unit_cone_1)⟩, by
    rw [exi_111, relative_measure_pow zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
theorem bot_basis_and_rank : T.PrincipalPartBasis (⊥ : T.Sub ι) ∧ T.exi_111 (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, transform_bot_1]⟩, by
    rw [exi_111, T.ree_100 bot_le, ENNReal.toReal_zero]⟩
theorem PrincipalPartBasis.log_quadratic_bound (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') : T.PrincipalPartBasis (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [shift_inf t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
theorem PrincipalPartBasis.subspace_correspondence_inf_matrix (h : T.PrincipalPartBasis S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.PrincipalPartBasis B) :
    T.PrincipalPartBasis (S ⊓ B.exi_108 g) := by
  refine ⟨T.subspace_correspondence_inf_matrix g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) ≤ (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow κ)).exi_108 g := by
    rw [← int_102.Sub.map_le_iff_le_comap_2, ← map_end_pow_apply t g origin_mem_unit_cone_1]
    exact (transform_le_transform_iff t (T.matrix_mem_1 g _ origin_mem_unit_cone_1) origin_mem_unit_cone_1).2 (map_le_pow_of_le_pow g le_rfl)
  rw [scale_inf_comap t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, int_102.Sub.comap_inf_1, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
theorem PrincipalPartBasis.sum_index_submodule (h : T.PrincipalPartBasis S) {B : T.Sub κ} (hB : T.PrincipalPartBasis B) :
    T.PrincipalPartBasis (S.sum_index_submodule B) ∧ T.exi_111 (S.sum_index_submodule B) = T.exi_111 S + T.exi_111 B := by
  have e : ∀ t, T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow (ι ⊕ κ)) = (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)).sum_index_submodule (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow κ)) := fun t => by
    rw [int_102.Sub.pow_sum_index, scale_sum_index t origin_mem_unit_cone_1 origin_mem_unit_cone_1]
  refine ⟨⟨T.matrix_mem_closed S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [int_102.Sub.pow_sum_index]
    exact int_102.Sub.sum_index_submodule_mono h.2.1 hB.2.1
  · rw [e, int_102.Sub.sum_index_submodule_inf, h.2.2 t ht, hB.2.2 t ht, scale_sum_index t h.1 hB.1]
  · rw [exi_111, e, T.relative_sum_index, ENNReal.toReal_add (rel_pow_ne_top h.2.1 zero_le_one)
      (rel_pow_ne_top hB.2.1 zero_le_one), exi_111, exi_111]
private theorem PrincipalPartBasis.relative_measure_principal_part_basis (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.exists_group_factorization φ S') = ENNReal.ofReal (φ * (T.exi_111 S - T.exi_111 S')) := by
  have e := relative_add_of_le le φ
  rw [h.measure_span_eq hφ, h'.measure_span_eq hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (rel_100 S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem PrincipalPartBasis.eq_of_le_of_coatom (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (le : S ≤ S') (e : T.exi_111 S' ≤ T.exi_111 S) : S = S' :=
  le_antisymm le <| le_of_forall_le_sup h'.1 h.1 fun φ => T.strict <| by
    rw [h'.relative_measure_principal_part_basis h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
theorem PrincipalPartBasis.rel_transform_eq (h : T.PrincipalPartBasis S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic t S) = ENNReal.ofReal (t * T.exi_111 S) := principal_part_measure_formula h ht
theorem PrincipalPartBasis.principal_basis_estimate (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.exists_group_factorization φ S') ≤ ENNReal.ofReal (φ * (T.exi_111 S - T.exi_111 (S ⊓ S'))) :=
  (T.rel_antitone_right_1 S (sup_le_sup_right inf_le_right _)).trans_eq (h.relative_measure_principal_part_basis (h.log_quadratic_bound h') inf_le_left hφ)

private theorem tendsto_factorization_zero (hS : S ∈ T.C ι) :
    T.subobject_family_condition (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S) (T.exists_nsmul_mem_lattice_span S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.exists_nsmul_mem_lattice_span S) (T.exists_group_factorization φ (T.o.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S))) atTop (𝓝 0) :=
  exists_range_limit (fun _ => (T.C ι).inf_mem origin_mem_unit_cone_1 (T.iterate_mem_ratio_closure _ S hS))
    (fun _ _ h => inf_le_inf_left _ (span_power_bound_antitone_1 (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) origin_mem_unit_cone_1 fun _ => inf_le_left
private theorem rel_lattice_span_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.exists_nsmul_mem_lattice_span S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ S) := by
  have lim := ((tendsto_factorization_zero hS).2 φ).add ((tendsto_relation_of_nonneg hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, filtration_inf_bound hS]
  exact relative_add_of_le ((tendsto_factorization_zero hS).1.2.1 _ ⟨t, rfl⟩) φ
private theorem lattice_span_recovery (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.exi_111 (T.exists_nsmul_mem_lattice_span S) = lie_representation_of_adjoint_generation T S := by
  rw [exi_111, rel_lattice_span_eq hS ho zero_le_one, lie_representation_of_adjoint_generation]
theorem principal_part_basis_limit (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.PrincipalPartBasis (T.exists_nsmul_mem_lattice_span S) ∧ S ≤ T.exists_nsmul_mem_lattice_span S ∧
    Tendsto (fun φ => T.exists_monic_annihilator_of_commute S φ / φ) atTop (𝓝 (T.exi_111 (T.exists_nsmul_mem_lattice_span S))) := by
  obtain ⟨mem, up, least⟩ := (tendsto_factorization_zero hS).1
  refine ⟨principal_part_basis_of_linear mem (least _ origin_mem_unit_cone_1 (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := lie_representation_of_adjoint_generation T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), lattice_span_recovery hS ho ▸ tendsto_annihilator_ratio hS ho⟩
  · rw [exists_monic_annihilator_of_commute, rel_lattice_span_eq hS ho hφ, measure_scaled_span hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (adjoint_generation_nonneg S))]
  · simpa only [NNReal.coe_zero, neg_zero, zero_stage_eq_self hS, le_inf_iff, le_refl, and_true] using ho
theorem saturation_le_prime (hS : S ∈ T.C ι) (h' : T.PrincipalPartBasis S') (le : S ≤ S') : T.exists_nsmul_mem_lattice_span S ≤ S' := by
  refine (tendsto_factorization_zero hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.iterate_mem_ratio_closure (-t) S hS
  rw [← transform_le_transform_iff t ((T.C ι).inf_mem origin_mem_unit_cone_1 ht) h'.1, shift_inf t origin_mem_unit_cone_1 ht, ← matrix_pow_prod_add_single _ _ hS, add_neg_cancel,
    zero_stage_eq_self hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
theorem lattice_span_inf_1 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.exists_nsmul_mem_lattice_span (S ⊓ S') = T.exists_nsmul_mem_lattice_span S ⊓ T.exists_nsmul_mem_lattice_span S' := by
  obtain ⟨p, le, -⟩ := principal_part_basis_limit hS ho
  obtain ⟨p', le', -⟩ := principal_part_basis_limit hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (principal_part_basis_limit hi (inf_le_left.trans ho)).1.eq_of_le_of_coatom (p.log_quadratic_bound p') (saturation_le_prime hi (p.log_quadratic_bound p') (inf_le_inf le le')) ?_
  have e := lie_representation_add p.1 p.2.1 p'.1 p'.2.1
  rw [← minor_invariant_eq p, ← minor_invariant_eq p', lattice_span_recovery hS ho, lattice_span_recovery hS' ho', ← lie_representation_add hS ho hS' ho'] at e
  rw [lattice_span_recovery hi (inf_le_left.trans ho), minor_invariant_eq (p.log_quadratic_bound p')]
  linarith [adjoint_generation_mono ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
theorem lattice_span_map (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.exists_nsmul_mem_lattice_span ((T.exists_nsmul_mem_lattice_span S).map g) = T.exists_nsmul_mem_lattice_span (S.map g) := by
  obtain ⟨p, le, -⟩ := principal_part_basis_limit hS ho
  obtain ⟨q, le', -⟩ := principal_part_basis_limit (T.matrix_mem_1 g _ p.1) (map_le_pow_of_le_pow g p.2.1)
  have hg := T.matrix_mem_1 g S hS
  refine ((principal_part_basis_limit hg (map_le_pow_of_le_pow g ho)).1.eq_of_le_of_coatom q (saturation_le_prime hg q ((int_102.Sub.map_monomial_1 g le).trans le')) ?_).symm
  have e := lie_representation_inf_kernel g p.1 p.2.1
  rw [← minor_invariant_eq p, lattice_span_recovery hS ho, lie_representation_inf_kernel g hS ho] at e
  rw [lattice_span_recovery hg (map_le_pow_of_le_pow g ho), lattice_span_recovery (T.matrix_mem_1 g _ p.1) (map_le_pow_of_le_pow g p.2.1)]
  linarith [adjoint_generation_mono (inf_matrix_preimage_bot_mem g hS) (inf_matrix_preimage_bot_mem g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
theorem lattice_span_inf (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.exi_111 (T.exists_nsmul_mem_lattice_span S) = T.exi_111 (T.exists_nsmul_mem_lattice_span (S.map g)) + T.exi_111 (T.exists_nsmul_mem_lattice_span (S ⊓ int_102.Sub.exi_108 g ⊥)) := by
  rw [lattice_span_recovery hS ho, lattice_span_recovery (T.matrix_mem_1 g S hS) (map_le_pow_of_le_pow g ho), lattice_span_recovery (inf_matrix_preimage_bot_mem g hS) (inf_le_left.trans ho),
    lie_representation_inf_kernel g hS ho]
theorem lattice_span_rank_add (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.exi_111 (T.exists_nsmul_mem_lattice_span (S ⊔ S')) + T.exi_111 (T.exists_nsmul_mem_lattice_span (S ⊓ S')) = T.exi_111 (T.exists_nsmul_mem_lattice_span S) + T.exi_111 (T.exists_nsmul_mem_lattice_span S') := by
  rw [lattice_span_recovery hS ho, lattice_span_recovery hS' ho', lattice_span_recovery ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    lattice_span_recovery ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), lie_representation_add hS ho hS' ho']

theorem exists_shifted_subobject_family {A : ℝ → T.Sub ι} (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.subobject_family_condition (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b)) n ∧
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = ∫ b, (T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  valuation_descent.exists_shifted_subobject_family hA anti int
set_option linter.unusedVariables false in
theorem is_lub_of_filtration {A : ℝ → T.Sub ι} (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.subobject_family_condition (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exists_lub_mem_of_bounded (Set.forall_mem_range.2 fun b => T.iterate_mem_ratio_closure (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.matrix_card_le ι hN) lub.1).trans (lub.2 hU)⟩
end Closed_1

end Ari_102
