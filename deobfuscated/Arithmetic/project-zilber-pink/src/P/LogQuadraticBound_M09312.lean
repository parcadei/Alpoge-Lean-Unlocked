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
private theorem rel_100 (S : T.Sub ι) : 0 ≤ T.exi_111 S := ENNReal.toReal_nonneg
private theorem PrincipalPartBasis.measure_span_eq (h : T.PrincipalPartBasis S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.exi_111 S) := by
  rw [rel_shift_eq h hφ, principal_part_measure_formula h hφ]

private theorem principal_part_basis_of_linear (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.exists_monic_annihilator_of_commute S φ = φ * r) : T.PrincipalPartBasis S := by
  have hr : lie_representation_of_adjoint_generation T S = r := tendsto_nhds_unique (tendsto_annihilator_ratio hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => le_antisymm ?_ (le_inf (T.ackermann_iterate_bound t ht S hS) ((transform_le_transform_iff t hS origin_mem_unit_cone_1).2 ho))⟩
  refine T.strict ?_
  have e := T.rel_add (le_inf (T.ackermann_iterate_bound t ht S hS) ((transform_le_transform_iff t hS origin_mem_unit_cone_1).2 ho)) inf_le_left
  rw [T.rel_inf_right, measure_scaled_span hS ho ht, hr, ← relation_eq_lintegral ho ht, h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

theorem nonneg_separator_eq_mul (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.PrincipalPartBasis S ↔ ∀ φ, 0 ≤ φ → T.exists_monic_annihilator_of_commute S φ = φ * T.exi_111 S :=
  ⟨fun h φ hφ => by rw [exists_monic_annihilator_of_commute, h.measure_span_eq hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (rel_100 S))],
    principal_part_basis_of_linear hS ho⟩
theorem principal_part_basis_pow : T.PrincipalPartBasis (T.o.pow ι) ∧ T.exi_111 (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨origin_mem_unit_cone_1, le_rfl, fun t ht => inf_eq_right.2 (T.ackermann_iterate_bound t ht _ origin_mem_unit_cone_1)⟩, ?_⟩
  rw [exi_111, relative_measure_pow zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem bot_basis_and_rank : T.PrincipalPartBasis (⊥ : T.Sub ι) ∧ T.exi_111 (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ => by rw [bot_inf_eq, transform_bot_1]⟩, by rw [exi_111, T.ree_100 bot_le, ENNReal.toReal_zero]⟩
theorem PrincipalPartBasis.log_quadratic_bound (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') : T.PrincipalPartBasis (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, shift_inf t h.1 h'.1]⟩
theorem PrincipalPartBasis.subspace_correspondence_inf_matrix (h : T.PrincipalPartBasis S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.PrincipalPartBasis B) :
    T.PrincipalPartBasis (S ⊓ B.exi_108 g) := by
  refine ⟨T.subspace_correspondence_inf_matrix g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) ≤ (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow κ)).exi_108 g := int_102.Sub.map_le_iff_le_comap_1.1 <| by
    rw [← map_end_pow_apply t g origin_mem_unit_cone_1]
    exact (transform_le_transform_iff t (T.matrix_mem_1 g _ origin_mem_unit_cone_1) origin_mem_unit_cone_1).2 (map_le_pow_of_le_pow g le_rfl)
  rw [scale_inf_comap t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, int_102.Sub.comap_inf_1]
  exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans le)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))
theorem PrincipalPartBasis.sum_index_submodule (h : T.PrincipalPartBasis S) {B : T.Sub κ} (hB : T.PrincipalPartBasis B) :
    T.PrincipalPartBasis (S.sum_index_submodule B) ∧ T.exi_111 (S.sum_index_submodule B) = T.exi_111 S + T.exi_111 B := by
  refine ⟨⟨T.matrix_mem_closed S h.1 B hB.1, by rw [int_102.Sub.pow_sum_index]; exact int_102.Sub.sum_index_submodule_mono h.2.1 hB.2.1, fun t ht => ?_⟩, ?_⟩
  · rw [int_102.Sub.pow_sum_index, scale_sum_index t origin_mem_unit_cone_1 origin_mem_unit_cone_1, int_102.Sub.sum_index_submodule_inf, h.2.2 t ht, hB.2.2 t ht, scale_sum_index t h.1 hB.1]
  · rw [exi_111, int_102.Sub.pow_sum_index, scale_sum_index 1 origin_mem_unit_cone_1 origin_mem_unit_cone_1, T.relative_sum_index, ENNReal.toReal_add
      (rel_pow_ne_top h.2.1 zero_le_one) (rel_pow_ne_top hB.2.1 zero_le_one), exi_111, exi_111]
theorem PrincipalPartBasis.eq_of_le_of_coatom (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (le : S ≤ S') (e : T.exi_111 S' ≤ T.exi_111 S) : S = S' := by
  refine le_antisymm le (le_of_forall_le_sup h'.1 h.1 fun φ => T.strict ?_)
  have := relative_add_of_le le φ
  rw [h'.measure_span_eq φ.cast_nonneg, h.measure_span_eq φ.cast_nonneg] at this
  have key : T.rel S' (T.exists_group_factorization φ S) + ENNReal.ofReal (φ * T.exi_111 S) ≤ 0 + ENNReal.ofReal (φ * T.exi_111 S) := by
    rw [zero_add, ← this]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e φ.cast_nonneg)
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key)
theorem PrincipalPartBasis.rel_transform_eq (h : T.PrincipalPartBasis S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic t S) = ENNReal.ofReal (t * T.exi_111 S) := principal_part_measure_formula h ht
private theorem PrincipalPartBasis.relative_measure_principal_part_basis (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.exists_group_factorization φ S') = ENNReal.ofReal (φ * (T.exi_111 S - T.exi_111 S')) := by
  have := relative_add_of_le le φ
  rw [h.measure_span_eq hφ, h'.measure_span_eq hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (rel_100 _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem PrincipalPartBasis.principal_basis_estimate (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.exists_group_factorization φ S') ≤ ENNReal.ofReal (φ * (T.exi_111 S - T.exi_111 (S ⊓ S'))) :=
  (T.rel_antitone_right_1 S (sup_le_sup_right inf_le_right _)).trans_eq (h.relative_measure_principal_part_basis (h.log_quadratic_bound h') inf_le_left hφ)

private theorem tendsto_factorization_zero (hS : S ∈ T.C ι) :
    T.subobject_family_condition (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S) (T.exists_nsmul_mem_lattice_span S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.exists_nsmul_mem_lattice_span S) (T.exists_group_factorization φ (T.o.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S))) atTop (𝓝 0) :=
  exists_range_limit (fun _ => (T.C ι).inf_mem origin_mem_unit_cone_1 (T.iterate_mem_ratio_closure _ S hS))
    (fun _ _ st => inf_le_inf_left _ (span_power_bound_antitone_1 (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) origin_mem_unit_cone_1
    fun _ => inf_le_left
private theorem rel_lattice_span_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.exists_nsmul_mem_lattice_span S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ S) := by
  have lim := ((tendsto_factorization_zero hS).2 φ).add ((tendsto_relation_of_nonneg hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e : Tendsto (fun _ : ℝ≥0 => T.rel (T.exists_nsmul_mem_lattice_span S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))) atTop (𝓝 (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ S))) :=
    lim.congr fun t => by
      simp only [Function.comp_apply, id, filtration_inf_bound hS]
      exact (relative_add_of_le ((tendsto_factorization_zero hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem lattice_span_recovery (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.exi_111 (T.exists_nsmul_mem_lattice_span S) = lie_representation_of_adjoint_generation T S := by
  rw [exi_111, rel_lattice_span_eq hS ho zero_le_one, lie_representation_of_adjoint_generation]
theorem principal_part_basis_limit (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.PrincipalPartBasis (T.exists_nsmul_mem_lattice_span S) ∧ S ≤ T.exists_nsmul_mem_lattice_span S ∧
    Tendsto (fun φ => T.exists_monic_annihilator_of_commute S φ / φ) atTop (𝓝 (T.exi_111 (T.exists_nsmul_mem_lattice_span S))) := by
  have sp := (tendsto_factorization_zero hS).1
  have le : S ≤ T.exists_nsmul_mem_lattice_span S := (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, zero_stage_eq_self hS]))
  refine ⟨principal_part_basis_of_linear sp.1 (sp.2.2 _ origin_mem_unit_cone_1 fun _ ⟨_, e⟩ => e ▸ inf_le_left) (r := lie_representation_of_adjoint_generation T S) fun φ hφ => ?_, le, ?_⟩
  · rw [exists_monic_annihilator_of_commute, rel_lattice_span_eq hS ho hφ, measure_scaled_span hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (adjoint_generation_nonneg S))]
  · rw [lattice_span_recovery hS ho]
    exact tendsto_annihilator_ratio hS ho
theorem saturation_le_prime (hS : S ∈ T.C ι) (h' : T.PrincipalPartBasis S') (le : S ≤ S') : T.exists_nsmul_mem_lattice_span S ≤ S' := by
  refine (tendsto_factorization_zero hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem origin_mem_unit_cone_1 (T.iterate_mem_ratio_closure (-t) S' h'.1)
  refine (inf_le_inf_left _ ((transform_le_transform_iff _ hS h'.1).2 le)).trans ((transform_le_transform_iff t hX h'.1).1 ?_)
  rw [shift_inf t origin_mem_unit_cone_1 (T.iterate_mem_ratio_closure _ S' h'.1), ← matrix_pow_prod_add_single _ _ h'.1, add_neg_cancel, zero_stage_eq_self h'.1, inf_comm,
    h'.2.2 t t.2]
theorem lattice_span_inf_1 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.exists_nsmul_mem_lattice_span (S ⊓ S') = T.exists_nsmul_mem_lattice_span S ⊓ T.exists_nsmul_mem_lattice_span S' := by
  have hi := (T.C ι).inf_mem hS hS'
  have p := (principal_part_basis_limit hS ho).1.log_quadratic_bound (principal_part_basis_limit hS' ho').1
  have hs : T.exists_nsmul_mem_lattice_span S ⊔ T.exists_nsmul_mem_lattice_span S' ∈ T.C ι := (T.C ι).sup_mem (principal_part_basis_limit hS ho).1.1 (principal_part_basis_limit hS' ho').1.1
  have zero_free_polydisc_iff_ring_bifiltration := principal_part_basis_limit hi (inf_le_left.trans ho)
  refine zero_free_polydisc_iff_ring_bifiltration.1.eq_of_le_of_coatom p ?_ ?_
  · exact le_inf (saturation_le_prime hi (principal_part_basis_limit hS ho).1 (inf_le_left.trans (principal_part_basis_limit hS ho).2.1))
      (saturation_le_prime hi (principal_part_basis_limit hS' ho').1 (inf_le_right.trans (principal_part_basis_limit hS' ho').2.1))
  · have := lie_representation_add (principal_part_basis_limit hS ho).1.1 (principal_part_basis_limit hS ho).1.2.1 (principal_part_basis_limit hS' ho').1.1 (principal_part_basis_limit hS' ho').1.2.1
    have m := adjoint_generation_mono ((T.C ι).sup_mem hS hS') hs (sup_le (principal_part_basis_limit hS ho).1.2.1 (principal_part_basis_limit hS' ho').1.2.1)
      (sup_le_sup (principal_part_basis_limit hS ho).2.1 (principal_part_basis_limit hS' ho').2.1)
    have := lie_representation_add hS ho hS' ho'
    rw [← minor_invariant_eq (principal_part_basis_limit hS ho).1, ← minor_invariant_eq (principal_part_basis_limit hS' ho').1, lattice_span_recovery hS ho, lattice_span_recovery hS' ho'] at *
    rw [minor_invariant_eq p, lattice_span_recovery hi (inf_le_left.trans ho)]
    linarith
theorem lattice_span_map (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.exists_nsmul_mem_lattice_span ((T.exists_nsmul_mem_lattice_span S).map g) = T.exists_nsmul_mem_lattice_span (S.map g) := by
  have p := principal_part_basis_limit hS ho
  have hm := T.matrix_mem_1 g _ p.1.1
  have hm' := principal_part_basis_limit hm (map_le_pow_of_le_pow g p.1.2.1)
  have hn := principal_part_basis_limit (T.matrix_mem_1 g S hS) (map_le_pow_of_le_pow g ho)
  refine (hn.1.eq_of_le_of_coatom hm'.1 (saturation_le_prime (T.matrix_mem_1 g S hS) hm'.1 ((int_102.Sub.map_monomial_1 g p.2.1).trans hm'.2.1)) ?_).symm
  have k := inf_matrix_preimage_bot_mem g hS
  have k' := inf_matrix_preimage_bot_mem g p.1.1
  have a := lie_representation_inf_kernel g hS ho
  have b := lie_representation_inf_kernel g p.1.1 p.1.2.1
  have := adjoint_generation_mono k k' (inf_le_left.trans p.1.2.1) (inf_le_inf_right _ p.2.1)
  rw [lattice_span_recovery hm (map_le_pow_of_le_pow g p.1.2.1), lattice_span_recovery (T.matrix_mem_1 g S hS) (map_le_pow_of_le_pow g ho)]
  rw [← minor_invariant_eq p.1, lattice_span_recovery hS ho] at b
  linarith
theorem lattice_span_inf (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.exi_111 (T.exists_nsmul_mem_lattice_span S) = T.exi_111 (T.exists_nsmul_mem_lattice_span (S.map g)) + T.exi_111 (T.exists_nsmul_mem_lattice_span (S ⊓ int_102.Sub.exi_108 g ⊥)) := by
  rw [lattice_span_recovery hS ho, lattice_span_recovery (T.matrix_mem_1 g S hS) (map_le_pow_of_le_pow g ho), lattice_span_recovery (inf_matrix_preimage_bot_mem g hS) (inf_le_left.trans ho),
    lie_representation_inf_kernel g hS ho]
theorem lattice_span_rank_add (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.exi_111 (T.exists_nsmul_mem_lattice_span (S ⊔ S')) + T.exi_111 (T.exists_nsmul_mem_lattice_span (S ⊓ S')) = T.exi_111 (T.exists_nsmul_mem_lattice_span S) + T.exi_111 (T.exists_nsmul_mem_lattice_span S') := by
  rw [lattice_span_recovery ((T.C ι).sup_mem hS hS') (sup_le ho ho'), lattice_span_recovery ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    lattice_span_recovery hS ho, lattice_span_recovery hS' ho', lie_representation_add hS ho hS' ho']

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
  obtain ⟨N, hN, lub⟩ := exists_lub_mem_of_bounded (G := Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.iterate_mem_ratio_closure _ _ (hA c).1) ⟨b, congrArg (fun X => T.exists_uniform_valuation_bound_of_is_algebraic (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.matrix_card_le ι hN) lub.1)) ▸ lub
end Closed_1

end Ari_102
