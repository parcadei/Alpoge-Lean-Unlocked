module

public import P.CompactChartDensityGluing_M21712
import P.PairedIntegralsEqDiagonal_M88680

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 PrimeModularArithmetic_1
set_option warn.classDefReducibility false
universe u

namespace Closed_1

structure GradedCoefficientSystem (T : Closed_1) (K : Type) [Field K] where
  M : Fin_101.{0} K
  mass : M.paired_integrals_eq_diagonal = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  measure_eq_minor_rank : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → Fin_101.eta_100 (M := M) (ρ S) = T.exi_111 S
  rho_factorization_eq : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.exists_group_factorization 1 S) = ρ S
  bounded_pair_condition : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  integer_matrix_condition_1 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (cast_int_matrix K t)
  integer_matrix_action_1 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.exists_group_factorization 1 S ⊓ (T.exists_group_factorization 1 B).exi_108 t) = ρ S ⊓ (ρ B).exi_108 (cast_int_matrix K t)
  bounded_pair_condition_2 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ,
    B ≤ T.o.pow κ →
    ρ (S.sum_index_submodule B) = ((ρ S).sum_index_submodule (ρ B) : M.Sub (ι ⊕ κ))

section h_arg_7327
variable {T : Closed_1} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def exists_multiple_of_eigenvalue_mem (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.exists_group_factorization 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem above_lift_eq_factorization (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (exists_multiple_of_eigenvalue_mem l S) = T.exists_group_factorization 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.exists_group_factorization 1 S)).2 ⟨one_action_mem hS, le_sup_right, pointed_comparison_of_columns_1 ho⟩
  have e : sSup {Y | l.above Y ≤ T.exists_group_factorization 1 S} = X :=
    le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 ((show l.above Y ≤ _ from hY).trans hX.ge))
      (le_sSup hX.le)
  exact (congrArg l.above e).trans hX
private def graded_system_of_lift (l : Lift T K) : T.GradedCoefficientSystem K where
  M := l.M
  mass := l.paired_integrals_eq_diagonal
  ρ := exists_multiple_of_eigenvalue_mem l
  surj B := ⟨l.above B, l.pow_mul_mem_of_span_mul_le B, l.matrix_image_le_power B,
    l.above.injective ((above_lift_eq_factorization l (l.pow_mul_mem_of_span_mul_le B) (l.matrix_image_le_power B)).trans (factorization_one_eq_self (l.mul_lower_le_error B)))⟩
  measure_eq_minor_rank S hS ho := by rw [l.eta_100, above_lift_eq_factorization l hS ho, exi_111, exists_group_factorization, T.rel_sup_right_1, exi_111]
  rho_factorization_eq S hS ho := l.above.injective <| by
    rw [above_lift_eq_factorization l (one_action_mem hS) (pointed_comparison_of_columns_1 ho), above_lift_eq_factorization l hS ho]
    exact factorization_one_eq_self le_sup_right
  bounded_pair_condition {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above_lift_eq_factorization l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.transfer_sup_1, above_lift_eq_factorization l hS ho,
      above_lift_eq_factorization l hS' ho']
    exact sup_sup_distrib_right _ _ _
  integer_matrix_condition_1 t S hS ho := l.above.injective <| by
    rw [above_lift_eq_factorization l (T.matrix_mem_1 t S hS) (map_le_pow_of_le_pow t ho), l.map, above_lift_eq_factorization l hS ho, exists_group_factorization, exists_group_factorization,
      int_102.Sub.subspace_correspondence_map_sup,
      sup_assoc, sup_eq_right.2 (map_low_le t)]
  integer_matrix_action_1 t S hS ho B hB ho' := l.above.injective <| by
    rw [above_lift_eq_factorization l (T.subspace_correspondence_inf_matrix t _ (one_action_mem hS) _ (one_action_mem hB)) (inf_le_of_left_le (pointed_comparison_of_columns_1 ho)),
      l.map_inf_of_injective, l.comap, above_lift_eq_factorization l hS ho, above_lift_eq_factorization l hB ho', ← inf_assoc,
      inf_eq_left.2 (inf_le_of_left_le (pointed_comparison_of_columns_1 ho))]
    exact factorization_one_eq_self (le_inf le_sup_right (int_102.Sub.map_le_iff_le_comap_2.1 ((map_low_le t).trans le_sup_right)))
  bounded_pair_condition_2 S hS ho B hB ho' := l.above.injective <| by
    rw [above_lift_eq_factorization l (T.matrix_mem_closed S hS B hB) (sum_index_le_pow ho ho'), l.above_sum_submodule, above_lift_eq_factorization l hS ho,
      above_lift_eq_factorization l hB ho', exists_group_factorization, exists_group_factorization, exists_group_factorization, int_102.Sub.sum_index_submodule_sup, ← exists_phase_of_lattice_shift]
end h_arg_7327

theorem exists_rational_graded_system (T : Closed_1) (h : T.homogeneous_degree_condition) : Nonempty (T.GradedCoefficientSystem ℚ) :=
  (exists_rational_lift h).map graded_system_of_lift
theorem nonempty_graded_system_mod_prime (T : Closed_1) (P : ℕ) [Fact P.Prime] (h : T.matrix_measure_condition P) :
    Nonempty (T.GradedCoefficientSystem (ZMod P)) :=
  (exists_prime_field_lift P h).map graded_system_of_lift
namespace GradedCoefficientSystem
variable {T : Closed_1} {K : Type} [Field K] (r : T.GradedCoefficientSystem K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rho_power_eq_top : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, hS, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_le_iff.1 (e.ge.trans (r.ρ.monotone hS))
theorem relation_image_eq {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.exists_group_factorization 1 S') := by
  have e : T.rel (S ⊔ T.exists_group_factorization 1 S') (low T ι) =
      T.rel S (T.exists_group_factorization 1 S') + T.rel (T.exists_group_factorization 1 S') (low T ι) := by
    rw [T.rel_add (B := T.exists_group_factorization 1 S') le_sup_right le_sup_right, T.rel_sup_right_1]
  have fin := relative_value_ne_top (sup_le ho (pointed_comparison_of_columns_1 ho'))
  rw [e, ENNReal.add_ne_top] at fin
  have l1 := r.measure_eq_minor_rank _ ((T.C ι).sup_mem hS hS') (sup_le ho ho')
  rw [r.bounded_pair_condition S hS ho S' hS' ho'] at l1
  rw [exists_group_factorization] at e fin ⊢
  rw [← ENNReal.toReal_eq_toReal_iff' (Fin_101.rel_ne_top_of_generic_fiberwise _ _) fin.1, Fin_101.rel_to_real_eq_sub,
    Con_101.rel_eq_val_sup_sub,
    Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, l1, r.measure_eq_minor_rank S' hS' ho', exi_111, exi_111, ← T.rel_sup_right_1 S',
    ← T.rel_sup_right_1 (S ⊔ S'),
    sup_assoc, e, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_right]
private theorem rho_bot : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  have h := r.measure_eq_minor_rank _ (T.bot_mem' ι) bot_le
  rw [bot_basis_and_rank.2, Fin_101.eta_100, ENNReal.toReal_eq_zero_iff] at h
  exact le_bot_iff.1 (r.M.strict (h.resolve_right (Fin_101.rel_ne_top_of_generic_fiberwise _ _)))
private theorem finite_sup_in_cone (s : Finset κ) (f : κ → T.Sub ι)
    (h : ∀ i, f i ∈ T.C ι ∧ f i ≤ T.o.pow ι) :
    r.ρ (s.sup f) = s.sup (r.ρ ∘ f) ∧ s.sup f ∈ T.C ι ∧ s.sup f ≤ T.o.pow ι := by
  classical
  refine Finset.induction_on s ?_ fun i s _ ih => ?_
  · rw [Finset.sup_empty, Finset.sup_empty]
    exact ⟨r.rho_bot, T.bot_mem' ι, bot_le⟩
  rw [Finset.sup_insert, Finset.sup_insert, r.bounded_pair_condition _ (h i).1 (h i).2 _ ih.2.1 ih.2.2, ih.1]
  exact ⟨rfl, (T.C ι).sup_mem (h i).1 ih.2.1, sup_le (h i).2 ih.2.2⟩
theorem specialized_block_unit_of_reduction (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit}
    (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (int_102.Sub.is_unit_of_specialized_block_matrix v V) = int_102.Sub.is_unit_of_specialized_block_matrix (cast_int_matrix K v) fun i => r.ρ (V i) := by
  exact (r.finite_sup_in_cone _ _ fun i => ⟨T.matrix_mem_1 _ _ (h i).1, map_le_pow_of_le_pow _ (h i).2⟩).1.trans
    (Finset.sup_congr rfl fun i _ => r.integer_matrix_condition_1 _ _ (h i).1 (h i).2)
section AdmissibleSubobjectAction
variable {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) (g : Γ) {S S' : T.Sub ι}

private theorem action_preserves_power_bound (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  a.o g ι ▸ (a.valuation_le_iff_inv_mul_mem_comap g hS origin_mem_unit_cone_1).2 ho
private theorem map_factorization_one (hS : S ∈ T.C ι) : a.app g (T.exists_group_factorization 1 S) = T.exists_group_factorization 1 (a.app g S) := by
  rw [exists_group_factorization, exists_group_factorization, a.sup g S hS _ (T.iterate_mem_ratio_closure 1 _ origin_mem_unit_cone_1), a.scaled_power_eq_sup]
private theorem rho_action_mono (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  refine r.M.strict ((r.relation_image_eq (a.mem g S hS) (action_preserves_power_bound a g hS ho) (a.mem g S' hS')
    (action_preserves_power_bound a g hS' ho')).trans
      (T.ree_100 (((a.valuation_le_iff_inv_mul_mem_comap g hS (one_action_mem hS')).2 ?_).trans_eq (map_factorization_one a g hS'))))
  exact T.strict ((r.relation_image_eq hS ho hS' ho').symm.trans (r.M.ree_100 h))
private def exists_prime_le_of_derivative_det_not_mem (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem descend_action_apply (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    r.exists_prime_le_of_derivative_det_not_mem a g (r.ρ S) = r.ρ (a.app g S) := by
  obtain ⟨h0, h_le_1001, e⟩ := (r.surj (r.ρ S)).choose_spec
  exact le_antisymm (r.rho_action_mono a g h0 h_le_1001 hS ho e.le) (r.rho_action_mono a g hS ho h0 h_le_1001 e.ge)
private theorem adjoin_descended_relation_eq_top : r.exists_prime_le_of_derivative_det_not_mem a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.rho_power_eq_top, r.descend_action_apply a g origin_mem_unit_cone_1 le_rfl, a.o]
private theorem descent_bot : r.exists_prime_le_of_derivative_det_not_mem a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.rho_bot, r.descend_action_apply a g (T.bot_mem' ι) bot_le, a.box_parametrization_bot]
private theorem descend_relation_sup (X Y : r.M.Sub ι) : r.exists_prime_le_of_derivative_det_not_mem a g (X ⊔ Y) = r.exists_prime_le_of_derivative_det_not_mem a g X ⊔ r.exists_prime_le_of_derivative_det_not_mem a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.bounded_pair_condition S hS ho S' hS' ho', r.descend_action_apply a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.descend_action_apply a g hS ho, r.descend_action_apply a g hS' ho', a.sup g S hS S' hS',
    r.bounded_pair_condition _ (a.mem g S hS) (action_preserves_power_bound a g hS ho) _ (a.mem g S' hS') (action_preserves_power_bound a g hS' ho')]
private theorem descent_map_int_matrix (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.exists_prime_le_of_derivative_det_not_mem a g (X.map (cast_int_matrix K t)) = (r.exists_prime_le_of_derivative_det_not_mem a g X).map (cast_int_matrix K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.integer_matrix_condition_1 t S hS ho, r.descend_action_apply a g (T.matrix_mem_1 t S hS) (map_le_pow_of_le_pow t ho), r.descend_action_apply a g hS ho,
    a.map g t S hS, r.integer_matrix_condition_1 t _ (a.mem g S hS) (action_preserves_power_bound a g hS ho)]
private theorem descend_inf_map (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.exists_prime_le_of_derivative_det_not_mem a g (X ⊓ Y.exi_108 (cast_int_matrix K t)) = r.exists_prime_le_of_derivative_det_not_mem a g X ⊓ (r.exists_prime_le_of_derivative_det_not_mem a g Y).exi_108 (cast_int_matrix K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.integer_matrix_action_1 t S hS ho B hB ho',
    r.descend_action_apply a g (T.subspace_correspondence_inf_matrix t _ (one_action_mem hS) _ (one_action_mem hB)) (inf_le_of_left_le (pointed_comparison_of_columns_1 ho)),
    r.descend_action_apply a g hS ho, r.descend_action_apply a g hB ho', a.subspace_correspondence_inf_matrix g t _ (one_action_mem hS) _ (one_action_mem hB),
    map_factorization_one a g hS, map_factorization_one a g hB,
    r.integer_matrix_action_1 t _ (a.mem g S hS) (action_preserves_power_bound a g hS ho) _ (a.mem g B hB) (action_preserves_power_bound a g hB ho')]
private theorem descend_relation_inf (X Y : r.M.Sub ι) : r.exists_prime_le_of_derivative_det_not_mem a g (X ⊓ Y) = r.exists_prime_le_of_derivative_det_not_mem a g X ⊓ r.exists_prime_le_of_derivative_det_not_mem a g Y := by
  classical
  have e : cast_int_matrix K (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have h := r.descend_inf_map a g 1 X Y
  rwa [e, int_102.Sub.comap_valuation_eq_one_iff_3, int_102.Sub.comap_valuation_eq_one_iff_3] at h
private theorem descent_preimage_int_matrix (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.exists_prime_le_of_derivative_det_not_mem a g (Y.exi_108 (cast_int_matrix K t)) = (r.exists_prime_le_of_derivative_det_not_mem a g Y).exi_108 (cast_int_matrix K t) := by
  simpa only [top_inf_eq, r.adjoin_descended_relation_eq_top] using r.descend_inf_map a g t ⊤ Y
end AdmissibleSubobjectAction

theorem base_preserving_action_on_lattice (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ]
    (a : T.AdmissibleSubobjectAction Γ) :
    ∃ b : int_102.AdmissibleSubobjectAction Γ r.M.toint_102,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), Fin_101.eta_100 (M := r.M) ((b.hom g).app ι B) = Fin_101.eta_100 B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
        (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {ι κ} (t : Matrix κ ι K), ∃ t' : Matrix κ ι ℤ, cast_int_matrix K t' = t := fun t =>
    ⟨fun i j => (hK (t i j)).choose, Matrix.ext fun i j => (hK (t i j)).choose_spec⟩
  let hom : Γ → r.M.toint_102.Hom r.M.toint_102 := fun g =>
    { app := fun ι _ =>
        { toFun := r.exists_prime_le_of_derivative_det_not_mem a g
          map_sup' := r.descend_relation_sup a g
          map_inf' := r.descend_relation_inf a g
          map_top' := r.adjoin_descended_relation_eq_top a g
          map_bot' := r.descent_bot a g }
      map_polynomial_action := fun t X => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.descent_map_int_matrix a g t' X
      matrix_identity_2 := fun t Y => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.descent_preimage_int_matrix a g t' Y }
  refine ⟨⟨hom, fun ι _ B => ?_, fun g h ι _ B => ?_⟩, fun g ι _ B => ?_,
    fun g ι _ S hS ho => r.descend_action_apply a g hS ho⟩
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    exact (r.descend_action_apply a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show r.exists_prime_le_of_derivative_det_not_mem a (g * h) (r.ρ S) = r.exists_prime_le_of_derivative_det_not_mem a g (r.exists_prime_le_of_derivative_det_not_mem a h (r.ρ S))
    rw [r.descend_action_apply a _ hS ho, r.descend_action_apply a h hS ho, r.descend_action_apply a g (a.mem h S hS) (action_preserves_power_bound a h hS ho),
      a.mul g h S hS]
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show Fin_101.eta_100 (r.exists_prime_le_of_derivative_det_not_mem a g (r.ρ S)) = _
    rw [r.descend_action_apply a g hS ho, r.measure_eq_minor_rank _ (a.mem g S hS) (action_preserves_power_bound a g hS ho), r.measure_eq_minor_rank S hS ho, exi_111, exi_111,
      ← a.rel g S hS _ (T.iterate_mem_ratio_closure 1 _ origin_mem_unit_cone_1), a.scaled_power_eq_sup]
end GradedCoefficientSystem
end Closed_1

end Ari_102
