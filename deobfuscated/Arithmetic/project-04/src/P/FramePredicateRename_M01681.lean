module

public import P.EvalWeightedHomogeneousScale_M73749
import P.FrameMatrixCongr_M99147
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteRenaming

theorem move_exceptional_integer_1 (I : Finset prime_measure_index) : ∃ (I' : Finset prime_measure_index) (g : configuration_permutation_subgroup prime_measure_index), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (exists_integral_tuple_of_valuation_bound I).move g.1 = exists_integral_tuple_of_valuation_bound I' ∧ (exists_common_exceptional_integer I).move g.1 = exists_common_exceptional_integer I' := by
  obtain ⟨σ, size, -, scaled_box_comparison, fix⟩ := exists_negating_reindexing I ∅
  obtain ⟨g, hg, -, move⟩ := move_eq_image_of_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, scaled_box_comparison.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N}

private theorem frame_predicate_rename {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (p : local_residue_space N → Prop) :
    complex_function_condition_2.thi_100 (fun a => p (g (exists_countable_compatible_extension I a))) = complex_function_condition_2.thi_100 fun a => p (exists_countable_compatible_extension I a) := by
  classical
  let e : ((n : I) → Fin (SizedAtLeastTwo.size (n : N))) → (n : I) → Fin (SizedAtLeastTwo.size (n : N)) :=
    fun a n => g (exists_countable_compatible_extension I a) n
  have comm : ∀ a, exists_countable_compatible_extension I (e a) = g (exists_countable_compatible_extension I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [exists_countable_compatible_extension, hn, e]
    · rw [coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg.1 _) n hn]
      simp [exists_countable_compatible_extension, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [exists_countable_compatible_extension] using this
  unfold complex_function_condition_2.thi_100
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem function_pair_distribution {α β : Type} (f : local_residue_space N → α) (f' : local_residue_space N → β)
    (h : exists_uniform_residue_bound I (Setoid.ker f ⊓ Setoid.ker f') = exists_uniform_residue_bound I (Setoid.ker f) + exists_uniform_residue_bound I (Setoid.ker f')) (a : α) (b : β) :
    complex_function_condition_2.thi_100 (fun c => (f (exists_countable_compatible_extension I c), f' (exists_countable_compatible_extension I c)) = (a, b)) =
      complex_function_condition_2.thi_100 (fun c => f (exists_countable_compatible_extension I c) = a) * complex_function_condition_2.thi_100 fun c => f' (exists_countable_compatible_extension I c) = b := by
  have ker : ∀ {γ : Type} (k : local_residue_space N → γ), exists_uniform_residue_bound I (Setoid.ker k) = complex_function_condition_2.H fun c => k (exists_countable_compatible_extension I c) := fun k =>
    (quotient_entropy_eq I _).trans (complex_function_condition_2.entropy_eq_of_same_fibers fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using complex_function_condition_2.joint_mass_eq_product h a b

theorem moved_residue_bound_add {Y Y' : RelationTerm N} (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I) {g : Equiv.Perm (local_residue_space N)}
    (hg : Renaming g I) (h : exists_uniform_residue_bound I (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I Y')
    (h' : exists_uniform_residue_bound I (Y ⊓ Y'.move g) = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.move_preserves_residue_bound hY').1
  obtain ⟨k, hk, e⟩ := exists_disjoint_reindexing I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := function_pair_distribution (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have exists_bounded_block_normal_form := function_pair_distribution (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show complex_function_condition_2.thi_100 (fun c => Quotient.mk Y' (g.symm (exists_countable_compatible_extension I c)) = b) = _ from
        frame_predicate_rename hg.exi_104 fun ω => Quotient.mk Y' ω = b, ← law, complex_function_condition_2.thi_100, complex_function_condition_2.thi_100,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at exists_bounded_block_normal_form
      unfold residue_fiber_card
      convert exists_bounded_block_normal_form.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [coefficient_order_condition.move_iff_1, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [coefficient_order_condition.move_iff_1, coefficient_order_condition.move_iff_1, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem exists_disjoint_moved_supports {I : Finset prime_measure_index} {Y Y' : RelationTerm prime_measure_index} (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I)
    (h : exists_uniform_residue_bound I (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I Y') :
    ∃ (k : configuration_permutation_subgroup prime_measure_index) (I' : Finset prime_measure_index), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).power_series_evaluation_condition I' := by
  obtain ⟨I', g, hd, hg, h_arg_11133, -⟩ := move_exceptional_integer_1 I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).power_series_evaluation_condition I' := h_arg_11133.ge.trans ((RelationTerm.move_le_move_iff _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := moved_residue_bound_add ((coefficient_order_condition.finite_index_bound_antitone left).trans hY)
    ((coefficient_order_condition.finite_index_bound_antitone left).trans hY') hg
    (by rw [residue_bound_eq_of_evaluation left (le_inf hY hY'), residue_bound_eq_of_evaluation left hY, residue_bound_eq_of_evaluation left hY', h])
    (by rw [residue_bound_union_inf hd hY on, residue_bound_eq_of_evaluation left hY, residue_bound_eq_of_evaluation Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end Ari_102.FiniteRenaming
