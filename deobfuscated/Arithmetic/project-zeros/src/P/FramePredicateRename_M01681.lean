module
public import P.EvalWeightedHomogeneousScale_M73749
import P.FrameMatrixCongr_M99147
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteRenaming

theorem move_exceptional_integer_1 (I : Finset prime_measure_index) : ∃ (I' : Finset prime_measure_index) (g : configuration_permutation_subgroup prime_measure_index), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (exists_integral_tuple_of_valuation_bound I).move g.1 = exists_integral_tuple_of_valuation_bound I' ∧ (exists_common_exceptional_integer I).move g.1 = exists_common_exceptional_integer I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := exists_negating_reindexing I I
  obtain ⟨g, hg, -, hm⟩ := move_eq_image_of_perm σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N}

private theorem frame_predicate_rename {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (p : local_residue_space N → Prop) :
    complex_function_condition_2.thi_100 (fun a => p (g (exists_countable_compatible_extension I a))) = complex_function_condition_2.thi_100 fun a => p (exists_countable_compatible_extension I a) := by
  classical
  have key : ∀ a, g (exists_countable_compatible_extension I a) = exists_countable_compatible_extension I fun n => g (exists_countable_compatible_extension I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I
    · simp [exists_countable_compatible_extension, hn]
    · rw [coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg.1 _) n hn]; simp [exists_countable_compatible_extension, hn]
  have inj : Function.Injective fun a (n : I) => g (exists_countable_compatible_extension I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (exists_countable_compatible_extension I) e).trans (key b).symm))
    funext n; simpa [exists_countable_compatible_extension, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (exists_countable_compatible_extension I a) = exists_countable_compatible_extension I (e a) from key, complex_function_condition_2.thi_100]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem function_pair_distribution {α β : Type} (f : local_residue_space N → α) (f' : local_residue_space N → β)
    (h : exists_uniform_residue_bound I (Setoid.ker f ⊓ Setoid.ker f') = exists_uniform_residue_bound I (Setoid.ker f) + exists_uniform_residue_bound I (Setoid.ker f')) (a : α) (b : β) :
    complex_function_condition_2.thi_100 (fun c => (f (exists_countable_compatible_extension I c), f' (exists_countable_compatible_extension I c)) = (a, b)) =
      complex_function_condition_2.thi_100 (fun c => f (exists_countable_compatible_extension I c) = a) * complex_function_condition_2.thi_100 fun c => f' (exists_countable_compatible_extension I c) = b := by
  have hH : ∀ {γ : Type} (u : local_residue_space N → γ), exists_uniform_residue_bound I (Setoid.ker u) = complex_function_condition_2.H fun c => u (exists_countable_compatible_extension I c) :=
    fun u => (quotient_entropy_eq I _).trans (complex_function_condition_2.entropy_eq_of_same_fibers fun x y =>
      (Quotient.eq (r := Setoid.ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show Setoid.ker (fun c => (f c, f' c)) = Setoid.ker f ⊓ Setoid.ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using complex_function_condition_2.joint_mass_eq_product (by rw [← hp, ← hH, ← hH, h]) a b

theorem moved_residue_bound_add {Y Y' : RelationTerm N} (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I) {g : Equiv.Perm (local_residue_space N)}
    (hg : Renaming g I) (h : exists_uniform_residue_bound I (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I Y')
    (h' : exists_uniform_residue_bound I (Y ⊓ Y'.move g) = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  have mv : ∀ (S : RelationTerm N) (p : Equiv.Perm (local_residue_space N)),
      Setoid.ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := exists_disjoint_reindexing I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound ((hg.move_preserves_residue_bound hY').1 e))) fun ⟨u, v⟩ => by
      have e1 := function_pair_distribution (Quotient.mk Y) (Quotient.mk Y') (by rwa [Setoid.ker_mk_eq, Setoid.ker_mk_eq]) u v
      have e2 := function_pair_distribution (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω)) (by rwa [Setoid.ker_mk_eq, mv]) u v
      have spe_100 := frame_predicate_rename (g := g.symm) hg.exi_104 fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 spe_100
      rw [← spe_100, ← e2] at e1
      unfold complex_function_condition_2.thi_100 at e1
      exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 e1
  have e := fun a => Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← mv, ← funext fun a => (e a).1, Setoid.ker_mk_eq]
  · rw [← mv, ← mv, ← funext fun a => (e a).2]

theorem exists_disjoint_moved_supports {I : Finset prime_measure_index} {Y Y' : RelationTerm prime_measure_index} (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I)
    (h : exists_uniform_residue_bound I (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I Y') :
    ∃ (k : configuration_permutation_subgroup prime_measure_index) (I' : Finset prime_measure_index), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).power_series_evaluation_condition I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := move_exceptional_integer_1 I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have blo_104 : ∀ {Z : RelationTerm prime_measure_index}, Z.power_series_evaluation_condition I → Z.power_series_evaluation_condition (I ∪ I') := fun int_109 => (coefficient_order_condition.finite_index_bound_antitone sub).trans int_109
  have h_loc_8392 : (Y'.move g.1).power_series_evaluation_condition I' := (hf ▸ (RelationTerm.move_le_move_iff g.1).2 hY' : exists_integral_tuple_of_valuation_bound I' ≤ _)
  obtain ⟨k, hk, h_loc_23163, h_le_6951⟩ := moved_residue_bound_add (blo_104 hY) (blo_104 hY') hg
    (by rw [residue_bound_eq_of_evaluation sub (le_inf hY hY'), residue_bound_eq_of_evaluation sub hY, residue_bound_eq_of_evaluation sub hY', h])
    (by rw [residue_bound_union_inf hd hY h_loc_8392, residue_bound_eq_of_evaluation sub hY,
      residue_bound_eq_of_evaluation Finset.subset_union_right h_loc_8392])
  exact ⟨⟨k, _, hk⟩, I', hd, h_loc_23163, h_le_6951 ▸ h_loc_8392⟩

end Ari_102.FiniteRenaming
