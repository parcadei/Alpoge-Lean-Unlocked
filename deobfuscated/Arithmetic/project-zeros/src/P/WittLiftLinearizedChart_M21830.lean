module

public import P.SignedLevelRealization_M88912
public import P.ValCongrOfEqOnSupport_M58202
public import P.ExistsHomogeneousOfBoundedPolynomial_M96762
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.AevalPreservesCongruence_M00706
public import P.DisjointAverageNormDistBounds_M28661
public import P.DistLeOfRareResidueError_M07926
public import P.CompareLocalMeasureProfiles_M75316
public import P.ExistsUniformTraceBound_M27058
public import P.ExistsResidueSpecialization_M85227
public import P.ExistsLipschitzRemainder_M12605

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace prime_congruence_bound

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

theorem witt_lift_linearized_chart {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) (h : configuration_permutation_subgroup) (a : ℕ) :
    (signed_level_realization R h 1 a).up = h • S.blo_106 (recursive_weight_bound U) lam (Function.Embedding.refl ℕ) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have one : induced_element_map (R.X.act.action_measure_preserving 1) (R.X.padic_value_prime_zpow a).up = (R.X.padic_value_prime_zpow a).up := Mri_100.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← EquivariantPrimeFamily.padic_value_prime_zpow_up, ← one]
  exact Mri_100.ext (funext fun _ => rfl)

theorem witt_lift_unit_fiber {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) (h : configuration_permutation_subgroup) (a : ℕ) :
    (signed_level_realization R h 1 a).exi_145 = h • S.blo_106 (recursive_weight_bound U) lam (Function.Embedding.refl ℕ) (hyp (1 : fib_100 p m) a) := by
  have one : induced_element_map (R.X.act.action_measure_preserving 1) (R.X.padic_value_prime_zpow a).exi_145 = (R.X.padic_value_prime_zpow a).exi_145 := Mri_100.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (hyp_satisfies_condition 1 a)), ← EquivariantPrimeFamily.prime_power_component_eq_zeta, ← one]
  exact Mri_100.ext (funext fun _ => rfl)

theorem theta_weighted_submodule_bound [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι a} (S.blo_106 γ lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
  rw [S.submodule_constructions_eq_of_fg (Submodule.fg_span_singleton _)]
  refine (S.prime_profile_mem_and_norm_sq hγ (Submodule.fg_span_singleton _)).2.1.supported_on_of_depends_on fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show exists_valuation_comparison_family ι v.1 ω = exists_valuation_comparison_family ι v.1 ω'
  rw [← hc, exists_valuation_comparison_family, PrimeLocalAnalysis.gram_form_smul]
  exact congrArg (c * ·) (depends_on_of_index_mem (Finset.mem_singleton_self _) e)

theorem exists_finite_move_support {X : Type} [MulAction PrimeLocalAnalysis.residue_coordinate_space X] {y : X} {n : prime_measure_index} (hy : PrimeLocalAnalysis.supported_on_variables {n} y)
    (σ : Equiv.Perm prime_measure_index) (g : PrimeLocalAnalysis.residue_coordinate_space)
    (hg : ∀ I : Finset prime_measure_index, RelationTerm.move g.1 (exists_integral_tuple_of_valuation_bound I) = exists_integral_tuple_of_valuation_bound (I.image σ) ∧
      RelationTerm.move g.1 (exists_common_exceptional_integer I) = exists_common_exceptional_integer (I.image σ)) :
    PrimeLocalAnalysis.supported_on_variables {σ n} (g • y) := by
  have hB : (PrimeLocalAnalysis.FilteredNilpotentGenerators.mk g {n}).power_series_evaluation_condition (g • y) := by
    show PrimeLocalAnalysis.supported_on_variables {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (PrimeLocalAnalysis.FilteredNilpotentGenerators.relation_congr (B := ⟨g, {n}⟩) (B' := PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [PrimeLocalAnalysis.FilteredNilpotentGenerators.power_series_evaluation_condition, PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices] using this
  · show RelationTerm.move g.1 (exists_integral_tuple_of_valuation_bound {n}) = RelationTerm.move (1 : PrimeLocalAnalysis.residue_coordinate_space).1 (exists_integral_tuple_of_valuation_bound {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show RelationTerm.move g.1 (exists_common_exceptional_integer {n}) = RelationTerm.move (1 : PrimeLocalAnalysis.residue_coordinate_space).1 (exists_common_exceptional_integer {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end prime_congruence_bound

open prime_congruence_bound in
theorem prime_congruence_estimate : prime_congruence_bound := by
  intro cs matrix_map_mul_1 integer_matrix_certificate_spec tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' int_109 hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1)) := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)
  obtain ⟨I, hI⟩ := (equivariant_action_of_compatibility m Z).2
  obtain ⟨I', hI'⟩ := (equivariant_action_of_compatibility m Z').2
  set M := (I ∪ I').sup (fun n : prime_measure_index => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have nonproportional_of_distinct_unit_residues : ∀ b, PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : prime_measure_index => n.2) hb
    simp only [PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (split_two_indices A) F
  have eq_zero_of_image_eq_zero_1 : Function.Injective t := by
    have low : ∀ x, split_two_indices A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((split_two_indices A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := split_two_indices (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : prime_measure_index → prime_measure_index := fun n => (n.1, τ n.2)
  let I₀ : Finset prime_measure_index := Finset.univ.image fun k => PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [eq_zero_of_image_eq_zero_1 this]
  obtain ⟨σ, S₀, keep, h_loc_25158, fix⟩ := FiniteCounting_2.exists_finite_support_extension I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c k)) = PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (t k) := fun k => by
    rw [h_loc_25158 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, mat_109⟩ := move_eq_image_of_perm σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : PrimeLocalAnalysis.residue_coordinate_space := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, PrimeLocalAnalysis.prime_power_lift_condition_reindex π (E (c k)) = E (t k) := fun k => by
    funext ω
    show exists_valuation_comparison_family ι (lie_preservation_equations (c k)) (g₀.symm ω) = exists_valuation_comparison_family ι (lie_preservation_equations (t k)) ω
    simp only [exists_valuation_comparison_family, lie_preservation_equations, PrimeLocalAnalysis.gram_single_eq]
    show (((g₀.symm ω (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have h_loc_6158 : ∀ {J : Finset prime_measure_index} {g : PrimeLocalAnalysis.residue_coordinate_space}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, PrimeLocalAnalysis.prime_power_lift_condition_reindex g (V b) = V b := fun blo_104 sub b =>
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on blo_104 (Finset.disjoint_singleton_right.2 fun h => nonproportional_of_distinct_unit_residues b (sub h))
      (depends_on_of_index_mem (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1))), PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Y α ω) →
      (∀ b, PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y) (V b) = V b) →
      ∀ k, PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y) (PrimeLocalAnalysis.prime_power_lift_condition_reindex π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have eventually_norm_sub_fderiv_le_second_variable : ∀ (Y : A → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1))), PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Y α ω) →
      (∀ b, PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y) (V b) = V b) → PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (PrimeLocalAnalysis.ResidueLinearAlgebra.siegel_uniformization_torsion_orbit_sum ι (1 : fib_100 p m) c).prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1))) (hY : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Y α ω))
      (hc : ∀ b, PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y) (V b) = V b) (b : B),
      level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) (theta_residue_matrix R) (Sum.elim Y V) (.inr b)
        (signed_level_realization R (equivariant_action_of_compatibility m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨integer_matrix_certificate_spec p W D S U lam m hU hUI ok R (Sum.elim Y V) (equivariant_action_of_compatibility m Y * π) 1 (.inr b) (eventually_norm_sub_fderiv_le_second_variable Y hY hc) rfl (one_action_eq _)
             (carry Y hY hc),
      tm cs matrix_map_mul_1 p W D S U lam m hU hUI ok R (Sum.elim Y V) (equivariant_action_of_compatibility m Y * π) 1 (.inr b) (eventually_norm_sub_fderiv_le_second_variable Y hY hc) rfl (one_action_eq _)
        (carry Y hY hc)⟩
  have hV := h_loc_6158 hI Finset.subset_union_left
  have hV' := h_loc_6158 hI' Finset.subset_union_right
  refine ⟨V, eventually_norm_sub_fderiv_le_second_variable Z int_109 hV, eventually_norm_sub_fderiv_le_second_variable Z' hZ' hV', fun b => ⟨_, level Z int_109 hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset prime_measure_index} {g : PrimeLocalAnalysis.residue_coordinate_space}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      PrimeLocalAnalysis.supported_on_variables {PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g blo_104 sub y hy
    rw [mul_smul]
    refine exists_finite_move_support hy σ π mat_109 g J blo_104 (Finset.disjoint_singleton_left.2 fun h => nonproportional_of_distinct_unit_residues b (sub ?_))
    rw [hσ] at h
    exact h
  have up := theta_weighted_submodule_bound S ok.pf lam ι m (c (.inr b))
  have exi_145 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine Sig_100.ext ?_ ?_
  · rw [witt_lift_linearized_chart, witt_lift_linearized_chart, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [witt_lift_unit_fiber, witt_lift_unit_fiber, move hI Finset.subset_union_left exi_145, move hI' Finset.subset_union_right exi_145]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
