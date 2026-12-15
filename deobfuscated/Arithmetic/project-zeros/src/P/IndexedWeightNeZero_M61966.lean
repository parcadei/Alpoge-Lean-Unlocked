module

public import P.SignedLevelRealization_M88912
public import P.ValCongrOfEqOnSupport_M58202
public import P.ExistsHomogeneousOfBoundedPolynomial_M96762
public import P.ExistsReindexDisjointDependencies_M76533
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DistLeOfRareResidueError_M07926
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.MatrixFamilyPairingComm_M10674
public import P.AevalPreservesCongruence_M00706
public import P.ExistsUniformTraceBound_M27058
public import P.ExistsResidueSpecialization_M85227
public import P.ExistsValuationComparisonFamily_M93186
public import P.ExistsBoundedCounterexampleCondition_M79179
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.DisjointAverageNormDistBounds_M28661
public import P.CompareLocalMeasureProfiles_M75316

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace signed_level_prime_congruence_condition

variable {p m : ℕ}

theorem valuation_comparison_sum_smul (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → weighted_polynomial_submodule_of_lattice_pairs p m) :
    exists_valuation_comparison_family ι (∑ k, c k • u k) = fun ω => ∑ k, c k * exists_valuation_comparison_family ι (u k) ω := by
  funext ω
  let L : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => exists_valuation_comparison_family ι a ω
      map_add' := fun a b => congrFun (PrimeLocalAnalysis.form_add_period ι a b) ω
      map_smul' := fun r a => congrFun (PrimeLocalAnalysis.gram_form_smul ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem indexed_weight_ne_zero {A : Type} [Fintype A] (k : A) : split_two_indices A k ≠ 0 := by
  simp [split_two_indices]

theorem sum_smul_basis_apply {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • lie_preservation_equations (j k') : weighted_polynomial_submodule_of_lattice_pairs p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, lie_preservation_equations, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem split_lie_equations_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (indexed_weight_ne_zero k).symm]

theorem update_basis_of_ne {a b : ℕ} (u : weighted_polynomial_submodule_of_lattice_pairs p m) (h : b ≠ a) : (update_index_pair a u).1 (lie_preservation_equations b) = lie_preservation_equations b := by
  rw [transvection_apply_1]
  simp [h]

theorem update_basis_self {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (h : u a = 1) : (update_index_pair a u).1 (lie_preservation_equations a) = u := by
  rw [transvection_apply_1]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem update_fixes_hyperplane_1 (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence (update_index_pair a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [aeval_preserves_congruence, Submodule.mem_map, mem_hyp_one_iff_1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((update_index_pair a u).1 x) a = 0
    rw [transvection_apply_1]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (update_index_pair a u).1 w = w; rw [transvection_apply_1, hw, zero_smul, add_zero]⟩

theorem update_fixes_zero_hyperplane {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    aeval_preserves_congruence (update_index_pair a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [aeval_preserves_congruence, Submodule.mem_map, mem_hyp_one_iff_1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((update_index_pair a u).1 x) 0 = 0
    rw [transvection_apply_1]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(update_index_pair a (-u)).1 w, ?_, ?_⟩
    · rw [transvection_apply_1]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (update_index_pair a u).1 ((update_index_pair a (-u)).1 w) = w
      rw [transvection_apply_1, transvection_apply_1]
      simp

variable [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem linearized_chart_eq_diagonal (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : weighted_polynomial_submodule_of_lattice_pairs p m} (hu : matrix_absolute_value_condition_1 u) :
    S.blo_106 γ lam ι (map_aeval_eq_zero_of_ker_le u) = S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι u) := by
  rw [show map_aeval_eq_zero_of_ker_le u = homogeneous_gluing_base_change u (m + 1) from (gluing_at_succ u).symm, S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _), S.gluing_component_eq_comparison hγ hu le_rfl]

end signed_level_prime_congruence_condition

open signed_level_prime_congruence_condition in
theorem congruence_at_prime : signed_level_prime_congruence_condition := by
  intro prime_power_criterion move the_104 h_arg_7339 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : weighted_polynomial_submodule_of_lattice_pairs p m := ∑ k, c k • lie_preservation_equations (i k) with h_loc_15804
  set v' : weighted_polynomial_submodule_of_lattice_pairs p m := ∑ k, c k • lie_preservation_equations (split_two_indices A k) with h_arg_3224
  have wed_100 : v (i l) = 1 := by rw [h_loc_15804, sum_smul_basis_apply, hc]
  have hv' : v' (split_two_indices A l) = 1 := by rw [h_arg_3224, sum_smul_basis_apply, hc]
  have extend_apply : ∀ k, Function.extend (split_two_indices A) (fun k => ι (i k)) id (split_two_indices A k) = ι (i k) :=
    fun k => (split_two_indices A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : prime_measure_index => (n.1, Function.extend (split_two_indices A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (split_two_indices A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, h_loc_2414, h_loc_23734⟩ := FiniteCounting_2.exists_finite_support_extension _ _ inj fun _ _ => rfl
  have h_loc_20629 : ∀ k, σ (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (split_two_indices A k)) = PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [h_loc_2414 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, h_loc_25116, happ, homogeneous_component_mem_move⟩ := move_eq_image_of_perm σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T h_loc_23734
  let h : PrimeLocalAnalysis.residue_coordinate_space := ⟨h₀, ⟨T, h_loc_25116⟩⟩
  have h_loc_8305 : ∀ k, PrimeLocalAnalysis.prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (lie_preservation_equations (i k)) := by
    intro k
    funext ω
    simp only [exists_valuation_comparison_family, lie_preservation_equations, PrimeLocalAnalysis.gram_single_eq, PrimeLocalAnalysis.prime_power_lift_condition_reindex, Function.comp_apply, PrimeLocalAnalysis.exists_geometric_bound_of_generators,
      Function.Embedding.refl_apply]
    rw [← h_loc_20629 k, ← happ (h₀.symm ω)]
    simp
  have complex_function_pairing : PrimeLocalAnalysis.prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) v') = exists_valuation_comparison_family ι v := by
    rw [h_arg_3224, h_loc_15804, valuation_comparison_sum_smul, valuation_comparison_sum_smul]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_loc_8305 k]
    rfl
  set g : fib_100 p m := update_index_pair (split_two_indices A l) v'
  have hg0 : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 := update_basis_of_ne v' (indexed_weight_ne_zero l).symm
  have hg1 : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 := update_fixes_zero_hyperplane (indexed_weight_ne_zero l) (by rw [h_arg_3224]; exact split_lie_equations_zero c)
  have int_109 : ∀ k, PrimeLocalAnalysis.prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations (split_two_indices A k)))) =
      Function.update (fun k => exists_valuation_comparison_family ι (lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l (exists_valuation_comparison_family ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [update_basis_self hv', Function.update_self, complex_function_pairing]
    · rw [update_basis_of_ne v' ((split_two_indices A).injective.ne hk), Function.update_of_ne hk, h_loc_8305 k]
  have h_loc_8499 : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Function.update (fun k => exists_valuation_comparison_family ι (lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l (exists_valuation_comparison_family ι v) α ω) := by
    have := (PrimeLocalAnalysis.ResidueLinearAlgebra.siegel_uniformization_torsion_orbit_sum (Function.Embedding.refl ℕ) g (split_two_indices A)).prime_power_lift_condition_reindex h
    convert this using 1
    funext ω α
    rw [← int_109 α]
    rfl
  refine ⟨signed_level_realization R h g (split_two_indices A l), ⟨the_104 p W D S U lam m hU hI ok R _ h g l h_loc_8499 hg0 hg1 int_109,
    h_arg_7339 prime_power_criterion move p W D S U lam m hU hI ok R _ h g l h_loc_8499 hg0 hg1 int_109⟩, ?_, ?_⟩
  · change h • induced_element_map R.hφ (R.X.a g • (R.X.padic_value_prime_zpow (split_two_indices A l)).up) = _
    rw [EquivariantPrimeFamily.padic_value_prime_zpow_up, R.X.smul_zeta_eq g (.inl (Submodule.fg_span_singleton _)), map_aeval_eq_zero_of_ker_le, map_span_eq_span_image, Set.image_singleton,
      update_basis_self hv', R.val _ (.inl (Submodule.fg_span_singleton _)), linearized_chart_eq_diagonal S ok.pf lam _ (primitive_of_coordinate_one hv'),
      linearized_chart_eq_diagonal S ok.pf lam _ (primitive_of_coordinate_one wed_100), (S.equivariant_filtration_of_le ok.pf le_rfl).eqv h _ (uniformization_of_residue_condition (primitive_of_coordinate_one hv')), complex_function_pairing]
  · change h • induced_element_map R.hφ (R.X.a g • (R.X.padic_value_prime_zpow (split_two_indices A l)).exi_145) = _
    have hneg : h • PrimeLocalAnalysis.finite_coordinate_element W {signed_matrix_term p m (Function.Embedding.refl ℕ) (split_two_indices A l)} =
        PrimeLocalAnalysis.finite_coordinate_element W {signed_matrix_term p m ι (i l)} := by
      have e := PrimeLocalAnalysis.FilteredNilpotentGenerators.counterexample_condition_congr (W := W) (B := ⟨h, {signed_matrix_term p m (Function.Embedding.refl ℕ) (split_two_indices A l)}⟩)
        (B' := PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices {signed_matrix_term p m ι (i l)}) (by
          show RelationTerm.move h₀ (exists_common_exceptional_integer _) = RelationTerm.move (1 : Equiv.Perm characteristic_locus) (exists_common_exceptional_integer _)
          rw [(homogeneous_component_mem_move _).2, Finset.image_singleton, RelationTerm.move_one]
          exact congrArg (fun n => exists_common_exceptional_integer ({n} : Finset prime_measure_index)) (h_loc_20629 l))
      simpa [PrimeLocalAnalysis.FilteredNilpotentGenerators.exi_106, PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices] using e
    rw [EquivariantPrimeFamily.prime_power_component_eq_zeta, R.X.smul_zeta_eq g (.inr (hyp_satisfies_condition 1 _)), update_fixes_hyperplane_1, R.val _ (.inr (hyp_satisfies_condition 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (split_two_indices A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, PrimeLocalAnalysis.smul_box_add, smul_comm h lam,
      (S.equivariant_filtration_co ok.pf lam (m + 1)).eqv h _ (uniformization_of_residue_condition weighted_integer_admissible), h_loc_8305 l, hneg]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
