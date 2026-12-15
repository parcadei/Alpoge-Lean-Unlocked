module

public import P.WeightedChartCondition_M85788
public import P.StalkResidueOfSubMemMaximalIdeal_M82739
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.SquareCornerBounds_M94311
public import P.DistLeOfRareResidueError_M07926

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace prime_residue_relation_1

open prime_residue_condition_58

theorem torsion_action_estimate {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} (h : configuration_permutation_subgroup) {x y : W.M.F} {c : ℝ}
    (hn : SquareCornerBounds x y c) : SquareCornerBounds (h • x) (h • y) c :=
  (square_corner_bounds_map_iff (W.ratio_multiplier_eq h)).2 hn


theorem hyperplane_stabilizer_constraint {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : configuration_permutation_subgroup} {g : fib_100 p m} {i k c : ℕ} {w : prime_residue_space_3 p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) (hgi : g.1 (lie_preservation_equations k) i = 0)
    (h_loc_4643 : prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (g.1 (lie_preservation_equations k))) :
    let a : weighted_polynomial_submodule_of_lattice_pairs p m := (p : ZMod (p ^ (m + 1))) ^ c • lie_preservation_equations k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι a) = exists_valuation_comparison_family ι (g.1 a) := by
  intro a
  have matrix_comparison_of_local_data : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm matrix_comparison_of_local_data), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact preserves_zero_coordinate hH (off 0 (Ne.symm matrix_comparison_of_local_data))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, exists_valuation_comparison_family, PrimeLocalAnalysis.gram_form_smul]
    funext ω
    have e := congrFun h_loc_4643 ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, exists_valuation_comparison_family] at e ⊢
    rw [e]

end prime_residue_relation_1

open prime_residue_relation_1 prime_residue_condition_58 in
theorem prime_residue_relation_holds : prime_residue_relation_1 := by
  intro lim differential_membership_iff h_arg_7974 hz h_arg_10872 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs mul_vec_mem_kernel hw0 hwi hg0 hH
    h_cont_63 h_loc_8305 hfix
  obtain ⟨u, hu, huw⟩ := differential_membership_iff p m w
  have derivation_minor_term : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι l.1) = exists_valuation_comparison_family ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact hyperplane_stabilizer_constraint hw0 hwi hk hH (h_cont_63 k hk).1 (h_cont_63 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have h_ne_zero_415 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (derivation_minor_term y hy).2.2.1
  have hc' : (assemble_padic_terms u').SubmodulePreorder (m + 1) (fiber_action g w) :=
    submodule_preorder_trans (inverse_perm_agrees (assemble_padic_terms_equivariant g u)) (fiber_action_monotone g huw)
  have step : ∀ E, h • induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (transform_weighted_pairs E u)) = induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (transform_weighted_pairs E u')) :=
    fun E => by
      have e := h_arg_7974 hz h_arg_10872 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (transform_weighted_pairs E u) hs mul_vec_mem_kernel
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact derivation_minor_term y hy) h_loc_8305 hfix
      rw [e]
      simp [u', transform_weighted_pairs, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (derivation_minor_term l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (fiber_action g w) h_ne_zero_415 hc'
  have t₁ : filtration_converges_at_prime p (fun E => induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (transform_weighted_pairs E u'))) (h • induced_element_map hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact torsion_action_estimate h ((square_corner_bounds_map_iff hφ).2 (hE.smul _))⟩
  have t₂ : filtration_converges_at_prime p (fun E => induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (transform_weighted_pairs E u')))
      (induced_element_map hφ (X.a s • O.pt (fiber_action g w))) :=
    ⟨c₂, h₂.mono fun E hE => (square_corner_bounds_map_iff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
