module
public import P.AevalPreservesCongruence_M00706
import P.FrameGeneratorLiftProperty_M76041

@[expose] public section
noncomputable section
namespace Ari_102.Pri_101
open PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {N N₀ : WeightedIrreducibilityBounds p m}

private theorem refl_trans_gen_cov_by_of_fg (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (weighted_polynomial_submodule_of_lattice_pairs p m)).Finite := fg_iff_finite_1.1 hN
  refine abs_value_valuation_compatibility_2.refl_trans_gen_cov_by_of_finite_interval (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem lower_space_eq_shifted_diagonal (d : ℕ) : low p m d = exists_rational_shift_diagonal (1 : fib_100 p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, abs_value_valuation_compatibility_2.gen (1 : fib_100 p m) (fun _ => m + 1) l = lie_preservation_equations l := fun l => by
    rw [abs_value_valuation_compatibility_2.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (abs_value_valuation_compatibility_2.weighted_radius_le_iff.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (abs_value_valuation_compatibility_2.frame_generator_lift_property 1 _ ⟨l, hl⟩)

theorem exists_weighted_local_family {d : ℕ} (h : N ≤ low p m d) : ∃ (g : fib_100 p m) (j : Fin d → ℕ),
    finitary_linear_group.GeneratedFunctionAlgebra g d ∧ finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = exists_rational_shift_diagonal g j := by
  have chain := refl_trans_gen_cov_by_of_fg (low_fg d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, PrimeMeasureTheory_1.exists_bounded_weight_map d, PrimeMeasureTheory_1.integral_transform_inv (PrimeMeasureTheory_1.exists_bounded_weight_map d), fun _ => le_rfl, lower_space_eq_shifted_diagonal d⟩
  | head local_orbit_comparison _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := abs_value_valuation_compatibility_2.diagonal_shift_mul hj local_orbit_comparison
    refine ⟨g * g', _, PrimeMeasureTheory_1.generated_function_algebra_mul hg hg', PrimeMeasureTheory_1.integral_transform_inv (PrimeMeasureTheory_1.generated_function_algebra_mul hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem weighted_bound_condition.exists_uniform_indep_residue_pair (h : weighted_bound_condition N) : ∃ g, MatrixSplittingConditions g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := exists_weighted_local_family hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := exists_weighted_local_family (N := N ⊓ low p m d) inf_le_right
    have sta_101 : nonproportional_of_distinct_unit_residues g d = nonproportional_of_distinct_unit_residues 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [sta_101, ← eq]; exact subspace_eq_inf_low_sup_complement hd)⟩

theorem rational_shift_diagonal_induction (hN : N.FG) (le : N₀ ≤ N) {P : WeightedIrreducibilityBounds p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : fib_100 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ exists_rational_shift_diagonal g j →
      P (exists_rational_shift_diagonal g j) → P (exists_rational_shift_diagonal g (Function.update j l (j l + 1)))) : P N := by
  have chain := refl_trans_gen_cov_by_of_fg hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain local_orbit_comparison ih =>
    have below := ih (fg_of_le_1 hN local_orbit_comparison.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := exists_weighted_local_family hd
    obtain ⟨g', l, -, pos, sta_101, rfl⟩ := abs_value_valuation_compatibility_2.diagonal_shift_mul hj local_orbit_comparison
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← sta_101] at up

end Ari_102.Pri_101
