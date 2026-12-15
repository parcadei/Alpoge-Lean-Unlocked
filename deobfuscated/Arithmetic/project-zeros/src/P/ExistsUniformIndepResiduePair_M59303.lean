module
public import P.AevalPreservesCongruence_M00706
import P.FrameGeneratorLiftProperty_M76041

@[expose] public section
noncomputable section
namespace Ari_102.Pri_101
open Filter PrimeLocalAnalysis PrimeLocalAnalysis.PrimeMeasureTheory_1
variable {p m : ℕ}

private theorem update_succ_le_succ {d : ℕ} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d) :
    ∀ l, Function.update j l₀ (j l₀ - 1) l ≤ m + 1 := fun l => by
  have := hj l; have := hj l₀; rw [Function.update_apply]; split_ifs <;> omega

private theorem lower_space_eq_shifted_diagonal (d : ℕ) :
    low p m d = exists_rational_shift_diagonal (1 : fib_100 p m) fun _ : Fin d => m + 1 := by
  simp only [exists_rational_shift_diagonal, homogeneous_gluing_base_change, tsub_self, pow_zero, one_smul, ← Submodule.span_iUnion, low,
    Finsupp.supported_eq_span_single]
  congr 1; ext; simp [exists_fraction_of_adjoin_eq, Fin.exists_iff, eq_comm]

variable [Fact p.Prime] {N N₀ : WeightedIrreducibilityBounds p m}

private theorem refl_trans_gen_cov_by_of_fg (hN : N.FG) (le : N₀ ≤ N) :
    Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have : Finite N := fg_iff_finite_1.1 hN
  refine abs_value_valuation_compatibility_2.refl_trans_gen_cov_by_of_finite_interval (Set.Finite.of_finite_image (f := fun K : WeightedIrreducibilityBounds p m =>
    {x : N | (x : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ K}) (Set.toFinite _) fun K hK K' hK' e => SetLike.ext fun x =>
      ⟨fun hx => (Set.ext_iff.1 e ⟨x, hK.2 hx⟩).1 hx,
        fun hx => (Set.ext_iff.1 e ⟨x, hK'.2 hx⟩).2 hx⟩) le

theorem exists_weighted_local_family {d : ℕ} (h : N ≤ low p m d) : ∃ (g : fib_100 p m) (j : Fin d → ℕ),
    finitary_linear_group.GeneratedFunctionAlgebra g d ∧ finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = exists_rational_shift_diagonal g j := by
  refine (refl_trans_gen_cov_by_of_fg (low_fg d) h).head_induction_on ⟨1, fun _ => m + 1, exists_bounded_weight_map d,
    integral_transform_inv (exists_bounded_weight_map d), fun _ => le_rfl, lower_space_eq_shifted_diagonal d⟩ ?_
  rintro K _ local_orbit_comparison - ⟨g, j, hg, -, hj, rfl⟩
  obtain ⟨k, l₀, hk, -, -, rfl⟩ := abs_value_valuation_compatibility_2.diagonal_shift_mul hj local_orbit_comparison
  exact ⟨g * k, _, generated_function_algebra_mul hg hk, integral_transform_inv (generated_function_algebra_mul hg hk), update_succ_le_succ hj l₀, rfl⟩

theorem weighted_bound_condition.exists_uniform_indep_residue_pair (h : weighted_bound_condition N) : ∃ g, MatrixSplittingConditions g N := by
  rcases h with fg | cof
  · obtain ⟨d, le⟩ := fg_iff_le_low.1 fg
    obtain ⟨g, j, -, -, hj, rfl⟩ := exists_weighted_local_family le
    exact ⟨g, d, j, hj, .inl rfl⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, e⟩ := exists_weighted_local_family (inf_le_right : N ⊓ low p m d ≤ _)
    refine ⟨g, d, j, hj, .inr ?_⟩
    rw [← e, show nonproportional_of_distinct_unit_residues g d = nonproportional_of_distinct_unit_residues 1 d by
      simp only [nonproportional_of_distinct_unit_residues]; congr 1; exact Set.image_congr fun l (hl : d ≤ l) => hg.1 l hl]
    exact subspace_eq_inf_low_sup_complement hd

theorem rational_shift_diagonal_induction (hN : N.FG) (le : N₀ ≤ N) {P : WeightedIrreducibilityBounds p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : fib_100 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) →
      j l ≤ m → N₀ ≤ exists_rational_shift_diagonal g j → P (exists_rational_shift_diagonal g j) →
      P (exists_rational_shift_diagonal g (Function.update j l (j l + 1)))) : P N := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
  refine ((refl_trans_gen_cov_by_of_fg hN le).rec (motive := fun K _ => K ≤ N → N₀ ≤ K ∧ P K)
    (fun _ => ⟨le_rfl, h₀⟩) (fun _ local_orbit_comparison ih hK' => ?_) le_rfl).2
  obtain ⟨h_le_7118, hP⟩ := ih (local_orbit_comparison.le.trans hK')
  obtain ⟨g, j, -, -, hj, rfl⟩ := exists_weighted_local_family (hK'.trans hd)
  obtain ⟨k, l₀, -, pos, e, rfl⟩ := abs_value_valuation_compatibility_2.diagonal_shift_mul hj local_orbit_comparison
  have := step (g * k) d _ l₀ (update_succ_le_succ hj l₀) (by have := hj l₀; simp; omega) h_le_7118 hP
  exact ⟨h_le_7118.trans local_orbit_comparison.le, e ▸ by simpa [Nat.sub_add_cancel pos] using this⟩

end Ari_102.Pri_101
