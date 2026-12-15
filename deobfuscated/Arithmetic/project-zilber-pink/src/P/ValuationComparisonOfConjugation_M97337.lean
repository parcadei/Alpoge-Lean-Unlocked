import P.OrderedFamilyIso_M48252
import P.WeightLtOfBoundaryBound_M52827
import P.ExistsCompatibleLevelOperators_M83538

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions.A
open IntermediateField Matrix
variable {p : ℕ} [Fact p.Prime]

theorem exists_primitive_residue_multiple (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ F : Subfield ℂ, ζ ∈ F → ∀ a ∈ K, a ∈ F := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun F h a ha => ?_⟩
  have le : ℚ⟮z⟯ ≤ (F.comap K.val.toRingHom).toIntermediateField fun q => by
      show ((algebraMap ℚ K q : K) : ℂ) ∈ F
      simp := adjoin_simple_le_iff.2 h
  exact le (hz ▸ mem_top : (⟨a, ha⟩ : K) ∈ ℚ⟮z⟯)
theorem valuation_preserving_map_padic_embedding (u u' : bounded_lattice_pairs_of_mem p) (s : ℂ →+* ℂ) (h : ∀ a, u'.v.ν (s a) = u.v.ν a) (b : ℚ_[p]) : s (u.j b) = u'.j b := by
  rw [← sub_eq_zero, ← u'.v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (u'.v.ν.nonneg _)
  obtain ⟨q, hq⟩ := Padic.rat_dense p b (half_pos e)
  have : s (u.j b) - u'.j b = s (u.j (b - q)) - u'.j (b - q) := by simp
  have t := u'.v.ν.sub_le_add (s (u.j (b - q))) (u'.j (b - q))
  rw [h, (u.hj _).2, (u'.hj _).2] at t
  rw [this]; linarith
theorem weight_lt_of_boundary_bound {u : bounded_lattice_pairs_of_mem p} {w : integral_matrix_polynomial_bound.PadicComplexValuation p} (e : TupleClosureAxioms u w) {x : ℂ} : w.V.valuation x < 1 ↔ u.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (u.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e]
theorem tendsto_of_completion_fixed (exists_adjoin_range_factorization : multivariate_polynomial_valuation_condition_1) {u : bounded_lattice_pairs_of_mem p} {w : integral_matrix_polynomial_bound.PadicComplexValuation p} (e : TupleClosureAxioms u w) : IsAdicComplete (Ideal.span {(p : w.V)}) w.V := by
  obtain ⟨w', e', c⟩ := (exists_adjoin_range_factorization.2.1 p u).2
  have : w'.V = w.V := ValuationSubring.ext _ _ fun x => (e' x).trans (e x).symm
  exact this ▸ c
theorem trdeg_of_surjective_eval_with_relation {D : IsHypersurfacePresentation} (y : complex_coordinate_condition D.n ℝ) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) 1 y = y := by
  rw [integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem val_151 (D : IsHypersurfacePresentation) : integral_matrix_polynomial_bound.WeightedPullbackData D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y hy => by show integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials 1 y ∈ _; rwa [trdeg_of_surjective_eval_with_relation]⟩
  refine ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp

end finite_scale_index.IntegralExtensions.A
