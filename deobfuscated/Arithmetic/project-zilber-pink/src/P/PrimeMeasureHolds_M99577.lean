import P.PrimePowerEvaluation_M69035

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem valuation_rel_eval_congr {α L : Type} [Lattice L] [Con_101 L] {f g : α → L}
    (h : ∀ x : BoundedLatticePairs α, Con_101.val (x.eval f) = Con_101.val (x.eval g)) (x y : BoundedLatticePairs α) :
    Con_101.rel (x.eval f) (y.eval f) = Con_101.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [BoundedLatticePairs.eval] at hxy
  simp only [Con_101.rel, h x, hxy]

private theorem lifted_basis_of_prime {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    IntegralDifferentialBasis (Matrix.of (exists_unit_coords_same_valuation dep p)) := by
  unfold IntegralDifferentialBasis
  have hrows : (fun α l => (Matrix.of (exists_unit_coords_same_valuation dep p) α l).coeff 0) =
      fun α => Pi.basisFun (padic_matrix_set_transform p) (G.NormalizedWeightCoordinates dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [exists_unit_coords_same_valuation]
    · simp [exists_unit_coords_same_valuation, hl]
  rw [hrows]
  exact (Pi.basisFun (padic_matrix_set_transform p) (G.NormalizedWeightCoordinates dep)).linearIndependent

theorem prime_measure_holds : value_reconstruction_of_family_and_measure := by
  intro hF hU ι _ _ dep n k hι h_linIndep_45 hk ε hε congruent_one_pow h_loc_18083 hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC int_109 hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) int_109 hw (fun i => i.elim)
  have hrel := valuation_rel_eval_congr (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (exists_unit_coords_same_valuation dep p) x hC int_109 hw hE
    (lifted_basis_of_prime dep p))
  have hbase : ultrascale_value ξ Z w σ ⟨A, ε, hA, hε⟩ = ultrascale_value ξ E (exists_unit_coords_same_valuation dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι h_linIndep_45 hk ε hε congruent_one_pow h_loc_18083 hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
