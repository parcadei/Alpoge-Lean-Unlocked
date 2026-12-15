module

public import P.FinitePlaceSumPermLe_M41889
public import P.NegMulErrorBound_M48366
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

section Gen
variable {w : com_125.FlatUltrafilterModel} {Γ Δ Θ scale_eq_1 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype scale_eq_1]

theorem square_corner_action_bound {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0)
    (φ : Δ → Θ) : Le act ξ (square_corner_bounds_map ρ φ y) δ := by
  have h1 := le_add_right_1 h (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Δ))
  have hn : SquareCornerBounds (add y (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Δ))) (square_corner_bounds_map ρ φ y) 0 := by
    intro X _
    simp [add, square_corner_bounds_map, exists_bounded_local_ideal_expansion, Inv_100.combine_siegel_families, zero_box_add_1]
  simpa using le_of_square_corner_bounds h1 hn

theorem injective_fiber_map_estimate {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → scale_eq_1)
    (b : scale_eq_1 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (square_corner_bounds_map ρ φ ξ) (square_corner_bounds_map ρ ψ y) δ := by
  have h1 := lintegral_le_of_exceptional_set h (injective_action_transport (w := w) hact ρ φ ψ b hb hφ)
  have hn : SquareCornerBounds (add ξ (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Γ))) (square_corner_bounds_map ρ φ ξ) 0 := by
    intro X _
    simp [add, square_corner_bounds_map, exists_bounded_local_ideal_expansion, Inv_100.combine_siegel_families, zero_box_add_1]
  have hn' : SquareCornerBounds (add y (square_corner_bounds_map ρ ψ (exists_bounded_local_ideal_expansion : Inv_100 w Δ))) (square_corner_bounds_map ρ ψ y) 0 := by
    intro X _
    simp [add, square_corner_bounds_map, exists_bounded_local_ideal_expansion, Inv_100.combine_siegel_families, zero_box_add_1]
  simpa using le_of_square_corner_bounds (action_bound_of_square_error h1 hn) hn'

end Gen

section ContinuousAutomorphismLift
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)

def single_variable_substitution {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') : Box Q' := fun α =>
  match e.symm α with
  | Sum.inl (π, j) => if j = i then b α + ((c π : ℤ) : ZMod (Q' α)) else b α
  | Sum.inr _ => b α

def box_place_coordinate {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  (((b (e.up π)).val % a + (d (e.up π)).val % a) / a : ℕ)

def box_place_difference {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  ((((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ) + (((d (e.up π)).val % a : ℕ) : ℤ)) / (a : ℤ)

end ContinuousAutomorphismLift

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
