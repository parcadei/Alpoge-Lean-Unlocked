module
public import P.ArithmeticCondition_M41197
public import P.Eval2PderivSumSmulMap_M00513

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel}

abbrev residue_family (G : Type) (κ m : ℕ) : Type := (G × Fin κ) × Fin (m + 1)

def equivariant_residue_action {G : Type} {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) {q : residue_family G κ m → ℕ}
    (Z : ∀ α, ZMod (q α)) (γ : G → EquivariantDomainMap 𝓔 N) : ∀ α, ZMod (q α) :=
  complex_period_condition.residue_translate Z fun α => domain_weight_vector 𝓔 N (γ α.1.1) (α.1.2, α.2)

def finite_ball_weight_3 (g : FiniteSetWithZeroAndFinset) {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter),
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) *
      (g.tendsto_centered_value_log i).indicator 1 μ

def sum_eq_zero_of_moments_eq_zero (ρ : marked_geometric_fiber → ℝ≥0) : ℝ≥0 := ∑ i : Fin 3, bounded_weighted_family_estimate (marked_fiber_triple i) * ρ (marked_fiber_triple i)


section arithmetic_chart_valuation_condition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def modular_pair_equiv (q q' : σ → ℕ) : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  toFun V := (fun α => V.1 α - ((V.2 α).val : ZMod (q α)), V.2)
  invFun V := (fun α => V.1 α + ((V.2 α).val : ZMod (q α)), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def residue_product_family (lam c : ℝ≥0) (y₁ : Inv_100 w (∀ α, ZMod (q α))) (y₂ : Inv_100 w (∀ α, ZMod (q' α))) :
    Inv_100 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  FiniteIndexData.square_corner_bounds_map lam Prod.snd
    (FiniteIndexData.add (FiniteIndexData.exi_108 (modular_pair_equiv q q') (FiniteIndexData.uniform_fibers_of_equiv _) (FiniteIndexData.exi_108 Prod.fst FiniteIndexData.fst_satisfies_prime_condition y₁))
      (FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition (Inv_100.smul c y₂)))

end arithmetic_chart_valuation_condition

section Degrees

variable {κ m k : ℕ}

def lift_weight_function (k : ℕ) (D : NormalizedWeightCoordinates κ k → ℤ) : NormalizedWeightCoordinates κ m → ℤ :=
  fun α => if h : (α.2 : ℕ) ≤ k then D (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) else 0

def transform_equivariant_map (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) (h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)) (MonotoneOrbitBounds : ℕ) (x : EquivariantDomainMap 𝓔 N)
    (γ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) : EquivariantDomainMap 𝓔 N :=
  (x.1, fun α => x.2 α + (lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α : ZMod N))

def marked_fiber_weight (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) {N₁ : ℕ} (x : EquivariantDomainMap 𝓔 N) (D : NormalizedWeightCoordinates κ k → ZMod N₁) : EquivariantDomainMap 𝓔 N :=
  (x.1, fun α => x.2 α + (lift_weight_function k (fun β => ((D β).val : ℤ)) α : ZMod N))

def marked_fiber_weight_2 (m k : ℕ) : marked_geometric_fiber → ℝ≥0
  | none => 0
  | some _ => ((m - k : ℕ) : ℝ≥0)

end Degrees

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
