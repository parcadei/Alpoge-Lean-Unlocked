module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ExistsFiniteFiberOffExceptionalSet_M74690
public import P.FiniteActionReindex_M30961

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

omit [Fintype Φ] [DecidableEq Φ] in
theorem fiber_weight_transform_add (v : marked_geometric_fiber) (x y : Φ × Fin (r + 1) → ℤ) :
    fiber_weight_transform v (x + y) = fiber_weight_transform v x + fiber_weight_transform v y := by
  funext p
  cases v with
  | none => rfl
  | some s =>
    change (scalar_step_matrix r s).mulVec ((fun l => x (p.1, l)) + fun l => y (p.1, l)) p.2 = _
    rw [Matrix.mulVec_add]
    rfl

def residue_pair_action (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (γ : Γ) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (residue_translate p.1 (T γ), residue_translate p.2 (fiber_weight_transform v (lift p.1) - fiber_weight_transform v (lift (residue_translate p.1 (T γ)))))

omit [DecidableEq Φ] [Fintype Γ] in
theorem modular_pair_map_bijective (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) (γ : Γ) :
    Function.Bijective fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => residue_pair_action v T p γ := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨Z₁, A₁⟩ ⟨Z₂, A₂⟩ h
  simp only [residue_pair_action, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have int_109 : Z₁ = Z₂ := by
    funext α
    have := congrFun h1 α
    simpa [residue_translate] using this
  subst int_109
  refine Prod.ext rfl ?_
  funext α
  have := congrFun h2 α
  simpa [residue_translate] using this

def exists_valuation_adapted_coordinates (v : marked_geometric_fiber) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : ∀ α, ZMod (q α) :=
  residue_translate p.2 (fiber_weight_transform v (lift p.1))

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [Fintype Γ] in
theorem adapted_coordinates_invariant (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) : exists_valuation_adapted_coordinates v (residue_pair_action v T p γ) = exists_valuation_adapted_coordinates v p := by
  funext α
  simp only [exists_valuation_adapted_coordinates, residue_pair_action, residue_translate, Pi.sub_apply]
  push_cast
  ring

def residue_shear_equiv (v : marked_geometric_fiber) :
    ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ≃ ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  toFun p := (p.1, residue_translate p.2 (fiber_weight_transform v (lift p.1)))
  invFun p := (p.1, residue_translate p.2 (-fiber_weight_transform v (lift p.1)))
  left_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [residue_translate]
  right_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [residue_translate]

theorem uniform_adapted_coordinates (v : marked_geometric_fiber) (X : characteristic_locus → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 fun o => exists_valuation_adapted_coordinates v (X o) :=
  uniformization_comp_1 FiniteIndexData.snd_projection_condition _ (uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (residue_shear_equiv v)) X hX)

def lift_modular_siegel_family (v : marked_geometric_fiber) (Y : Inv_100 w (∀ α, ZMod (q α))) : Inv_100 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :=
  Y.exi_108 (exists_valuation_adapted_coordinates v) (uniform_adapted_coordinates v)

theorem marked_fiber_family_le (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) (Y : Inv_100 w (∀ α, ZMod (q α))) :
    Le (residue_pair_action v T) (lift_modular_siegel_family (q' := q') v Y) (exists_bounded_local_ideal_expansion : Inv_100 w Γ) 0 := by
  refine ⟨modular_pair_map_bijective v T, fun A X _ => ?_⟩
  have e : (fun o => exists_valuation_adapted_coordinates v (residue_pair_action v T (A o) (X o))) = fun o => exists_valuation_adapted_coordinates v (A o) :=
    funext fun o => adapted_coordinates_invariant v T (A o) (X o)
  change dist (Y.Y (fun o => exists_valuation_adapted_coordinates v (A o)) ⊞₂ _) (Y.Y (fun o => exists_valuation_adapted_coordinates v (residue_pair_action v T (A o) (X o))) ⊞₂ _) ≤ 0
  rw [e, dist_self]

def place_interpolation_coeff (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) :
    Φ × Fin (r + 1) → ℤ :=
  fiber_weight_transform v (lift p.1) - fiber_weight_transform v (lift (residue_translate p.1 (T γ))) + fiber_weight_transform v (T γ)

end ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_4
