module
public import P.FinitePolynomialSystemEstimate_M04780
public import P.SquareCornerBounds_M08298
public import P.ProjCoordinateEq_M26956
public import P.AdjointInvariantProjector_M93831
public import P.ExistsUniformWeightPowerBound_M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem combine_residue_coordinates_spec {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    padic_coefficient_condition fun V : Box Q × Box N => combine_residue_families_1 V.1 V.2 := by
  intro c
  let f : {V : Box Q × Box N // combine_residue_families_1 V.1 V.2 = c} ≃ Box N :=
    { toFun := fun V => V.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (Q α)), d), by
        funext α; simp [combine_residue_families_1]⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        subst h
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        simp [combine_residue_families_1]
      right_inv := fun d => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

def siegel_family_product {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ) : Inv_100 w (Box Q) :=
  FiniteIndexData.exi_108 (e.finite_polynomial_system_estimate u) (e.prime_system_estimate u) (Inv_100.wei_100 J)

def box_siegel_family_1 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : Inv_100 w (Box N) :=
  Inv_100.proj (FiniteIndexData.square_corner_bounds_map 1 Prod.fst (FiniteIndexData.exi_108 (fun V : Box Q × Box N => combine_residue_families_1 V.1 V.2) combine_residue_coordinates_spec
    (siegel_family_product e J u)))

def multiplicity_scale_condition (N : σ → ℕ) (H J : ℝ) : Prop := ∀ π, H * J * N (e.lo π) ≤ N (e.up π)

def stage_measure_bound (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, profile_comparison n (st α) (st α)

def aggregate_weight [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, (family_mass n (st (e.up π)) - family_mass n (st (e.lo π)))

def family_scale_sum [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ π, weight_family_integral n (st (e.up π))

def aggregate_statistic [Fintype Pl] [Fintype h_arg_11590] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, weight_family_integral n (st (e.lo π)) + ∑ i, weight_family_integral n (st (e (Sum.inr i)))

def scale_family_condition (st : σ → ℕ → ℝ → ℝ≥0) : Prop :=
  ∀ π m μ, st (e.lo π) m μ ≤ st (e.up π) m μ ∧ st (e.up π) (m + 1) μ ≤ st (e.lo π) m μ ∧
    st (e.up π) m μ ≤ 1 ∧ (st (e.up π) m μ = st (e.lo π) m μ ∨ 1 / 2 ≤ (st (e.up π) m μ : ℝ) - st (e.lo π) m μ)

def residue_coordinate_index : Pl ⊕ h_arg_11590 → σ := Sum.elim e.lo fun i => e (Sum.inr i)

def shift_box_coordinates {N : σ → ℕ} (v : ℤ) (Z : characteristic_locus → Box N) : characteristic_locus → ∀ π, ZMod (N (e.up π)) :=
  fun o π => e.finite_polynomial_system_estimate v (Z o) (e.up π)

def reindex_box_coordinates {N : σ → ℕ} (Z : characteristic_locus → Box N) : characteristic_locus → ∀ x, ZMod (N (residue_coordinate_index e x)) := fun o x => Z o (residue_coordinate_index e x)

end ExtendedRiemannHypothesis_1.BlockNormalForm
