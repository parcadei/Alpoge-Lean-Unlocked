module

public import P.ResidueRingMatrixCondition_M21139
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.PrimePowerLiftConditionReindex_M74183
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace residue_matrix_relation

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_square_corner_bounds {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} (h : ∀ ε > 0, SquareCornerBounds x y ε) : x = y := by
  have le : ∀ {x y : Mri_100 L}, (∀ ε > 0, SquareCornerBounds x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact Mri_100.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem siegel_uniformization_restrict {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q] {E : σ → characteristic_locus → ZMod q}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (i : τ ↪ σ) : siegel_uniformization_1 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (PrimeLocalAnalysis.prime_condition_of_surjective f hf)

theorem lifted_basis_of_coeff_zero {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M : Matrix τ σ (witt_vector_ring p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IntegralDifferentialBasis M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IntegralDifferentialBasis
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end residue_matrix_relation

open residue_matrix_relation in
theorem residue_matrix_relation_holds : residue_matrix_relation := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a int_109 hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let rational_box_approximation_of_coordinates : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (witt_vector_ring p) := fun b => match b with
    | false => (1 : Matrix σ σ (witt_vector_ring p))
    | true => S.map (Int.cast : ℤ → witt_vector_ring p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have valuation_specialization_of_finite_generation : IntegralDifferentialBasis (S.map (Int.cast : ℤ → witt_vector_ring p)) := lifted_basis_of_coeff_zero i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have quadratic_form_column_eq_one : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IntegralDifferentialBasis (1 : Matrix ρ ρ (witt_vector_ring p)) := fun {ρ} _ _ =>
    lifted_basis_of_coeff_zero (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, mab_100⟩ := tr Z w L b int_109 hw fun b => by cases b; exacts [quadratic_form_column_eq_one, valuation_specialization_of_finite_generation]
  have h_loc_24041 : siegel_uniformization_1 fun ω k => E (i k) ω := siegel_uniformization_restrict hE i
  have pro_100 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : siegel_uniformization_1 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert h_loc_24041 using 3 with ω k
    exact congrFun (congrFun pro_100 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (witt_vector_ring p)) a' hE hU quadratic_form_column_eq_one
  rw [pro_100, rule.base _ a' h_loc_24041, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have h_loc_13410 : S.map (Int.cast : ℤ → witt_vector_ring p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine eq_of_square_corner_bounds fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := mab_100 (ε / 2) (half_pos hε)
  have h0 : SquareCornerBounds (induced_element_map hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : SquareCornerBounds (induced_element_map hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → witt_vector_ring p)) a' := sub.trans pulled
    rw [e, ← h_loc_13410]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
