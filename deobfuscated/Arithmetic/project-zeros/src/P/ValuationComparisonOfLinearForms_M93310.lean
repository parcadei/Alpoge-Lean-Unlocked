module

public import P.UniformizationRowSum_M01645
public import P.UniformizationCompBijective_M39734

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeResidue
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone com_125

def valuation_comparison_of_linear_forms {κ T : Type} [DecidableEq κ] {m : ℕ} (k : κ) (X : characteristic_locus → κ × T → ZMod m) : characteristic_locus → κ × T → ZMod m :=
  fun ω α => if α.1 = k then X ω α else X ω α - X ω (k, α.2)

def residue_slice {κ T : Type} [DecidableEq κ] [DecidableEq T] {m : ℕ} (k : κ) (s : Finset (κ × T))
    (X : characteristic_locus → κ × T → ZMod m) : characteristic_locus → κ × T → ZMod m :=
  fun ω α => if α ∈ s then X ω α - X ω (k, α.2) else X ω α

theorem bijective_update_sub {σ : Type} [DecidableEq σ] {m : ℕ} {α γ : σ} (h : γ ≠ α) :
    Function.Bijective fun v : σ → ZMod m => Function.update v α (v α - v γ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v => Function.update v α (v α + v γ), fun v => ?_, fun v => ?_⟩
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

theorem prime_family_coordinate_bound_1 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : characteristic_locus → κ × T → ZMod (p ^ n)} (hX : siegel_uniformization_1 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hle : ∀ i τ m, ∀ μ ∈ ima_100 p, A (i, τ) m μ ≤ A (k, τ) m μ)
    (s : Finset (κ × T)) (hs : ∀ α ∈ s, α.1 ≠ k) :
    siegel_uniformization_1 (residue_slice k s X) ∧ com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (residue_slice k s X) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A X := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : residue_slice k (∅ : Finset (κ × T)) X = X := by
      funext ω α
      simp [residue_slice]
    rw [h0]
    exact ⟨hX, rfl⟩
  | insert α s h_loc_19048 ih =>
    have h_ne_6 : α.1 ≠ k := hs α (Finset.mem_insert_self α s)
    obtain ⟨hU, hM⟩ := ih fun β hβ => hs β (Finset.mem_insert_of_mem hβ)
    have h_ne_170 : ((k, α.2) : κ × T) ≠ α := fun h => h_ne_6 (by rw [← h])
    have hγs : ((k, α.2) : κ × T) ∉ s := fun h => hs _ (Finset.mem_insert_of_mem h) rfl
    have h_loc_12675 : residue_slice k (insert α s) X = fun ω => Function.update (residue_slice k s X ω) α
        ((((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * residue_slice k s X ω α +
          (p : ZMod (p ^ n)) ^ (((0 : Fin 2) : ℕ)) * (-1) * residue_slice k s X ω (k, α.2)) := by
      funext ω β
      by_cases hβ : β = α
      · subst hβ
        simp [residue_slice, h_loc_19048, hγs, sub_eq_add_neg]
      · rw [Function.update_of_ne hβ]
        simp [residue_slice, Finset.mem_insert, hβ]
    have hcomp : residue_slice k (insert α s) X =
        (fun v : κ × T → ZMod (p ^ n) => Function.update v α (v α - v (k, α.2))) ∘ residue_slice k s X := by
      rw [h_loc_12675]
      funext ω β
      simp [sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact com_125.Field.FiniteResidueSets.uniformization_comp_bijective hU (bijective_update_sub h_ne_170)
    · rw [h_loc_12675, com_125.Cone.witness_update_of_weight_le S hA h_ne_170.symm 0 (fun m μ hμ => by simpa using hle α.1 α.2 m μ hμ) 1 (-1) hU]
      exact hM

theorem uniform_coordinate_family_bound [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : characteristic_locus → κ × T → ZMod (p ^ n)} (hX : siegel_uniformization_1 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hle : ∀ i τ m, ∀ μ ∈ ima_100 p, A (i, τ) m μ ≤ A (k, τ) m μ) :
    siegel_uniformization_1 (valuation_comparison_of_linear_forms k X) ∧ com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (valuation_comparison_of_linear_forms k X) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A X := by
  have h : valuation_comparison_of_linear_forms k X = residue_slice k (Finset.univ.filter fun α : κ × T => α.1 ≠ k) X := by
    funext ω α
    by_cases hα : α.1 = k <;> simp [valuation_comparison_of_linear_forms, residue_slice, hα]
  rw [h]
  exact prime_family_coordinate_bound_1 S k hX hA hle _ fun α hα => (Finset.mem_filter.1 hα).2

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeResidue
