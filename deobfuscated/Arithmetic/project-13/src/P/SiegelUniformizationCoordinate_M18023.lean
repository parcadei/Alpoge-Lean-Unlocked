import P.PrimeResidueOfResidueMeasure_M44110

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.height_transfer_prime_residue_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem siegel_uniformization_coordinate_1 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod q}
    (h : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω)) (β : σ) : PrimeLocalAnalysis.siegel_uniformization_1 (E β) :=
  h.comp (PrimeLocalAnalysis.prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c =>
      ⟨fun _ => c, rfl⟩)

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
  {κ κ₁ : ℝ} {l : ℝ≥0}

theorem zeta_restrict_coordinate (hz : IndependentSumAdditivity ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hF : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl

theorem uniformized_sum_comparison (hz : IndependentSumAdditivity ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω)) (hle_121 : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(PrimeLocalAnalysis.H fun ω => E β ω - E' β ω) := by
  rw [zeta_restrict_coordinate hz E a β hE, zeta_restrict_coordinate hz E' a β hle_121]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (siegel_uniformization_coordinate_1 hE β) (siegel_uniformization_coordinate_1 hle_121 β)

theorem uniformized_sum_distance_bound (hz : IndependentSumAdditivity ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω)) (hle_121 : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) *
        √(PrimeLocalAnalysis.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0)
      (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(PrimeLocalAnalysis.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i →
          (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ hle_121 hc, show E ∘ i = E' ∘ i from funext fun x => x.elim,
          dist_self]
      simp
    | insert β s hβ ih =>
      have commuting_matrix_polynomial_relation : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [commuting_matrix_polynomial_relation, hz.add E _ _ hE, hz.add E' _ _ hle_121, Finset.sum_insert hβ]
      exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add (uniformized_sum_comparison hz E E' a β hE hle_121) ih)
  simpa using hsplit Finset.univ

end

theorem prime_measure_condition_holds : prime_residue_bound_of_residue_measure := by
  intro hV h_arg_3791
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_5134, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE hle_121 hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', h_loc_18042⟩ := hle_121
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have h_le_5329 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) h_loc_18042
  have exh_100 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.residue_polynomial_1 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, PrimeLocalAnalysis.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.residue_polynomial_1) := by
    intro α
    have h1 := h_arg_5134 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', h_loc_18042⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left exh_100 (add_nonneg hp0 h_le_5329)
    linarith
  refine (uniformized_sum_distance_bound (S.moment_bounds_of_normalization P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(PrimeLocalAnalysis.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.residue_polynomial_1)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.exists_uniform_approximation_exponent (p + p') := by
        rw [ThresholdIndexedPath.exists_uniform_approximation_exponent, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.height_transfer_prime_residue_bound
