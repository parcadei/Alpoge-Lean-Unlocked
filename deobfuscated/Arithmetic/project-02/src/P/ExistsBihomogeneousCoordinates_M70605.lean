import P.FgAdjoinAndIsTranscendenceBasis_M69025

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {A B : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ}

theorem ProperFlatModel.exists_bihomogeneous_coordinates (admissible_polynomial_family_estimate : differential_field_hypothesis) (hA : laurent_subalgebra_condition A γ) (hB : ProperFlatModel A B) :
    A ≤ B ∧ IsIntegrallyClosed B ∧ ∃ γ', laurent_subalgebra_condition B γ' := by
  obtain ⟨B', γ', h₁, h₂, h₃, h₄, -⟩ := (admissible_polynomial_family_estimate.2 A γ hA).2.2.2
  obtain rfl : B' = B := SetLike.ext fun y => (h₁ y).trans (hB y).symm
  exact ⟨h₂, h₄, γ', h₃⟩

theorem laurent_subalgebra_monic_polynomial_condition.exists_monic_pair_decomposition (dl : laurent_subalgebra_monic_polynomial_condition) {γ' : ℕ} (hA : laurent_subalgebra_condition A γ) (hB : laurent_subalgebra_condition B γ') (i : A ≤ B)
    (hk : 0 < k)
    {φ f : A} (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) {D : ℂ[X]} (hD : D.Monic) (hd : pair_decomposition_condition k φ D) :
    ∃ D' η : ℂ[X], D'.Monic ∧ pair_decomposition_condition k (Subalgebra.inclusion i φ) D' ∧ η.Monic ∧ D = D' * η ^ 2 ∧
      γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨D', ⟨h₁, h₂⟩, -⟩ := (dl B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).1
  obtain ⟨η, h⟩ := (dl A γ k φ f hA hk hφ hf).2.2.2 B γ' i D D' hB hD h₁ hd h₂
  exact ⟨D', η, h₁, h₂, h⟩

theorem finite_relative_characters (admissible_polynomial_family_estimate : differential_field_hypothesis) (fl : differential_field_condition) (dl : laurent_subalgebra_monic_polynomial_condition) (hA : laurent_subalgebra_condition A γ) (hB : ProperFlatModel A B) :
    (relative_characters A B).Finite := by
  obtain ⟨i, -, γ', hB'⟩ := hB.exists_bihomogeneous_coordinates admissible_polynomial_family_estimate hA
  obtain ⟨φ, hφA, hφ⟩ := (admissible_polynomial_family_estimate.2 A γ hA).1 (2 * γ + 1) (by omega)
  obtain ⟨f, hfA, hf⟩ := (admissible_polynomial_family_estimate.2 A γ hA).1 (2 * γ + 1 + 1) (by omega)
  have hk : 0 < 2 * γ + 1 := by omega
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := (dl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).1
  obtain ⟨-, η, -, -, hη, -, -, h⟩ := dl.exists_monic_pair_decomposition hA hB' i hk (φ := ⟨φ, hφA⟩) (f := ⟨f, hfA⟩) hφ hf hD hd
  refine ((η.finite_setOfPred_isRoot hη.ne_zero).biUnion fun T _ =>
    (fl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).2.2.1 T).subset fun x hx => ?_
  refine mem_biUnion (x := x ⟨φ, hφA⟩) ?_ rfl
  have h0 := hx (aeval (⟨φ, hφA⟩ : A) η) fun z hz => by rw [coe_aeval_intermediate_field]; exact h z hz
  rwa [apply_aeval_eq_eval] at h0

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
