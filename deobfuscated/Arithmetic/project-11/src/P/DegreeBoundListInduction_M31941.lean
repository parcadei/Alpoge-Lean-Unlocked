import P.FgAdjoinAndIsTranscendenceBasis_M08708

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private theorem degree_bound_list_induction (M : ProjectiveImageCriterion K δ Λ) (hδ : 1 ≤ δ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4) (A : (𝓞 K)[X][X]) (k n : ℕ)
    (hk : k + l.length ≤ 2 * δ ^ 5) (hn : n + 6 * δ ^ 3 * l.length ≤ 14 * δ ^ 8)
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (transform_bivariate_polynomial_1 M l A k).natDegree ≤ n + 6 * δ ^ 3 * l.length ∧
      (∀ j, ((transform_bivariate_polynomial_1 M l A k).coeff j).natDegree ≤ n + 6 * δ ^ 3 * l.length) ∧
      bivariate_polynomial_height_1 (transform_bivariate_polynomial_1 M l A k) ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * bivariate_polynomial_height_1 A := by
  induction l generalizing A k n with
  | nil => simpa [transform_bivariate_polynomial_1] using ⟨hA, hA'⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.1 ≤ δ ∧ q.2 ≤ 2 * δ ^ 4 := fun q hq => hl q (by simp [hq])
    simp only [List.length_cons] at hk hn ⊢
    have exists_square_parameter_configuration : transform_bivariate_polynomial_1 M (p :: l) A k = transform_bivariate_polynomial_1 M l (projective_auxiliary_polynomial M p.1 p.2 k A) (k + 1) := rfl
    obtain ⟨hd, hd'⟩ := auxiliary_polynomial_degree_bounds M p.1 p.2 k n A hA hA'
    have hh := auxiliary_polynomial_height_bound M hδ p.1 p.2 k n hp.1 hp.2 (by omega) (by nlinarith) A hA hA'
    obtain ⟨h1, h2, h3⟩ := ih hl' (projective_auxiliary_polynomial M p.1 p.2 k A) (k + 1) (n + 6 * δ ^ 3) (by omega)
        (by nlinarith) hd hd'
    rw [exists_square_parameter_configuration]
    refine ⟨by nlinarith, fun j => by nlinarith [h2 j], ?_⟩
    calc bivariate_polynomial_height_1 (transform_bivariate_polynomial_1 M l (projective_auxiliary_polynomial M p.1 p.2 k A) (k + 1))
        ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * bivariate_polynomial_height_1 (projective_auxiliary_polynomial M p.1 p.2 k A) := h3
      _ ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * (Real.exp (3 * Λ + 100 * δ) * bivariate_polynomial_height_1 A) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = Real.exp (3 * Λ + 100 * δ) ^ (l.length + 1) * bivariate_polynomial_height_1 A := by ring

theorem degree_and_coeff_bounds (M : ProjectiveImageCriterion K δ Λ) (hδ : 1 ≤ δ) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ 2 * δ ^ 3)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ 2 * δ ^ 3) :
    (projective_polynomial_transform M δ (2 * δ ^ 4) A).natDegree ≤ 14 * δ ^ 8 ∧
      (∀ j, ((projective_polynomial_transform M δ (2 * δ ^ 4) A).coeff j).natDegree ≤ 14 * δ ^ 8) ∧
      bivariate_polynomial_height_1 (projective_polynomial_transform M δ (2 * δ ^ 4) A) ≤ Real.exp
          ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * bivariate_polynomial_height_1 A := by
  set l := (List.range δ).flatMap fun e => (List.range (2 * δ ^ 4)).map fun i =>
      (e + 1, 2 * δ ^ 4 - i) with hl
  have hlen : l.length = 2 * δ ^ 5 := by
    simp [hl, List.length_flatMap, List.sum_replicate]
    ring
  have hmem : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4 := by
    intro p hp
    simp only [hl, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨e, he, i, -, rfl⟩ := hp
    exact ⟨by simp; omega, by simp⟩
  have h_le_3988 : 2 * δ ^ 3 + 6 * δ ^ 3 * (2 * δ ^ 5) ≤ 14 * δ ^ 8 := by
    have : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    nlinarith
  obtain ⟨h1, h2, h3⟩ := degree_bound_list_induction M hδ l hmem A 0 (2 * δ ^ 3) (by omega)
      (by rw [hlen]; exact h_le_3988) hA hA'
  rw [hlen] at h1 h2 h3
  refine ⟨h1.trans h_le_3988, fun j => (h2 j).trans h_le_3988, ?_⟩
  change bivariate_polynomial_height_1 (transform_bivariate_polynomial_1 M l A 0) ≤ _
  rw [← Real.exp_nat_mul] at h3
  convert h3 using 3
  push_cast
  ring

end ExplicitBounds_1.NumberFieldPlaces_1
