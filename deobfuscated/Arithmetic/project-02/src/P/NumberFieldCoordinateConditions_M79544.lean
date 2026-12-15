import P.HomogeneousSystemOfIntegralExtension_M70292
noncomputable section
namespace w_arith.EffectiveForm_1
namespace AdjoinedCoordinates
open MvPolynomial V.SchemeSetting_1 SearchHeights_1

def Num_100 (E : List Sea_100) (x : ℕ → ℂ) (n : ℕ) (D : MvPolynomial ℕ ℤ) (auxiliary_coefficient_polynomial R : ℕ → MvPolynomial ℕ ℤ) : Prop :=
  aeval x D ≠ 0 ∧ ∀ θ : ℂ, aeval x D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x (auxiliary_coefficient_polynomial k) * θ ^ k = 0 →
    ∀ c ∈ E, c.val (exists_iterate_close_to_constant x fun i => if i < exists_uniform_lattice_bound_1 E then aeval (bound_of_adjoint_spectral_condition θ x) (R i) / aeval x D else 0) = 0

theorem aeval_spectral_sum (x : ℕ → ℂ) (D : MvPolynomial ℕ ℤ) (p : Polynomial (IntermediateField.adjoin ℚ (Set.range x)))
    (P : ℕ → MvPolynomial ℕ ℤ) (hP : ∀ k, (p.coeff k : ℂ) * aeval x D = aeval x (P k)) (s : ℂ) :
    aeval (bound_of_adjoint_spectral_condition s x) (∑ k ∈ Finset.range (p.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k) =
      aeval x D * Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (bound_of_adjoint_spectral_condition s x ∘ Nat.succ) = x := rfl
  have e0 : bound_of_adjoint_spectral_condition s x 0 = s := rfl
  rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
  ring

theorem lie_word_functional_of_index_bounds (tendsto_coeff_sum_smul : PowerClassTransfer) (E : List Sea_100) (x : ℕ → ℂ) (hs : siegel_scale_estimate E x) :
    ∃ n D auxiliary_coefficient_polynomial R, Num_100 E x n D auxiliary_coefficient_polynomial R := by
  classical
  obtain ⟨y, hy, halg⟩ := tendsto_coeff_sum_smul.witness E x hs
  obtain ⟨θ, hθ, q, hq⟩ := exists_primitive_residue_multiple E x y hy halg
  let W := minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ
  have hN : 0 < W.natDegree := minpoly.natDegree_pos hθ
  have h_monic_17 : W.coeff W.natDegree = 1 := (minpoly.monic hθ).coeff_natDegree
  let l : List ℂ := (List.range (W.natDegree + 1)).map (fun k => (W.coeff k : ℂ)) ++
    (List.range (exists_uniform_lattice_bound_1 E)).flatMap fun i => (List.range ((q i).natDegree + 1)).map fun k => ((q i).coeff k : ℂ)
  have hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact (W.coeff k).2
    · obtain ⟨i, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact ((q i).coeff k).2
  obtain ⟨D, hD, hP⟩ := exists_common_aeval_denominator x l hl
  have h_loc_19122 : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (W.coeff k : ℂ) * aeval x D = aeval x P := by
    intro k
    by_cases hk : k < W.natDegree + 1
    · exact hP _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have h_loc_3991 : ∀ i k, ∃ P : MvPolynomial ℕ ℤ, i < exists_uniform_lattice_bound_1 E → ((q i).coeff k : ℂ) * aeval x D = aeval x P := by
    intro i k
    by_cases hi : i < exists_uniform_lattice_bound_1 E
    · by_cases hk : k < (q i).natDegree + 1
      · obtain ⟨P, e⟩ := hP _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩))
        exact ⟨P, fun _ => e⟩
      · refine ⟨0, fun _ => ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · exact ⟨0, fun h => absurd h hi⟩
  choose auxiliary_coefficient_polynomial h_loc_19122 using h_loc_19122
  choose MapComplexityBound h_loc_3991 using h_loc_3991
  let R : ℕ → MvPolynomial ℕ ℤ := fun i =>
    ∑ k ∈ Finset.range ((q i).natDegree + 1), rename Nat.succ (MapComplexityBound i k) * X 0 ^ k
  have hR : ∀ i < exists_uniform_lattice_bound_1 E, ∀ s, aeval (bound_of_adjoint_spectral_condition s x) (R i) = aeval x D * Polynomial.aeval s (q i) :=
    fun i hi s => aeval_spectral_sum x D (q i) (MapComplexityBound i) (fun k => h_loc_3991 i k hi) s
  have h_loc_4569 : ∀ s : ℂ, aeval x D * s ^ (W.natDegree - 1 + 1) +
      ∑ k ∈ Finset.range (W.natDegree - 1 + 1), aeval x (auxiliary_coefficient_polynomial k) * s ^ k = aeval x D * Polynomial.aeval s W := by
    intro s
    rw [Nat.sub_add_cancel hN, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, h_monic_17, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← h_loc_19122 k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    · simp
  refine ⟨W.natDegree - 1, D, auxiliary_coefficient_polynomial, R, hD, fun θ' h_loc_10794 c hc => ?_⟩
  rw [h_loc_4569] at h_loc_10794
  have h_ne_zero_699 : Polynomial.aeval θ' W = 0 := (mul_eq_zero.mp h_loc_10794).resolve_left hD
  have := hq θ' h_ne_zero_699 c hc
  refine Eq.trans ?_ this
  congr 2
  funext i
  by_cases hi : i < exists_uniform_lattice_bound_1 E
  · simp only [hi, ite_true]
    rw [hR i hi, mul_div_cancel_left₀ _ hD]
  · simp [hi]

end AdjoinedCoordinates
end w_arith.EffectiveForm_1
