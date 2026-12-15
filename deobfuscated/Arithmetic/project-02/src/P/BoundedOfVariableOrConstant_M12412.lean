module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.local_valuation_condition_7
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety
open MvPolynomial

variable {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}

private theorem bounded_of_lift {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : g ≤ g')
    (hQ : Bounded_1 g Q) : Bounded_1 g' Q :=
  ⟨hQ.1.trans h, hQ.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_of_lift h hb, hz⟩

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (1 : K) := by
  classical
  have eva_108 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right eva_108.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair eva_108, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

def pair_of_derivation_basis_1 (𝒜 : V.PolynomialReconstructionConditions q s) (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : Pair where
  K := V.K
  M := s
  x := Fin.cons 1 (𝒜.t 0)
  x_zero := rfl
  x_ne := Fin.cases one_ne_zero (𝒜.ne_zero 0)
  integral_comparison_eq := by
    refine eq_top_iff.2 (le_trans (le_of_eq 𝒜.local_ratio_and_ne_zero.symm) (IntermediateField.adjoin.mono _ _ _ ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩
  n := V.dim
  aev_100 := aev_100
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def reconstruction_index (𝒜 : V.PolynomialReconstructionConditions q s) : Fin V.dim → Fin (s + 1) := fun i => (𝒜.base i).succ

theorem derivation_basis_coordinates_comp (𝒜 : V.PolynomialReconstructionConditions q s) (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) :
    (pair_of_derivation_basis_1 𝒜 aev_100).x ∘ reconstruction_index 𝒜 = 𝒜.τ := by
  funext i
  rfl

theorem polynomial_reconstruction_bound {𝒜 : V.PolynomialReconstructionConditions q s} {g g' : ℕ} (h : 𝒜.Pol_100 g) (hg : g + 1 ≤ g')
    (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : height_index_condition g' (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜) := by
  obtain ⟨hqs, ht⟩ := h
  refine ⟨?_, 𝒜.independent, fun b => ?_, fun _ => bounded_of_variable_or_constant g'⟩
  · change s + 1 ≤ g'
    omega
  · change Alg_102 g' 𝒜.τ ((Fin.cons 1 (𝒜.t 0) : Fin (s + 1) → V.K) b)
    refine Fin.cases ?_ (fun j => ?_) b
    · exact alg_103 _ (by omega)
    · exact alg_of_size_mono (by omega) (ht 0 j)

theorem derivation_index_admissible (𝒜 : V.PolynomialReconstructionConditions q s) (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0) : GeometricAuxiliaryHypotheses.admissible_multi_index (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜) := by
  intro i j
  exact has_deriv_at_radial_eval i j

end w_arith.MonotoneChainCompleteness.local_valuation_condition_7
