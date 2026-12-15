module
public import P.ExistsCenterOfProper_M06366
public import P.ValuationUnitAdjoinReduction_M54213
public import P.ExistsMinimalValuationMinor_M26682

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6
open AbcStatement_1

private theorem log_jacobian_eq_prod_mul_det (P : Pair) (u : Fin P.n → P.K) :
    P.der_117 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.aev_100 j (u i)).det := by
  rw [Pair.der_117, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

private theorem logarithmic_jacobian_det (P : Pair) (b : Fin (P.M + 1)) (σ₀ : Fin P.n → Fin (P.M + 1))
    (u : Fin P.n → P.K) (hdu : ∀ i j, P.aev_100 j (u i) = P.aev_100 j (P.x (σ₀ i) / P.x b)) :
    P.der_117 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.aev_100 j (P.x (σ₀ i) / P.x b)).det := by
  rw [log_jacobian_eq_prod_mul_det]
  simp only [hdu]

theorem determinant_valuation_of_units (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (σ₀ : Fin P.n → Fin (P.M + 1))
    (h₀ : (Matrix.of fun i j => P.aev_100 j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.aev_100 j (u i) = P.aev_100 j (P.x (σ₀ i) / P.x b)) : P.der_117 u ≠ 0 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  rw [logarithmic_jacobian_det P b σ₀ u hdu]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu0 i)) h₀

theorem determinant_valuation_of_maximal_minor (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (σ₀ : Fin P.n → Fin (P.M + 1))
    (h_ne_zero_819 : ∀ σ : Fin P.n → Fin (P.M + 1),
      O.valuation (Matrix.of fun i j => P.aev_100 j (P.x (σ i) / P.x b)).det ≤
      O.valuation (Matrix.of fun i j => P.aev_100 j (P.x (σ₀ i) / P.x b)).det)
    (h₀ : (Matrix.of fun i j => P.aev_100 j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.aev_100 j (u i) = P.aev_100 j (P.x (σ₀ i) / P.x b))
    (w : Fin P.n → P.K) (hw : ∀ i, O.valuation (w i) = 1)
    (hws : ∀ i, ∃ s ∈ P.exists_chart_for_parameter_fiber b, O.valuation s = 1 ∧ s * w i ∈ P.exists_chart_for_parameter_fiber b) :
    P.der_117 w / P.der_117 u ∈ O := by
  have hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range fun l => P.x l / P.x b), a ∈ O :=
    fun a ha => chart_element_mem_valuation_ring P O b hQ hx ha
  have hc : ∀ i, ∃ c : Fin (P.M + 1) → P.K, (∀ l, c l ∈ O) ∧
      ∀ D : Derivation ℚ P.K P.K, D (w i) / w i = ∑ l, c l * D (P.x l / P.x b) := by
    intro i
    obtain ⟨s, hs, hs₁, hlo_119⟩ := hws i
    exact valuation_unit_adjoin_reduction O (fun l => P.x l / P.x b) hA hs hs₁ hlo_119 (hw i)
  choose C torsion_points hC using hc
  have h_le_8654 : P.der_117 w = (Matrix.of fun i j => ∑ l, C i l * P.aev_100 j (P.x l / P.x b)).det := by
    rw [Pair.der_117]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hC i (P.aev_100 j)
  have hmem :=
    exists_minimal_valuation_minor O (fun l j => P.aev_100 j (P.x l / P.x b)) σ₀ h_ne_zero_819 h₀ C torsion_points
  have height_bound_prod : ∏ i, u i ∈ O := prod_mem fun i _ => (O.valuation_le_one_iff _).mp (hu i).le
  have key : ∀ X D p : P.K, X / (p⁻¹ * D) = p * (X / D) := fun X D p => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [h_le_8654, logarithmic_jacobian_det P b σ₀ u hdu, Finset.prod_inv_distrib, key]
  exact mul_mem height_bound_prod hmem

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6
