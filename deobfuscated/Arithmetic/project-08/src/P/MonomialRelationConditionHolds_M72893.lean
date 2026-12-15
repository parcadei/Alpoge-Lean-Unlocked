module
public import P.RelationCoeffWeightFiltration_M56690
public import Q.ArithmeticAction_M31110

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

def analytic_coordinate_filtration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    MultivariatePolynomial_2.Mri_100 (AnalyticCoordinateData K n ι) where
  F x := (weight_filtration_1 p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : AnalyticCoordinateData K n ι) ∈ weight_filtration_1 p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_filtration_1 p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_weight_filtration_add_2 ha hb

theorem witt_coefficient_shift {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m D) : MultivariatePolynomial_2.witt_coefficient_condition Φ ((n : ℤ) - 1) m (witt_vector_shift n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller h0
  have hs : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.exi_106
  have hneg : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (-1 : WittVector p S) := (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (Φ := Φ) (m := m)).exi_106
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ideal_morphism_transport (by omega)

theorem monomial_relation_condition_holds : monomial_relation_condition := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have h_loc_11879 : MultivariatePolynomial_2.witt_coefficient_condition (analytic_coordinate_filtration p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ weight_filtration_1 p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := witt_coefficient_shift n h_loc_11879
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (witt_vector_shift n D).coeff j ∈
      weight_filtration_1 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.exi_106 j (by omega)
    change (-witt_vector_shift n D).coeff j ∈
      weight_filtration_1 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
