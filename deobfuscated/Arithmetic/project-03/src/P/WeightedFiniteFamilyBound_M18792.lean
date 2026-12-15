module
public import P.BinaryCrossEntropySum_M63878

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteLiftingFamily
open Finset Real
open scoped Classical

private lemma component_size_mono_1 {Ω : Type} (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.analytic_component_size E ≤ μ.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma component_size_nonneg {Ω : Type} (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem weighted_finite_family_bound (exists_bihomogeneous_coordinates : number_field_arithmetic_condition_2) {Ω δ γ : Type} (μ : AdicLiftingConditions Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ)
    (hμ : μ.adic_lifting_property) (dif_105 : μ.observable_dependence W (fun ω => (c ω, Z ω + V ω))) (ρ : ℝ) (t q : δ → ℝ)
    (exc_101 : ∀ l, 0 < t l) (mem_base_of_mem_dvr_localizations : ∀ l, t l < 1) (tan_101 : ∀ l, 0 < q l) (tangent_size_one_of_height_axioms : ∀ l, q l < 1) :
    μ.joint_information (fun ω => ρ < (Z ω : ℝ)) W ≤ ∑ l ∈ μ.supp.image c,
      ((μ.analytic_component_size fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.analytic_component_size fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.analytic_component_size fun ω => c ω = l ∧ ρ < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.analytic_component_size fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) := by
  let x : Ω → Prop := fun ω => ρ < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => (ρ < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, exc_101, mem_base_of_mem_dvr_localizations, tan_101, tangent_size_one_of_height_axioms]
  have hdet' : μ.observable_dependence W Y := by
    intro ω hω ω' h_loc_10146 h
    have := dif_105 ω hω ω' h_loc_10146 h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have rational_function_derivation_identity : μ.joint_information x W ≤ μ.joint_information x Y := (exists_bihomogeneous_coordinates μ x Y W hμ).2.2.2.1 hdet'
  have rat_func_derivation_identity := FiniteLogSum_1.binary_cross_entropy_sum μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.analytic_component_size fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.analytic_component_size fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.analytic_component_size fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.analytic_component_size fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (component_size_nonneg μ hμ _) (hnl y).1) (mul_nonneg (component_size_nonneg μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  calc μ.joint_information x W ≤ _ := rational_function_derivation_identity.trans rat_func_derivation_identity
    _ ≤ _ := by convert step3 using 3
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Fintype.sum_Prop]
      have h_loc_21966 : Q (True, l) = q l := by simp [Q]
      have hQF : Q (False, l) = t l := by simp [Q]
      rw [h_loc_21966, hQF]
      have n1 := hnl (True, l)
      have power_growth_estimate_of_le_pow := hnl (False, l)
      rw [h_loc_21966] at n1
      rw [hQF] at power_growth_estimate_of_le_pow
      have e1 : (μ.analytic_component_size fun ω => x ω ∧ Y ω = (True, l)) ≤ μ.analytic_component_size fun ω => c ω = l ∧ ρ < (Z ω : ℝ) :=
        component_size_mono_1 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1⟩
      have e2 : (μ.analytic_component_size fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤
          μ.analytic_component_size fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        component_size_mono_1 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have spe_100 : (μ.analytic_component_size fun ω => x ω ∧ Y ω = (False, l)) ≤
          μ.analytic_component_size fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        component_size_mono_1 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have finite_prime_condition_of_max_valuation_diff : (μ.analytic_component_size fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ μ.analytic_component_size fun ω => c ω = l :=
        component_size_mono_1 μ hμ fun ω h => by
          simp only [Y, Prod.mk.injEq] at h
          exact h.2.2
      have f1 := mul_le_mul_of_nonneg_right e1 n1.1
      have f2 := mul_le_mul_of_nonneg_right e2 n1.2
      have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right spe_100 power_growth_estimate_of_le_pow.1
      have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_right finite_prime_condition_of_max_valuation_diff power_growth_estimate_of_le_pow.2
      linarith

end Corollaries_1.SumProduct_1.FiniteLiftingFamily
