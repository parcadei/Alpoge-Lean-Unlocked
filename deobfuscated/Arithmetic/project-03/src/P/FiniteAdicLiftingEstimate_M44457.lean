module
public import P.BinaryCrossEntropySum_M63878

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteTypeCardinality
open Finset Real LogarithmicSums
open scoped Classical

private lemma component_size_mono_1 {Ω : Type} (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.analytic_component_size E ≤ μ.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma component_size_nonneg {Ω : Type} (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem finite_adic_lifting_estimate (exists_bihomogeneous_coordinates : number_field_arithmetic_condition_2) (ε : ℝ) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : AdicLiftingConditions Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.adic_lifting_property →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.analytic_component_size (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.analytic_component_size (fun ω => A (c ω) (Z ω)) * μ.analytic_component_size (fun ω => B (V ω))) →
    μ.observable_dependence W (fun ω => (c ω, Z ω + V ω)) →
    μ.analytic_component_size (fun ω => V ω < 0) ≤ θ → μ.analytic_component_size (fun ω => 0 < V ω) ≤ θ → ∀ η : ℝ, 0 < η →
    μ.joint_information (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W ≤
      3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.analytic_component_size (fun ω => c ω = l) *
        log_weight (μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) +
        μ.analytic_component_size (fun ω => 0 < V ω)) + η := by
  obtain ⟨θ, hθ, h_le_327, hW⟩ := ExponentialEstimates.exists_small_log_parameters ε hε congruent_one_pow
  refine ⟨θ, hθ, h_le_327, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind dif_105 hneg hpos η hη
  set w := μ.analytic_component_size (fun ω => 0 < V ω) with h_arg_482
  have hw0 : 0 ≤ w := component_size_nonneg μ hμ _
  have hM : ∀ l, 0 ≤ μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l) ∧
      μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (component_size_nonneg μ hμ _) (component_size_nonneg μ hμ _), div_le_one_of_le₀ ?_ (component_size_nonneg μ hμ _)⟩
    exact component_size_mono_1 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) * -Real.log t + -Real.log (1 - t) +
        (μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (log_weight (μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) + w) + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hpos hη
  choose t q exc_101 mem_base_of_mem_dvr_localizations tan_101 tangent_size_one_of_height_axioms hbound using hex
  let x : Ω → Prop := fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => ((1 / 2 : ℝ) < ((Z ω + V ω : ℤ) : ℝ), c ω)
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
  have h_loc_2946 : ∀ z : ℤ, (1 / 2 : ℝ) < (z : ℝ) ↔ 0 < z := by
    intro z
    constructor
    · intro h
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ z := by exact_mod_cast h
      linarith
  have h_loc_12456 : ∑ l ∈ μ.supp.image c, μ.analytic_component_size (fun ω => c ω = l) = 1 := by
    have := FiniteEnumeration_11.sum_fiber_mass μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold AdicLiftingConditions.analytic_component_size
    simpa using hμ.2
  have eve_101 : ∀ l ∈ μ.supp.image c, ∑ g : Prop, ((μ.analytic_component_size fun ω => x ω ∧ Y ω = (g, l)) * -Real.log (Q (g, l)) +
      (μ.analytic_component_size fun ω => ¬ x ω ∧ Y ω = (g, l)) * -Real.log (1 - Q (g, l))) ≤
      μ.analytic_component_size (fun ω => c ω = l) * (3 * ε / 256 * (log_weight
        (μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) + w) + η) := by
    intro l _
    rw [Fintype.sum_Prop]
    set m := μ.analytic_component_size (fun ω => c ω = l) with hm
    set A := μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) with h_arg_13123
    set P := A / m with h_arg_7160
    have hm0 : 0 ≤ m := component_size_nonneg μ hμ _
    have h_measurable_7 : A ≤ m := component_size_mono_1 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ h_measurable_7) (component_size_nonneg μ hμ _)
      · rw [h_arg_7160]; field_simp
    have h_loc_21966 : Q (True, l) = q l := by simp [Q]
    have hQF : Q (False, l) = t l := by simp [Q]
    rw [h_loc_21966, hQF]
    have e1 : (μ.analytic_component_size fun ω => x ω ∧ Y ω = (True, l)) ≤ A := component_size_mono_1 μ hμ fun ω h => by
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact ⟨h.2.2, (h_loc_2946 _).mp h.1⟩
    have e2 : (μ.analytic_component_size fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤ m * w := by
      have := hind (fun l' _ => l' = l) (fun v => 0 < v)
      rw [h_arg_482, ← this]
      refine component_size_mono_1 μ hμ fun ω h => ?_
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      refine ⟨h.2.2, ?_⟩
      have h1 := (h_loc_2946 _).mp h.2.1
      have h2 : ¬ 0 < Z ω := fun h' => h.1 ((h_loc_2946 _).mpr h')
      omega
    have spe_100 : (μ.analytic_component_size fun ω => x ω ∧ Y ω = (False, l)) ≤ A * θ := by
      have := hind (fun l' z => l' = l ∧ 0 < z) (fun v => v < 0)
      calc _ ≤ μ.analytic_component_size (fun ω => (c ω = l ∧ 0 < Z ω) ∧ V ω < 0) := component_size_mono_1 μ hμ fun ω h => by
              simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
              have h1 := (h_loc_2946 _).mp h.1
              have h2 : ¬ 0 < Z ω + V ω := fun h' => h.2.1 ((h_loc_2946 _).mpr h')
              exact ⟨⟨h.2.2, h1⟩, by omega⟩
        _ = A * μ.analytic_component_size (fun ω => V ω < 0) := this
        _ ≤ A * θ := mul_le_mul_of_nonneg_left hneg (component_size_nonneg μ hμ _)
    have finite_prime_condition_of_max_valuation_diff : (μ.analytic_component_size fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ m := component_size_mono_1 μ hμ fun ω h => by
      simp only [Y, Prod.mk.injEq] at h
      exact h.2.2
    have n1 := hnl (True, l)
    have power_growth_estimate_of_le_pow := hnl (False, l)
    rw [h_loc_21966] at n1
    rw [hQF] at power_growth_estimate_of_le_pow
    have f1 := mul_le_mul_of_nonneg_right e1 n1.1
    have f2 := mul_le_mul_of_nonneg_right e2 n1.2
    have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right spe_100 power_growth_estimate_of_le_pow.1
    have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_right finite_prime_condition_of_max_valuation_diff power_growth_estimate_of_le_pow.2
    have hb := mul_le_mul_of_nonneg_left (hbound l) hm0
    rw [← h_arg_13123, ← hm, ← h_arg_7160] at hb
    have hP0 : 0 ≤ P := div_nonneg (component_size_nonneg μ hμ _) hm0
    have g1 : 0 ≤ m * (θ * P * -Real.log (t l)) := by have := power_growth_estimate_of_le_pow.1; positivity
    have g2 : 0 ≤ m * (2 * θ * P * -Real.log (1 - q l)) := by have := n1.2; positivity
    rw [hA] at f1 map_ring_bifiltration_exp_mul_exp
    nlinarith
  calc μ.joint_information x W ≤ _ := rational_function_derivation_identity.trans rat_func_derivation_identity
    _ ≤ _ := by convert step3 using 3
    _ ≤ ∑ l ∈ μ.supp.image c, μ.analytic_component_size (fun ω => c ω = l) * (3 * ε / 256 * (log_weight
        (μ.analytic_component_size (fun ω => c ω = l ∧ 0 < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) + w) + η) := Finset.sum_le_sum eve_101
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_loc_12456, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end Corollaries_1.SumProduct_1.FiniteTypeCardinality
