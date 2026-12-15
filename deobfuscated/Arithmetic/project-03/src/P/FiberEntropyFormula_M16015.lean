module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.AdicLiftingConditions.FiniteLogSums_4
open Finset Real
open scoped Classical
variable {Ω α β γ : Type}

theorem sum_weights_eq_sum_fibers [DecidableEq γ] (μ : AdicLiftingConditions Ω) (U : Ω → γ) (F : γ → ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * F (U ω) = ∑ u ∈ μ.supp.image U, μ.analytic_component_size (fun ω => U ω = u) * F u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := μ.supp.image U) (fun ω h => mem_image_of_mem U h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [analytic_component_size, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun ω h => ?_
  · ext; simp
  · simp only [Finset.mem_filter] at h; rw [h.2]

theorem sum_fiber_probabilities [DecidableEq γ] (μ : AdicLiftingConditions Ω) (U : Ω → γ) :
    ∑ u ∈ μ.supp.image U, μ.analytic_component_size (fun ω => U ω = u) = ∑ ω ∈ μ.supp, μ.w ω := by
  simpa using (sum_weights_eq_sum_fibers μ U (fun _ => (1 : ℝ))).symm

theorem component_size_nonneg (μ : AdicLiftingConditions Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hw ω

theorem weight_le_component_size (μ : AdicLiftingConditions Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (h : ω ∈ μ.supp) (hE : E ω) :
    μ.w ω ≤ μ.analytic_component_size E :=
  Finset.single_le_sum (f := μ.w) (fun ω _ => hw ω) (mem_filter.2 ⟨h, hE⟩)

theorem fiber_entropy_formula (μ : AdicLiftingConditions Ω) (X : Ω → α) :
    μ.exists_uniform_residue_bound X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.analytic_component_size fun ω' => X ω' = X ω) := by
  rw [sum_weights_eq_sum_fibers μ X (fun x => -Real.log (μ.analytic_component_size fun ω' => X ω' = x)), exists_uniform_residue_bound]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [negMulLog]; ring

theorem conditional_probability_eq_ratio (μ : AdicLiftingConditions Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (Y : Ω → β) :
    μ.joint_information X Y = ∑ ω ∈ μ.supp, μ.w ω *
      -Real.log (μ.analytic_component_size (fun ω' => X ω' = X ω ∧ Y ω' = Y ω) / μ.analytic_component_size (fun ω' => Y ω' = Y ω)) := by
  rw [joint_information, fiber_entropy_formula, fiber_entropy_formula, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω h => ?_
  rcases (hw ω).eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 := weight_le_component_size μ hw h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩
  have h2 := weight_le_component_size μ hw h (E := fun ω' => Y ω' = Y ω) rfl
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [Prod.mk.injEq]
  ring

theorem joint_information_le_log_bound (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β) (Q : α → β → ℝ)
    (h_ne_zero_368 : ∀ a b, 0 ≤ Q a b) (h_loc_3705 : ∀ b, ∑ a ∈ μ.supp.image X, Q a b ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) (Y ω)) :
    μ.joint_information X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) (Y ω)) := by
  set BinaryPolynomial_1 : α → β → ℝ := fun a b => μ.analytic_component_size (fun ω' => X ω' = a ∧ Y ω' = b) with hP2
  set scaled_corrections_mem_valuation_subring : β → ℝ := fun b => μ.analytic_component_size (fun ω' => Y ω' = b) with hP1
  have key : ∀ ω ∈ μ.supp, μ.w ω * -Real.log (BinaryPolynomial_1 (X ω) (Y ω) / scaled_corrections_mem_valuation_subring (Y ω)) -
      μ.w ω * -Real.log (Q (X ω) (Y ω)) ≤
      μ.w ω * (Q (X ω) (Y ω) * scaled_corrections_mem_valuation_subring (Y ω) / BinaryPolynomial_1 (X ω) (Y ω)) - μ.w ω := by
    intro ω h
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    have h1 : 0 < BinaryPolynomial_1 (X ω) (Y ω) := lt_of_lt_of_le h0 (weight_le_component_size μ hμ.1 h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩)
    have h2 : 0 < scaled_corrections_mem_valuation_subring (Y ω) := lt_of_lt_of_le h0 (weight_le_component_size μ hμ.1 h (E := fun ω' => Y ω' = Y ω) rfl)
    have hq := hpos ω h h0
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < Q (X ω) (Y ω) * scaled_corrections_mem_valuation_subring (Y ω) / BinaryPolynomial_1 (X ω) (Y ω) by positivity)
    rw [Real.log_div (by positivity) h1.ne', Real.log_mul hq.ne' h2.ne'] at hl
    rw [Real.log_div h1.ne' h2.ne']
    nlinarith
  rw [conditional_probability_eq_ratio μ hμ.1]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ.2] at hsum
  have hb : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) (Y ω) * scaled_corrections_mem_valuation_subring (Y ω) / BinaryPolynomial_1 (X ω) (Y ω)) ≤ 1 := by
    rw [sum_weights_eq_sum_fibers μ (fun ω => (X ω, Y ω)) (fun p => Q p.1 p.2 * scaled_corrections_mem_valuation_subring p.2 / BinaryPolynomial_1 p.1 p.2)]
    refine le_trans (Finset.sum_le_sum fun p _ => (?_ : _ ≤ Q p.1 p.2 * scaled_corrections_mem_valuation_subring p.2)) ?_
    · have he : μ.analytic_component_size (fun ω => (X ω, Y ω) = p) = BinaryPolynomial_1 p.1 p.2 := by
        simp only [hP2, Prod.ext_iff]
      rw [he]
      rcases eq_or_ne (BinaryPolynomial_1 p.1 p.2) 0 with h0 | h0
      · simp only [h0, zero_mul]
        exact mul_nonneg (h_ne_zero_368 _ _) (component_size_nonneg μ hμ.1 _)
      · rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
    calc _ ≤ ∑ p ∈ (μ.supp.image X) ×ˢ (μ.supp.image Y), Q p.1 p.2 * scaled_corrections_mem_valuation_subring p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            mul_nonneg (h_ne_zero_368 _ _) (component_size_nonneg μ hμ.1 _)
          intro p hp
          obtain ⟨ω, hω, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨mem_image_of_mem X hω, mem_image_of_mem Y hω⟩
      _ = ∑ b ∈ μ.supp.image Y, (∑ a ∈ μ.supp.image X, Q a b) * scaled_corrections_mem_valuation_subring b := by
          rw [Finset.sum_product_right]
          simp only [Finset.sum_mul]
      _ ≤ ∑ b ∈ μ.supp.image Y, scaled_corrections_mem_valuation_subring b := by
          refine Finset.sum_le_sum fun b _ => ?_
          have := h_loc_3705 b
          have := component_size_nonneg μ hμ.1 (fun ω' => Y ω' = b)
          nlinarith
      _ = 1 := by rw [sum_fiber_probabilities, hμ.2]
  linarith
