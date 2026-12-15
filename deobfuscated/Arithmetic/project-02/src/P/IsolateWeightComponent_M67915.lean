import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace SubmoduleBasis

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem order_add_of_lt_1 (hC : Bou_101) (P : Place_1 L K) {a b : K} (ha : a ≠ 0) (hb : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a + 1) b) :
    P.valuation_pow_degree_le_of_total_degree_le (a + b) = P.valuation_pow_degree_le_of_total_degree_le a := by
  rcases hb with hb | hb
  · rw [hb, add_zero]
  · by_cases analytic_polynomial_condition_of_special_linear : b = 0
    · rw [analytic_polynomial_condition_of_special_linear, add_zero]
    · exact P.order_add_of_order_lt_1 hC ha (by omega)

theorem isolate_weight_component (hC : Bou_101) (h_arg_4449 : AdmissibleSubobjectAction) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : Place_1 L K)
    (h : arithmeticAction_1 φ P = P) (c : L) (v : K) (wed_100 : v ≠ 0) (hT : pull X φ v = c • v) :
    c = eventually_exists_algebraic_model φ P ^ (P.valuation_pow_degree_le_of_total_degree_le v + 2 * X.K P + 2) := by
  obtain ⟨-, -, hA⟩ := h_arg_4449 L K X
  have := ((hA φ φ).2.2.2.2.2.2 P h).2.1 v wed_100
  rw [hT, Algebra.smul_def, mul_div_assoc, div_self wed_100, mul_one,
    P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] at this
  exact this.2

end SubmoduleBasis

theorem modular_independence_subspace : normalized_moments_of_invariant_spans := by
  classical
  intro hC hE h_arg_4449 h_loc_13705 projective_scalar_extension L K _ _ _ _ X E φ e ζ d s hP P k O hfix h_loc_21134 hO
  have hR := (projective_scalar_extension L K X E φ e ζ d s hP).1
  obtain ⟨-, hsup, hind⟩ := hE L K e ζ (pull X φ) (X.R 2 E) hR
  have weierstrass_root_parameters : ∀ j ∈ O, ∃ v ∈ X.R 2 E, v ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le v + 2 * X.K P + 2 = j ∧
      pull X φ v = ζ ^ (j * k) • v := by
    intro j hj
    obtain ⟨q, hq, tan_101, h_loc_22326⟩ := hO j hj
    rw [← hsup] at hq
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ q).1 hq
    have h_loc_7493 : ∀ i, (μ i : K) ∈ X.R 2 E := fun i => (Submodule.mem_inf.1 (μ i).2).1
    have h_loc_7761 : ∀ i, pull X φ (μ i) = ζ ^ i • (μ i : K) := fun i =>
      Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 (μ i).2).2
    have hdist : ∀ i ∈ range e, ∀ i' ∈ range e, (μ i : K) ≠ 0 → (μ i' : K) ≠ 0 →
        P.valuation_pow_degree_le_of_total_degree_le (μ i : K) = P.valuation_pow_degree_le_of_total_degree_le (μ i' : K) → i = i' := by
      intro i hi i' hi' h0 h_loc_23187 ho
      have e1 := SubmoduleBasis.isolate_weight_component hC h_arg_4449 X φ P hfix _ _ h0 (h_loc_7761 i)
      have e2 := SubmoduleBasis.isolate_weight_component hC h_arg_4449 X φ P hfix _ _ h_loc_23187 (h_loc_7761 i')
      rw [ho, ← e2] at e1
      exact hP.prim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') e1
    have h1 : ∑ i ∈ (range e).filter (fun i => (μ i : K) ≠ 0), (μ i : K) = q :=
      (Finset.sum_filter_of_ne fun x _ hx => hx).trans hμ
    have eva_108 : ((range e).filter (fun i => (μ i : K) ≠ 0)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at h1
      exact tan_101 h1.symm
    obtain ⟨i0, mul_vec_mem_kernel, stable_subspace_of_commuting_span⟩ :=
      ((range e).filter (fun i => (μ i : K) ≠ 0)).exists_min_image (fun i => P.valuation_pow_degree_le_of_total_degree_le (μ i : K)) eva_108
    have hm0 := Finset.mem_filter.1 mul_vec_mem_kernel
    have h_mem_588 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le (μ i0 : K) + 1)
        (∑ i ∈ ((range e).filter (fun i => (μ i : K) ≠ 0)).erase i0, (μ i : K)) := by
      apply P.local_bound_sum hC.to_add_valuation_1
      intro i hi
      obtain ⟨hii, his⟩ := Finset.mem_erase.1 hi
      have hm := Finset.mem_filter.1 his
      right
      have h2 := stable_subspace_of_commuting_span i his
      have h3 : P.valuation_pow_degree_le_of_total_degree_le (μ i : K) ≠ P.valuation_pow_degree_le_of_total_degree_le (μ i0 : K) := fun h => hii (hdist i hm.1 i0 hm0.1 hm.2 hm0.2 h)
      omega
    have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le q = P.valuation_pow_degree_le_of_total_degree_le (μ i0 : K) := by
      rw [← h1, ← Finset.add_sum_erase _ _ mul_vec_mem_kernel]
      exact SubmoduleBasis.order_add_of_lt_1 hC P hm0.2 h_mem_588
    refine ⟨μ i0, h_loc_7493 i0, hm0.2, by rw [← h_loc_11950]; exact h_loc_22326, ?_⟩
    rw [h_loc_7761 i0]
    congr 1
    have e1 := SubmoduleBasis.isolate_weight_component hC h_arg_4449 X φ P hfix _ _ hm0.2 (h_loc_7761 i0)
    rw [← h_loc_11950, h_loc_22326, h_loc_21134, zpow_natCast] at e1
    rw [e1, ← pow_mul, mul_comm]
  choose! v h_le_18 height_cons_one_le_sum hvo h_loc_17048 using weierstrass_root_parameters
  have hli : LinearIndependent L (fun j : ↥O => v j) := by
    apply (h_loc_13705 L K P).1
    · intro j
      exact height_cons_one_le_sum j j.2
    · intro a b h
      change P.valuation_pow_degree_le_of_total_degree_le (v a) = P.valuation_pow_degree_le_of_total_degree_le (v b) at h
      have ha := hvo a a.2
      have hb := hvo b b.2
      apply Subtype.ext
      have : ((a : ℕ) : ℤ) = (b : ℕ) := by rw [← ha, ← hb, h]
      exact_mod_cast this
  have := (hind ↥O (fun j : ↥O => v j) (fun j => j * k) hli (fun j => h_le_18 j j.2) (fun j => h_loc_17048 j j.2)).1
  exact (Finset.sum_coe_sort O (fun j => ((j * k % e : ℕ) : ℝ) / e)).symm.trans_le this

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
