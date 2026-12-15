module
public import Q.LinearFactorPowDvdOfWeightGap_M32042

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

namespace Siegel_1

lemma tsum_geometric_tail_1 (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  have hg : Function.Injective (fun t : ℕ => t + d) := add_left_injective d
  rw [← hg.tsum_eq]
  · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro s hs
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
    exact ⟨s - d, Nat.sub_add_cancel hs.1⟩

open Classical in
lemma addition_formula_derivatives {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext a
  rw [mul_comm ((1 - x)⁻¹), ← tsum_geometric_tail_1 x (σ a)]
  congr 1; ext s; split_ifs <;> simp

end Siegel_1

theorem exists_nonzero_relation_of_card_lt {A C k : Type*} [Field k] (σ : A → ℕ) (norm_kronecker_eq_mul : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ norm_kronecker_eq_mul c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → norm_kronecker_eq_mul c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  set is_double_indexing : ℕ → ℝ≥0∞ := fun s => ∑' a, if σ a ≤ s then (1:ℝ≥0∞) else 0 with h_mem_1609
  set ideal_variable_locus : ℕ → ℝ≥0∞ := fun s => ∑' c, if norm_kronecker_eq_mul c ≤ s then (1:ℝ≥0∞) else 0 with h_loc_10562
  have h1x : (1 - x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have h_ne_95 : (1 - x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne'
  have hlt : ∑' s, x ^ s * ideal_variable_locus s < ∑' s, x ^ s * is_double_indexing s := by
    simp only [h_mem_1609, h_loc_10562]
    rw [Siegel_1.addition_formula_derivatives, Siegel_1.addition_formula_derivatives]; exact ENNReal.mul_lt_mul_right h1x h_ne_95 h
  obtain ⟨s, hs⟩ : ∃ s, ideal_variable_locus s < is_double_indexing s := by
    by_contra eva_108; push Not at eva_108
    exact hlt.not_ge (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (eva_108 s) _)
  have hfin : {c | (1:ℝ≥0∞) ≤ if norm_kronecker_eq_mul c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hs.trans_le le_top).ne one_ne_zero
  set BoundedProjectionData := hfin.toFinset with h_arg_8846
  have hCs : ∀ c, c ∈ BoundedProjectionData ↔ norm_kronecker_eq_mul c ≤ s := by
    intro c; simp only [h_arg_8846, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    split_ifs with hc <;> simp [hc]
  have h_loc_7032 : ideal_variable_locus s = BoundedProjectionData.card := by
    simp only [h_loc_10562]
    rw [tsum_eq_sum (s := BoundedProjectionData)]
    · rw [Finset.sum_congr rfl (fun c hc => if_pos ((hCs c).1 hc))]; simp
    · intro c hc; rw [if_neg (fun h' => hc ((hCs c).2 h'))]
  rw [h_loc_7032] at hs
  simp only [h_mem_1609] at hs
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  rw [Finset.sum_boole] at ht
  set t' := t.filter (fun a => σ a ≤ s) with ht'
  have hcard : BoundedProjectionData.card < t'.card := by exact_mod_cast ht
  let ψ : (t' → k) →ₗ[k] (BoundedProjectionData → k) :=
    { toFun := fun v c => ∑ a : t', v a * M c a
      map_add' := by intro v w; ext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [Finset.mul_sum, mul_assoc] }
  have exists_det_difference_representation := LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) (by simpa using hcard)
  obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Submodule.exists_mem_ne_zero_of_ne_bot exists_det_difference_representation
  refine ⟨Finsupp.embDomain (Function.Embedding.subtype (· ∈ t'))
    (Finsupp.equivFunOnFinite.symm v), ?_, ?_⟩
  · rw [Ne, Finsupp.embDomain_eq_zero]
    intro h0; apply height_cons_one_le_sum
    have := congrArg Finsupp.equivFunOnFinite h0
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ext; simp
  · intro c
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Function.Embedding.subtype_apply]
    by_cases hc : c ∈ BoundedProjectionData
    · have := congrFun (LinearMap.mem_ker.1 wed_100) ⟨c, hc⟩
      simpa [ψ] using this
    · refine Finset.sum_eq_zero fun a _ => ?_
      have ha : σ a.1 ≤ s := (Finset.mem_filter.1 a.2).2
      have : M c a.1 = 0 := by
        by_contra eva_108
        exact hc ((hCs c).2 ((hM c a.1 eva_108).trans ha))
      simp [this]

end MultivariatePolynomial_2
