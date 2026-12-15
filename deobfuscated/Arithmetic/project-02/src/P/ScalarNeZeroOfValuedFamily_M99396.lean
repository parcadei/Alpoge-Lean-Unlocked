import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

namespace analytic_family_exp_rescaling
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem exists_bounded_coefficients_2 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {g : Fin r → V} (hg : valued_family_condition b ν g)
    {v : V} (wed_100 : v ∈ Submodule.span k (Set.range g)) (h1 : ν v ≤ 1) :
    ∃ a : Fin r → k, (∀ i, b (a i) ≤ 1) ∧ v = ∑ i, a i • g i := by
  obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests (e := g) v wed_100
  exact ⟨a, fun i => (unit_norm_and_coeff_le hg a i).trans h1, rfl⟩

theorem span_le_span_smul {r : ℕ} {f : Fin r → V} {c : Fin r → k} (hc : ∀ i, c i ≠ 0) :
    Submodule.span k (Set.range f) ≤ Submodule.span k (Set.range fun i => c i • f i) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have : f i = (c i)⁻¹ • (c i • f i) := by rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem scalar_ne_zero_of_valued_family {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {f : Fin r → V} {c : Fin r → k}
    (h : valued_family_condition b ν fun i => c i • f i) (i : Fin r) : c i ≠ 0 := by
  intro h0
  have h1 := valuation_basis_eq_one h i
  simp only [h0, zero_smul] at h1
  rw [valuation_zero_1 h] at h1
  exact zero_ne_one h1

theorem valued_family_span_comparison {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {W : Submodule k V}
    {W' : Submodule k V'} {r r' : ℕ} {g : Fin r → V} {g' : Fin r' → V'} (hg : valued_family_condition b ν g) (hg' : valued_family_condition b ν' g')
    (hW : W ≤ Submodule.span k (Set.range g)) (hW' : W' ≤ Submodule.span k (Set.range g'))
    {s : V ⊗[k] V'} (hs : s ∈ sums_1 k (exists_ball_differentiable_scaled_chart ν W) (exists_ball_differentiable_scaled_chart ν' W')) :
    ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧ s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l') := by
  refine tensor_sums_induction (p := fun s => ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧
    s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l')) ?_ ?_ ?_ ?_ hs
  · intro u hu q hq
    obtain ⟨a, ha, rfl⟩ := exists_bounded_coefficients_2 hg (hW hu.1) hu.2
    obtain ⟨a', ha', rfl⟩ := exists_bounded_coefficients_2 hg' (hW' hq.1) hq.2
    refine ⟨fun l l' => a l * a' l', fun l l' => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha l) (ha' l')
    · rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
  · exact ⟨0, fun _ _ => by simp, by simp⟩
  · rintro s t ⟨β, hβ, rfl⟩ ⟨β', hβ', rfl⟩
    refine ⟨β + β', fun l l' => (Valuation.map_add b _ _).trans (max_le (hβ l l') (hβ' l l')), ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro s ⟨β, hβ, rfl⟩
    refine ⟨-β, fun l l' => by simpa using hβ l l', ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

end analytic_family_exp_rescaling

theorem valued_submodule_polynomial_property : root_valuation_bound := by
  intro hA k V V' _ _ _ _ _ b ν μ ν' μ' W W' hν hμ hν' hμ' hle hle' s hs hs0
  obtain ⟨r, f, c, commuting_matrix_polynomial_relation, hfμ, hgν, -⟩ := (hA.norm k V V' b).common μ ν W hμ hν
  obtain ⟨r', f', c', h_loc_15016, h_arg_799, h_arg_13862, -⟩ := (hA.norm k V' V b).common μ' ν' W' hμ' hν'
  have hc := analytic_family_exp_rescaling.scalar_ne_zero_of_valued_family hgν
  have hc' := analytic_family_exp_rescaling.scalar_ne_zero_of_valued_family h_arg_13862
  have h_mem_1994 : ∀ l, f l ∈ W := fun l => commuting_matrix_polynomial_relation ▸ Submodule.subset_span ⟨l, rfl⟩
  have h_mem_2365 : ∀ l, f' l ∈ W' := fun l => h_loc_15016 ▸ Submodule.subset_span ⟨l, rfl⟩
  have hcb : ∀ l, b (c l) ≤ 1 := fun l => by
    calc b (c l) = μ (c l • f l) := (evaluation_condition_smul hfμ _ _).symm
      _ ≤ ν (c l • f l) := hle _ (W.smul_mem _ (h_mem_1994 l))
      _ = 1 := valuation_basis_eq_one hgν l
  have h_le_7033 : ∀ l, b (c' l) ≤ 1 := fun l => by
    calc b (c' l) = μ' (c' l • f' l) := (evaluation_condition_smul h_arg_799 _ _).symm
      _ ≤ ν' (c' l • f' l) := hle' _ (W'.smul_mem _ (h_mem_2365 l))
      _ = 1 := valuation_basis_eq_one h_arg_13862 l
  have hW : W ≤ Submodule.span k (Set.range fun i => c i • f i) := by
    rw [← commuting_matrix_polynomial_relation]; exact analytic_family_exp_rescaling.span_le_span_smul hc
  have hW' : W' ≤ Submodule.span k (Set.range fun i => c' i • f' i) := by
    rw [← h_loc_15016]; exact analytic_family_exp_rescaling.span_le_span_smul hc'
  obtain ⟨β, hβ, h_loc_4270⟩ := analytic_family_exp_rescaling.valued_family_span_comparison hgν h_arg_13862 hW hW' hs
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → Fin r' → k, ∀ l l', δ l l' = β l l' * (c l * c' l') := ⟨_, fun _ _ => rfl⟩
  have hsδ : s = ∑ l, ∑ l', δ l l' • (f l ⊗ₜ[k] f' l') := by
    rw [h_loc_4270]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [hδ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1
    ring
  have eva_108 : ∃ l l', δ l l' ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    rw [hsδ]
    simp [h]
  obtain ⟨l1, h_loc_21460, level_ne_one⟩ := eva_108
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image Finset.univ (fun p : Fin r × Fin r' => b (δ p.1 p.2))
    ⟨(l1, h_loc_21460), Finset.mem_univ _⟩
  have hc0 : δ p0.1 p0.2 ≠ 0 := by
    intro h0
    have := hp0 (l1, h_loc_21460) (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact level_ne_one ((Valuation.zero_iff b).1 (le_antisymm this zero_le))
  have h_le_213 : b (δ p0.1 p0.2) ≠ 0 := (Valuation.ne_zero_iff b).2 hc0
  have hνf : ∀ l, ν (f l) = b (c l)⁻¹ := fun l => by
    have := evaluation_condition_smul hgν (c l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc l), one_smul] at this
    exact this
  have h_loc_16507 : ∀ l, ν' (f' l) = b (c' l)⁻¹ := fun l => by
    have := evaluation_condition_smul h_arg_13862 (c' l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc' l), one_smul] at this
    exact this
  refine ⟨r, r', f, f', fun l l' => δ l l' / δ p0.1 p0.2, δ p0.1 p0.2, h_mem_1994, h_mem_2365, hfμ, h_arg_799, hc0, ?_, ?_,
    ⟨p0.1, p0.2, ?_⟩, ?_⟩
  · rw [hsδ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← TensorProduct.smul_tmul', smul_smul]
    congr 1
    field_simp
  · intro l l'
    dsimp only
    rw [map_div₀]
    exact div_le_one_of_le₀ (hp0 (l, l') (Finset.mem_univ _)) zero_le
  · dsimp only
    rw [div_self hc0, map_one]
  · intro l l' h1
    dsimp only at h1
    rw [map_div₀, div_eq_one_iff_eq h_le_213] at h1
    have hbl : b (c l) ≠ 0 := (Valuation.ne_zero_iff b).2 (hc l)
    have h_loc_9992 : b (c' l') ≠ 0 := (Valuation.ne_zero_iff b).2 (hc' l')
    constructor
    · rw [← h1, hνf, hδ, map_mul, map_mul, map_inv₀, mul_comm (b (c l)), ← mul_assoc, mul_inv_cancel_right₀ hbl]
      exact mul_le_one' (hβ l l') (h_le_7033 l')
    · rw [← h1, h_loc_16507, hδ, map_mul, map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel_right₀ h_loc_9992]
      exact mul_le_one' (hβ l l') (hcb l)

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
