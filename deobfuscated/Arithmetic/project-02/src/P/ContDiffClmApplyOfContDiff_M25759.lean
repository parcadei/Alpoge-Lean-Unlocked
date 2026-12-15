import P.FiniteSetWithZeroAndFinset_M01546
import P.Core_M62950

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100

open Module IntermediateFieldIndependence_2 Val Loc
open scoped NNReal Classical

namespace standard_monomial_index_condition

variable {k : Type} [Field k] (v : Valuation k ℝ≥0) {r : ℕ}

theorem abs_dot_product_le_1 {a w : Fin r → k} {s : ℝ≥0} (ha : ∀ j, v (a j) ≤ 1) (hw : ∀ j, v (w j) ≤ s) :
    v (∑ j, a j * w j) ≤ s :=
  v.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_mul' (ha j) (hw j)).trans (one_mul s).le

theorem con_101 (w : Fin r → k) (c : k) (hc : v c ≤ 1) (hw : ∀ j, v (w j) ≤ 1) :
    ∃ δ : Matrix (Fin r) (Fin r) k, (∀ i j, v (δ i j) ≤ 1) ∧ v c ≤ v δ.det ∧ ∀ i, v (∑ j, δ i j * w j) ≤ v c := by
  have one (i j : Fin r) : v ((1 : Matrix (Fin r) (Fin r) k) i j) ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  by_cases h : ∀ j, w j = 0
  · exact ⟨1, one, by simpa using hc, fun i => by simp [h]⟩
  obtain ⟨j₁, h₁⟩ := not_forall.mp h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (w j)) ⟨j₁, Finset.mem_univ _⟩
  have m0 : v (w m) ≠ 0 := fun e => h₁ (v.zero_iff.mp (le_zero_iff.mp (e ▸ hm j₁ (Finset.mem_univ _))))
  have m1 : w m ≠ 0 := v.ne_zero_iff.mp m0
  refine ⟨Matrix.updateCol 1 m fun i => if i = m then c else -(w i / w m), fun i j => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.updateCol_apply]
    split_ifs
    · exact hc
    · rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (hm i (Finset.mem_univ _)) zero_le
    · exact one i j
  · rw [← Matrix.cramer_apply, Matrix.cramer_one]
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Matrix.updateCol_self,
      Finset.sum_congr rfl (g := fun j => if i = j then w j else 0) fun j hj => by
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply, ite_mul, one_mul, zero_mul],
      Finset.sum_ite_eq]
    by_cases e : i = m
    · subst e
      simpa using mul_le_of_le_one_right zero_le (hw i)
    · simp [e, m1]

theorem kernel {ι : Type} (E : Finset ι) (w : ι → Fin r → k) (c : ι → k) (hc : ∀ β ∈ E, v (c β) ≤ 1)
    (hw : ∀ β ∈ E, ∀ j, v (w β j) ≤ 1) : ∃ γ : Matrix (Fin r) (Fin r) k, (∀ i j, v (γ i j) ≤ 1) ∧
      ∏ β ∈ E, v (c β) ≤ v γ.det ∧ ∀ β ∈ E, ∀ i, v (∑ j, γ i j * w β j) ≤ v (c β) := by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨δ, h1, h2, -⟩ := con_101 v (0 : Fin r → k) 1 (by simp) (by simp)
    exact ⟨δ, h1, by simpa using h2, by simp⟩
  | insert β E hβ ih =>
    obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining⟩ := ih (fun a h => hc a (Finset.mem_insert_of_mem h))
      fun a h => hw a (Finset.mem_insert_of_mem h)
    obtain ⟨δ, d1, d2, d3⟩ := con_101 v (fun i => ∑ j, γ i j * w β j) (c β) (hc β (Finset.mem_insert_self ..))
      fun i => abs_dot_product_le_1 v (g1 i) (hw β (Finset.mem_insert_self ..))
    have e (a i) : ∑ j, (δ * γ) i j * w a j = ∑ l, δ i l * ∑ j, γ l j * w a j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨δ * γ, fun i j => abs_dot_product_le_1 v (d1 i) fun l => g1 l j, ?_, fun a ha i => ?_⟩
    · rw [Finset.prod_insert hβ, Matrix.det_mul, map_mul]
      exact mul_le_mul' d2 g2
    · rw [e]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact d3 i
      · exact abs_dot_product_le_1 v (d1 i) (lift_compatibility_of_intertwining a ha)

theorem sum_le_half_marked_fiber_sum {L : Type} [Field L] (S : FiniteFieldFamily L) (hS : S.valuative_submodule_condition) (f : S.monodromy_comparison_condition → ℝ)
    (hf : ∀ β ∈ S.filtration_data_of_injective_cast, 0 < f β ∧ f (S.adj_100 β) = f β) (E : Finset S.monodromy_comparison_condition) (hE : E ⊆ S.level_seven_fiber_relations) :
    ∑ β ∈ E, f β ≤ (∑ β ∈ S.filtration_data_of_injective_cast, f β) / 2 := by
  have h1 (β) (h : β ∈ E) : β ∈ S.filtration_data_of_injective_cast ∧ 0 < S.d β.1 := Finset.mem_filter.mp (hE h)
  have hd : Disjoint E (E.image S.adj_100) := Finset.disjoint_left.mpr fun β h h' => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h'
    exact (h1 γ hγ).2.ne' ((hS.2 γ (h1 γ hγ).1).mpr (h1 _ h).2)
  have h2 : ∑ β ∈ E ∪ E.image S.adj_100, f β ≤ ∑ β ∈ S.filtration_data_of_injective_cast, f β := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun β h => ?_) fun β h _ => (hf β h).1.le
    rcases Finset.mem_union.mp h with h | h
    · exact (h1 β h).1
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
      exact S.adjoint_mem_iff.mpr (h1 γ hγ).1
  rw [Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => S.adjoint_relation_injective_1 h,
    Finset.sum_congr rfl (f := fun β => f (S.adj_100 β)) fun β h => (hf β (h1 β h).1).2] at h2
  linarith

theorem prime_specialization_of_uniformizer (T : GrowthDualityHypotheses) (hb : graded_expansion_absolute_value_independence) (hm : PlaceAveragingData) (hs : bounded_embedding_set) (hp : Span) : sta_100 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C b r e η hη he hon
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t hB C.X b hg (η / (2 * r + 1)) (by positivity)
  have hn (β) (h : β ∈ E) : β ∈ S.filtration_data_of_injective_cast := (Finset.mem_filter.mp (hE.mat_110.1 h)).1
  have hball (a : Fin r → Ω) (ha : ∀ j, b.1 (a j) ≤ 1) : ∑ j, a j • e j ∈ exists_ball_differentiable_scaled_chart C.X b.1 32 :=
    ⟨he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      (hon a).trans_le (Finset.sup_le fun j _ => ha j)⟩
  have hO := (hb L Ω F t hB C.X b S M hM.pre 32).1
  have hlen (β) (h : β ∈ S.filtration_data_of_injective_cast) : 0 < M.sum_nat_abs_coeff_le β ∧ M.sum_nat_abs_coeff_le (S.adj_100 β) = M.sum_nat_abs_coeff_le β :=
    (T.loc.coord L Ω F t hB C.X b S M hM.pre β).2.2.2 h
  choose! l _ hl using hm L Ω F t hB C.X b S M hM.pre
  choose c hc using fun β : S.monodromy_comparison_condition => hM.group (S.adj_100 β).1 (M.par β)
  have c0 (β) (h : β ∈ E) : b.1 (c β) ≠ 0 := fun e => by
    have := (hlen β (hn β h)).1
    rw [AnalyticLocalSection.sum_nat_abs_coeff_le, hc, e] at this
    simp [eta_100] at this
  obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining⟩ := kernel b.1 E (fun β j => l β (e j * M.gen C.X β ^ 32)) c
    (fun β _ => hc β ▸ (hM.par β).1.2.2) fun β h j => by
      have h1 : e j ∈ exists_ball_differentiable_scaled_chart C.X b.1 32 := by
        simpa [Pi.single_apply] using hball (Pi.single j 1) fun i => by
          rw [Pi.single_apply]
          split_ifs <;> simp
      have h2 := (hl β (hn β h) _ ((hO _).mp h1 β)).1
      have h3 := b.1.map_add_le h2.le (b.valuation_algebra_map_le_one (M.ev β (e j * M.gen C.X β ^ 32)))
      rwa [sub_add_cancel] at h3
  have p0 : ∏ β ∈ E, b.1 (c β) ≠ 0 := Finset.prod_ne_zero_iff.mpr c0
  have h_ne_zero_397 : b.1 γ.det ≠ 0 := fun e => p0 (le_zero_iff.mp (e ▸ g2))
  have mu_ne_zero : b.1 μ ≠ 0 := b.1.ne_zero_iff.mpr hE.small.1
  refine ⟨μ ^ 2 • γ, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hE.small.1)) (b.1.ne_zero_iff.mp h_ne_zero_397)
  · have h1 : eta_100 (b.1 γ.det) ≤ ∑ β ∈ E, M.sum_nat_abs_coeff_le β := by
      refine (fin_104 (pos_iff_ne_zero.mpr p0) g2).trans_eq ?_
      rw [log_prod_1 _ _ c0]
      exact Finset.sum_congr rfl fun β _ => by rw [AnalyticLocalSection.sum_nat_abs_coeff_le, hc]
    have h2 := sum_le_half_marked_fiber_sum S hE.submodule_valuation_law M.sum_nat_abs_coeff_le hlen E hE.mat_110.1
    have h3 : 0 < eta_100 (b.1 μ) := (ratio_multiplier_pos_iff mu_ne_zero).mpr hE.small.2
    rw [le_div_iff₀ (by positivity)] at hμ
    rw [Matrix.det_smul, map_mul, map_pow, map_pow, val_131 (pow_ne_zero _ (pow_ne_zero _ mu_ne_zero)) h_ne_zero_397, matrix_bounds_of_pow, matrix_bounds_of_pow,
      (T.exists_map_of_projective_relations.intermediate_valuation_condition_26 L Ω F t hB hg C).2.1 b S M hM hE.submodule_valuation_law, AnalyticLocalSection.lie_word_functional_of_graph_condition, Fintype.card_fin]
    push_cast
    nlinarith
  · have := hp L Ω F t hB hg C.X b S M hM E μ hE _ (hball (γ i) (g1 i)) fun β h => by
      refine (hl β (hn β h) _ ((hO _).mp (hball (γ i) (g1 i)) β)).2.mpr ?_
      rw [hc, Finset.sum_mul, map_sum]
      simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using lift_compatibility_of_intertwining β h i
    simpa only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul] using this

end standard_monomial_index_condition

theorem index (T : GrowthDualityHypotheses) : sta_100 :=
  have absolute_value_independence_holds := matrix_valuation_finsupp_bound T
  have ideal := projective_vanishing_ideal T
  have h_loc_8095 := real_valuation_matrix_bound T absolute_value_independence_holds ideal (matrix_valuation_real_bound T ideal) (matrix_valuation_comparison_2 T)
  have h_loc_19896 := minor_valuation_condition_holds T
  have h_loc_5475 := inverse_valuation_condition_holds T
  have extend_derivation_family_1 := matrix_valuation_finset_bound T h_loc_19896 h_loc_5475 (matrix_valuation_support_estimate T h_loc_19896 h_loc_5475)
  have logarithmic_weight := matrix_valuation_finite_bound T absolute_value_independence_holds ideal (matrix_valuation_support_bound T ideal) (matrix_valuation_finset_estimate T absolute_value_independence_holds ideal)
  have pick := valued_extension_of_finite_support T absolute_value_independence_holds h_loc_8095 (matrix_valuation_condition_holds T valuation_interpolation_condition_holds absolute_value_independence_holds ideal h_loc_8095 extend_derivation_family_1)
  standard_monomial_index_condition.prime_specialization_of_uniformizer T absolute_value_independence_holds (subfield_valuation_estimate_holds T ideal) (modular_independence_criterion T (matrix_valuation_finite_estimate T) (matrix_valuation_finite_comparison T (valuation_matrix_estimate T.loc.skel)))
    (multivariate_polynomial_condition_holds_8 T absolute_value_independence_holds ideal pick (polynomial_relation_of_interpolation T absolute_value_independence_holds ideal logarithmic_weight) (matrix_valuation_real_estimate T absolute_value_independence_holds ideal))

end w_arith.ValuedFieldExtensions_5.wit_100
