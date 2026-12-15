module
public import P.DerivationExpansionComparison_M85044
public import P.SumLogBoundsLe_M40635
public import P.GeneratedSublatticeOfWeightParity_M03215
public import P.ReductionFiltrationLe_M48255
public import P.SumLogBoundsLe_M93608

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2
open Ari_102 MetricCone Had_100

namespace GaloisIntegration

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem map_binary_monomial_row_1 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (weighted_atlas_transform.binary_monomial_row x e).map φ = weighted_atlas_transform.binary_monomial_row (φ x.1, φ x.2) e := by
  ext i j
  simp [weighted_atlas_transform.binary_monomial_row, map_mul, map_pow]

theorem relative_map_le {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : Con_101.rel (A.map t) (B.map t) ≤ Con_101.rel A B := by
  rw [← Fin_101.rel_to_real_eq_sub, ← Fin_101.rel_to_real_eq_sub]
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (RelativeSubmoduleMeasure.rel_map_le _ t A B)

theorem valuation_ring_specialization_unique {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : PadicComplexValuation L) {E₁ E₂ : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k}
    (h₁ : E.IsValuationRingSpecialization p E₁) (h₂ : E.IsValuationRingSpecialization p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', h_loc_2297, ap', z', R', it'⟩
  obtain ⟨hg1, coordinate_height_bound_one, hR1⟩ := h₁
  obtain ⟨hg2, hz2, h_le_389⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (coordinate_height_bound_one v).trans (hz2 v).symm
  have spe_100 : R = R' := hR1.trans h_le_389.symm
  subst e1 e2 spe_100
  rfl

theorem lifted_filtration_rank_difference {k : ℕ} (E : h.IntegralUnimodularLifts k) (q : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k) (hE : E.IsValuationRingSpecialization q E')
    (e : ℕ) : 0 ≤ Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) := by
  have h1 := Fin_101.subspace_measure_strict_mono.monotone (h.reduction_filtration_le E q E' hE e)
  rw [(h.res q).eventually_exists_bounded_ratio_multiplier_1] at h1
  linarith

theorem binary_monomial_matrix_relation {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (q : PadicComplexValuation L) (e : ℕ) :
    ((h.res q).red (E.map_product_le_add_degree_1 e e)).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) := by
  have exi_115 : toF (weighted_atlas_transform.binary_monomial_row p e) = weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e := map_binary_monomial_row_1 _ p e
  have h_loc_15145 : (weighted_atlas_transform.binary_monomial_row p e).map q.1.ι = weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e := map_binary_monomial_row_1 _ p e
  rw [← exi_115, ← h_loc_15145]
  exact (h.res q).relation_bound_map_int_matrix _ _

theorem local_degree_measure_nonneg {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (q : PadicComplexValuation L) (e : ℕ) :
    0 ≤ Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) -
      Fin_101.eta_100 (M := (h.A.res q.1.P).M) (((h.res q).red (E.map_product_le_add_degree_1 e e)).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e)) := by
  have h1 := Fin_101.subspace_measure_strict_mono.monotone (binary_monomial_matrix_relation h E p q e)
  rw [(h.res q).eventually_exists_bounded_ratio_multiplier_1] at h1
  linarith

theorem log_estimate_of_parameter_bounds {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : PadicComplexValuation L)
    (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k) (hE : E.IsValuationRingSpecialization q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) (e : ℕ) :
    Con_101.is_term_conditional_prod ((h.res q).red ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)))
        ((E'.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * ((Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) -
        Fin_101.eta_100 (M := (h.A.res q.1.P).M) (((h.res q).red (E.map_product_le_add_degree_1 e e)).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e))) +
        Con_101.rel ((h.res q).red (E.map_product_le_add_degree_1 e e)) (E'.map_product_le_add_degree_1 e e)) +
      (Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)) := by
  have hxa := binary_monomial_matrix_relation h E p q e
  set a := (h.res q).red ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.map_product_le_add_degree_1 e e)).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : Fin_101.eta_100 (M := (h.A.res q.1.P).M) a =
      Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) := (h.res q).eventually_exists_bounded_ratio_multiplier_1 _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    have h_loc_21736 : p.1 = 0 := by exact_mod_cast h1
    have h2' : p.2 = 0 := by exact_mod_cast h2
    exact Prod.ext h_loc_21736 h2'
  have h_loc_11349 : Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) = E.lie_representation_of_adjoint_generation e := by
    rw [← E.fiber_eq_map_binary_monomial_1 e hp', weighted_atlas_transform.SaturatedSiegelFamilyData.fiber_rank_eq _ hp', E.polynomial_rank_eq]
  have h_loc_3025 : Fin_101.eta_100 b = E'.lie_representation_of_adjoint_generation e := by
    rw [hb, ← E'.fiber_eq_map_binary_monomial_1 e hq, weighted_atlas_transform.SaturatedSiegelFamilyData.fiber_rank_eq _ hq, E'.polynomial_rank_eq]
  have h_prime : Con_101.rel a b ≤ Con_101.rel a x + Con_101.rel x b := Con_101.rel_triangle_1 _ _ _
  have hax : Con_101.rel a x = Fin_101.eta_100 a - Fin_101.eta_100 x := by
    rw [Con_101.rel_eq_val_sup_sub, sup_eq_left.2 hxa, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]
  have hxb : Con_101.rel x b ≤ Con_101.rel ((h.res q).red (E.map_product_le_add_degree_1 e e)) (E'.map_product_le_add_degree_1 e e) :=
    relative_map_le _ _ _
  have hd : Con_101.is_term_conditional_prod a b = 2 * Con_101.rel a b + (Fin_101.eta_100 b - Fin_101.eta_100 a) := by
    have wed_100 := Con_101.valuation_sub_eq_relative_difference a b
    rw [Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier] at wed_100
    rw [Con_101.derivation_correction_formula]
    linarith
  have hg1 := lifted_filtration_rank_difference h E q E' hE (e - 1)
  have hlo_150 : E'.lie_representation_of_adjoint_generation e - E.lie_representation_of_adjoint_generation e ≤ Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) := by
    unfold weighted_atlas_transform.Data_1.lie_representation_of_adjoint_generation
    linarith
  rw [hd]
  linarith

end GaloisIntegration

namespace GaloisIntegration

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem degree_height_estimate_1 {k : ℕ} (E : h.IntegralUnimodularLifts k) (c : ℝ) :
    2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (∑ v, h.height_1 (E.z v) + c * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ≤
      unimodular_lift_bound_3 h (2 + 2 * max c 0) E 1 := by
  have hS := sum_height_nonneg h E
  have hΛ := log_lift_height_nonneg h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have commute_adjoin_of_commute_pow : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [lift_bound_eq_mul]
  unfold derivation_expansion_comparison
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.height_1 (E.z v)
  set r : ℝ := (E.arithmetic_compatibility_of_three_comparisons : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hR : 0 ≤ (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by rw [← h0]; ring
    rw [hL]
    exact hR
  · have h1 : (1 : ℝ) ≤ r := by
      have h3 : (1 : ℕ) ≤ E.arithmetic_compatibility_of_three_comparisons := by
        rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h' | h'
        · exfalso
          have h4 : r = 0 := by simp only [r, h', Nat.cast_zero]
          linarith
        · exact h'
      have h2 : ((1 : ℕ) : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := Nat.cast_le.2 h3
      simpa [r] using h2
    have hlo_200 : 0 ≤ Real.log (2 * E.H * r) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        have : 0 ≤ r ^ 2 * Real.log (2 * E.H * r) := mul_nonneg (sq_nonneg _) hlo_200
        nlinarith
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
        exact mul_le_mul this hl hlo_200 (by positivity)
      have spe_100 : max c 0 * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hm
      linarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      have : 0 ≤ (r + 1) ^ 2 * Λ := mul_nonneg (sq_nonneg _) hΛ
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (by linarith) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    calc 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r))
        ≤ 2 * r * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by
          apply mul_le_mul_of_nonneg_left hB; positivity
      _ ≤ 2 * (r + 1) * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by nlinarith
      _ = (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) := by ring

end GaloisIntegration

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

open GaloisIntegration in
theorem valuation_derivation_change_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → PadicComplexValuation L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (PadicComplexValuation L), ∑ q ∈ s, ε e q * h.log_place_weight q ≤ unimodular_lift_bound_3 h c E Hp) ∧
      ∀ (q : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k), E.IsValuationRingSpecialization q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        Con_101.is_term_conditional_prod ((h.res q).red ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)))
          ((E'.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  classical
  obtain ⟨c1, hc1, H1⟩ := exists_uniform_valuation_constant h
  obtain ⟨c2, nor_101, H2⟩ := exists_uniform_place_bound_1 h
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, binary_cubic_covariant⟩ := GaloisCardinality.unimodular_tuple_estimate_1 h
  have hc3 : 0 ≤ 2 + 2 * max curve_point_vanishing_of_fiber_hypotheses 0 := by have := le_max_right curve_point_vanishing_of_fiber_hypotheses 0; linarith
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max curve_point_vanishing_of_fiber_hypotheses 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev : ℕ → PadicComplexValuation L → ℝ := fun e q =>
    Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) -
      Fin_101.eta_100 (M := (h.A.res q.1.P).M) (((h.res q).red (E.map_product_le_add_degree_1 e e)).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e))
  let G : ℕ → PadicComplexValuation L → ℝ := fun e =>
    if he : 1 ≤ e ∧ e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons then Classical.choose (H2 E e he.1 he.2) else fun _ => 0
  let X : PadicComplexValuation L → ℝ := fun q =>
    if hx : ∃ E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k, E.IsValuationRingSpecialization q E' then
      ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (hx.choose.map_111 e) - Fin_101.eta_100 (E.map_111 e)) else 0
  have h_loc_24386 : ∀ q, 0 ≤ X q := fun q => by
    simp only [X]
    split_ifs with hx
    · exact Finset.sum_nonneg fun e _ => lifted_filtration_rank_difference h E q _ hx.choose_spec e
    · exact le_rfl
  have h_loc_19856 : ∀ s : Finset (PadicComplexValuation L), ∑ q ∈ s, X q * h.log_place_weight q ≤ unimodular_lift_bound_3 h (2 + 2 * max curve_point_vanishing_of_fiber_hypotheses 0) E 1 := fun s => by
    have hs : ∑ q ∈ s, X q * h.log_place_weight q =
        ∑ q ∈ s.filter (fun q => ∃ E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k, E.IsValuationRingSpecialization q E'), X q * h.log_place_weight q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hx
      · rfl
      · simp [X, hx]
    rw [hs]
    refine (binary_cubic_covariant E _ X fun q hq => ?_).trans (degree_height_estimate_1 h E curve_point_vanishing_of_fiber_hypotheses)
    have hx := (Finset.mem_filter.1 hq).2
    exact ⟨hx.choose, hx.choose_spec, by simp only [X, dif_pos hx]⟩
  refine ⟨fun e q => 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 intertwine_transformed_operator
  have hG : G e = Classical.choose (H2 E e he1 intertwine_transformed_operator) := by simp only [G, dif_pos (And.intro he1 intertwine_transformed_operator)]
  have h_le_3485 := Classical.choose_spec (H2 E e he1 intertwine_transformed_operator)
  rw [← hG] at h_le_3485
  obtain ⟨hne_106, h_loc_11854, hlo_167⟩ := h_le_3485
  refine ⟨fun q => ?_, fun s => ?_, fun q E' hE hq => ?_⟩
  · have := local_degree_measure_nonneg h E p q e
    have := hne_106 q
    have := h_loc_24386 q
    simp only [ev] at *
    linarith
  · have h1 := H1 E p Hp hp hHp hp1 hp2 e he1 intertwine_transformed_operator s
    have h2 := h_loc_11854 s
    have h3 := h_loc_19856 s
    have hb1 := lift_bound_one_le h nor_101 E hHp
    have h_mem_2364 := lift_bound_one_le h hc3 E hHp
    have hsplit : ∑ q ∈ s, (2 * (ev e q + G e q) + X q) * h.log_place_weight q =
        2 * ∑ q ∈ s, ev e q * h.log_place_weight q + 2 * ∑ q ∈ s, G e q * h.log_place_weight q + ∑ q ∈ s, X q * h.log_place_weight q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have h_loc_12195 : unimodular_lift_bound_3 h (2 * c1 + 2 * c2 + (2 + 2 * max curve_point_vanishing_of_fiber_hypotheses 0)) E Hp =
        2 * unimodular_lift_bound_3 h c1 E Hp + 2 * unimodular_lift_bound_3 h c2 E Hp + unimodular_lift_bound_3 h (2 + 2 * max curve_point_vanishing_of_fiber_hypotheses 0) E Hp := by
      simp only [lift_bound_eq_mul]; ring
    rw [h_loc_12195]
    simp only [ev] at h1 ⊢
    linarith
  · have hd := log_estimate_of_parameter_bounds h E p hp q E' hE hq e
    have hrel := hlo_167 q E' hE
    have h_loc_24861 : Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) ≤ X q := by
      have hx : ∃ E'' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k, E.IsValuationRingSpecialization q E'' := ⟨E', hE⟩
      have hu : hx.choose = E' := valuation_ring_specialization_unique h E q hx.choose_spec hE
      simp only [X, dif_pos hx, hu]
      exact Finset.single_le_sum (f := fun e => Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e))
        (fun e _ => lifted_filtration_rank_difference h E q E' hE e) (Finset.mem_Icc.2 ⟨he1, intertwine_transformed_operator⟩)
    simp only [ev]
    linarith

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2
