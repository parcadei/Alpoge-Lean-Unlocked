module
public import P.ErrorBoundTransform_M77087
public import P.ExistsRelationWithNonzeroConstant_M30952
public import P.HomogeneousEliminationData_M89851
public import P.ProjectiveWeightPrimePowerSmul_M64791
public import P.UniformizationProjectiveTransform_M95638

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem fundamental_interval_profile_bound {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W) (hp : 7 ≤ p)
    {η l : ℝ} (hlt_103 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) (h_mem_156 : PrimeLocalAnalysis.exists_group_factorization η l ⊆ Set.Ico 1 (p : ℝ))
    {U : ℝ → ℝ≥0} (hU : measurable_bounded_on_fundamental_interval p U) (dedekind_valuation : ∀ μ, U μ ≤ 1) (h_loc_20672 : ∀ μ ∈ PrimeLocalAnalysis.exists_group_factorization η l, U μ = 1) :
    ∃ h_arg_3832 γ₂ : ℝ → ℝ≥0, Measurable h_arg_3832 ∧ Measurable γ₂ ∧ (∀ μ, (h_arg_3832 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), h_arg_3832 μ - PrimeLocalAnalysis.exists_aeval_compatible_specialization η l = PrimeLocalAnalysis.exists_bounded_degree_map η l μ) ∧
      ∀ e₁ e₂ : characteristic_locus → ZMod p, siegel_uniformization_1 (exi_114 e₁ e₂) →
        int_109 p (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ)) (fun v => D.indicator_transform_at_six (l.toNNReal • U) fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod p) * e₂ ω) 6 =
          D.indicator_transform_at_six h_arg_3832 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ D.indicator_transform_at_six γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  classical
  have h_loc_23876 : PrimeLocalAnalysis.lo η l = l * (1 - η / 4) := rfl
  have h_loc_17173 : PrimeLocalAnalysis.specialize_at_vanishing_parameter η l = l * (1 + η / 2) := rfl
  have h_loc_12016 : PrimeLocalAnalysis.lo η l < PrimeLocalAnalysis.specialize_at_vanishing_parameter η l := by rw [h_loc_23876, h_loc_17173]; nlinarith
  have h_le_1780 : 1 ≤ PrimeLocalAnalysis.lo η l := by
    by_contra h
    push_neg at h
    have hx : (PrimeLocalAnalysis.lo η l + min 1 (PrimeLocalAnalysis.specialize_at_vanishing_parameter η l)) / 2 ∈ PrimeLocalAnalysis.exists_group_factorization η l := by
      constructor
      · have := lt_min h h_loc_12016; linarith
      · have := min_le_right 1 (PrimeLocalAnalysis.specialize_at_vanishing_parameter η l); have := lt_min h h_loc_12016; linarith
    have := (h_mem_156 hx).1
    have := min_le_left 1 (PrimeLocalAnalysis.specialize_at_vanishing_parameter η l)
    have := lt_min h h_loc_12016
    linarith
  have h_le_444 : PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ p := by
    by_contra h
    push_neg at h
    have hx : (max (p : ℝ) (PrimeLocalAnalysis.lo η l) + PrimeLocalAnalysis.specialize_at_vanishing_parameter η l) / 2 ∈ PrimeLocalAnalysis.exists_group_factorization η l := by
      constructor
      · have := max_lt h h_loc_12016; have := le_max_right (p : ℝ) (PrimeLocalAnalysis.lo η l); linarith
      · have := max_lt h h_loc_12016; linarith
    have := (h_mem_156 hx).2
    have := le_max_left (p : ℝ) (PrimeLocalAnalysis.lo η l)
    have := max_lt h h_loc_12016
    linarith
  set N : Finset (OnePoint (ZMod p)) := projective_residues p with hN
  set dominates_ackermann_of_graded_generators : OnePoint (ZMod p) := ((6 : ZMod p) : OnePoint (ZMod p)) with h_lt_1280
  set t2 : OnePoint (ZMod p) := ((2 : ZMod p) : OnePoint (ZMod p)) with height_pair_one
  set γ : ℝ → ℝ≥0 := l.toNNReal • U with h_arg_3359
  have hγ : measurable_bounded_on_fundamental_interval p γ := hU.smul _
  have hcard : N.card = 3 := ContinuousMeasureTheory_1.card_residue_set_eq_three hp
  set a : ℝ → ℝ≥0 := ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.exists_valuation_adapted_coordinates N) γ with h_arg_1638
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity N dominates_ackermann_of_graded_generators t) γ with h_arg_11181
  have ha : measurable_bounded_on_fundamental_interval p a := (ContinuousMeasureTheory_1.adapted_coordinates_spec N).measurable_bounded_hom hγ
  have hb : ∀ t, measurable_bounded_on_fundamental_interval p (b t) := fun t => (ContinuousMeasureTheory_1.two_torsion_cardinality_spec N dominates_ackermann_of_graded_generators t).measurable_bounded_hom hγ
  have h_ne_zero_920 : ∀ μ, (γ μ : ℝ) ≤ l := by
    intro μ
    have h1 : (U μ : ℝ) ≤ 1 := by exact_mod_cast dedekind_valuation μ
    have h0 : (0 : ℝ) ≤ U μ := (U μ).2
    simp only [h_arg_3359, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith
  have hsum : ∀ μ, 0 < μ → ∀ t, ((a + b t) μ : ℝ) =
      μ * ((3 * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) - projective_set_weight N (γ μ / μ.toNNReal)) / 2) +
        μ * (ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity N dominates_ackermann_of_graded_generators t (γ μ / μ.toNNReal) : ℝ) := by
    intro μ hμ t
    simp only [Pi.add_apply, NNReal.coe_add, h_arg_1638, h_arg_11181, ContinuousMeasureTheory_1.coe_hom_of_nonneg hμ.le,
      ContinuousMeasureTheory_1.adapted_coordinate_formula, hcard]
    push_cast
    ring
  have h_loc_6877 : ∀ t ω, (ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity N dominates_ackermann_of_graded_generators t ω : ℝ) ≤ projective_set_weight N ω := by
    intro t ω
    unfold ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity
    split_ifs <;> simp
  have h_le_3657 : ∀ ω : ℝ≥0, (projective_set_weight N ω : ℝ) ≤ 3 * ω := by
    intro ω
    have := ContinuousMeasureTheory_1.projective_weight_le_card_mul N ω
    rw [hcard] at this
    exact_mod_cast this
  have h_lt_10 : ∀ μ, 0 < μ → μ * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) = γ μ := by
    intro μ hμ
    rw [ContinuousMeasureTheory_1.nonnegative_division_coercion hμ.le]
    field_simp
  have hbound : ∀ t μ, ((a + b t) μ : ℝ) ≤ 3 * l := by
    intro t μ
    rcases le_or_gt μ 0 with hμ | hμ
    · have : μ.toNNReal = 0 := Real.toNNReal_of_nonpos hμ
      simp [h_arg_1638, h_arg_11181, ContinuousMeasureTheory_1.hom, this]
      nlinarith
    · rw [hsum μ hμ t]
      have h1 := h_loc_6877 t (γ μ / μ.toNNReal)
      have h2 := h_le_3657 (γ μ / μ.toNNReal)
      have h3 := h_lt_10 μ hμ
      have h4 := h_ne_zero_920 μ
      have m1 := mul_le_mul_of_nonneg_left h1 hμ.le
      have dot_product_singleton_words := mul_le_mul_of_nonneg_left h2 hμ.le
      nlinarith
  refine ⟨a + b dominates_ackermann_of_graded_generators, a + b t2, (ha.add (hb dominates_ackermann_of_graded_generators)).1, (ha.add (hb t2)).1, fun μ => hbound dominates_ackermann_of_graded_generators μ,
    fun μ => hbound t2 μ, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨hμ1, hμp⟩ := hμ
    have hμ0 : 0 < μ := by linarith
    have wed_100 := hsum μ hμ0 dominates_ackermann_of_graded_generators
    have h_loc_11953 := h_lt_10 μ hμ0
    set ω : ℝ≥0 := γ μ / μ.toNNReal with hω
    have hθ : (PrimeLocalAnalysis.exists_aeval_compatible_specialization η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ PrimeLocalAnalysis.exists_group_factorization η l
    · have h_loc_14416 : U μ = 1 := h_loc_20672 μ hw
      have h_loc_12657 : (γ μ : ℝ) = l := by simp [h_arg_3359, h_loc_14416, Real.coe_toNNReal _ hl.le]
      have h_loc_7138 : μ * (ω : ℝ) = l := by rw [h_loc_11953, h_loc_12657]
      obtain ⟨hW, h_loc_10227⟩ := projective_set_weight_le hp hlt_103 hη hl hw h_loc_7138
      rw [← hN] at hW h_loc_10227
      have weight_difference_bound : (ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity N dominates_ackermann_of_graded_generators dominates_ackermann_of_graded_generators ω : ℝ) = projective_set_weight N ω := by
        unfold ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity; rw [if_pos (h_loc_10227 dominates_ackermann_of_graded_generators)]
      have com_102 : ((a + b dominates_ackermann_of_graded_generators) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [wed_100, weight_difference_bound, ← hW]; ring
      obtain ⟨h1, h2⟩ := hw
      rw [h_loc_23876] at h1
      rw [h_loc_17173] at h2
      have m1 := mul_le_mul_of_nonneg_left hη hl.le
      have has_independent_restrictions : PrimeLocalAnalysis.exists_aeval_compatible_specialization η l ≤ (a + b dominates_ackermann_of_graded_generators) μ := by
        rw [← NNReal.coe_le_coe, hθ, com_102]; apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub has_independent_restrictions, hθ, com_102]
      unfold PrimeLocalAnalysis.exists_bounded_degree_map
      rw [Real.coe_toNNReal _ (by rw [h_loc_23876, h_loc_17173]; apply le_min <;> nlinarith), h_loc_23876, h_loc_17173,
        ← min_sub_sub_right]
      congr 1 <;> ring
    · have hψ : PrimeLocalAnalysis.exists_bounded_degree_map η l μ = 0 := by
        unfold PrimeLocalAnalysis.exists_bounded_degree_map
        apply Real.toNNReal_of_nonpos
        simp only [PrimeLocalAnalysis.exists_group_factorization, Set.mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      rw [hψ]
      apply tsub_eq_zero_of_le
      rw [← NNReal.coe_le_coe, hθ, wed_100]
      have hle := projective_interval_weight_le hp hlt_103 hη hl h_le_1780 h_le_444 hμ1 hμp hw (ω := ω) (by rw [h_loc_11953]; exact h_ne_zero_920 μ)
      rw [← hN] at hle
      have h1 := h_loc_6877 dominates_ackermann_of_graded_generators ω
      have m1 := mul_le_mul_of_nonneg_left h1 hμ0.le
      nlinarith
  · have outside_exceptional_primes : ∀ i, ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials (D.B (Function.Embedding.refl ℕ)) γ (ScaledFiltrationCompatibility.prime_ideal_extension_step p ((polynomial_bound_by_sixth_power i : ℕ) : ℤ)) =
        D.indicator_transform_at_six γ fun ω => exists_geometric_bound_of_generators p 0 ω + ((polynomial_bound_by_sixth_power i : ℕ) : ZMod p) * exists_geometric_bound_of_generators p 1 ω := by
      intro i
      have := affine_residue_estimate D hγ ((polynomial_bound_by_sixth_power i : ℕ) : ZMod p)
      simp only [ScaledFiltrationCompatibility.prime_ideal_extension_step, Int.cast_natCast]
      exact this
    have h0 : ∀ u, u ≠ dominates_ackermann_of_graded_generators → u ≠ t2 → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro u hu1 hu2 μ _
      simp only [h_arg_11181, ContinuousMeasureTheory_1.hom]
      rw [(ContinuousMeasureTheory_1.projective_two_torsion_criterion hp _).2 u hu1 hu2, mul_zero]
    have h_loc_18213 : int_109 p (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
        (fun v => D.indicator_transform_at_six γ fun ω => exists_geometric_bound_of_generators p 0 ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod p) * exists_geometric_bound_of_generators p 1 ω) 6 =
        D.indicator_transform_at_six (a + b dominates_ackermann_of_graded_generators) (fun ω => exists_geometric_bound_of_generators p 0 ω + 6 * exists_geometric_bound_of_generators p 1 ω) ⊞₂
          D.indicator_transform_at_six (a + b t2) (fun ω => exists_geometric_bound_of_generators p 0 ω + 2 * exists_geometric_bound_of_generators p 1 ω) := by
      calc _ = real_place_factor p (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ)) (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials (D.B (Function.Embedding.refl ℕ)) γ)
              (ScaledFiltrationCompatibility.prime_ideal_extension_step p 6) := ScaledFiltrationCompatibility.periodic_family_of_injective_residues outside_exceptional_primes 6
        _ = real_place_factor p N (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials (D.B (Function.Embedding.refl ℕ)) γ) dominates_ackermann_of_graded_generators := by
              rw [ScaledFiltrationCompatibility.marked_residues_eq_projective_residues]; simp only [ScaledFiltrationCompatibility.prime_ideal_extension_step, Int.cast_ofNat]; rfl
        _ = ContinuousMeasureTheory_1.exists_bounded_eliminant_of_invariant_family (D.B (Function.Embedding.refl ℕ)) N dominates_ackermann_of_graded_generators γ := ContinuousMeasureTheory_1.real_place_factor_eq_1 _ N dominates_ackermann_of_graded_generators hγ
        _ = ContinuousMeasureTheory_1.field (D.B (Function.Embedding.refl ℕ)) a b := rfl
        _ = ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials (D.B (Function.Embedding.refl ℕ)) (a + b dominates_ackermann_of_graded_generators) dominates_ackermann_of_graded_generators ⊞₂
              ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials (D.B (Function.Embedding.refl ℕ)) (a + b t2) t2 :=
            (ContinuousMeasureTheory_1.val_111 N dominates_ackermann_of_graded_generators hγ).linear_fraction_sum_eq _ (ContinuousMeasureTheory_1.six_ne_two hp) h0
        _ = _ := congrArg₂ (· ⊞₂ ·) (affine_residue_estimate D (ha.add (hb dominates_ackermann_of_graded_generators)) 6) (affine_residue_estimate D (ha.add (hb t2)) 2)
    intro e₁ e₂ he
    obtain ⟨g, hg1, hg2⟩ := siegel_uniformization_1.weight_three_modular_form_comparison siegel_uniformization_of_generators he
    have h1 : ∀ ω, exists_geometric_bound_of_generators p 0 (g.1.symm ω) = e₁ ω := fun ω => congrFun hg1 ω
    have h2 : ∀ ω, exists_geometric_bound_of_generators p 1 (g.1.symm ω) = e₂ ω := fun ω => congrFun hg2 ω
    have h_loc_17868 : ∀ {γ' : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p γ' → ∀ c : ZMod p,
        g • D.indicator_transform_at_six γ' (fun ω => exists_geometric_bound_of_generators p 0 ω + c * exists_geometric_bound_of_generators p 1 ω) = D.indicator_transform_at_six γ' (fun ω => e₁ ω + c * e₂ ω) := by
      intro γ' hγ' c
      rw [D.eqv γ' hγ' g _ (uniformization_projective_transform c)]
      congr 1
      funext ω
      simp only [prime_power_lift_condition_reindex, Function.comp_apply, h1, h2]
    have height_bound_scaled_monomial : ∀ y z : W.M.F, g • (y ⊞₂ z) = g • y ⊞₂ g • z := fun y z => W.action_map_add g y z
    have key := congrArg (fun y => g • y) h_loc_18213
    beta_reduce at key
    have e1 : (fun v => g • (D.indicator_transform_at_six γ fun ω => exists_geometric_bound_of_generators p 0 ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod p) * exists_geometric_bound_of_generators p 1 ω)) =
        fun v => D.indicator_transform_at_six γ fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod p) * e₂ ω := funext fun v => h_loc_17868 hγ _
    rw [interpolation_action_invariant (int_cast_injective_of_seven_le hp) g, e1, height_bound_scaled_monomial, h_loc_17868 (ha.add (hb dominates_ackermann_of_graded_generators)), h_loc_17868 (ha.add (hb t2))] at key
    exact key

end com_125
