import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.IsAlgebraicOfMemAdjoin_M49428
import P.UniformCriterionIffCongruent_M26108

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace LogarithmicIndexBounds

theorem update_index_pair_one_zero {σ : Type} [DecidableEq σ] (Z : σ → augmented_index_sum) (α γ : σ) : update_index_pair Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [update_index_pair]
  · simp [update_index_pair, Function.update_of_ne hx]

theorem row_update_apply {σ : Type} [DecidableEq σ] (Z : σ → augmented_index_sum) (α γ : σ) (β χ : ℤ) :
    update_index_pair Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [update_index_pair]
  · simp [update_index_pair, hx, Function.update_of_ne hx]

theorem permute_inverse_cancel {σ : Type} (g : configuration_permutation_subgroup) (Z : σ → augmented_index_sum) : permute_configuration g⁻¹ (permute_configuration g Z) = Z := by
  funext α
  exact Ari_102.PrimeLocalAnalysis.FiniteSetMeasure.reindex_inv_reindex_1 g (Z α)

theorem generator_label_unique {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain b₀ = l ∧ G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension b₀ = 0 ∧ ∀ β : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

theorem update_unique_fiber {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : NormalizedWeightCoordinates dep → augmented_index_sum) (z : ι → ℤ) (l : ι)
    (b₀ : FilteredNilpotentGenerators dep) (hb₀ : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain b₀ = l) (huniq : ∀ β : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l → β = b₀) :
    update_index_pair (G.exists_fraction_of_adjoin_eq dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.exists_fraction_of_adjoin_eq dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [update_index_pair, G.exists_fraction_of_adjoin_eq]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [update_index_pair, G.exists_fraction_of_adjoin_eq, hb₀]
    · have hl : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ≠ l := fun h => hβ (huniq β h)
      simp [update_index_pair, G.exists_fraction_of_adjoin_eq, hβ, hl]

end LogarithmicIndexBounds

theorem core_conclusion_holds : core_conclusion_3 := by
  intro logarithmic_bound_data finite_family_eq finset_card_eq nnreal_estimate measure_independence_eq finite_set_identity nnreal_real_spec residue_finset_identity nat_bound_1 number_field_card_bound_1
  intro A d n ι _ _ K dep τ a exists_uniformization_lattice shape V z l u g b s hz h_linIndep_45 h_le_1280 hu hg0 h_loc_7537 hs
  have hN : K.ScaleSeparationBounds_1 := exists_uniformization_lattice.num
  obtain ⟨b₀, h_arg_6904, h_arg_11123, h_arg_11717⟩ := LogarithmicIndexBounds.generator_label_unique h_linIndep_45
  have qua_113 : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [h_arg_6904]
    · have h_integrable_5 : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ≠ l := fun h => hβ (h_arg_11717 β h)
      simp [hβ, h_integrable_5]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : FilteredNilpotentGenerators dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [qua_113 β]
    constructor
    · split_ifs <;> simp
    · simp
  have h_loc_15215 : is_profile_comparison s (0 : FilteredNilpotentGenerators dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [qua_113 b₀, if_pos rfl]; norm_num)⟩
  have mk := nnreal_estimate K hN
  have rk := measure_independence_eq K hN (NormalizedWeightCoordinates dep)
  have partial_derivative_relations := finite_family_eq K dep τ hN shape
  have admissible_polynomial_family_estimate := finset_card_eq K dep τ hN shape
  obtain ⟨-, -, char_zero_coordinate_data_permute, -, residue_measure_condition_holds_1, -⟩ := logarithmic_bound_data.var
  obtain ⟨e1, e2, -⟩ := logarithmic_bound_data.steps
  have polynomial_criterion_of_valuation_reduction := logarithmic_bound_data.exact.polynomial_criterion_of_valuation_reduction
  obtain ⟨h_loc_4630, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have intermediate_valuation_condition_holds_2 : weight_vector_condition (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension b₀) (0 + 1) := by
      funext j
      simp [G.wt, weighted_monomial_index, h_arg_11123, qua_113]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension b₀) 0 := by
      funext j
      simp [G.wt, weighted_monomial_index, h_arg_11123]
    rw [e₁, e₀]
    exact partial_derivative_relations.successive_measure_bounds b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (admissible_polynomial_family_estimate.bounded_weight_comparison_1 1 s 0 hwk).2
    have h₂ := hN.mul_pow_le_of_mul_le (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.re_quadratic_form_pos
    rw [pow_one] at h₂
    linarith
  have h_loc_11649 : K.WeightedCoordinateMinorBounds (permute_configuration (a.mv z) a.F) a.irreducibility_scalar (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { finite_index_condition_3 := char_zero_coordinate_data_permute a.F a.irreducibility_scalar 0 a.finite_index_condition_3 (a.mv z)
      exi_138 := fun δ => (a.size δ).2
      card := partial_derivative_relations.card.2.2
      ne := by simp
      field_tower_derivation_property_of_uniformity := a.field_tower_derivation_property_of_uniformity b₀
      dist_segment_le_max := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 h_loc_4630
      exists_finite_level_representatives := rk.mv a.F _ _ _ _ _ (a.mv z) a.finite_index_condition_3.1 hrp
      rel_index_eq_map_mul_ker := intermediate_valuation_condition_holds_2
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := exists_uniformization_lattice.con _ _ _ _ _ _ h_loc_11649
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have h_loc_11065 : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l = Real.exp (a.InvolutionPreservingRepresentation l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.InvolutionPreservingRepresentation l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.homogeneous_relation_matrix l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.scale_j_pos.le (hN.one_le_relation_prime_pow 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.InvolutionPreservingRepresentation l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h_le_1280.le⟩
  have h_lt_880 : 0 < s₀ := by omega
  have h_loc_8235 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have h_loc_6152 : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have h_loc_596 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := h_loc_6152 ▸ h_loc_11065
  have h_le_6688 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have h_loc_5751 : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.scale_j_pos]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h_lt_880 h_loc_8235
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have valuation_condition_of_analytic_hypotheses : 2 ≤ K.k := hN.nodes.1
  have h_lt_380 : 0 < K.k := by omega
  have h_loc_23798 : (0 : ℝ) < K.k := by exact_mod_cast h_lt_380
  obtain ⟨hC₁, hC₂, h_lt_213, -⟩ := hN.ceiling_scale_bounds
  have h_le_170 : 0 ≤ g * K.sig := mul_nonneg hg0 hN.one_le_signature.le
  have h_le_7652 : 1 ≤ K.eval_append_rename_right 4 := hN.one_le_eval_append_rename_right_of_le_sixty (by norm_num)
  have h_loc_6346 : (K.k : ℝ) * (2 * K.eval_append_rename_right 60) ≤ K.k * K.eval_append_rename_right 52 := by
    have h₁ := hN.hundred_mul_later_le_earlier (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.weighted_valuation_bound (i := 52) (j := 59) (by norm_num)
    have h₃ := hN.scale_function_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_loc_23798.le
  have h_loc_16069 : (K.k : ℝ) * (2 * K.eval_append_rename_right 60) ≤ K.k * K.eval_append_rename_right 50 := by
    have h₁ := hN.weighted_valuation_bound (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ h_loc_23798.le
    linarith
  have h_le_5239 : 2 ≤ K.Q ^ 10 := by
    have := hN.mul_pow_le_geometric_moment (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have h_le_8759 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.mul_pow_le_geometric_moment (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, extension_size_le⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.eval_append_rename_right 4⌉₊)
    ((K.k : ℤ) * V.norm_kronecker_eq_mul s 0 b - ((K.k * ⌈K.eval_append_rename_right 4⌉₊ : ℕ) : ℤ)) h_lt_880 h_loc_8235 (Nat.mul_pos h_lt_380 h_lt_213)
  have h_loc_10947 : (K.k : ℤ) * V.norm_kronecker_eq_mul s 0 b - (K.k : ℤ) * (⌈K.eval_append_rename_right 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have h_le_3537 : c ≤ (K.k : ℤ) * V.norm_kronecker_eq_mul s 0 b := by
    push_cast at hc₂
    linarith
  have h_loc_21856 : (K.k : ℝ) * (V.norm_kronecker_eq_mul s 0 b : ℝ) - (K.k : ℝ) * (⌈K.eval_append_rename_right 4⌉₊ : ℝ) < c := by exact_mod_cast h_loc_10947
  have h_loc_19822 : (c : ℝ) ≤ (K.k : ℝ) * (V.norm_kronecker_eq_mul s 0 b : ℝ) := by exact_mod_cast h_le_3537
  have h_loc_17574 : -(⌈K.eval_append_rename_right 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 b ∧ (c : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 b = ((c : ℝ) - K.k * V.norm_kronecker_eq_mul s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ h_loc_23798]
      linarith
    · rw [div_le_iff₀ h_loc_23798]
      linarith
  have h_loc_4863 : |(c : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 b| ≤ 2 * K.eval_append_rename_right 4 := by
    rw [abs_le]
    constructor <;> linarith [h_loc_17574.1, h_loc_17574.2]
  have hw₁ := V.exists_group_factorization s 0 b
  have hw₂ := V.exists_group_factorization s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one h_le_170
  have h_loc_7655 : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have h_loc_24425 : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 (b - g)| ≤ 5 * K.eval_append_rename_right 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [h_loc_7655]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [h_loc_17574.1, h_loc_17574.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have h_loc_1029 := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, LogarithmicIndexBounds.update_index_pair_one_zero] at h_loc_1029
  have h_loc_6408 : K.LieRepresentationData (G.exists_fraction_of_adjoin_eq dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.eval_append_rename_right 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.polynomial_comparison_5 z hz) h_loc_1029) h_loc_6346 (by norm_num) le_rfl
  have hlo_120 := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ h_loc_11649.finite_index_condition_3.1 h_loc_1029
  rw [LogarithmicIndexBounds.permute_inverse_cancel] at hlo_120
  have hHL := nnreal_real_spec a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) h_lt_380 hwk
    (rk.mono _ _ _ _ _ _ _ _ _ hlo_120 h_loc_16069 (by norm_num) h_le_5239)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) h_loc_1029.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at extension_size_le
  have h_loc_12995 : uniform_polynomial_criterion (update_index_pair (permute_configuration (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (update_index_pair (G.exists_fraction_of_adjoin_eq dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [LogarithmicIndexBounds.row_update_apply, LogarithmicIndexBounds.row_update_apply]
    exact residue_measure_condition_holds_1 _ _ _ (a.polynomial_comparison_5 z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have h_loc_6780 := rk.off _ _ _ _ _ 97 _ h_loc_12995 (hrep s₀ h_loc_596)
  rw [hs₀, LogarithmicIndexBounds.update_unique_fiber a.F z l b₀ h_arg_6904 h_arg_11717] at h_loc_6780
  have h_exists_120 : ∀ β, s β ≤ (0 : FilteredNilpotentGenerators dep → ℝ≥0) β ∨ Function.update z l 0 (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = 0 := by
    intro β
    by_cases hβ : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have h_loc_5881 : K.LieRepresentationData (G.exists_fraction_of_adjoin_eq dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.eval_append_rename_right 60)) 97 2 := by
    rw [finite_set_identity K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [finite_set_identity K a.F (Function.update z l 0) s 0 _ _ _ _ _ h_exists_120] at h_loc_6780
  have ts₁ := residue_finset_identity a hN shape K.k 2 z s 0 (h 0) c (V.norm_kronecker_eq_mul s 0 b) (2 * K.eval_append_rename_right 4) h_lt_380 h_loc_15215 h_loc_6408 h_loc_4863
  have ts₂ := residue_finset_identity a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.norm_kronecker_eq_mul s 0 (b - g))
    (5 * K.eval_append_rename_right 4) h_lt_380 h_loc_15215 (rk.mono _ _ _ _ _ _ _ _ _ h_loc_5881 h_loc_6346 (by norm_num) le_rfl) h_loc_24425
  rw [h_loc_7655] at ts₂
  have h_loc_20785 : a.SmallRangeSequence 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_loc_17037 := ((number_field_card_bound_1 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, h_loc_15215⟩).1
  have h_loc_9901 := ((number_field_card_bound_1 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨h_loc_20785, h_loc_15215⟩).1
  have dA := (nat_bound_1 a hN shape).2 _ _ (a.specializes_of_normalized_monomials z s 0 (V.norm_kronecker_eq_mul s 0 b)) _ _ _ _ h_loc_17037 ts₁ h_le_8759.1
  have h_le_1636 := (nat_bound_1 a hN shape).2 _ _ (a.specializes_of_normalized_monomials 0 s 0 (V.norm_kronecker_eq_mul s 0 (b - g))) _ _ _ _ ts₂ h_loc_9901 h_le_8759.2
  have first_period_eq := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : ArithmeticHypotheses.subobject_comparison_value A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.eval_append_rename_right 5 * K.J := by
    have height_bound_prod : K.eval_append_rename_right 4 * K.eval_append_rename_right 5 = K.eval_append_rename_right 9 * K.lam := by
      rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_product_identity]
    have h_lt_92 : K.J ≤ K.k * K.eval_append_rename_right 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast h_lt_380
      have h₂ : (1 : ℝ) ≤ K.k * K.eval_append_rename_right 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.one_le_eval_append_rename_right_of_le_sixty (by norm_num)))
          hN.eventually_one_le_scale_1
      exact le_mul_of_one_le_left hN.scale_j_pos.le h₂
    have h_le_2297 : (K.k : ℝ) * (K.eval_append_rename_right 60 * K.lam * K.J) ≤ K.k * (K.eval_append_rename_right 9 * K.lam * K.J) := by
      have h₁ := hN.weighted_valuation_bound (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.eventually_lambda_pos.le) hN.scale_j_pos.le
      exact mul_le_mul_of_nonneg_left h₂ h_loc_23798.le
    have h_loc_18474 := mul_le_mul_of_nonneg_left hD h_loc_23798.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h_loc_23798.le) first_period_eq
    push_cast at extension_size_le
    have key : (K.k : ℝ) * K.eval_append_rename_right 4 * ArithmeticHypotheses.subobject_comparison_value A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.eval_append_rename_right 4 * (5 * K.eval_append_rename_right 5 * K.J) := by
      have e : (K.k : ℝ) * K.eval_append_rename_right 4 * (5 * K.eval_append_rename_right 5 * K.J) = 5 * (K.k * K.eval_append_rename_right 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.eval_append_rename_right 4 * (5 * K.eval_append_rename_right 5 * K.J) = 5 * (K.k * (K.eval_append_rename_right 4 * K.eval_append_rename_right 5) * K.J) by ring, height_bound_prod]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos h_loc_23798 (hN.scale_function_pos 4))
  have hmono := (polynomial_criterion_of_valuation_reduction A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ h_le_170 hG₁
  have h_le_1139 : K.sig ≤ K.lam := by linarith [hN.sigma_bounds_in_terms_of_lambda.2, hN.eventually_lambda_pos]
  have h_loc_24882 : g * K.sig ≤ K.Q * K.lam := mul_le_mul h_loc_7537 h_le_1139 hN.one_le_signature.le hN.re_quadratic_form_pos.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.scaled_div_pow_le (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.scaled_div_pow_le (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hlo_200 := hN.eventually_lambda_pos.ne'
  have hq4 := (hN.prime_pow_pos 4).ne'
  have hq3 := (hN.prime_pow_pos 3).ne'
  have hr₁ : 2 * (2 * K.eval_append_rename_right 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.eval_append_rename_right 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    field_simp
    ring
  have hd : Con_101.is_term_conditional_prod (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + Con_101.is_term_conditional_prod ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at h_le_1636
    refine (add_le_add dA h_le_1636).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : Con_101.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ Con_101.is_term_conditional_prod (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [Con_101.derivation_correction_formula]
    linarith [Con_101.rel_nonneg ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : Con_101.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ Con_101.is_term_conditional_prod ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [Con_101.derivation_correction_formula]
    linarith [Con_101.rel_nonneg (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : Con_101.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + Con_101.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have h_mem_1283 : 0 ≤ Con_101.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + Con_101.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    add_nonneg (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _)
  have h_loc_5964 : Real.log u * (g * K.sig) * (Con_101.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + Con_101.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.eval_append_rename_right 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul h_loc_5751 h_loc_24882 h_le_170 (by linarith [hN.scale_j_pos])
    have h₂ := mul_le_mul h₁ hrel h_mem_1283
      (by have := hN.scale_j_pos; have := hN.re_quadratic_form_pos; have := hN.eventually_lambda_pos; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.eval_append_rename_right 3 * K.J := by
      rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
      field_simp
      ring
    linarith
  have hfin : 90 * K.eval_append_rename_right 3 * K.J + 5 * K.eval_append_rename_right 5 * K.J ≤ 3 * K.eval_append_rename_right 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (i := 2) (j := 3) (by norm_num)) hN.scale_j_pos.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (i := 2) (j := 5) (by norm_num)) hN.scale_j_pos.le
    have h₃ := mul_pos (hN.scale_function_pos 2) hN.scale_j_pos
    linarith
  calc ArithmeticHypotheses.subobject_comparison_value A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ ArithmeticHypotheses.subobject_comparison_value A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ArithmeticHypotheses.subobject_comparison_value A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ h_le_170
    _ ≤ ArithmeticHypotheses.subobject_comparison_value A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (ArithmeticHypotheses.subobject_comparison_value A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + ArithmeticHypotheses.subobject_comparison_value A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add le_rfl (e2 A u (g * K.sig) _ _ _ h_le_170)
    _ ≤ Real.log u * (g * K.sig) * Con_101.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.eval_append_rename_right 5 * K.J + Real.log u * (g * K.sig) * Con_101.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add (e1 A u (g * K.sig) _ _ h_le_170).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ h_le_170).2)
    _ = Real.log u * (g * K.sig) * (Con_101.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + Con_101.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.eval_append_rename_right 5 * K.J := by ring
    _ ≤ 90 * K.eval_append_rename_right 3 * K.J + 5 * K.eval_append_rename_right 5 * K.J := by linarith
    _ ≤ 3 * K.eval_append_rename_right 2 * K.J := hfin

end w_arith.E.RationalUltrascale
