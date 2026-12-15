import P.CutoffDistLeOfRowBounds_M60317
import P.FilteredGeneratorVanishing_M46515
import P.DifferentialCoverTransform_M70656
import P.LogQuadraticBound_M72146
import P.IsAlgebraicOfMemAdjoin_M49428
import P.UniformCriterionIffCongruent_M26108

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem update_index_pair_one_zero {σ : Type} [DecidableEq σ] (Z : σ → residue_measure) (α γ : σ) :
    residue_pair_transform Z α γ 1 0 = Z := by
  simp [residue_pair_transform]

private theorem residue_pair_transform_condition {σ : Type} [Finite σ] [DecidableEq σ] {Z Z' : σ → residue_measure} {p : ℝ}
    (int_109 : residue_family_comparison_1 Z Z' p) (α γ : σ) (b c : ℤ) : residue_family_comparison_1 (residue_pair_transform Z α γ b c) (residue_pair_transform Z' α
             γ b c) p := by
  have := Fintype.ofFinite σ
  convert residue_measure_lower_bound_holds Z Z' p int_109 (fun x v => if x = α then b * v α + c * v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx : x = α <;> simp [residue_pair_transform, hx]

private theorem permute_inverse_cancel {σ : Type} (g : configuration_permutation_subgroup) (Z : σ → residue_measure) : permute_configuration_1 g⁻¹ (permute_configuration_1 g
    Z) = Z :=
  funext fun α => PrimeLocalAnalysis.FiniteSetMeasure.reindex_inv_reindex_1 g (Z α)

private theorem generator_label_unique {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ β₀ : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β₀ = l ∧ G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β₀ = 0 ∧ ∀ β : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj0 : j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl

private theorem update_unique_fiber {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : NormalizedWeightCoordinates dep → residue_measure)
    (z : ι → ℤ) (l : ι) (β₀ : FilteredNilpotentGenerators dep) (hl : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β₀ = l)
    (huniq : ∀ β : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l → β = β₀) :
    residue_pair_transform (G.exists_fraction_of_adjoin_eq dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.exists_fraction_of_adjoin_eq dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [residue_pair_transform, G.exists_fraction_of_adjoin_eq]
  | false =>
    by_cases hβ : β = β₀
    · subst hβ
      simp [residue_pair_transform, G.exists_fraction_of_adjoin_eq, hl]
    · have h_integrable_5 : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ≠ l := fun h => hβ (huniq β h)
      simp [residue_pair_transform, G.exists_fraction_of_adjoin_eq, hβ, h_integrable_5]

namespace PrimeTestData.WeightedLevelRepresentation
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}
  (V : a.WeightedLevelRepresentation)

theorem divisible_coordinate_bound (h : K.LargeParameterHypotheses) (hs : BoundedGeneratorDepths K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : FilteredNilpotentGenerators dep → ℝ≥0) (hz : a.BoundedAdjointLattice z) (hl : dep l = 1) (h_le_1280 : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (h_loc_7537 : g ≤ K.Q)
    (exists_bounded_automorphy_factor_1 : ∀ β, s β = if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l then 1 else 0) :
    PrimeIndexedFamilies.local_pair_weight_1 A u (g * K.prime_sum_constant_2) (V.weighted_residue_subobject ⟨z, s, 0, b⟩) (V.weighted_residue_subobject ⟨0, s, 0, b
        - g⟩) ≤
      3 * K.number_field_rank_parameter 2 * K.J := by
  have hN := h.large_parameter_bounds
  obtain ⟨β₀, h_arg_7573, h_arg_1690, h_arg_13221⟩ := generator_label_unique hl
  have h_loc_4270 : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [exists_bounded_automorphy_factor_1, h_arg_7573]
    · have h_integrable_5 : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ≠ l := fun h' => hβ (h_arg_13221 β h')
      simp [exists_bounded_automorphy_factor_1, hβ, h_integrable_5]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : FilteredNilpotentGenerators dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [h_loc_4270]; split_ifs <;> simp, by simp⟩
  have hw : filtration_weight_comparison s 0 := ⟨hst, β₀, Or.inl (by simp [h_loc_4270])⟩
  obtain ⟨h_loc_4630, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have intermediate_valuation_condition_holds_2 : weight_vector_condition (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert coordinate_pair_weight_condition hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, coordinate_pair_weight, h_arg_1690, h_loc_4270]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (prime_cutoff_weight_bounds hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.scale_pow_mono (by norm_num)
    nlinarith [hN.hundred_le_q]
  have h_loc_16461 := finite_measure_estimate_8 a.frame a.archimedean_matrix_height 0 a.finite_index_condition_3 (a.move z)
  have h_loc_11649 : K.ResidueCoordinateMinorBounds (permute_configuration_1 (a.move z) a.frame) a.archimedean_matrix_height (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { finite_index_condition_3 := h_loc_16461
      exi_138 := fun δ => (a.size δ).2
      card := (coordinate_card_bounds hN hs).2.2
      ne := by simp
      field_tower_derivation_property_of_uniformity := a.field_tower_derivation_property_of_uniformity β₀
      dist_segment_le_max := h_loc_4630.smul hN _ (V.rep_weight_parity s 0)
      rep := hrep.smul hN _ a.finite_index_condition_3.1
      successive_measure_bounds := intermediate_valuation_condition_holds_2
      sum_le := hsum }
  obtain ⟨f, hlo_133, hcon⟩ := h.prime_family_exp_condition _ _ _ _ _ _ h_loc_11649
  have h_loc_11065 : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.exponents_1 l = Real.exp (a.exponents_1 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.tau_mul_le_log_bound l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.scale_j_pos.le (hN.one_le_scale_pow_1 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.exponents_1 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.exponents_1 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h_le_1280.le⟩
  have h_lt_880 : 0 < s₀ := by omega
  have h_loc_8235 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have h_loc_596 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have h_loc_5751 : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h_lt_880 h_loc_8235
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos h_loc_8235 h_lt_880)]
    linarith
  have h_lt_380 : 0 < K.k := by have := hN.nodes.1; omega
  have h_loc_23798 : (0 : ℝ) < K.k := by exact_mod_cast h_lt_380
  obtain ⟨hC₁, hC₂, h_lt_213, -⟩ := hN.log_bound_ceil_bounds
  have hφ : 0 ≤ g * K.prime_sum_constant_2 := mul_nonneg hg hN.prime_sum_constant_pos_1.le
  have h_le_7652 : 1 ≤ K.number_field_rank_parameter 4 := hN.one_le_number_field_log_bound_of_le_sixty (by norm_num)
  have h_loc_6346 : (K.k : ℝ) * (2 * K.number_field_rank_parameter 60) ≤ K.k * K.number_field_rank_parameter 52 := by
    have := hN.hundred_mul_scale_le (i := 52) (j := 60) (by norm_num)
    have := hN.log_scale_pos 60
    gcongr
    linarith
  have h_loc_16069 : (K.k : ℝ) * (2 * K.number_field_rank_parameter 60) ≤ K.k * K.number_field_rank_parameter 50 :=
    h_loc_6346.trans (by gcongr; exact hN.log_scale_antitone (by norm_num))
  have h_le_5239 : 2 ≤ K.Q ^ 10 := by
    have := hN.hundred_mul_pow_le_pow_1 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have h_le_8759 : 100 ≤ K.Q ^ 9 := by
    have := hN.hundred_mul_pow_le_pow_1 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, extension_size_le⟩ := hcon s₀ u ⌈g * K.prime_sum_constant_2⌉₊ (K.k * ⌈K.number_field_rank_parameter 4⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.number_field_rank_parameter 4⌉₊ : ℕ)) h_lt_880 h_loc_8235 (Nat.mul_pos h_lt_380 h_lt_213)
  have h_loc_21856 : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.number_field_rank_parameter 4⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.number_field_rank_parameter 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have h_loc_19822 : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have h_loc_14422 : (V.level s 0 b : ℝ) - ⌈K.number_field_rank_parameter 4⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ h_loc_23798]
    linarith
  have h_loc_19359 : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ h_loc_23798]
    linarith
  have hw₁ := V.level_bounds s 0 b
  have hw₂ := V.level_bounds s 0 (b - g)
  have hG₁ : g * K.prime_sum_constant_2 ≤ ⌈g * K.prime_sum_constant_2⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.prime_sum_constant_2⌉₊ : ℝ) < g * K.prime_sum_constant_2 + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 2 * K.number_field_rank_parameter 4 := by
    rw [abs_le]
    constructor <;> linarith
  have h_loc_7655 : ((c - ⌈g * K.prime_sum_constant_2⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.prime_sum_constant_2⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.prime_sum_constant_2⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      5 * K.number_field_rank_parameter 4 := by
    rw [h_loc_7655, sub_div, mul_div_cancel_right₀ _ h_loc_23798.ne', abs_le]
    constructor <;> linarith
  have hf₀ := hlo_133 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, update_index_pair_one_zero] at hf₀
  have h_loc_6408 : K.weighted_residue_condition_1 (G.exists_fraction_of_adjoin_eq dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * K.number_field_rank_parameter 52) 90 2 :=
    (hf₀.residue_condition_of_succ (i := 97) hN (a.unimodular_lift_house_bound z hz)).mono hN h_loc_6346 (by norm_num) le_rfl
  have hlo_120 := hf₀.smul hN (a.move z)⁻¹ h_loc_16461.1
  rw [permute_inverse_cancel] at hlo_120
  have hHL := a.generator_weight_bound hN hs K.k s 0 _ h_lt_380 hst (hlo_120.mono hN h_loc_16069 (by norm_num) h_le_5239)
  rw [LevelParameters.degree_smul_eq_of_parity _ hf₀.1.1] at hHL
  rw [LevelParameters.degree_smul_eq_of_parity _ (V.rep_weight_parity s 0)] at extension_size_le
  have pairing_sub_left := (hlo_133 s₀ h_loc_596).residue_condition_of_succ (i := 97) hN (residue_pair_transform_condition (a.unimodular_lift_house_bound z hz) _ _ 1 _)
  rw [hs₀, update_unique_fiber a.frame z l β₀ h_arg_7573 h_arg_13221] at pairing_sub_left
  have h_exists_120 : ∀ β, s β ≤ (0 : FilteredNilpotentGenerators dep → ℝ≥0) β ∨ Function.update z l 0 (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = 0 := by
    intro β
    by_cases hβ : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l
    · right
      simp [hβ]
    · left
      simp [exists_bounded_automorphy_factor_1, hβ]
  have h_loc_6780 : K.weighted_residue_condition_1 (G.exists_fraction_of_adjoin_eq dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * K.number_field_rank_parameter 52) 90 2 := by
    rw [LevelParameters.filtered_generator_vanishing a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [LevelParameters.filtered_generator_vanishing a.frame (Function.update z l 0) s 0 _ _ _ _ _ h_exists_120] at pairing_sub_left
    exact pairing_sub_left.mono hN h_loc_6346 (by norm_num) le_rfl
  have ts₁ := a.weighted_residue_of_bounded_depth hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2 * K.number_field_rank_parameter 4) h_lt_380 hw
    h_loc_6408 hd₁
  have ts₂ := a.weighted_residue_of_bounded_depth hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.prime_sum_constant_2⌉₊ * K.k)
    (V.level s 0 (b - g)) (5 * K.number_field_rank_parameter 4) h_lt_380 hw h_loc_6780 hd₂
  rw [h_loc_7655] at ts₂
  have h_loc_20785 : a.BoundedAdjointLattice 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_loc_17037 := (period_derivation_of_large_parameters hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have h_loc_9901 := (period_derivation_of_large_parameters hN hs V ⟨0, s, 0, b - g⟩ ⟨h_loc_20785, hw⟩).1
  have dA := h_loc_17037.controlled_product_of_add_le hN hs ts₁ (by omega)
  have h_le_1636 := ts₂.controlled_product_of_add_le hN hs h_loc_9901 (by omega)
  have hmid : PrimeIndexedFamilies.local_pair_weight_1 A u ⌈g * K.prime_sum_constant_2⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.prime_sum_constant_2⌉₊ * K.k)) ≤ 5 * K.number_field_rank_parameter 5 * K.J := by
    have hX := (PrimeIndexedFamilies.local_pair_weight_log_bound A u (⌈g * K.prime_sum_constant_2⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.prime_sum_constant_2⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have val_151 : (1 : ℝ) ≤ K.k * K.number_field_rank_parameter 9 * K.prime_sum_constant :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_lt_380)
        (hN.one_le_number_field_log_bound_of_le_sixty (by norm_num))) hN.one_le_prime_sum_constant
    have blo_104 := le_mul_of_one_le_left hN.scale_j_pos.le val_151
    have h_le_2297 : (K.k : ℝ) * (K.number_field_rank_parameter 60 * K.prime_sum_constant * K.J) ≤
        K.k * (K.number_field_rank_parameter 9 * K.prime_sum_constant * K.J) := by
      have := hN.log_scale_antitone (i := 9) (j := 60) (by norm_num)
      have := hN.prime_constant_pos
      have := hN.scale_j_pos
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h_loc_23798.le) hX
    have hB := mul_le_mul_of_nonneg_left hD h_loc_23798.le
    have e : (K.k : ℝ) * K.number_field_rank_parameter 4 * (5 * K.number_field_rank_parameter 5 * K.J) =
        5 * (K.k * K.number_field_rank_parameter 9 * K.prime_sum_constant * K.J) := by
      linear_combination (5 * K.k * K.J) * K.log_bound_mul 4 5
    push_cast at extension_size_le
    refine le_of_mul_le_mul_left ?_ (mul_pos h_loc_23798 (hN.log_scale_pos 4))
    linarith
  have hmono := (PrimeCounting_1.prime_parameter_estimate A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ : K.prime_sum_constant_2 ≤ K.prime_sum_constant := by
    linarith [hN.prime_sum_constant_bounds.2, hN.prime_constant_pos]
  have h_loc_24882 : g * K.prime_sum_constant_2 ≤ K.Q * K.prime_sum_constant :=
    mul_le_mul h_loc_7537 hσ hN.prime_sum_constant_pos_1.le hN.re_quadratic_form_pos.le
  have h_loc_5704 := hN.geometric_scale_separation zero_le_one (i := 4) (j := 32) (by norm_num)
  have h_loc_945 := hN.geometric_scale_separation zero_le_one (i := 4) (j := 60) (by norm_num)
  have hlo_200 := hN.prime_constant_pos.ne'
  have hq4 := (hN.q_pow_pos 4).ne'
  have hr₁ : 2 * (2 * K.number_field_rank_parameter 4) / K.prime_sum_constant = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [LevelParameters.log_bound_eq_prime_sum_div_pow]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.number_field_rank_parameter 4) / K.prime_sum_constant = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [LevelParameters.log_bound_eq_prime_sum_div_pow]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at h_le_1636
  have h_loc_22722 := Con_101.rel_nonneg ((f 0).step c) (V.weighted_residue_subobject ⟨z, s, 0, b⟩)
  have h_loc_14283 := Con_101.rel_nonneg (V.weighted_residue_subobject ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.prime_sum_constant_2⌉₊ * K.k))
  rw [Con_101.derivation_correction_formula] at dA h_le_1636
  have hrel : Con_101.rel (V.weighted_residue_subobject ⟨z, s, 0, b⟩) ((f 0).step c) +
      Con_101.rel ((f s₀).step ((c : ℝ) - ⌈g * K.prime_sum_constant_2⌉₊ * K.k))
        (V.weighted_residue_subobject ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.q_pow_pos 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have h_loc_5964 : Real.log u * (g * K.prime_sum_constant_2) * (Con_101.rel (V.weighted_residue_subobject ⟨z, s, 0, b⟩)
      ((f 0).step c) + Con_101.rel ((f s₀).step ((c : ℝ) - ⌈g * K.prime_sum_constant_2⌉₊ * K.k))
        (V.weighted_residue_subobject ⟨0, s, 0, b - g⟩)) ≤ 90 * K.number_field_rank_parameter 3 * K.J := by
    have blo_104 := hN.scale_j_pos
    have h₁ : Real.log u * (g * K.prime_sum_constant_2) ≤ 3 * K.J * (K.Q * K.prime_sum_constant) :=
      mul_le_mul h_loc_5751 h_loc_24882 hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _))
      (by have := hN.re_quadratic_form_pos; have := hN.prime_constant_pos; positivity)
    have e : 3 * K.J * (K.Q * K.prime_sum_constant) * (30 * (1 / (K.Q : ℝ) ^ 4)) =
        90 * K.number_field_rank_parameter 3 * K.J := by
      have := hN.re_quadratic_form_pos.ne'
      rw [LevelParameters.log_bound_eq_prime_sum_div_pow]
      field_simp
      ring
    linarith
  have hfin : 90 * K.number_field_rank_parameter 3 * K.J + 5 * K.number_field_rank_parameter 5 * K.J ≤ 3 * K.number_field_rank_parameter 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.hundred_mul_scale_le (i := 2) (j := 3) (by norm_num)) hN.scale_j_pos.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.hundred_mul_scale_le (i := 2) (j := 5) (by norm_num)) hN.scale_j_pos.le
    have h₃ := mul_pos (hN.log_scale_pos 2) hN.scale_j_pos
    linarith
  have t₁ := PrimeIndexedFamilies.prime_support_criterion A u _ (V.weighted_residue_subobject ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.weighted_residue_subobject ⟨0, s, 0, b - g⟩) hφ
  have t₂ := PrimeIndexedFamilies.prime_support_criterion A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.prime_sum_constant_2⌉₊ * K.k)) (V.weighted_residue_subobject ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (PrimeIndexedFamilies.local_pair_weight_log_bound A u _ (V.weighted_residue_subobject ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (PrimeIndexedFamilies.local_pair_weight_log_bound A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.prime_sum_constant_2⌉₊ *
      K.k))
    (V.weighted_residue_subobject ⟨0, s, 0, b - g⟩) hφ).2
  linarith

end PrimeTestData.WeightedLevelRepresentation

end ExplicitBounds_1.RationalUltrascale
