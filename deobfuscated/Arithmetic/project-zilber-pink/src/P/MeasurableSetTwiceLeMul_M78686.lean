module
public import P.ProfileTruncationLe_M29985
public import P.PolynomialPairIndexOneX_M45975
public import P.HomogeneousEliminationData_M89851
public import P.ExistsBoundedEliminantOfInvariantFamil_M98009
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.MeasuredLinearIndependence
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime]

def iterate_weight_profile (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}.indicator f

def shift_profile (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ.indicator f

theorem measurable_set_twice_le_mul (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    MeasurableSet {μ : ℝ | 2 * μ ≤ k * (f μ : ℝ)} :=
  measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.coe_nnreal_real)

theorem bounded_measurable_iterate_profile (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) : measurable_bounded_on_fundamental_interval p (iterate_weight_profile k f) :=
  hf.ind_100 (measurable_set_twice_le_mul k hf.1)

theorem bounded_measurable_shift_profile (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) : measurable_bounded_on_fundamental_interval p (shift_profile k f) :=
  hf.ind_100 (measurable_set_twice_le_mul k hf.1).compl

theorem iterate_add_shift_profile (k : ℕ) (f : ℝ → ℝ≥0) : iterate_weight_profile k f + shift_profile k f = f := by
  funext μ
  simp only [Pi.add_apply, iterate_weight_profile, shift_profile]
  exact Set.indicator_self_add_compl_apply _ _ _

theorem iterate_mul_shift_eq_zero (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : iterate_weight_profile k f μ * shift_profile k f μ = 0 := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [iterate_weight_profile, shift_profile, h]

theorem error_transform_split (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    error_bound_transform k f μ = error_bound_transform k (iterate_weight_profile k f) μ + error_bound_transform k (shift_profile k f) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [iterate_weight_profile, shift_profile, h, error_bound_transform]

theorem profile_error_split (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f - error_bound_transform k f) μ = (iterate_weight_profile k f - error_bound_transform k (iterate_weight_profile k f)) μ + (shift_profile k f - error_bound_transform k (shift_profile k f)) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [iterate_weight_profile, shift_profile, h, error_bound_transform]


theorem integral_le_bound_mul_mass {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {g : ℝ → ℝ} {C : ℝ} (h0 : ∀ μ, 0 ≤ g μ)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ C) : ∫ μ, g μ ∂B.m ≤ C * B.m.real Set.univ := by
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (integrable_const C)
    ((aeval_mem_adjoin_of_coeff_mem (NormalizedActionData.measure_compl_ico_eq_zero B)).mono fun μ hμ => h μ hμ)
  simpa [integral_const, mul_comm] using hle

theorem dist_le_mul_sqrt_of_sq_le {X' : Type*} [MetricSpace X'] [Zero X'] {x : X'} {X L : ℝ} (hX : 0 ≤ X)
    (h : dist x 0 ^ 2 ≤ X ^ 2 * L) : dist x 0 ≤ X * √L := by
  calc dist x 0 = √(dist x 0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(X ^ 2 * L) := Real.sqrt_le_sqrt h
    _ = X * √L := by rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX]

section NormalizedActionData
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M)

theorem standard_pair_projective_combination : projective_linear_combination_1 p (e p 0) (e p 1) = projective_line_vector_1 := by
  funext v
  cases v <;> rfl

theorem standard_pair_linear_independent : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  have h := linear_independent_projective_vectors (p := p) (s := ((0 : ZMod p) : OnePoint (ZMod p))) (t := OnePoint.infty)
    (OnePoint.coe_ne_infty 0)
  simpa [projective_line_vector_1] using h

theorem sum_iterated_generators_eq_smul (N : Finset (OnePoint (ZMod p))) (hk : N.card ≠ 0) (s : ZMod p) {f : ℝ → ℝ≥0}
    (hf : measurable_bounded_on_fundamental_interval p f) (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) :
    real_place_factor p N (polynomial_expression_bound_map_of_monomials B (iterate_weight_profile N.card f)) s = (N.card : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B (error_bound_transform N.card (iterate_weight_profile N.card f)) s ⊞₂
      polynomial_expression_bound_map_of_monomials B (iterate_weight_profile N.card f - error_bound_transform N.card (iterate_weight_profile N.card f)) OnePoint.infty) := by
  set k := N.card with h_arg_1200
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h_lt_380 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hd := standard_pair_linear_independent (p := p)
  have h1 := bounded_measurable_iterate_profile k hf
  have he1 := measurable_bounded_error_transform k h1
  have hr1 := measurable_bounded_sub_error_transform k h1
  have h_exists_120 : ∀ μ ∈ Set.Ico (1 : ℝ) p, iterate_weight_profile k f μ = 0 ∨
      2 * μ ≤ k * (iterate_weight_profile k f μ : ℝ) ∧ (iterate_weight_profile k f μ : ℝ) ≤ μ := by
    intro μ hμ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · right
      have hb : iterate_weight_profile k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
      rw [hb]
      exact ⟨h, hfμ μ hμ⟩
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  have hc := NormalizedActionData.finite_modification_weight_formula B hd h1 N h_exists_120 (s := (s : OnePoint (ZMod p)))
    (t := OnePoint.infty) (OnePoint.coe_ne_infty s)
  rw [standard_pair_projective_combination] at hc
  refine hc.trans ?_
  rw [smul_metric_cone_box, ← NormalizedActionData.map_smul_of_ne_zero B he1 _ (basis_add_smul_ne_zero _), ← NormalizedActionData.map_smul_of_ne_zero B hr1 _ (basis_add_smul_ne_zero _)]
  have h_loc_15676 : ∀ μ, 0 < μ → 2 * μ ≤ k * (f μ : ℝ) →
      iterate_weight_profile k f μ = f μ ∧ (error_bound_transform k (iterate_weight_profile k f) μ : ℝ) = f μ - μ / k ∧ (μ : ℝ) ≤ k * (f μ : ℝ) := by
    intro μ hμ h
    have hb : iterate_weight_profile k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
    refine ⟨hb, ?_, by linarith⟩
    have h2 : μ / k ≤ (f μ : ℝ) / 2 := by
      rw [div_le_div_iff₀ h_lt_380 two_pos]
      linarith
    have hle : Real.toNNReal μ / k ≤ f μ := by
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ hμ.le]
      linarith [(f μ).2]
    simp only [error_bound_transform, hb]
    rw [NNReal.coe_max, NNReal.coe_sub hle]
    push_cast [Real.coe_toNNReal _ hμ.le]
    exact max_eq_left (by linarith)
  have h_loc_18716 : ∀ μ, ¬ 2 * μ ≤ k * (f μ : ℝ) → iterate_weight_profile k f μ = 0 :=
    fun μ h => Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  congr 1
  · refine functional_congr B (h1.smul _ |>.fg_adjoin_and_is_transcendence_basis measurable_real_toNNReal) (he1.smul _) (basis_add_smul_ne_zero _) fun μ hμ => ?_
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := h_loc_15676 μ hμ0 h
      apply NNReal.eq
      have hle : Real.toNNReal μ ≤ (k : ℝ≥0) * iterate_weight_profile k f μ := by
        rw [← NNReal.coe_le_coe, hb]
        push_cast [Real.coe_toNNReal _ hμ0.le]
        exact hl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [NNReal.coe_sub hle]
      push_cast [Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
    · have hb := h_loc_18716 μ h
      simp [hb, error_bound_transform]
  · refine functional_congr B ((measurable_bounded_on_fundamental_interval.analytic_at_matrix_of).ind_100 ?_) (hr1.smul _) (basis_add_smul_ne_zero _) fun μ hμ => ?_
    · exact (h1.1 (measurableSet_singleton 0)).compl
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := h_loc_15676 μ hμ0 h
      have eq_zero_of_rat_mul_integral : iterate_weight_profile k f μ ≠ 0 := by
        rw [hb]
        intro h0
        rw [h0] at h
        simp at h
        linarith
      apply NNReal.eq
      have hle : error_bound_transform k (iterate_weight_profile k f) μ ≤ iterate_weight_profile k f μ := profile_truncation_le k _ μ
      rw [Set.indicator_of_mem (show μ ∈ {μ | iterate_weight_profile k f μ ≠ 0} from eq_zero_of_rat_mul_integral)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast [NNReal.coe_sub hle, Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
      ring
    · have hb := h_loc_18716 μ h
      simp [hb, error_bound_transform]

theorem supported_profile_distance_le (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_mem_1289 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (real_place_factor p N (polynomial_expression_bound_map_of_monomials B (shift_profile N.card f)) s) ((N.card : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B (error_bound_transform N.card (shift_profile N.card f)) s ⊞₂
      polynomial_expression_bound_map_of_monomials B (shift_profile N.card f - error_bound_transform N.card (shift_profile N.card f)) OnePoint.infty)) ≤
      2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with h_arg_1200
  have matrix_comparison_of_local_data : k ≠ 0 := by omega
  have h_lt_380 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero matrix_comparison_of_local_data)
  have h2 : measurable_bounded_on_fundamental_interval p (shift_profile k f) := bounded_measurable_shift_profile k hf
  set f₂ := shift_profile k f with h_arg_1480
  have h_loc_8030 := val_111 N (s : OnePoint (ZMod p)) h2
  set σ := differentiable_on_fderiv_apply N (s : OnePoint (ZMod p)) f₂
  set a := hom (exists_valuation_adapted_coordinates N) f₂ with h_loc_17518
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => hom (field_tower_derivation_property_of_uniformity N (s : OnePoint (ZMod p)) t) f₂ with h_arg_12842
  set h₂ : ℝ → ℝ≥0 := (1 / 2 : ℝ≥0) • f₂ with h_arg_10324
  have hh₂ : measurable_bounded_on_fundamental_interval p h₂ := h2.smul _
  set g₂ : ℝ → ℝ≥0 := (k : ℝ≥0) • h₂ with h_arg_2433
  have hg₂ : measurable_bounded_on_fundamental_interval p g₂ := hh₂.smul _
  set D : ℝ → ℝ≥0 := fun μ => projective_set_weight N (f₂ μ / Real.toNNReal μ) with h_arg_1973
  set X : ℝ := hi * k / p with h_loc_21112
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hX : 0 ≤ X := by positivity
  have eva_108 : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have eval2_smul_of_is_homogeneous : ∀ μ, f₂ μ = 0 ∨ (f₂ μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
    intro μ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) (by simpa using h) f
    · right
      exact ⟨Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) h f, by linarith [not_le.1 h]⟩
  have h_le_3096 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases hz : f₂ μ = 0
    · simp [h_arg_1973, hz, projective_set_weight_zero, hX]
    obtain ⟨hfe, hlt⟩ := (eval2_smul_of_is_homogeneous μ).resolve_left hz
    have h_le_3652 : μ ≤ hi := by
      by_contra hc
      exact hz (hfe.trans (h_mem_1289 μ hμ (lt_of_not_ge hc)))
    have h_loc_1784 : (N.card : ℝ) * ((f₂ μ / Real.toNNReal μ : ℝ≥0) : ℝ) ≤ 2 := by
      rw [nonnegative_division_coercion hμ0.le, hfe, ← mul_div_assoc, div_le_iff₀ hμ0]
      linarith
    have hD := com_125.polynomial_map_family_condition.projective_weight_le_card_div_prime N hk h_loc_1784
    calc μ * (D μ : ℝ) ≤ hi * ((N.card : ℝ) / p) :=
          mul_le_mul h_le_3652 hD (D μ).2 hhi
      _ = X := by rw [h_loc_21112]; ring
  have h_le_7408 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 0 ≤ μ * (D μ : ℝ) := fun μ hμ =>
    mul_nonneg (zero_le_one.trans hμ.1) (D μ).2
  have hale : ∀ μ, a μ ≤ g₂ μ := by
    intro μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [h_loc_17518, hom, Real.toNNReal_of_nonpos hμ]
    rw [← NNReal.coe_le_coe, h_loc_17518, coe_hom_of_nonneg hμ.le, adapted_coordinate_formula, nonnegative_division_coercion hμ.le]
    simp only [h_arg_2433, h_arg_10324, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hD0 : (0 : ℝ) ≤ projective_set_weight N (f₂ μ / Real.toNNReal μ) := (projective_set_weight N _).2
    have : μ * (((k : ℝ) * (f₂ μ / μ) - projective_set_weight N (f₂ μ / Real.toNNReal μ)) / 2) =
        (k * f₂ μ - μ * projective_set_weight N (f₂ μ / Real.toNNReal μ)) / 2 := by field_simp
    rw [this]
    nlinarith [hμ]
  set c : ℝ → ℝ≥0 := g₂ - a with h_arg_12545
  have hc : measurable_bounded_on_fundamental_interval p c := hg₂.fg_adjoin_and_is_transcendence_basis h_loc_8030.base.1
  have hac : a + c = g₂ := funext fun μ => add_tsub_cancel_of_le (hale μ)
  have h_loc_15730 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (c μ : ℝ) = μ * D μ / 2 := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    simp only [h_arg_12545, Pi.sub_apply]
    rw [NNReal.coe_sub (hale μ), h_loc_17518, coe_hom_of_nonneg hμ0.le, adapted_coordinate_formula, nonnegative_division_coercion hμ0.le]
    simp only [h_arg_2433, h_arg_10324, h_arg_1973, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h_loc_12821 : AuxiliarySizeBounds σ a (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨h_loc_8030.base, fun _ => measurable_bounded_on_fundamental_interval.const 0, fun t μ h => (h rfl).elim⟩
  have h_loc_10114 : AuxiliarySizeBounds σ (0 : ℝ → ℝ≥0) b := ⟨measurable_bounded_on_fundamental_interval.const 0, h_loc_8030.field_tower_derivation_property_of_uniformity, h_loc_8030.supp⟩
  have h_ne_zero_458 : AuxiliarySizeBounds σ c (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hc, fun _ => measurable_bounded_on_fundamental_interval.const 0, fun t μ h => (h rfl).elim⟩
  have h_loc_17402 : field B a b = field B a 0 ⊞₂ field B 0 b := by
    have h := AuxiliarySizeBounds.field_add B h_loc_12821 h_loc_10114
    simpa using h
  have h_loc_24956 : field B g₂ 0 = field B a 0 ⊞₂ field B c 0 := by
    have h := AuxiliarySizeBounds.field_add B h_loc_12821 h_ne_zero_458
    rwa [hac, add_zero] at h
  have hV : field B g₂ 0 = V B g₂ := by
    unfold field
    have hz : (prime_power_fiber_scaling_finset_sum Finset.univ fun t => polynomial_expression_bound_map_of_monomials B ((0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t) t) = 0 :=
      PrimeIndexedMeasures.finset_sum_character_zero fun t _ => integral_transform_eq_zero B (measurable_bounded_on_fundamental_interval.const 0) (basis_add_smul_ne_zero t) (fun _ _ => rfl)
    rw [hz, box_zero_eq_top]
  have hT : (k : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B (error_bound_transform k f₂) s ⊞₂ polynomial_expression_bound_map_of_monomials B (f₂ - error_bound_transform k f₂) OnePoint.infty) = V B g₂ := by
    have com_102 : ∀ μ, error_bound_transform k f₂ μ = h₂ μ ∧ (f₂ - error_bound_transform k f₂) μ = h₂ μ := by
      intro μ
      rcases eval2_smul_of_is_homogeneous μ with h0 | ⟨hfe, hlt⟩
      · simp [error_bound_transform, h0, h_arg_10324]
      have hμ0 : 0 ≤ μ := by
        by_contra hn
        push_neg at hn
        nlinarith [mul_nonneg h_lt_380.le (f μ).2]
      have hle : f₂ μ - Real.toNNReal μ / k ≤ f₂ μ / 2 := by
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hμ0]
        rw [hfe]
        have : (f μ : ℝ) / 2 ≤ μ / k := by
          rw [div_le_div_iff₀ two_pos h_lt_380]
          linarith
        linarith
      have he : error_bound_transform k f₂ μ = f₂ μ / 2 := by
        simp only [error_bound_transform]
        exact max_eq_right hle
      refine ⟨by rw [he]; simp [h_arg_10324, div_eq_inv_mul], ?_⟩
      rw [Pi.sub_apply, he]
      apply NNReal.eq
      rw [NNReal.coe_sub (half_le_self (f₂ μ).2)]
      simp [h_arg_10324]
      ring
    have e1 : polynomial_expression_bound_map_of_monomials B (error_bound_transform k f₂) s = polynomial_expression_bound_map_of_monomials B h₂ s :=
      functional_congr B (measurable_bounded_error_transform k h2) hh₂ (basis_add_smul_ne_zero _) fun μ _ => (com_102 μ).1
    have e2 : polynomial_expression_bound_map_of_monomials B (f₂ - error_bound_transform k f₂) OnePoint.infty = polynomial_expression_bound_map_of_monomials B h₂ OnePoint.infty :=
      functional_congr B (measurable_bounded_sub_error_transform k h2) hh₂ (basis_add_smul_ne_zero _) fun μ _ => (com_102 μ).2
    rw [e1, e2, smul_metric_cone_box, ← NormalizedActionData.map_smul_of_ne_zero B hh₂ _ (basis_add_smul_ne_zero _),
      ← NormalizedActionData.map_smul_of_ne_zero B hh₂ _ (basis_add_smul_ne_zero _)]
    exact ((pair_decomposition_of_ne B hg₂ eva_108).1).symm
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hn1 : dist (field B 0 b) 0 ≤ X * √(Real.log p) := by
    apply dist_le_mul_sqrt_of_sq_le hX
    have hsq := AuxiliarySizeBounds.field_norm_sq_eq_integral B h_loc_10114
    unfold isi_100 at hsq
    rw [hsq, ← hm]
    refine integral_le_bound_mul_mass B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [projective_weight_sum]
      positivity
    · classical
      have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
      have hsum : projective_weight_sum ((0 : ℝ → ℝ≥0) μ) (fun t => b t μ) = (μ * D μ) ^ 2 := by
        have ht : ∀ t, ((b t μ : ℝ≥0) : ℝ) * b t μ =
            if exists_scaled_comparison_maps N (f₂ μ / Real.toNNReal μ) (s : OnePoint (ZMod p)) = t then (μ * D μ) ^ 2 else 0 := by
          intro t
          simp only [h_arg_12842, hom, field_tower_derivation_property_of_uniformity, h_arg_1973]
          split_ifs <;> push_cast [Real.coe_toNNReal _ hμ0.le] <;> ring
        simp only [projective_weight_sum, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hsum]
      exact pow_le_pow_left₀ (h_le_7408 μ hμ) (h_le_3096 μ hμ) 2
  have hn2 : dist (field B c 0) 0 ≤ X * √(Real.log p) := by
    apply dist_le_mul_sqrt_of_sq_le hX
    have hsq := AuxiliarySizeBounds.field_norm_sq_eq_integral B h_ne_zero_458
    unfold isi_100 at hsq
    rw [hsq, ← hm]
    refine integral_le_bound_mul_mass B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [projective_weight_sum]
      positivity
    · have hden : projective_weight_sum (c μ) (fun t => (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t μ) = 2 * (c μ : ℝ) ^ 2 := by
        simp [projective_weight_sum, sq]
      rw [hden, h_loc_15730 μ hμ]
      have h1 := h_le_7408 μ hμ
      have h2' := h_le_3096 μ hμ
      nlinarith
  rw [real_place_factor_eq_1 B N _ h2, hT]
  show dist (field B a b) (V B g₂) ≤ _
  rw [h_loc_17402, ← hV, h_loc_24956]
  calc dist (field B a 0 ⊞₂ field B 0 b) (field B a 0 ⊞₂ field B c 0)
      ≤ dist (field B a 0) (field B a 0) + dist (field B 0 b) (field B c 0) := dist_translate_scaled_sum _ _ _ _
    _ = dist (field B 0 b) (field B c 0) := by rw [dist_self, zero_add]
    _ ≤ dist (field B 0 b) 0 + dist (field B c 0) 0 := dist_triangle_right _ _ 0
    _ ≤ X * √(Real.log p) + X * √(Real.log p) := add_le_add hn1 hn2
    _ = 2 * N.card * hi * √(Real.log p) / p := by rw [h_loc_21112]; ring

theorem dominated_profile_estimate (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_mem_1289 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (real_place_factor p N (polynomial_expression_bound_map_of_monomials B f) s) ((N.card : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B (error_bound_transform N.card f) s ⊞₂
      polynomial_expression_bound_map_of_monomials B (f - error_bound_transform N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with h_arg_1200
  have hd := standard_pair_linear_independent (p := p)
  have h1 := bounded_measurable_iterate_profile k hf
  have h2 := bounded_measurable_shift_profile k hf
  have hsplit : real_place_factor p N (polynomial_expression_bound_map_of_monomials B f) s = real_place_factor p N (polynomial_expression_bound_map_of_monomials B (iterate_weight_profile k f)) s ⊞₂ real_place_factor p N (polynomial_expression_bound_map_of_monomials B (shift_profile k f)) s := by
    have h := NormalizedActionData.real_place_factor_decomposition B hd h1 h2 (iterate_mul_shift_eq_zero k f) N s
    rw [iterate_add_shift_profile, standard_pair_projective_combination] at h
    exact h
  have he1 := measurable_bounded_error_transform k h1
  have intertwine_transformed_operator := measurable_bounded_error_transform k h2
  have hr1 := measurable_bounded_sub_error_transform k h1
  have rea_104 := measurable_bounded_sub_error_transform k h2
  have eva_108 : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have htarget : polynomial_expression_bound_map_of_monomials B (error_bound_transform k f) s ⊞₂ polynomial_expression_bound_map_of_monomials B (f - error_bound_transform k f) OnePoint.infty =
      (polynomial_expression_bound_map_of_monomials B (error_bound_transform k (iterate_weight_profile k f)) s ⊞₂ polynomial_expression_bound_map_of_monomials B (iterate_weight_profile k f - error_bound_transform k (iterate_weight_profile k f)) OnePoint.infty) ⊞₂
        (polynomial_expression_bound_map_of_monomials B (error_bound_transform k (shift_profile k f)) s ⊞₂ polynomial_expression_bound_map_of_monomials B (shift_profile k f - error_bound_transform k (shift_profile k f)) OnePoint.infty) := by
    rw [linear_generators_add B he1 hr1 intertwine_transformed_operator rea_104 eva_108]
    congr 1
    · exact functional_congr B (measurable_bounded_error_transform k hf) (he1.add intertwine_transformed_operator) (basis_add_smul_ne_zero _)
        fun μ _ => error_transform_split k f μ
    · exact functional_congr B (measurable_bounded_sub_error_transform k hf) (hr1.add rea_104) (basis_add_smul_ne_zero _)
        fun μ _ => profile_error_split k f μ
  rw [hsplit, htarget, smul_metric_cone_box, sum_iterated_generators_eq_smul B N (by omega) s hf hfμ]
  calc _ ≤ dist ((k : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B (error_bound_transform k (iterate_weight_profile k f)) s ⊞₂
          polynomial_expression_bound_map_of_monomials B (iterate_weight_profile k f - error_bound_transform k (iterate_weight_profile k f)) OnePoint.infty))
        ((k : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B (error_bound_transform k (iterate_weight_profile k f)) s ⊞₂
          polynomial_expression_bound_map_of_monomials B (iterate_weight_profile k f - error_bound_transform k (iterate_weight_profile k f)) OnePoint.infty)) +
        dist (real_place_factor p N (polynomial_expression_bound_map_of_monomials B (shift_profile k f)) s) ((k : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B (error_bound_transform k (shift_profile k f)) s ⊞₂
          polynomial_expression_bound_map_of_monomials B (shift_profile k f - error_bound_transform k (shift_profile k f)) OnePoint.infty)) := dist_translate_scaled_sum _ _ _ _
    _ ≤ _ := by
      rw [dist_self, zero_add]
      exact supported_profile_distance_le B N hk s hm hf hhi h_mem_1289

end NormalizedActionData

end com_125.MeasuredLinearIndependence
