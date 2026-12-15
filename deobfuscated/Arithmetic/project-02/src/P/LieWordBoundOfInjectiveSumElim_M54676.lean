import P.ExistsIntegralCommutatorExpansion_M79455
import P.ResidueCongrMul_M50120
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem multiplier_pow (a : ℝ≥0) (n : ℤ) : eta_100 (a ^ n) = n * eta_100 a := by
  unfold eta_100
  rw [NNReal.coe_zpow, Real.log_zpow]
  ring

theorem multiplier_le_iff {a a' : ℝ≥0} (ha : a ≠ 0) (ha' : a' ≠ 0) : eta_100 a ≤ eta_100 a' ↔ a' ≤ a := by
  unfold eta_100
  rw [neg_le_neg_iff, Real.log_le_log_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha'))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_le_coe

theorem ratio_multiplier_pos_iff {a : ℝ≥0} (ha : a ≠ 0) : 0 < eta_100 a ↔ a < 1 := by
  unfold eta_100
  rw [neg_pos, Real.log_neg_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_lt_one

theorem ne_zero_and_lt_one_of_level_one {a : ℝ≥0} (h : eta_100 a = 1) : a ≠ 0 ∧ a < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [eta_100] at h
  exact ⟨ha, (ratio_multiplier_pos_iff ha).mp (by rw [h]; exact one_pos)⟩

section ResidueValuationFamily

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : ResidueValuationFamily F S}

namespace CompatibleValuationReductions
variable (h : CompatibleValuationReductions b M)
include h

theorem red_zero (i : S.ι) : M.red i 0 = 0 :=
  (h.ad_mul_vec_eq_zero_map i 0 (by simp)).mpr (by simp)

theorem pow_succ_le_sup (i : S.ι) : M.red i 1 = 1 := by
  simpa using h.map_algebra_map_eq_algebra_map_residue i 1

theorem reduction_neg {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.red i (-f) = -M.red i f := by
  have h1 := h.residue_reduction_add i f (-f) hf (by rwa [Valuation.map_neg])
  rw [add_neg_cancel, h.red_zero i] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem red_sub {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i (f - f') = M.red i f - M.red i f' := by
  rw [sub_eq_add_neg, h.residue_reduction_add i f (-f') hf (by rwa [Valuation.map_neg]), h.reduction_neg hf', sub_eq_add_neg]

theorem valuation_sub_le_one {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f - f') ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le hf hf')

theorem valuation_add_le_one_1 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f + f') ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le hf hf')

theorem valuation_mul_le_one_1 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f * f') ≤ 1 := by
  rw [Valuation.map_mul]
  exact mul_le_one' hf hf'

theorem reduction_pow {i : S.ι} {f : F} (hf : M.v i f ≤ 1) (n : ℕ) : M.red i (f ^ n) = M.red i f ^ n := by
  induction n with
  | zero => simpa using h.pow_succ_le_sup i
  | succ n ih =>
    rw [pow_succ, h.reduce_prime_pow_mul i _ _ (by rw [Valuation.map_pow]; exact pow_le_one₀ (by simp) hf) hf, ih, pow_succ]

theorem residue_sum_smul_2 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∑ j ∈ s, g j) = ∑ j ∈ s, M.red i (g j) ∧ M.v i (∑ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.red_zero i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.residue_reduction_add i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.valuation_add_le_one_1 hga ih'.2⟩

theorem reduction_prod_of_valuation_le_one {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∏ j ∈ s, g j) = ∏ j ∈ s, M.red i (g j) ∧ M.v i (∏ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.pow_succ_le_sup i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.reduce_prime_pow_mul i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.valuation_mul_le_one_1 hga ih'.2⟩

theorem valuation_eq_one_iff_red_ne_zero {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.v i f = 1 ↔ M.red i f ≠ 0 := by
  rw [Ne, h.ad_mul_vec_eq_zero_map i f hf, not_lt]
  exact ⟨fun e => e.ge, fun e => le_antisymm hf e⟩

theorem red_inv_of_valuation_one {i : S.ι} {f : F} (hf : M.v i f = 1) : M.red i f⁻¹ = (M.red i f)⁻¹ := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hi : M.v i f⁻¹ = 1 := by rw [map_inv₀, hf, inv_one]
  have h1 := h.reduce_prime_pow_mul i f f⁻¹ hf.le hi.le
  rw [mul_inv_cancel₀ eq_zero_of_rat_mul_integral, h.pow_succ_le_sup i] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem reduction_div_of_unit {i : S.ι} {f g : F} (hf : M.v i f ≤ 1) (hg : M.v i g = 1) :
    M.red i (f / g) = M.red i f / M.red i g := by
  have hi : M.v i g⁻¹ = 1 := by rw [map_inv₀, hg, inv_one]
  rw [div_eq_mul_inv, h.reduce_prime_pow_mul i _ _ hf hi.le, h.red_inv_of_valuation_one hg, div_eq_mul_inv]

theorem residue_zpow_1 {i : S.ι} {f : F} (hf : M.v i f = 1) (n : ℤ) : M.red i (f ^ n) = M.red i f ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, h.reduction_pow hf.le]
  · have hm : M.v i (f ^ m) = 1 := by rw [Valuation.map_pow, hf, one_pow]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h.red_inv_of_valuation_one hm, h.reduction_pow hf.le]

theorem witt_reduction_eq_iff {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i f = M.red i f' ↔ M.v i (f - f') < 1 := by
  rw [← sub_eq_zero, ← h.red_sub hf hf']
  exact h.ad_mul_vec_eq_zero_map i _ (h.valuation_sub_le_one hf hf')

theorem valuation_smul (i : S.ι) (c : Ω) (f : F) : M.v i (c • f) = b c * M.v i f := by
  rw [Algebra.smul_def, Valuation.map_mul, h.ext]

theorem reduction_smul_1 {i : S.ι} {c : L} (hc : b (algebraMap L Ω c) ≤ 1) {f : F} (hf : M.v i f ≤ 1) :
    M.red i (algebraMap L Ω c • f) = algebraMap L (S.K i) c * M.red i f := by
  rw [Algebra.smul_def, h.reduce_prime_pow_mul i _ _ (by rw [h.ext]; exact hc) hf, h.map_algebra_map_eq_algebra_map_residue]

theorem reduction_eq_of_close {i : S.ι} {c : Ω} {c0 : L} (hc0 : b (algebraMap L Ω c0) ≤ 1)
    (hc : b (c - algebraMap L Ω c0) < 1) : M.red i (algebraMap Ω F c) = algebraMap L (S.K i) c0 := by
  rw [← h.map_algebra_map_eq_algebra_map_residue i c0]
  have h0 : M.v i (algebraMap Ω F (algebraMap L Ω c0)) ≤ 1 := by rw [h.ext]; exact hc0
  have h1 : M.v i (algebraMap Ω F c) ≤ 1 := by
    rw [h.ext]
    calc b c = b ((c - algebraMap L Ω c0) + algebraMap L Ω c0) := by rw [sub_add_cancel]
      _ ≤ max (b (c - algebraMap L Ω c0)) (b (algebraMap L Ω c0)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hc.le hc0
  rw [h.witt_reduction_eq_iff h1 h0, ← map_sub, h.ext]
  exact hc

end CompatibleValuationReductions

end ResidueValuationFamily

section field_tower_coordinate_size_identity
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem AbsoluteValueExtensionPoint.modular_multiplier_eq_one (b : AbsoluteValueExtensionPoint L t) {a : L} (ha : a ≠ 0) : b.1 (algebraMap L Ω a) = 1 := b.2.1 a ha

theorem AbsoluteValueExtensionPoint.valuation_algebra_map_le_one (b : AbsoluteValueExtensionPoint L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (b.modular_multiplier_eq_one ha).le

theorem AbsoluteValueExtensionPoint.exists_prime_lt_one_of_log_sum (b : AbsoluteValueExtensionPoint L t) : ∃ c : Ω, c ≠ 0 ∧ b.1 c < 1 := by
  rcases b.2.2 with h | ⟨c, h⟩
  · have h' : eta_100 (b.1 t⁻¹) = 1 := by rw [map_inv₀, val_102, h]; norm_num
    obtain ⟨h1, h2⟩ := ne_zero_and_lt_one_of_level_one             h'
    exact ⟨t⁻¹, fun e => h1 (by rw [e,     map_zero]), h2⟩
  · obtain ⟨h1, h2⟩ := ne_zero_and_lt_one_of_level_one h
    exact ⟨_, fun e => h1 (by rw [e, map_zero]), h2⟩

theorem AbsoluteValueExtensionPoint.exists_pow_value_lt (b : AbsoluteValueExtensionPoint L t) {r : ℝ≥0} (hr : 0 < r) {c : Ω} (hc : b.1 c < 1) :
    ∃ N : ℕ, b.1 (c ^ N) < r := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hr hc
  exact ⟨N, by rwa [map_pow]⟩

theorem TrivialPolynomialReduction.local_implicit_function_estimate (hB : TrivialPolynomialReduction L t) (c : Ω) {k : ℕ} (hk : 0 < k) : ∃ ξ : Ω, ξ ^ k = c := by
  haveI := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq c hk

theorem TrivialPolynomialReduction.infinite_of_trivial_reduction (hB : TrivialPolynomialReduction L t) : Infinite L := by
  haveI := hB.is_alg_closed_1
  infer_instance

end field_tower_coordinate_size_identity

namespace FiniteFieldFamily
variable {L : Type} [Field L] (S : FiniteFieldFamily L)

theorem mem_moved_set_iff_1 {β : S.monodromy_comparison_condition} : β ∈ S.filtration_data_of_injective_cast ↔ S.adj_100 β ≠ β := by
  unfold filtration_data_of_injective_cast
  rw [Set.Finite.mem_toFinset]
  rfl

theorem not_mem_iff_fixed {β : S.monodromy_comparison_condition} : β ∉ S.filtration_data_of_injective_cast ↔ S.adj_100 β = β := by
  rw [S.mem_moved_set_iff_1, not_not]

theorem adjoint_involutive : Function.Involutive S.adj_100 := S.pointwise_refl_eq_1

theorem adjoint_relation_injective_1 : Function.Injective S.adj_100 := S.adjoint_involutive.injective

theorem adjoint_relation_bijective : Function.Bijective S.adj_100 := S.adjoint_involutive.bijective

theorem adjoint_mem_iff {β : S.monodromy_comparison_condition} : S.adj_100 β ∈ S.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast := by
  rw [S.mem_moved_set_iff_1, S.mem_moved_set_iff_1, S.pointwise_refl_eq_1, ne_comm]

theorem unmarked_fiber_infinite (hI : curve_function_field_infinite_places) (i : S.ι) :
    {P : Place_1 L (S.K i) | (⟨i, P⟩ : S.monodromy_comparison_condition) ∉ S.filtration_data_of_injective_cast}.Infinite := by
  haveI := hI L (S.K i)
  have hfin : {P : Place_1 L (S.K i) | (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast}.Finite :=
    Set.Finite.preimage sigma_mk_injective.injOn S.filtration_data_of_injective_cast.finite_toSet
  have h2 := (Set.infinite_univ (α := Place_1 L (S.K i))).diff hfin
  convert h2 using 1
  ext P
  simp

end FiniteFieldFamily

namespace AnalyticLocalSection
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)

theorem over_specialization (x : Place_1 Ω F) : M.Over x (M.sp x) := Or.inl rfl

theorem over_transform_iff {x : Place_1 Ω F} {β : S.monodromy_comparison_condition} : M.Over x (S.adj_100 β) ↔ M.Over x β := by
  unfold Over
  rw [S.pointwise_refl_eq_1]
  exact Or.comm

theorem prime_extension_unique {x : Place_1 Ω F} {β γ : S.monodromy_comparison_condition} (hβ : M.Over x β) (hγ : M.Over x γ) :
    γ = β ∨ γ = S.adj_100 β := by
  rcases hβ with h1 | h1 <;> rcases hγ with h2 | h2
  · left
    rw [← h2, h1]
  · right
    calc γ = S.adj_100 (S.adj_100 γ) := (S.pointwise_refl_eq_1 γ).symm
      _ = S.adj_100 β := by rw [← h2, h1]
  · right
    rw [← h2, h1]
  · left
    exact S.adjoint_relation_injective_1 (h2.symm.trans h1)

theorem atlas_invariant_under_adjoint (β : S.monodromy_comparison_condition) : M.Pol_101 (S.adj_100 β) = M.Pol_101 β := by
  ext a
  simp only [Pol_101, Set.mem_setOf_eq, M.over_transform_iff, S.pointwise_refl_eq_1]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

variable [IsCurveFunctionField Ω F]

def ring (hC : Bou_101) (β : S.monodromy_comparison_condition) : Subring F where
  carrier := M.Pol_101 β
  zero_mem' := ⟨fun x _ => x.local_contribution_bound_zero 0, by simp, by simp⟩
  one_mem' := ⟨fun x _ => by simpa using x.constant_regular_at_place hC.field_algebra_condition (1 : Ω), by simp, by simp⟩
  add_mem' := fun {a a'} ha ha' => ⟨fun x hx => hC.to_add_valuation_1 Ω F x 0 a a' (ha.1 x hx) (ha'.1 x hx),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.1 ha'.2.1),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.2 ha'.2.2)⟩
  mul_mem' := fun {a a'} ha ha' => ⟨fun x hx => by simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (ha.1 x hx) (ha'.1 x hx),
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.1 ha'.2.1,
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.2 ha'.2.2⟩
  neg_mem' := fun {a} ha => ⟨fun x hx => x.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 (ha.1 x hx),
    by rw [Valuation.map_neg]; exact ha.2.1, by rw [Valuation.map_neg]; exact ha.2.2⟩

theorem local_ring_carrier (hC : Bou_101) (β : S.monodromy_comparison_condition) : (M.ring hC β : Set F) = M.Pol_101 β := rfl

theorem mem_of_valuation_tests (hC : Bou_101) (β : S.monodromy_comparison_condition) {a : F} : a ∈ M.ring hC β ↔ a ∈ M.Pol_101 β := Iff.rfl

theorem algebra_map_mem_of_valuation_le_one (hC : Bou_101) {b : Valuation Ω ℝ≥0} (h : CompatibleValuationReductions b M.toResidueValuationFamily) (β : S.monodromy_comparison_condition) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ M.Pol_101 β :=
  ⟨fun x _ => x.constant_regular_at_place hC.field_algebra_condition c, by rw [h.ext]; exact hc, by rw [h.ext]; exact hc⟩

theorem pow_mem_polynomial_atlas (hC : Bou_101) (β : S.monodromy_comparison_condition) {a : F} (ha : a ∈ M.Pol_101 β) (n : ℕ) : a ^ n ∈ M.Pol_101 β :=
  (M.ring hC β).pow_mem ha n

theorem sum_mem_local_ring_1 (hC : Bou_101) (β : S.monodromy_comparison_condition) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.Pol_101 β) : ∑ j ∈ s, g j ∈ M.Pol_101 β :=
  (M.ring hC β).sum_mem hg

theorem prod_mem_local_ring (hC : Bou_101) (β : S.monodromy_comparison_condition) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.Pol_101 β) : ∏ j ∈ s, g j ∈ M.Pol_101 β :=
  (M.ring hC β).prod_mem hg

end AnalyticLocalSection


section Values
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F)

namespace Place_1

theorem vanishing_order_sub_value (hC : Bou_101) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) : P.finrank_le_sum_local_contributions 1 (a - algebraMap k F (P.val a)) :=
  P.sub_residue_mem_next hC.field_extension_condition_31 ha

theorem val_100 (hC : Bou_101) : P.val (1 : F) = 1 := by
  simpa using P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (1 : k)

theorem val_flip_signs (hC : Bou_101) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) : P.val (-a) = -P.val a := by
  apply P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
  have h : -a - algebraMap k F (-P.val a) = -(a - algebraMap k F (P.val a)) := by rw [map_neg]; ring
  rw [h]
  exact P.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 (P.vanishing_order_sub_value hC ha)

theorem val_sub_1 (hC : Bou_101) {a a' : F} (ha : P.finrank_le_sum_local_contributions 0 a) (ha' : P.finrank_le_sum_local_contributions 0 a') :
    P.val (a - a') = P.val a - P.val a' := by
  rw [sub_eq_add_neg, P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ha (P.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 ha'),
    P.val_flip_signs hC ha', sub_eq_add_neg]

theorem place_condition_pow (hC : Bou_101) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) (n : ℕ) : P.finrank_le_sum_local_contributions 0 (a ^ n) := by
  induction n with
  | zero => simpa using P.constant_regular_at_place hC.field_algebra_condition (1 : k)
  | succ n ih => simpa [pow_succ] using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ih ha

theorem valuation_bound_of_curve_expansion (hC : Bou_101) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) (n : ℕ) : P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero => simpa using P.val_100 hC
  | succ n ih =>
    rw [pow_succ, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (P.place_condition_pow hC ha n) ha, ih,
      pow_succ]

theorem place_val_eq_zero_iff (hC : Bou_101) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) : P.val a = 0 ↔ P.finrank_le_sum_local_contributions 1 a := by
  constructor
  · intro h
    simpa [h] using P.vanishing_order_sub_value hC ha
  · intro h
    exact P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (by simpa using h)

theorem value_ne_zero_iff_order_eq_zero (hC : Bou_101) {a : F} (ha0 : a ≠ 0) (ha : P.finrank_le_sum_local_contributions 0 a) : P.val a ≠ 0 ↔ P.valuation_pow_degree_le_of_total_degree_le a = 0 := by
  rw [Ne, P.place_val_eq_zero_iff hC ha, P.filtration_iff_le_valuation ha0]
  have := (P.filtration_iff_le_valuation ha0).mp ha
  omega

theorem inverse_local_contribution (hC : Bou_101) {a : F} (ha0 : a ≠ 0) (ha : P.valuation_pow_degree_le_of_total_degree_le a = 0) : P.finrank_le_sum_local_contributions 0 a⁻¹ :=
  Or.inr (by rw [P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 ha0, ha]; rfl)

theorem map_inv_of_mem (hC : Bou_101) {a : F} (ha0 : a ≠ 0) (ha : P.valuation_pow_degree_le_of_total_degree_le a = 0) : P.val a⁻¹ = (P.val a)⁻¹ := by
  have h1 := P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr ha.ge) (P.inverse_local_contribution hC ha0 ha)
  rw [mul_inv_cancel₀ ha0, P.val_100 hC] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem val_aeval_div (hC : Bou_101) {a a' : F} (ha : P.finrank_le_sum_local_contributions 0 a) (ha0 : a' ≠ 0) (ha' : P.valuation_pow_degree_le_of_total_degree_le a' = 0) :
    P.val (a / a') = P.val a / P.val a' := by
  rw [div_eq_mul_inv, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ha (P.inverse_local_contribution hC ha0 ha'),
    P.map_inv_of_mem hC ha0 ha', div_eq_mul_inv]

theorem zpow_mem_and_val (hC : Bou_101) {a : F} (ha0 : a ≠ 0) (ha : P.valuation_pow_degree_le_of_total_degree_le a = 0) (n : ℤ) :
    P.val (a ^ n) = P.val a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, P.valuation_bound_of_curve_expansion hC (Or.inr ha.ge)]
  · have hm : P.valuation_pow_degree_le_of_total_degree_le (a ^ m) = 0 := by rw [P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 ha0, ha, mul_zero]
    rw [zpow_neg, zpow_neg, zpow_natCast,  zpow_natCast, P.map_inv_of_mem hC (pow_ne_zero m ha0) hm,
      P.valuation_bound_of_curve_expansion hC (Or.inr ha.ge)]

theorem exists_integral_fraction_of_valuation_le_one (hC : Bou_101) (c : k) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) : P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (P.constant_regular_at_place hC.field_algebra_condition c) ha,
    P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]

theorem order_add_of_order_lt_1 (hC : Bou_101) {a a' : F} (ha : a ≠ 0) (h : P.valuation_pow_degree_le_of_total_degree_le a < P.valuation_pow_degree_le_of_total_degree_le a') :
    P.valuation_pow_degree_le_of_total_degree_le (a + a') = P.valuation_pow_degree_le_of_total_degree_le a := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hA := hC.to_add_valuation_1
  have h1 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a) (a + a') := hA k F P _ a a' (Or.inr le_rfl) (Or.inr h.le)
  have hs : a + a' ≠ 0 := by
    intro e
    have e2 : a = -a' := eq_neg_of_add_eq_zero_left e
    rw [e2, P.valuation_neg hM] at h
    exact lt_irrefl _ h
  rcases h1 with e | h1
  · exact absurd e hs
  by_contra eva_108
  have h2 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a + 1) (a + a') := Or.inr (by omega)
  have h3 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a + 1) a' := Or.inr (by omega)
  have h4 := P.local_bound_sub hM hA h2 h3
  rw [add_sub_cancel_right] at h4
  rcases h4 with e | e
  · exact ha e
  · omega

theorem valuation_add_ge_min (hC : Bou_101) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : P.valuation_pow_degree_le_of_total_degree_le a ≠ P.valuation_pow_degree_le_of_total_degree_le a') :
    P.valuation_pow_degree_le_of_total_degree_le (a + a') = min (P.valuation_pow_degree_le_of_total_degree_le a) (P.valuation_pow_degree_le_of_total_degree_le a') := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [P.order_add_of_order_lt_1 hC ha h', min_eq_left h'.le]
  · rw [add_comm, P.order_add_of_order_lt_1 hC ha' h', min_eq_right h'.le]

end Place_1

end Values

section Transport
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem Place_1.place_ext_of_ring_eq_1 {P Q : Place_1 k F} (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def SemilinearFieldEquiv.symm (φ : SemilinearFieldEquiv k F F') : SemilinearFieldEquiv k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

theorem Place_1.transport_place_symm (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) : (P.eventually_siegel_family_estimate φ).eventually_siegel_family_estimate φ.symm = P := by
  apply Place_1.place_ext_of_ring_eq_1
  ext a
  simp [Place_1.eventually_siegel_family_estimate, SemilinearFieldEquiv.symm, ValuationSubring.mem_comap]

theorem Place_1.transport_symm_transport (φ : SemilinearFieldEquiv k F F') (Q : Place_1 k F') : (Q.eventually_siegel_family_estimate φ.symm).eventually_siegel_family_estimate φ = Q := by
  apply Place_1.place_ext_of_ring_eq_1
  ext a
  simp [Place_1.eventually_siegel_family_estimate, SemilinearFieldEquiv.symm, ValuationSubring.mem_comap]

theorem Place_1.place_map_bijective (φ : SemilinearFieldEquiv k F F') : Function.Bijective (Place_1.eventually_siegel_family_estimate (k := k) φ) :=
  Function.bijective_iff_has_inverse.mpr ⟨Place_1.eventually_siegel_family_estimate φ.symm, Place_1.transport_place_symm φ, Place_1.transport_symm_transport φ⟩

end Transport

namespace AnalyticLocalSection
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)

def lie_102 (β : S.monodromy_comparison_condition) (a : F) : ℤ := ∑ᶠ (x) (_ : M.Over x β), x.valuation_pow_degree_le_of_total_degree_le a

theorem sum_over_fiber_eq_sum_ite (β : S.monodromy_comparison_condition) (a : F) (s : Finset (Place_1 Ω F))
    (hs : ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le a ≠ 0 → x ∈ s) :
    M.lie_102 β a = ∑ x ∈ s, if M.Over x β then x.valuation_pow_degree_le_of_total_degree_le a else 0 := by
  unfold lie_102
  have e : (fun x => ∑ᶠ (_ : M.Over x β), x.valuation_pow_degree_le_of_total_degree_le a) = fun x => if M.Over x β then x.valuation_pow_degree_le_of_total_degree_le a else 0 :=
    funext fun x => finsum_eq_if
  rw [e]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Function.mem_support] at hx
  split_ifs at hx with h
  · exact hs x h hx
  · exact absurd rfl hx

variable [IsCurveFunctionField Ω F]

theorem fractional_count_mul (hC : Bou_101) (β : S.monodromy_comparison_condition) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    M.lie_102 β (a * a') = M.lie_102 β a + M.lie_102 β a' := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  let s := (hC.algebraic_relation Ω F a ha).toFinset ∪ (hC.algebraic_relation Ω F a' ha').toFinset
  have h1 : ∀ x : Place_1 Ω F, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (a * a') ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [hM Ω F x a a' ha ha'] at hx
    simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : Place_1 Ω F, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  have h3 : ∀ x : Place_1 Ω F, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le a' ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.sum_over_fiber_eq_sum_ite β _ s h1, M.sum_over_fiber_eq_sum_ite β _ s h2, M.sum_over_fiber_eq_sum_ite β _ s h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact hM Ω F x a a' ha ha'
  · rfl

theorem embedding_bound_inv (hC : Bou_101) (β : S.monodromy_comparison_condition) {a : F} (ha : a ≠ 0) : M.lie_102 β a⁻¹ = -M.lie_102 β a := by
  let s := (hC.algebraic_relation Ω F a ha).toFinset
  have h1 : ∀ x : Place_1 Ω F, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le a⁻¹ ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 ha] at hx
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : Place_1 Ω F, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.sum_over_fiber_eq_sum_ite β _ s h1, M.sum_over_fiber_eq_sum_ite β _ s h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 ha
  · rfl

theorem constant_valuation_exponent_zero (hC : Bou_101) (β : S.monodromy_comparison_condition) {c : Ω} (hc : c ≠ 0) : M.lie_102 β (algebraMap Ω F c) = 0 := by
  rw [M.sum_over_fiber_eq_sum_ite β _ ∅ fun x _ hx => absurd (hC.field_algebra_condition Ω F x c hc) hx]
  simp

theorem local_bound_smul (hC : Bou_101) (β : S.monodromy_comparison_condition) {c : Ω} (hc : c ≠ 0) (a : F) : M.lie_102 β (c • a) = M.lie_102 β a := by
  unfold lie_102
  rw [Algebra.smul_def]
  congr 1
  funext x
  rw [x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition hc]

theorem local_order_pow (hC : Bou_101) (β : S.monodromy_comparison_condition) {a : F} (ha : a ≠ 0) (n : ℕ) : M.lie_102 β (a ^ n) = n * M.lie_102 β a := by
  induction n with
  | zero => simpa using M.constant_valuation_exponent_zero hC β (one_ne_zero (α := Ω))
  | succ n ih =>
    rw [pow_succ, M.fractional_count_mul hC β (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem local_order_unit_pow (hC : Bou_101) (β : S.monodromy_comparison_condition) {a : F} (ha : a ≠ 0) (n : ℤ) : M.lie_102 β (a ^ n) = n * M.lie_102 β a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, M.local_order_pow hC β ha]
  · rw [zpow_neg, zpow_natCast, M.embedding_bound_inv hC β (pow_ne_zero m ha), M.local_order_pow hC β ha]
    ring

end AnalyticLocalSection

namespace AnalyticLocalSection
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)

theorem sum_over_fiber (hC : Bou_101) (β : S.monodromy_comparison_condition) {a : F} (ha : a ≠ 0) :
    M.lie_102 β a = ∑ x ∈ (hC.algebraic_relation Ω F a ha).toFinset, if M.Over x β then x.valuation_pow_degree_le_of_total_degree_le a else 0 :=
  M.sum_over_fiber_eq_sum_ite β a _ fun x _ hx => by simp [hx]

theorem conditional_order_nonneg {β : S.monodromy_comparison_condition} {a : F} (hp : ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 a) (ha : a ≠ 0) (x : Place_1 Ω F) :
    0 ≤ if M.Over x β then x.valuation_pow_degree_le_of_total_degree_le a else 0 := by
  split_ifs with h
  · exact (x.filtration_iff_le_valuation ha).mp (hp x h)
  · exact le_rfl

theorem fiber_bound_nonneg (hC : Bou_101) {β : S.monodromy_comparison_condition} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 a) :
    0 ≤ M.lie_102 β a := by
  rw [M.sum_over_fiber hC β ha]
  exact Finset.sum_nonneg fun x _ => M.conditional_order_nonneg hp ha x

theorem order_le_fiber_bound (hC : Bou_101) {β : S.monodromy_comparison_condition} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 a)
    {x : Place_1 Ω F} (hx : M.Over x β) : x.valuation_pow_degree_le_of_total_degree_le a ≤ M.lie_102 β a := by
  by_cases h0 : x.valuation_pow_degree_le_of_total_degree_le a = 0
  · rw [h0]
    exact M.fiber_bound_nonneg hC ha hp
  rw [M.sum_over_fiber hC β ha]
  have hmem : x ∈ (hC.algebraic_relation Ω F a ha).toFinset := by simp [h0]
  have := Finset.single_le_sum (fun y _ => M.conditional_order_nonneg hp ha y) hmem
  simpa [hx] using this

theorem fiber_bound_eq_zero_iff (hC : Bou_101) {β : S.monodromy_comparison_condition} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 a) :
    M.lie_102 β a = 0 ↔ ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le a = 0 := by
  rw [M.sum_over_fiber hC β ha, Finset.sum_eq_zero_iff_of_nonneg fun x _ => M.conditional_order_nonneg hp ha x]
  constructor
  · intro h x hx
    by_contra h0
    have := h x (by simp [h0])
    simp [hx, h0] at this
  · intro h x _
    split_ifs with hx
    · exact h x hx
    · rfl

end AnalyticLocalSection

end w_arith.IntermediateFieldIndependence_2
