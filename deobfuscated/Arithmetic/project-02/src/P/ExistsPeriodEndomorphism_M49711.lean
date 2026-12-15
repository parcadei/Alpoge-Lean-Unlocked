import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FiniteFieldFamily L} {t : Ω}

variable (Ω) in
def ResidueValuationFamily.o (V : ResidueValuationFamily F S) (i : S.ι) (P : Place_1 L (S.K i)) (a : F) : ℤ :=
  P.valuation_pow_degree_le_of_total_degree_le (V.red i (Classical.epsilon (fun c : Ω => V.v i (c • a) = 1) • a))

namespace CompatibleValuationReductions
variable {b : AbsoluteValueExtensionPoint L t} {V : ResidueValuationFamily F S} (h : CompatibleValuationReductions b.1 V) (hC : Bou_101) (hR : ValuationActionHypotheses L t)
include h

include hR in
theorem exists_residue_smul_reduction {i : S.ι} {e : Ω} (he : b.1 e = 1) {a : F} (ha : V.v i a ≤ 1) :
    ∃ l : L, l ≠ 0 ∧ b.1 (e - algebraMap L Ω l) < 1 ∧ V.red i (e • a) = algebraMap L (S.K i) l * V.red i a := by
  obtain ⟨l, hl⟩ := hR.residue b e he.le
  refine ⟨l, ?_, hl, ?_⟩
  · rintro rfl
    simp [he] at hl
  · rw [Algebra.smul_def, h.reduce_prime_pow_mul i _ _ ((h.ext i e).trans he).le ha, h.reduction_eq_of_close (b.valuation_algebra_map_le_one l) hl]

theorem exists_period_endomorphism {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) {a : F} (ha : a ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ V.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := hg a
  have h0 : b.1 c ≠ 0 := hc ▸ (map_ne_zero _).mpr ha
  exact ⟨c⁻¹, inv_ne_zero ((map_ne_zero _).mp h0), by rw [h.valuation_smul, hc, map_inv₀, inv_mul_cancel₀ h0]⟩

include hC hR

theorem reduction_exponent_independent {i : S.ι} (P : Place_1 L (S.K i)) {a : F} {c c' : Ω} (hc : V.v i (c • a) = 1)
    (hc' : V.v i (c' • a) = 1) : P.valuation_pow_degree_le_of_total_degree_le (V.red i (c • a)) = P.valuation_pow_degree_le_of_total_degree_le (V.red i (c' • a)) := by
  have h0 : c' ≠ 0 := by
    rintro rfl
    simp at hc'
  have e : c • a = (c / c') • c' • a := by rw [smul_smul, div_mul_cancel₀ _ h0]
  have he : b.1 (c / c') = 1 := by rwa [e, h.valuation_smul, hc', mul_one] at hc
  obtain ⟨l, hl, -, hr⟩ := h.exists_residue_smul_reduction hR he hc'.le
  rw [e, hr, P.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition hl]

theorem order_eq_of_normalized {i : S.ι} (P : Place_1 L (S.K i)) {a : F} {c : Ω} (hc : V.v i (c • a) = 1) :
    V.o Ω i P a = P.valuation_pow_degree_le_of_total_degree_le (V.red i (c • a)) :=
  h.reduction_exponent_independent hC hR P (Classical.epsilon_spec (p := fun c : Ω => V.v i (c • a) = 1) ⟨c, hc⟩) hc

theorem local_order_eq_reduction_order {i : S.ι} (P : Place_1 L (S.K i)) {a : F} (ha : V.v i a = 1) : V.o Ω i P a = P.valuation_pow_degree_le_of_total_degree_le (V.red i a) := by
  simpa using h.order_eq_of_normalized hC hR P (c := 1) (by simpa using ha)

theorem order_algebra_map_eq_zero_2 {i : S.ι} (P : Place_1 L (S.K i)) {e : Ω} (he : e ≠ 0) : V.o Ω i P (algebraMap Ω F e) = 0 := by
  have e1 : e⁻¹ • algebraMap Ω F e = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ he, map_one]
  rw [h.order_eq_of_normalized hC hR P (c := e⁻¹) (by rw [e1, map_one]), e1, h.pow_succ_le_sup, P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6]

variable {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) (P : Place_1 L (S.K i))
include hg

theorem order_mul_eq_add_2 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : V.o Ω i P (a * a') = V.o Ω i P a + V.o Ω i P a' := by
  obtain ⟨c, -, hc⟩ := h.exists_period_endomorphism hg ha
  obtain ⟨c', -, hc'⟩ := h.exists_period_endomorphism hg ha'
  have e : (c * c') • (a * a') = (c • a) * (c' • a') := by rw [smul_mul_smul_comm]
  rw [h.order_eq_of_normalized hC hR P (c := c * c') (by rw [e, map_mul, hc, hc', mul_one]), h.order_eq_of_normalized hC hR P hc, h.order_eq_of_normalized hC hR P hc', e,
    h.reduce_prime_pow_mul i _ _ hc.le hc'.le,
    hC.intermediate_field_polynomial_condition_holds_6 _ _ P _ _ ((h.valuation_eq_one_iff_red_ne_zero hc.le).mp hc) ((h.valuation_eq_one_iff_red_ne_zero hc'.le).mp hc')]

theorem order_inv_eq_neg {a : F} (ha : a ≠ 0) : V.o Ω i P a⁻¹ = -V.o Ω i P a := by
  have h1 := h.order_mul_eq_add_2 hC hR hg P ha (inv_ne_zero ha)
  have h2 := h.order_algebra_map_eq_zero_2 hC hR P (one_ne_zero (α := Ω))
  rw [map_one] at h2
  rw [mul_inv_cancel₀ ha, h2] at h1
  omega

theorem order_smul {e : Ω} (he : e ≠ 0) {a : F} (ha : a ≠ 0) : V.o Ω i P (e • a) = V.o Ω i P a := by
  rw [Algebra.smul_def, h.order_mul_eq_add_2 hC hR hg P ((map_ne_zero _).mpr he) ha, h.order_algebra_map_eq_zero_2 hC hR P he, zero_add]

theorem order_eq_of_small_difference {a a' : F} (hlt : V.v i (a' - a) < V.v i a) : V.o Ω i P a' = V.o Ω i P a := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨c, hc0, hc⟩ := h.exists_period_endomorphism hg ha
  have h1 : V.v i (c • a' - c • a) < 1 := by
    rw [← smul_sub, ← hc, h.valuation_smul, h.valuation_smul]
    exact mul_lt_mul_of_pos_left hlt (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hc0))
  have h2 : V.v i (c • a') = 1 := by
    rw [← hc]
    exact Valuation.map_eq_of_sub_lt _ (hc ▸ h1)
  rw [h.order_eq_of_normalized hC hR P hc, h.order_eq_of_normalized hC hR P h2, (h.witt_reduction_eq_iff h2.le hc.le).mpr h1]

end CompatibleValuationReductions

theorem LocalSectionSlopeCondition.embedding_weight_correction {b : AbsoluteValueExtensionPoint L t} {M : AnalyticLocalSection Ω F S} (h : LocalSectionSlopeCondition b.1 M) (hC : Bou_101) (hR : ValuationActionHypotheses L t)
    (hg : ∀ i f, ∃ c, M.v i f = b.1 c) (β : S.monodromy_comparison_condition) {a : F} (ha : a ≠ 0) : M.lie_102 β a =
      M.toResidueValuationFamily.o Ω β.1 β.2 a + if β ∈ S.filtration_data_of_injective_cast then M.toResidueValuationFamily.o Ω (S.adj_100 β).1 (S.adj_100 β).2 a else 0 := by
  obtain ⟨c, -, hc⟩ := h.toCompatibleValuationReductions.exists_period_endomorphism (hg β.1) ha
  obtain ⟨c', -, hc'⟩ := h.toCompatibleValuationReductions.exists_period_endomorphism (hg (S.adj_100 β).1) ha
  rw [h.toCompatibleValuationReductions.order_eq_of_normalized hC hR _ hc, h.toCompatibleValuationReductions.order_eq_of_normalized hC hR _ hc']
  exact h.slope β a c c' hc hc'

def eq_zero_of_infinite_zeros_fwd_diff (p : Place_1 Ω F → Prop) (a : F) : ℤ := ∑ᶠ (x) (_ : p x), x.valuation_pow_degree_le_of_total_degree_le a

theorem restricted_sum_eq_sum_ite (p : Place_1 Ω F → Prop) (a : F) (s : Finset (Place_1 Ω F)) (hs : ∀ x, p x → x.valuation_pow_degree_le_of_total_degree_le a ≠ 0 → x ∈ s) :
    eq_zero_of_infinite_zeros_fwd_diff p a = ∑ x ∈ s, if p x then x.valuation_pow_degree_le_of_total_degree_le a else 0 := by
  have e : (fun x => ∑ᶠ (_ : p x), x.valuation_pow_degree_le_of_total_degree_le a) = fun x => if p x then x.valuation_pow_degree_le_of_total_degree_le a else 0 := funext fun x => finsum_eq_if
  unfold eq_zero_of_infinite_zeros_fwd_diff
  rw [e]
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_cases hp : p x
  · exact hs x hp (by simpa [hp] using hx)
  · simp [hp] at hx

theorem order_sum_eq_zero {p : Place_1 Ω F → Prop} {a : F} (h : ∀ x, p x → x.valuation_pow_degree_le_of_total_degree_le a = 0) : eq_zero_of_infinite_zeros_fwd_diff p a = 0 := by
  rw [restricted_sum_eq_sum_ite p a ∅ fun x hp hx => (hx (h x hp)).elim, Finset.sum_empty]

theorem valuation_mul_additive [IsCurveFunctionField Ω F] (hC : Bou_101) (p : Place_1 Ω F → Prop) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    eq_zero_of_infinite_zeros_fwd_diff p (a * a') = eq_zero_of_infinite_zeros_fwd_diff p a + eq_zero_of_infinite_zeros_fwd_diff p a' := by
  let s := (hC.algebraic_relation Ω F a ha).toFinset ∪ (hC.algebraic_relation Ω F a' ha').toFinset
  have h1 : ∀ x, x.valuation_pow_degree_le_of_total_degree_le a ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_left _ (by simpa using hx)
  have h2 : ∀ x, x.valuation_pow_degree_le_of_total_degree_le a' ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_right _ (by simpa using hx)
  rw [restricted_sum_eq_sum_ite p a s fun x _ => h1 x, restricted_sum_eq_sum_ite p a' s fun x _ => h2 x, restricted_sum_eq_sum_ite p _ s fun x _ hx => ?_,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ x _ _ ha ha']
    split_ifs <;> simp
  · rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ x _ _ ha ha'] at hx
    by_cases h0 : x.valuation_pow_degree_le_of_total_degree_le a = 0
    · exact h2 x (by omega)
    · exact h1 x h0

theorem vanishing_of_generator_relations (φ : F → ℤ) (hφ : ∀ a a', a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a') {e : Ω} (he : e ≠ 0)
    {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) (m : Ω →₀ ℤ) (h0 : φ (algebraMap Ω F e) = 0) (h1 : k = 0 ∨ φ x = 0)
    (h2 : φ u = 0) (h3 : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0 ∧ φ (x - algebraMap Ω F ξ) = 0) :
    φ (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u)) = 0 := by
  have one : φ 1 = 0 := by
    have := hφ 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  let A : Submonoid F :=
    { carrier := {a | a ≠ 0 ∧ φ a = 0}
      mul_mem' := fun ha ha' => ⟨mul_ne_zero ha.1 ha'.1, by rw [hφ _ _ ha.1 ha'.1, ha.2, ha'.2, add_zero]⟩
      one_mem' := ⟨one_ne_zero, one⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    intro a ha j
    have hi : a⁻¹ ∈ A := ⟨inv_ne_zero ha.1, by
      have := hφ a a⁻¹ ha.1 (inv_ne_zero ha.1)
      rw [mul_inv_cancel₀ ha.1, one, ha.2] at this
      omega⟩
    rcases j with j | j
    · simpa using A.pow_mem ha j
    · simpa [zpow_negSucc, inv_pow] using A.pow_mem hi (j + 1)
  have hk : x ^ k ∈ A := by
    rcases h1 with rfl | h1
    · simpa using A.one_mem
    · exact zp x ⟨hx, h1⟩ k
  rw [Algebra.smul_def]
  exact (A.mul_mem ⟨(map_ne_zero _).mpr he, h0⟩ (A.mul_mem (A.mul_mem hk
    (A.prod_mem fun ξ hξ => zp _ (h3 ξ hξ) _)) ⟨hu, h2⟩)).2

end w_arith.IntermediateFieldIndependence_2
