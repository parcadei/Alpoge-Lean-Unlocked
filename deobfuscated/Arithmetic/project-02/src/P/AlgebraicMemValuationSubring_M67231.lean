module
public import P.AbsoluteValueExtensionPoint_M73884

@[expose] public section

noncomputable section
namespace w_arith.V.bombieri_lang_height_hypothesis
open Polynomial w_arith.V.FieldExtensionData

namespace SiegelGeneratorStep

variable {M : Type} [Field M]

section number_field_extension_condition_21
variable [CharZero M] (D : Derivation ℚ M M)

theorem log_deriv_mul_12 {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem period_ratio_difference {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem log_deriv_multiset_prod (s : Multiset M) (hs : ∀ a ∈ s, a ≠ 0) :
    D s.prod / s.prod = (s.map fun a => D a / a).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs' : ∀ c ∈ s, c ≠ 0 := fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      log_deriv_mul_12 D (hs a (Multiset.mem_cons_self a s)) (Multiset.prod_ne_zero fun h => hs' 0 h rfl), ih hs']

end number_field_extension_condition_21

section Valuation
variable {O : ValuationSubring M}

theorem valuation_div_lt_one_1 {y z : M} (h : O.valuation y < O.valuation z) : O.valuation (y / z) < 1 := by
  rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
  exact h

theorem valuation_div_uniformizer_le_one_of_lt_one_2 {y z : M} (hz : z ≠ 0) (h : O.valuation y ≤ O.valuation z) :
    O.valuation (y / z) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))]
  exact h

theorem valuation_multiset_sum_le_one (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) ≤ 1) :
    O.valuation (s.map f).sum ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_le _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

theorem valuation_multiset_sum_lt_one (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) < 1) :
    O.valuation (s.map f).sum < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_lt _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

end Valuation

section Comparison
variable (O : ValuationSubring M) (x a₀ b : M)

def valued_field_transform (a : M) : M :=
  if O.valuation (x - a₀) < O.valuation (a₀ - a) then a₀ - a else b

variable {O x a₀ b}

theorem valued_transform_eq_difference {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    valued_field_transform O x a₀ b a = a₀ - a := by
  simp [valued_field_transform, h]

theorem valued_transform_eq_parameter {a : M} (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    valued_field_transform O x a₀ b a = b := by
  simp [valued_field_transform, h]

theorem valued_field_transform_ne_zero (hb : b ≠ 0) (a : M) : valued_field_transform O x a₀ b a ≠ 0 := by
  unfold valued_field_transform
  split_ifs with h
  · intro h0
    rw [h0, map_zero] at h
    exact not_lt_zero h
  · exact hb

theorem valuation_sub_eq_of_sub_lt {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    O.valuation (x - a) = O.valuation (a₀ - a) := by
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ h]

theorem valuation_sub_eq_of_le_of_not_lt {a : M} (h_loc_19040 : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) : O.valuation (x - a) = O.valuation (x - a₀) := by
  refine le_antisymm ?_ h_loc_19040
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this]
  exact Valuation.map_add_le _ le_rfl (not_lt.1 h)

theorem valuation_prod_transform_1 (hvb : O.valuation b = O.valuation (x - a₀)) (s : Multiset M)
    (h_loc_19040 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    O.valuation (s.map (x - ·)).prod = O.valuation (s.map (valued_field_transform O x a₀ b)).prod := by
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  simp only [Function.comp_apply]
  by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
  · rw [valued_transform_eq_difference h, valuation_sub_eq_of_sub_lt h]
  · rw [valued_transform_eq_parameter h, valuation_sub_eq_of_le_of_not_lt (h_loc_19040 a ha) h, hvb]

theorem valuation_prod_transform_2 (hb1 : O.valuation b = 1) (s : Multiset M)
    (h_loc_19040 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n : ℕ, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (valued_field_transform O x a₀ b)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hn⟩ := ih fun c hc => h_loc_19040 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, ?_⟩
      rw [valued_transform_eq_difference h, valuation_sub_eq_of_sub_lt h]
      ac_rfl
    · refine ⟨n + 1, ?_⟩
      rw [valued_transform_eq_parameter h, valuation_sub_eq_of_le_of_not_lt (h_loc_19040 a (Multiset.mem_cons_self a s)) h, hb1, one_mul,
        pow_succ]
      ac_rfl

section arithmetic_dedekind_polynomial_condition
variable [CharZero M]

theorem derivation_sub_log_decomposition (D : Derivation ℚ M M) (hb : b ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b)) (a : M) :
    D (x - a) = (x - a) * (D b / b) + (a₀ - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
  by_cases hu : a₀ - a = 0
  · obtain rfl : a = a₀ := (sub_eq_zero.1 hu).symm
    rw [map_sub, hx]
    ring
  · have h1 : D ((a₀ - a) / b) = (b * D (a₀ - a) - (a₀ - a) * D b) / b ^ 2 := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [map_sub D x a, hx, h1, map_sub D a₀ a]
    field_simp
    ring

theorem valuation_bound_of_log_decomposition (strict : Prop) (D : Derivation ℚ M M) (hb : b ≠ 0)
    (hx : D x = D a₀ + (x - a₀) * (D b / b)) {a : M} (hxa : x - a ≠ 0)
    (h_loc_19040 : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : log_derivative_valuation_condition O strict D ((a₀ - a) / b))
    (h_loc_19963 : O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1) :
    O.valuation (D (x - a) / (x - a) - D (valued_field_transform O x a₀ b a) / valued_field_transform O x a₀ b a) ≤ 1 ∧
      (strict → O.valuation
        (D (x - a) / (x - a) - D (valued_field_transform O x a₀ b a) / valued_field_transform O x a₀ b a) < 1) := by
  have key : D (x - a) / (x - a) =
      D b / b + (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
    rw [derivation_sub_log_decomposition D hb hx a, add_div, mul_div_cancel_left₀ _ hxa]
    ring
  have hr := hbound.1
  unfold valued_field_transform
  split_ifs with h_le_8549
  · have hu : a₀ - a ≠ 0 := by
      intro h
      rw [h, map_zero] at h_le_8549
      exact not_lt_zero h_le_8549
    have hw : D (a₀ - a) / (a₀ - a) = D b / b + D ((a₀ - a) / b) / ((a₀ - a) / b) := by
      rw [period_ratio_difference D hu hb]
      ring
    have h1 : (a₀ - a) / (x - a) - 1 = -((x - a₀) / (x - a)) := by
      field_simp
      ring
    have he : D (x - a) / (x - a) - D (a₀ - a) / (a₀ - a) =
        -((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key, hw]
      linear_combination (D ((a₀ - a) / b) / ((a₀ - a) / b)) * h1
    have h_loc_18716 : O.valuation ((x - a₀) / (x - a)) < 1 :=
      valuation_div_lt_one_1 (by rw [valuation_sub_eq_of_sub_lt h_le_8549]; exact h_le_8549)
    have hlt : O.valuation (-((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b))) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) h_loc_18716
    rw [he]
    exact ⟨hlt.le, fun _ => hlt⟩
  · have he : D (x - a) / (x - a) - D b / b =
        (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key]
      ring
    have hle : O.valuation (a₀ - a) ≤ O.valuation (x - a₀) := not_lt.1 h_le_8549
    have hint : O.valuation ((a₀ - a) / (x - a)) ≤ 1 := valuation_div_uniformizer_le_one_of_lt_one_2 hxa (hle.trans h_loc_19040)
    rw [he, map_mul]
    refine ⟨mul_le_one' hint hr, fun hs => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) (valuation_div_lt_one_1 (hlt.trans_le h_loc_19040))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' hint) (hbound.2 hs (h_loc_19963 heq))

theorem valuation_comparison_of_shift (strict : Prop) (D : Derivation ℚ M M) {c : M} {P Q : Multiset M}
    (hb : b ≠ 0) (hc : c ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b))
    (hxa : ∀ a ∈ P + Q, x - a ≠ 0) (h_loc_19040 : ∀ a ∈ P + Q, O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : ∀ a ∈ P + Q, log_derivative_valuation_condition O strict D ((a₀ - a) / b))
    (h_loc_19963 : ∀ a ∈ P + Q, O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1)
    (com_102 : O.valuation (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) = 1 →
      O.valuation (c * (P.map (valued_field_transform O x a₀ b)).prod / (Q.map (valued_field_transform O x a₀ b)).prod) = 1)
    (hcomp : log_derivative_valuation_condition O strict D
      (c * (P.map (valued_field_transform O x a₀ b)).prod / (Q.map (valued_field_transform O x a₀ b)).prod)) :
    log_derivative_valuation_condition O strict D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) := by
  have hP : ∀ a ∈ P, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inl ha)
  have hQ : ∀ a ∈ Q, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inr ha)
  have hw0 : ∀ a ∈ P + Q, valued_field_transform O x a₀ b a ≠ 0 := fun a _ => valued_field_transform_ne_zero hb a
  have height_bound_prod : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → (s.map f).prod ≠ 0 := by
    intro f s hs h
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    exact hs a ha h0
  have hmem : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → ∀ y ∈ s.map f, y ≠ 0 := by
    intro f s hs y hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hs a ha
  have hsplit : ∀ f : M → M, (∀ a ∈ P + Q, f a ≠ 0) →
      D (c * (P.map f).prod / (Q.map f).prod) / (c * (P.map f).prod / (Q.map f).prod) =
        D c / c + (P.map fun a => D (f a) / f a).sum - (Q.map fun a => D (f a) / f a).sum := by
    intro f hf
    have hfP : ∀ a ∈ P, f a ≠ 0 := fun a ha => hf a (hP a ha)
    have h_mem_1557 : ∀ a ∈ Q, f a ≠ 0 := fun a ha => hf a (hQ a ha)
    rw [period_ratio_difference D (mul_ne_zero hc (height_bound_prod f P hfP)) (height_bound_prod f Q h_mem_1557), log_deriv_mul_12 D hc (height_bound_prod f P hfP),
      log_deriv_multiset_prod D _ (hmem f P hfP), log_deriv_multiset_prod D _ (hmem f Q h_mem_1557), Multiset.map_map, Multiset.map_map]
    rfl
  have hdiff : D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) / (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) =
      D (c * (P.map (valued_field_transform O x a₀ b)).prod / (Q.map (valued_field_transform O x a₀ b)).prod) /
          (c * (P.map (valued_field_transform O x a₀ b)).prod / (Q.map (valued_field_transform O x a₀ b)).prod) +
        ((P.map fun a => D (x - a) / (x - a) - D (valued_field_transform O x a₀ b a) / valued_field_transform O x a₀ b a).sum -
          (Q.map fun a => D (x - a) / (x - a) - D (valued_field_transform O x a₀ b a) / valued_field_transform O x a₀ b a).sum) := by
    rw [hsplit (fun a => x - a) hxa, hsplit (valued_field_transform O x a₀ b) hw0, Multiset.sum_map_sub, Multiset.sum_map_sub]
    ring
  have hlo_101 := fun a (ha : a ∈ P + Q) =>
    valuation_bound_of_log_decomposition strict D hb hx (hxa a ha) (h_loc_19040 a ha) (hbound a ha) (h_loc_19963 a ha)
  refine ⟨?_, fun hs wed_100 => ?_⟩
  · rw [hdiff]
    exact Valuation.map_add_le _ hcomp.1 (Valuation.map_sub_le _
      (valuation_multiset_sum_le_one P _ fun a ha => (hlo_101 a (hP a ha)).1)
      (valuation_multiset_sum_le_one Q _ fun a ha => (hlo_101 a (hQ a ha)).1))
  · rw [hdiff]
    exact Valuation.map_add_lt _ (hcomp.2 hs (com_102 wed_100)) (Valuation.map_sub_lt _
      (valuation_multiset_sum_lt_one P _ fun a ha => (hlo_101 a (hP a ha)).2 hs)
      (valuation_multiset_sum_lt_one Q _ fun a ha => (hlo_101 a (hQ a ha)).2 hs))

end arithmetic_dedekind_polynomial_condition

end Comparison

variable [CharZero M]

theorem eq_one_of_no_power_eq {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m : ℕ} (hδ : δ ≠ 0)
    (h : y * δ ^ n = δ ^ m) (eva_108 : ∀ k : ℕ, 0 < k → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (eva_108 k hk).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (eva_108 (k + 1) k.succ_pos).2

theorem exists_element_of_root_valuation (O : ValuationSubring M) (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {h : M}
    (hh : h ∈ K₀) {γ : O.ValueGroup} {k : ℕ} (hk : 0 < k) (wed_100 : O.valuation h = γ ^ k) :
    ∃ w ∈ K₀, O.valuation w = γ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨h, hh⟩ : K₀) hk
  refine ⟨z, z.2, ?_⟩
  have hz' : (z : M) ^ k = h := by simpa using congrArg (fun t : K₀ => (t : M)) hz
  have : O.valuation (z : M) ^ k = γ ^ k := by rw [← map_pow, hz', wed_100]
  exact (pow_left_inj₀ zero_le zero_le hk.ne').1 this

theorem exists_split_rational_expression (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] (x : M) {g : M}
    (hg : g ∈ K₀ ⊔ IntermediateField.adjoin ℚ {x}) :
    ∃ (c : M) (P Q : Multiset M), c ∈ K₀ ∧ (∀ a ∈ P + Q, a ∈ K₀) ∧
      g = c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.mem_restrictScalars,
    IntermediateField.mem_adjoin_simple_iff] at hg
  obtain ⟨r, s, rfl⟩ := hg
  have key : ∀ p : K₀[X],
      aeval x p = (p.leadingCoeff : M) * ((p.roots.map fun a : K₀ => (a : M)).map (x - ·)).prod := by
    intro p
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    simp [map_multiset_prod, Multiset.map_map]
  refine ⟨(r.leadingCoeff : M) / s.leadingCoeff, r.roots.map fun a : K₀ => (a : M),
    s.roots.map fun a : K₀ => (a : M), div_mem r.leadingCoeff.2 s.leadingCoeff.2, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.1 ha with ha | ha <;>
    · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ha
      exact y.2
  · rw [key r, key s]
    ring

theorem algebraic_mem_valuation_subring_1 (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {x : M} (h : IsAlgebraic K₀ x) :
    x ∈ K₀ := by
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible K₀ (minpoly.irreducible h.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 (natDegree_eq_of_degree_eq_some h1)
  rw [← hy]
  exact y.2

theorem exists_derivation_apply_eq_one (dual : valuation_compatibility_with_absolute_values) (K₀ : IntermediateField ℚ M) {x : M}
    (hx : Transcendental K₀ x) : ∃ E : Derivation ℚ M M, (∀ y ∈ K₀, E y = 0) ∧ E x = 1 := by
  have hind : AlgebraicIndepOn K₀ id ({x} : Set M) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set M))).2 hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  classical
  obtain ⟨E, h_loc_1940, number_field_polynomial_4⟩ := dual M K₀ t ((↑) : t → M) ht
  refine ⟨E ⟨x, hxt rfl⟩, h_loc_1940 _, ?_⟩
  simpa using number_field_polynomial_4 ⟨x, hxt rfl⟩ ⟨x, hxt rfl⟩

end SiegelGeneratorStep

open SiegelGeneratorStep

theorem valuation_absolute_value_criterion : singleton_edge_compatibility_of_valuation := by
  intro dual M _ _ O K₀ hK₀ x
  by_cases hxK : x ∈ K₀
  · have hsup : K₀ ⊔ IntermediateField.adjoin ℚ {x} = K₀ :=
      sup_eq_left.2 (IntermediateField.adjoin_simple_le_iff.2 hxK)
    intro Ξ h_loc_23822
    exact ⟨Ξ, fun g hg => hsup ▸ h_loc_23822 g hg, fun strict D hD => ⟨D, fun _ _ => rfl, hD⟩⟩
  classical
  have trace_bound_of_entry_bounds : Transcendental K₀ x := fun h => hxK (algebraic_mem_valuation_subring_1 K₀ h)
  obtain ⟨E, h_loc_1940, number_field_polynomial_4⟩ := exists_derivation_apply_eq_one dual K₀ trace_bound_of_entry_bounds
  have hxa : ∀ a ∈ K₀, x - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  intro Ξ h_loc_23822
  choose c P Q h_le_8713 hPQ hfac using fun g : Ξ => exists_split_rational_expression K₀ x (h_loc_23822 g g.2)
  let A : Finset M := insert 0 (Ξ.attach.biUnion fun g => (P g + Q g).toFinset)
  have hA : ∀ a ∈ A, a ∈ K₀ := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact zero_mem _
    · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 ha
      exact hPQ g a (Multiset.mem_toFinset.1 hg)
  have h_loc_984 : ∀ (g : Ξ), ∀ a ∈ P g + Q g, a ∈ A := fun g a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, Finset.mem_attach _ _, Multiset.mem_toFinset.2 ha⟩)
  obtain ⟨a₀, h_arg_5115, ha₀⟩ := A.exists_min_image (fun a => O.valuation (x - a)) ⟨0, Finset.mem_insert_self _ _⟩
  have hδ : x - a₀ ≠ 0 := hxa a₀ (hA a₀ h_arg_5115)
  have h_le_4695 : O.valuation (x - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hδ
  obtain ⟨b, h_le_7069, analytic_polynomial_condition_of_special_linear, h_arg_12490⟩ : ∃ b ∈ K₀, b ≠ 0 ∧ (O.valuation b = O.valuation (x - a₀) ∨
      (b = 1 ∧ ∀ h ∈ K₀, O.valuation h ≠ O.valuation (x - a₀))) := by
    by_cases hex : ∃ h ∈ K₀, O.valuation h = O.valuation (x - a₀)
    · obtain ⟨h, hK, wed_100⟩ := hex
      refine ⟨h, hK, fun h0 => ?_, Or.inl wed_100⟩
      rw [h0, map_zero] at wed_100
      exact h_le_4695 wed_100.symm
    · simp only [not_exists, not_and] at hex
      exact ⟨1, one_mem _, one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  have hwK : ∀ a ∈ K₀, valued_field_transform O x a₀ b a ∈ K₀ := by
    intro a ha
    unfold valued_field_transform
    split_ifs
    · exact sub_mem (hA a₀ h_arg_5115) ha
    · exact h_le_7069
  have h_loc_11134 : ∀ s : Multiset M, (∀ a ∈ s, a ∈ K₀) → (s.map (valued_field_transform O x a₀ b)).prod ∈ K₀ := by
    intro s hs
    refine multiset_prod_mem _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hwK a (hs a ha)
  have h_loc_6958 : ∀ g : Ξ, c g * ((P g).map (valued_field_transform O x a₀ b)).prod /
      ((Q g).map (valued_field_transform O x a₀ b)).prod ∈ K₀ := fun g =>
    div_mem (mul_mem (h_le_8713 g) (h_loc_11134 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inl ha))))
      (h_loc_11134 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inr ha)))
  let h_loc_11587 : Finset M := A.image (fun a => (a₀ - a) / b) ∪ Ξ.attach.image fun g =>
    c g * ((P g).map (valued_field_transform O x a₀ b)).prod / ((Q g).map (valued_field_transform O x a₀ b)).prod
  have h_mem_2376 : ∀ y ∈ h_loc_11587, y ∈ K₀ := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact div_mem (sub_mem (hA a₀ h_arg_5115) (hA a ha)) h_le_7069
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact h_loc_6958 g
  refine ⟨h_loc_11587, h_mem_2376, fun strict D hD => ?_⟩
  obtain ⟨D', h_loc_12066, h_le_1988⟩ : ∃ D' : Derivation ℚ M M, (∀ y ∈ K₀, D' y = D y) ∧
      D' x = D a₀ + (x - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (x - a₀) * (D b / b) - D x) • E, fun y hy => by simp [h_loc_1940 y hy], by simp [number_field_polynomial_4]⟩
  rw [← h_loc_12066 a₀ (hA a₀ h_arg_5115), ← h_loc_12066 b h_le_7069] at h_le_1988
  have hbound : ∀ y ∈ h_loc_11587, log_derivative_valuation_condition O strict D' y := by
    intro y hy
    unfold log_derivative_valuation_condition
    rw [h_loc_12066 y (h_mem_2376 y hy)]
    exact hD y hy
  refine ⟨D', h_loc_12066, fun g hg => ?_⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp [log_derivative_valuation_condition]
  have hfg : g = c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod :=
    hfac ⟨g, hg⟩
  have hc0 : c ⟨g, hg⟩ ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_div] at hfg
    exact hg0 hfg
  have h_loc_19040 : ∀ a ∈ P ⟨g, hg⟩ + Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => ha₀ a (h_loc_984 _ a ha)
  have h_le_6114 : ∀ a ∈ P ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => h_loc_19040 a (Multiset.mem_add.2 (Or.inl ha))
  have h_le_2579 : ∀ a ∈ Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => h_loc_19040 a (Multiset.mem_add.2 (Or.inr ha))
  rw [hfg]
  refine valuation_comparison_of_shift strict D' analytic_polynomial_condition_of_special_linear hc0 h_le_1988 (fun a ha => hxa a (hA a (h_loc_984 _ a ha))) h_loc_19040
    (fun a ha => hbound _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h_loc_984 _ a ha)))) ?_ ?_
    (hbound _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))))
  · intro a ha heq
    rcases h_arg_12490 with hvb | ⟨-, hnone⟩
    · rw [map_div₀, heq, hvb, div_self h_le_4695]
    · exact absurd heq (hnone _ (sub_mem (hA a₀ h_arg_5115) (hA a (h_loc_984 _ a ha))))
  · rcases h_arg_12490 with hvb | ⟨rfl, hnone⟩
    · have wed_100 : O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod) =
          O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (valued_field_transform O x a₀ b)).prod /
            ((Q ⟨g, hg⟩).map (valued_field_transform O x a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, valuation_prod_transform_1 hvb _ h_le_6114, valuation_prod_transform_1 hvb _ h_le_2579]
      exact fun h1 => wed_100 ▸ h1
    · intro h1
      obtain ⟨n, hn⟩ := valuation_prod_transform_2 (b := 1) (map_one _) (P ⟨g, hg⟩) h_le_6114
      obtain ⟨m, hm⟩ := valuation_prod_transform_2 (b := 1) (map_one _) (Q ⟨g, hg⟩) h_le_2579
      have h_le_3994 : O.valuation ((Q ⟨g, hg⟩).map (valued_field_transform O x a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨a, -, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact valued_field_transform_ne_zero one_ne_zero a h0
      refine eq_one_of_no_power_eq (n := n) (m := m) h_le_4695 ?_ fun k hk => ⟨fun heq => ?_, fun heq => ?_⟩
      · rw [map_div₀, map_mul, hn, hm, div_eq_one_iff_eq (mul_ne_zero h_le_3994 (pow_ne_zero _ h_le_4695))] at h1
        rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff h_le_3994, mul_assoc, h1, mul_comm]
      · obtain ⟨w, hwK, hw⟩ := exists_element_of_root_valuation O K₀ (h_loc_6958 ⟨g, hg⟩) hk heq.symm
        exact hnone w hwK hw
      · obtain ⟨w, hwK, hw⟩ := exists_element_of_root_valuation O K₀ (inv_mem (h_loc_6958 ⟨g, hg⟩)) hk
          (by rw [map_inv₀]; exact heq.symm)
        exact hnone w hwK hw

end w_arith.V.bombieri_lang_height_hypothesis
