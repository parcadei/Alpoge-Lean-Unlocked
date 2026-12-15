import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

private noncomputable def polynomial_valuation_order (b : Valuation Ω ℝ≥0) (l : L) (p : Polynomial Ω) : ℤ :=
  ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ)

private theorem finite_nearby_root_support (l : L) {p : Polynomial Ω} (hp : p ≠ 0) :
    {c | b (c - algebraMap L Ω l) < 1 ∧ (p.rootMultiplicity c : ℤ) ≠ 0}.Finite := by
  refine (p.roots.toFinset.finite_toSet).subset fun c hc => ?_
  have h0 : 0 < p.rootMultiplicity c := by
    have := hc.2
    omega
  simpa [Multiset.mem_toFinset, mem_roots hp] using (rootMultiplicity_pos hp).1 h0

private theorem weighted_valuation_mul_1 (l : L) {p q : Polynomial Ω} (hp : p ≠ 0) (hq : q ≠ 0) :
    polynomial_valuation_order b l (p * q) = polynomial_valuation_order b l p + polynomial_valuation_order b l q := by
  unfold polynomial_valuation_order
  rw [← finsum_add_of_finite_support _ (finite_nearby_root_support l hp) (finite_nearby_root_support l hq)]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  rw [rootMultiplicity_mul (mul_ne_zero hp hq)]
  push_cast
  rfl

private theorem local_root_count_const (l : L) (a : Ω) : polynomial_valuation_order b l (C a) = 0 := by
  simp [polynomial_valuation_order, rootMultiplicity_C]

private theorem local_root_count_linear (l : L) (c : Ω) :
    polynomial_valuation_order b l (X - C c) = if b (c - algebraMap L Ω l) < 1 then 1 else 0 := by
  unfold polynomial_valuation_order
  rw [finsum_eq_sum_filter _ _ {c} fun x _ hx => by
    rw [rootMultiplicity_X_sub_C] at hx
    by_contra h
    simp_all]
  by_cases h : b (c - algebraMap L Ω l) < 1 <;> simp [h, rootMultiplicity_X_sub_C]

private theorem local_reduction_const {a : Ω} {a' : L} (h : b (a - algebraMap L Ω a') < 1) :
    LocalPolynomialReduction b (C a) (C a') := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h
  · simp [coeff_C, hk.ne']

private theorem local_reduction_x_sub_const {c : Ω} {c' : L} (h : b (c - algebraMap L Ω c') < 1) :
    LocalPolynomialReduction b (X - C c) (X - C c') := by
  intro k
  rcases k with _ | _ | k
  · rw [← b.map_neg]
    convert h using 2
    simp [coeff_X_zero]
    ring
  · simp [coeff_X]
  · simp [coeff_X]

private theorem local_reduction_one_sub_mul_x {d : Ω} (h : b d < 1) : LocalPolynomialReduction b (1 - C d * X) (1 : Polynomial L) := by
  intro k
  simp only [coeff_sub, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simpa using h
  · simp

private theorem exists_reduction_of_factor (hK : GaussNormLaws L b) {p u q : Polynomial Ω} {p' u' : Polynomial L} (hpu : p = u * q)
    (hp : LocalPolynomialReduction b p p') (hp0 : p' ≠ 0) (hu : LocalPolynomialReduction b u u') (hu0 : u' ≠ 0) :
    ∃ q' : Polynomial L, LocalPolynomialReduction b q q' ∧ p' = u' * q' ∧ q' ≠ 0 := by
  have h1 : adjoin_image_eq_top_of_base_change b u = 1 := le_antisymm (hK.size u u' hu).1 (not_lt.1 fun h => hu0 ((hK.size u u' hu).2.2 h))
  have h2 : adjoin_image_eq_top_of_base_change b q ≤ 1 := by
    have := (hK.size p p' hp).1
    rwa [hpu, hK.mul, h1, one_mul] at this
  obtain ⟨q', hq⟩ := hK.red q h2
  have h3 : p' = u' * q' := hK.uniq p _ _ hp (hpu ▸ hK.reduce_prime_pow_mul u q u' q' hu hq)
  exact ⟨q', hq, h3, fun h => hp0 (by simp [h3, h])⟩

private theorem ne_zero_of_reduction_ne_zero (hK : GaussNormLaws L b) {p : Polynomial Ω} {p' : Polynomial L} (hp : LocalPolynomialReduction b p p')
    (hp0 : p' ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp0 ((hK.size 0 p' hp).2.2 (by simp [(hK.zero 0).2]))

private theorem local_order_eq_root_multiplicity (hb : AlgebraicallyClosedValuedExtension L b) (hK : GaussNormLaws L b) (l : L) {p : Polynomial Ω} {p' : Polynomial L}
    (hd : p.natDegree = 0) (hp : LocalPolynomialReduction b p p') :
    polynomial_valuation_order b l p = p'.rootMultiplicity l := by
  have hle : b (p.coeff 0) ≤ 1 := by
    have := (hK.size p p' hp).1
    exact (hK.coeff p 0).trans this
  obtain ⟨a', ha'⟩ := hb.residue _ hle
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
  have : p' = C a' := hK.uniq p _ _ hp (hC ▸ local_reduction_const ha')
  rw [hC, local_root_count_const, this, rootMultiplicity_C]
  rfl

private theorem root_multiplicity_of_nonzero_reduction (hb : AlgebraicallyClosedValuedExtension L b) (hK : GaussNormLaws L b) (l : L) (n : ℕ) :
    ∀ (p : Polynomial Ω) (p' : Polynomial L), p.natDegree = n → LocalPolynomialReduction b p p' → p' ≠ 0 →
      polynomial_valuation_order b l p = p'.rootMultiplicity l := by
  have := hb.closed
  induction n with
  | zero => exact fun p p' hd hp hp0 => local_order_eq_root_multiplicity hb hK l hd hp
  | succ n ih =>
    intro p p' hd hp hp0
    have hpne := ne_zero_of_reduction_ne_zero hK hp hp0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hpne, hd]; exact_mod_cast Nat.succ_ne_zero n)
    set q := p /ₘ (X - C c) with h_arg_1052
    have hpq : p = (X - C c) * q := ((mul_divByMonic_eq_iff_isRoot).2 hc).symm
    have h_loc_3709 : q.natDegree = n := by
      rw [h_arg_1052, natDegree_divByMonic _ (monic_X_sub_C c), hd, natDegree_X_sub_C]; rfl
    have h_ne_zero_80 : q ≠ 0 := fun h => hpne (by rw [hpq, h, mul_zero])
    have h_ne_zero_618 : (X - C c : Polynomial Ω) ≠ 0 := X_sub_C_ne_zero c
    by_cases hcb : b c ≤ 1
    · obtain ⟨c', hc'⟩ := hb.residue c hcb
      have h_loc_205 : (X - C c' : Polynomial L) ≠ 0 := X_sub_C_ne_zero c'
      obtain ⟨q', hq, hpq', tan_101⟩ := exists_reduction_of_factor hK hpq hp hp0 (local_reduction_x_sub_const hc') h_loc_205
      rw [hpq, weighted_valuation_mul_1 l h_ne_zero_618 h_ne_zero_80, local_root_count_linear, ih q q' h_loc_3709 hq tan_101, hpq',
        rootMultiplicity_mul (mul_ne_zero h_loc_205 tan_101), rootMultiplicity_X_sub_C]
      have key : b (c - algebraMap L Ω l) < 1 ↔ l = c' :=
        ⟨fun h => hb.eq_of_square_corner_bounds h hc', fun h => h ▸ hc'⟩
      by_cases hl : l = c'
      · subst hl
        simp [hc']
      · simp [hl, key]
    · have hc0 : c ≠ 0 := by rintro rfl; simp at hcb
      have exists_normalized_moment_derivative : b c⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (not_le.1 hcb)
      set u : Polynomial Ω := 1 - C c⁻¹ * X
      set q₂ : Polynomial Ω := C (-c) * q
      have coefficient_linear_map_3 : X - C c = C (-c) * u := by
        simp only [u, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hc0, C_neg, C_1]
        ring
      have hpu : p = u * q₂ := by rw [hpq, coefficient_linear_map_3]; simp only [q₂]; ring
      have h_ne_zero_268 : u ≠ 0 := fun h => h_ne_zero_618 (by rw [coefficient_linear_map_3, h, mul_zero])
      have h_ne_zero_423 : q₂ ≠ 0 := mul_ne_zero (by simpa using hc0) h_ne_zero_80
      have h_loc_24649 : q₂.natDegree = n := by rw [natDegree_C_mul (neg_ne_zero.2 hc0), h_loc_3709]
      obtain ⟨q', hq, hpq', tan_101⟩ := exists_reduction_of_factor hK hpu hp hp0 (local_reduction_one_sub_mul_x exists_normalized_moment_derivative) one_ne_zero
      have h_le_8549 : ¬b (c - algebraMap L Ω l) < 1 := fun h => hcb (hb.dir_103 h)
      have hu : polynomial_valuation_order b     l u = 0 := by
        have h1 : polynomial_valuation_order     b l (X - C c) = polynomial_valuation_order b l (C (-c)) + polynomial_valuation_order b l u := by
          rw [coefficient_linear_map_3, weighted_valuation_mul_1 l (by simpa using hc0) h_ne_zero_268]
        have h2 : (if b (c - algebraMap L Ω l) < 1 then (1 : ℤ) else 0) = 0 := by simp [h_le_8549]
        rw [local_root_count_linear, h2,      local_root_count_const, zero_add] at h1
        exact h1.symm
      rw [hpu, weighted_valuation_mul_1        l h_ne_zero_268 h_ne_zero_423, hu, zero_add, ih q₂ q' h_loc_24649 hq tan_101, hpq', one_mul]

theorem local_polynomial_reduction_law : residue_extension_condition_3 := by
  intro hPL L Ω _ _ _ b hb p p' l hp hp0
  exact root_multiplicity_of_nonzero_reduction hb (hPL L Ω b hb) l _ p p' rfl hp hp0

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
