module
public import P.PrimeLocalProjector_M02036
import P.DerivationMvPolynomialAeval_M33390

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
open Dual IsLocalRing Polynomial
open scoped NNReal

namespace has_valued_transcendence_basis

variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

theorem projector_eq_residue (y : w.valuationSubring) : prime_local_projector w (y : Φ) = residue w.valuationSubring y := by
  unfold prime_local_projector
  rw [dif_pos ((Valuation.mem_valuationSubring_iff w _).1 y.2)]

theorem is_unit_iff_finite_place_eq_one (y : w.valuationSubring) : IsUnit y ↔ w y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : w ((u : w.valuationSubring) : Φ) * w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Φ) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, map_one]
    refine le_antisymm ((Valuation.mem_valuationSubring_iff w _).1 (u : w.valuationSubring).2) ?_
    calc (1 : ℝ≥0) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff w _).1 (↑u⁻¹ : w.valuationSubring).2)
  · intro h
    have hy0 : (y : Φ) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(y : Φ)⁻¹, (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hy0)⟩

theorem residue_zero_iff_valuation_lt_one (y : w.valuationSubring) : residue w.valuationSubring y = 0 ↔ w y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_finite_place_eq_one]
  exact ⟨fun h => lt_of_le_of_ne ((Valuation.mem_valuationSubring_iff w _).1 y.2) h, ne_of_lt⟩

def residue_preimage_subring (k : Subfield (ResidueField w.valuationSubring)) : Subring Φ :=
  (k.toSubring.comap (residue w.valuationSubring)).map w.valuationSubring.subtype

variable {w}

theorem mem_residue_preimage_iff {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} :
    x ∈ residue_preimage_subring w k ↔ ∃ _ : w x ≤ 1, prime_local_projector w x ∈ k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Valuation.mem_valuationSubring_iff w _).1 y.2, ?_⟩
    show prime_local_projector w (y : Φ) ∈ k
    rw [projector_eq_residue]
    exact hy
  · rintro ⟨h, hk⟩
    refine ⟨⟨x, (Valuation.mem_valuationSubring_iff w _).2 h⟩, ?_, rfl⟩
    show residue w.valuationSubring ⟨x, _⟩ ∈ k
    rw [← projector_eq_residue]
    exact hk

theorem inv_mem_of_residue_ne_zero {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} (hx : x ∈ residue_preimage_subring w k)
    (h : w x = 1) : x⁻¹ ∈ residue_preimage_subring w k := by
  obtain ⟨y, hy, rfl⟩ := hx
  change w (y : Φ) = 1 at h
  have hy0 : (y : Φ) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have h1 : (y : Φ)⁻¹ ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])
  refine ⟨⟨_, h1⟩, ?_, rfl⟩
  have e : residue w.valuationSubring ⟨_, h1⟩ = (residue w.valuationSubring y)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one (residue w.valuationSubring)]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hy0)
  show residue w.valuationSubring ⟨_, h1⟩ ∈ k
  rw [e]
  exact k.inv_mem hy

end has_valued_transcendence_basis

open has_valued_transcendence_basis in
public theorem exists_valued_transcendence_basis : has_valued_transcendence_basis := by
  intro F Φ _ _ _ _ c s w g T hT f hf
  haveI : CharZero Φ := charZero_of_injective_algebraMap (algebraMap base_field Φ).injective
  set k := Subfield.closure (Set.range (prime_local_projector w ∘ c ∘ T))
  have wed_100 : ∀ x : base_field, w (algebraMap base_field Φ x) = s.v x := fun x => by
    rw [← c.commutes]; exact hT.place.const x
  have hint : ∀ n : ℤ, w (n : Φ) = s.v (n : base_field) := fun n => by rw [← wed_100, map_intCast (algebraMap base_field Φ) n]
  have log_height_nat_cast_le_finrank_mul : ∀ n : ℕ, w (n : Φ) = s.v (n : base_field) := fun n => by rw [← wed_100, map_natCast (algebraMap base_field Φ) n]
  have pow_dvd_of_mem_sup_span : ∀ Y : MvPolynomial (Fin g) ℤ,
      w (c (MvPolynomial.aeval T Y)) = Y.support.sup fun d => s.v (Y.coeff d : base_field) := by
    intro Y
    have h := hT.pow_dvd_of_mem_sup_span (Y.map (algebraMap ℤ base_field))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.support_map_of_injective _ (algebraMap ℤ base_field).injective_int] at h
    refine h.trans ?_
    congr 1
  have h_mem_1604 : ∀ i, c (T i) ∈ residue_preimage_subring w k := fun i =>
    mem_residue_preimage_iff.2 ⟨hT.frame.mem i, Subfield.subset_closure ⟨i, rfl⟩⟩
  have hq : ∀ m n : ℤ, n ≠ 0 → s.v (m : base_field) ≤ s.v (n : base_field) → (m : Φ) * (n : Φ)⁻¹ ∈ residue_preimage_subring w k := by
    intro m n hn hmn
    set r : ℚ := m / n with hr
    have h_loc_21870 : s.v (n : base_field) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hn)
    have hr1 : s.v (r : base_field) ≤ 1 := by
      rw [hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, map_div₀]
      exact (div_le_one (pos_iff_ne_zero.2 h_loc_21870)).2 hmn
    have hden : s.v ((r.den : ℕ) : base_field) = 1 := by
      by_cases hp : s.p ∣ r.den
      · exfalso
        have hnum : ¬ s.p ∣ r.num.natAbs := fun h => Nat.not_coprime_of_dvd_of_dvd s.prime.one_lt h hp r.reduced
        have v1 : s.v (r.num : base_field) = 1 := by
          rcases Int.natAbs_eq r.num with h | h
          · conv_lhs => rw [h]
            rw [Int.cast_natCast]
            exact integral_presentation_of_lifted_basis.valuation_nat_eq_one_of_not_dvd_3 s hnum
          · conv_lhs => rw [h]
            rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact integral_presentation_of_lifted_basis.valuation_nat_eq_one_of_not_dvd_3 s hnum
        have v2 : s.v ((r.den : ℕ) : base_field) < 1 := by
          obtain ⟨k', hk'⟩ := hp
          rw [hk', Nat.cast_mul, map_mul]
          exact (mul_le_of_le_one_right' (integral_presentation_of_lifted_basis.ring_valuation_nat_le_one s k')).trans_lt s.lt
        have v3 : s.v ((r.den : ℕ) : base_field) ≠ 0 :=
          (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz)
        rw [Rat.cast_def, map_div₀, v1] at hr1
        exact not_lt.2 ((div_le_one (pos_iff_ne_zero.2 v3)).1 hr1) v2
      · exact integral_presentation_of_lifted_basis.valuation_nat_eq_one_of_not_dvd_3 s hp
    have e : (m : Φ) * (n : Φ)⁻¹ = (r.num : Φ) * ((r.den : ℕ) : Φ)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Rat.cast_def, hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    rw [e]
    exact mul_mem (intCast_mem _ _) (inv_mem_of_residue_ne_zero (natCast_mem _ _) (by rw [log_height_nat_cast_le_finrank_mul, hden]))
  have hM : ∀ (Y : MvPolynomial (Fin g) ℤ) (n₀ : ℤ), n₀ ≠ 0 → (∀ d, s.v (Y.coeff d : base_field) ≤ s.v (n₀ : base_field)) →
      c (MvPolynomial.aeval T Y) * (n₀ : Φ)⁻¹ ∈ residue_preimage_subring w k := by
    intro Y n₀ hn hY
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
    refine Subring.sum_mem _ fun d _ => ?_
    have e : c (algebraMap ℤ F (Y.coeff d) * ∏ i, T i ^ d i) * (n₀ : Φ)⁻¹ =
        ((Y.coeff d : Φ) * (n₀ : Φ)⁻¹) * ∏ i, c (T i) ^ d i := by
      simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
      ring
    rw [e]
    exact mul_mem (hq _ _ hn (hY d)) (prod_mem fun i _ => pow_mem (h_mem_1604 i) _)
  have exists_mvpolynomial_of_bivariate : ∀ y ∈ Subring.closure (Set.range T), ∃ Y : MvPolynomial (Fin g) ℤ, MvPolynomial.aeval T Y = y := by
    intro y hy
    have h : y ∈ Algebra.adjoin ℤ (Set.range T) := by
      rw [Algebra.adjoin_int]; exact hy
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact (AlgHom.mem_range _).1 h
  have hK : ∀ κ ∈ Subfield.closure (Set.range T), w (c κ) ≤ 1 → c κ ∈ residue_preimage_subring w k := by
    intro κ hκ h_le_1469
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hκ
    rcases eq_or_ne z 0 with rfl | h_loc_8439
    · rw [div_zero, map_zero]; exact zero_mem _
    obtain ⟨Y, rfl⟩ := exists_mvpolynomial_of_bivariate y hy
    obtain ⟨Z, rfl⟩ := exists_mvpolynomial_of_bivariate z hz
    have h_diff : Z ≠ 0 := by rintro rfl; exact h_loc_8439 (map_zero _)
    obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Z.support (fun d => s.v (Z.coeff d : base_field))
      (MvPolynomial.support_nonempty.2 h_diff)
    have form_nonneg_of_mem : Z.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
    have h_loc_21870 : s.v (Z.coeff d₀ : base_field) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 form_nonneg_of_mem)
    have wz : w (c (MvPolynomial.aeval T Z)) = s.v (Z.coeff d₀ : base_field) := by
      rw [pow_dvd_of_mem_sup_span]
      exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun d => s.v (Z.coeff d : base_field)) hd₀)
    have coordinate_exponent_2 : w (c (MvPolynomial.aeval T Y)) ≤ s.v (Z.coeff d₀ : base_field) := by
      rw [map_div₀, map_div₀, wz] at h_le_1469
      exact (div_le_one (pos_iff_ne_zero.2 h_loc_21870)).1 h_le_1469
    have h_le_8416 : ∀ d, s.v (Y.coeff d : base_field) ≤ s.v (Z.coeff d₀ : base_field) := by
      intro d
      by_cases hd : d ∈ Y.support
      · exact (Finset.le_sup (f := fun d => s.v (Y.coeff d : base_field)) hd).trans ((pow_dvd_of_mem_sup_span Y).symm.le.trans coordinate_exponent_2)
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have h_diff_52 : ∀ d, s.v (Z.coeff d : base_field) ≤ s.v (Z.coeff d₀ : base_field) := by
      intro d
      by_cases hd : d ∈ Z.support
      · exact hmax d hd
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have h_loc_4055 : (Z.coeff d₀ : Φ) ≠ 0 := fun h => h_loc_21870 (by rw [← hint, h, map_zero])
    have hcz : c (MvPolynomial.aeval T Z) ≠ 0 := by
      intro h; rw [h, map_zero] at wz; exact h_loc_21870 wz.symm
    have hu : w (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹) = 1 := by
      rw [map_mul, map_inv₀, wz, hint, mul_inv_cancel₀ h_loc_21870]
    have e : c (MvPolynomial.aeval T Y / MvPolynomial.aeval T Z) = (c (MvPolynomial.aeval T Y) * (Z.coeff d₀ : Φ)⁻¹) *
        (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact mul_mem (hM Y _ form_nonneg_of_mem h_le_8416) (inv_mem_of_residue_ne_zero (hM Z _ form_nonneg_of_mem h_diff_52) hu)
  obtain ⟨q, hqc, tan_101, tangent_size_one_of_height_axioms⟩ := hT.valuation_growth_of_transcendental f hf
  have hcf : c f ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 hf
  set t : w.valuationSubring := ⟨c f, hcf⟩
  obtain ⟨map_mem_valuation_subring_of_mem, h_mem_2459⟩ : q.map (c : F →+* Φ) ∈ Polynomial.lifts w.valuationSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact ⟨⟨c (q.coeff i), (Valuation.mem_valuationSubring_iff w _).2 (hqc i).2⟩, rfl⟩
  have h_loc_16067 : map_mem_valuation_subring_of_mem.map w.valuationSubring.subtype = q.map (c : F →+* Φ) := h_mem_2459
  have e0 : ((map_mem_valuation_subring_of_mem.eval t : w.valuationSubring) : Φ) = c (q.eval f) := by
    show w.valuationSubring.subtype (map_mem_valuation_subring_of_mem.eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_loc_16067]
    change Polynomial.eval ((c : F →+* Φ) f) (q.map (c : F →+* Φ)) = (c : F →+* Φ) (q.eval f)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have e1 : (((derivative map_mem_valuation_subring_of_mem).eval t : w.valuationSubring) : Φ) = c (q.derivative.eval f) := by
    show w.valuationSubring.subtype ((derivative map_mem_valuation_subring_of_mem).eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, h_loc_16067]
    change Polynomial.eval ((c : F →+* Φ) f) (derivative (q.map (c : F →+* Φ))) = (c : F →+* Φ) (q.derivative.eval f)
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  set quadratic_form_eq_neg_trace := map_mem_valuation_subring_of_mem.map (residue w.valuationSubring)
  have matrix_comparison_of_local_data : quadratic_form_eq_neg_trace.eval (residue w.valuationSubring t) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, residue_zero_iff_valuation_lt_one, e0]
    exact tan_101
  have h_ne_zero_1187 : quadratic_form_eq_neg_trace ≠ 0 := by
    intro h
    have h' : (derivative quadratic_form_eq_neg_trace).eval (residue w.valuationSubring t) = 0 := by rw [h]; simp
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, residue_zero_iff_valuation_lt_one, e1] at h'
    exact (lt_irrefl (1 : ℝ≥0)) (tangent_size_one_of_height_axioms ▸ h')
  obtain ⟨p', hp'⟩ : quadratic_form_eq_neg_trace ∈ Polynomial.lifts (algebraMap k (ResidueField w.valuationSubring)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hc : ((map_mem_valuation_subring_of_mem.coeff i : w.valuationSubring) : Φ) = c (q.coeff i) := by
      have := congrArg (fun p => Polynomial.coeff p i) h_loc_16067
      simpa [coeff_map] using this
    have hm := mem_residue_preimage_iff.1 (hK _ (hqc i).1 (hqc i).2)
    rw [← hc, projector_eq_residue] at hm
    obtain ⟨-, hm⟩ := hm
    exact ⟨⟨_, hm⟩, by rw [coeff_map]; rfl⟩
  have hp'' : p'.map (algebraMap k (ResidueField w.valuationSubring)) = quadratic_form_eq_neg_trace := hp'
  refine ⟨p', fun h => h_ne_zero_1187 (by rw [← hp'', h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp'', show prime_local_projector w (c f) = residue w.valuationSubring t from
    projector_eq_residue w t]
  exact matrix_comparison_of_local_data

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
