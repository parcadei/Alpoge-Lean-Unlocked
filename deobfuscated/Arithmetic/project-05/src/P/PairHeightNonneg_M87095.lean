module
public import P.BoundedProjectiveMap_M62262
import P.HeightMulLe_M99787
import P.FieldArithmeticAssertion_M71202

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain AbcStatement_1 ProjectiveLineMap

variable {F : Type} [Field F] [NumberField F]

private lemma le_exp_neg_one_of_lt_one_2 {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

open Classical in
private def exceptional_coordinate_places (β : F) (x : Fin 2 → F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if x 1 ≠ 0 ∧ x 0 ≠ β * x 1 then
    (prime_support (hypersurface_of_finite_trdeg x - β)).filter fun v ↦ v.valuation F (hypersurface_of_finite_trdeg x - β) < 1
  else ∅

private lemma pair_height_nonneg_1 (x : Fin 2 → F) : 0 ≤ pair_height x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

private lemma finite_prime_weight_le_pair_height (β : F) (x : Fin 2 → F) :
    finite_prime_weight (exceptional_coordinate_places β x) ≤ pair_height x + (ht β + 1) := by
  classical
  unfold exceptional_coordinate_places
  split_ifs with h
  · obtain ⟨h1, h0⟩ := h
    have hy : hypersurface_of_finite_trdeg x - β ≠ 0 := by
      rw [hypersurface_of_finite_trdeg, sub_ne_zero, Ne, div_eq_iff h1]
      exact h0
    have hT := prime_weight_mul_le_height hy
      ((prime_support (hypersurface_of_finite_trdeg x - β)).filter fun v ↦ v.valuation F (hypersurface_of_finite_trdeg x - β) < 1) 1
      fun v wed_100 ↦ le_exp_neg_one_of_lt_one_2 (by simpa using hy) (Finset.mem_filter.mp wed_100).2
    have hsub := height_sub_le_1 (hypersurface_of_finite_trdeg x) β
    rw [field_arithmetic_assertion F x h1] at hsub
    have exh_100 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    push_cast at hT
    linarith
  · simp only [finite_prime_weight, Finset.sum_empty, zero_div]
    have := pair_height_nonneg_1 x
    have := ht_nonneg_of_number_field β
    linarith

private lemma mem_prime_set_of_ideal_relation {β : F} {x : Fin 2 → F} {v : HeightOneSpectrum (𝓞 F)}
    (h0 : x 0 ≠ β * x 1) (wed_100 : ideal_relation_condition v β x) : v ∈ exceptional_coordinate_places β x := by
  classical
  have h1 : x 1 ≠ 0 := by
    rintro h
    rw [ideal_relation_condition, h, map_zero] at wed_100
    exact not_lt_zero wed_100
  have hy : hypersurface_of_finite_trdeg x - β = (x 0 - β * x 1) / x 1 := by
    rw [hypersurface_of_finite_trdeg]
    field_simp
  have hlt : v.valuation F (hypersurface_of_finite_trdeg x - β) < 1 := by
    rw [hy, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr h1)]
    exact wed_100
  have eva_108 : hypersurface_of_finite_trdeg x - β ≠ 0 := by
    rw [hy]
    exact div_ne_zero (sub_ne_zero.mpr h0) h1
  simp only [exceptional_coordinate_places, ne_eq, h1, h0, not_false_eq_true, and_self, ↓reduceIte,
    Finset.mem_filter, mem_valuation_support_iff eva_108]
  exact ⟨hlt.ne, hlt⟩

theorem height_one_prime_condition_1 : number_field_reduction_condition_3 := by
  intro F _ _ x β N
  classical
  refine ⟨(Finset.range N).biUnion fun m ↦ exceptional_coordinate_places β (x m), ?_, ?_⟩
  · induction N with
    | zero => simp [finite_prime_weight]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
      have hu := ideal_bound_union_le (exceptional_coordinate_places β (x N))
        ((Finset.range N).biUnion fun m ↦ exceptional_coordinate_places β (x m))
      have hN := finite_prime_weight_le_pair_height β (x N)
      push_cast
      linarith
  · intro v wed_100 m hm h0 h_loc_14297
    exact wed_100 (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, mem_prime_set_of_ideal_relation h0 h_loc_14297⟩)

end Corollaries_1.NumberFieldPolynomials_4
