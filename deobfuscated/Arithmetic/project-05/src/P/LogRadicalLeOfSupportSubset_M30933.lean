module
public import P.HeightMulLe_M99787

@[expose] public section

namespace Corollaries_1

open NumberField IsDedekindDomain AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

private theorem log_radical_le_of_support_subset {x : F} (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v, (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) → v ∈ U) :
    logarithmicRadical_1 x ≤ finite_prime_weight U := by
  have hs : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    U.finite_toSet.subset fun v wed_100 => hU v wed_100
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨
      v.valuation F (x - 1) ≠ 1), Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ hs.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum _ hs
  unfold logarithmicRadical_1 finite_prime_weight
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => hU v (hs.mem_toFinset.1 wed_100))
    fun _ _ _ => Real.log_natCast_nonneg _

theorem log_radical_le_of_unit_outside {x : F} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, v.valuation F x = 1 ∧ v.valuation F (x - 1) = 1) : logarithmicRadical_1 x ≤ finite_prime_weight T := by
  refine log_radical_le_of_support_subset T fun v wed_100 => ?_
  by_contra h_loc_17048
  obtain ⟨h1, h2⟩ := h v h_loc_17048
  exact wed_100.elim (· h1) (· h2)

theorem three_point_valuation_estimate {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (house_zero_2 : ∀ v ∉ T, v.valuation F x < 1 → v.valuation F x ≤ WithZero.exp (-(p : ℤ)))
    (h_loc_23654 : ∀ v ∉ T, 1 < v.valuation F x → WithZero.exp (r : ℤ) ≤ v.valuation F x)
    (bounded_field_representation_one : ∀ v ∉ T, v.valuation F (x - 1) < 1 → v.valuation F (x - 1) ≤ WithZero.exp (-(q : ℤ))) :
    logarithmicRadical_1 x ≤ finite_prime_weight T + ht x / p + ht x / r + ht (x - 1) / q := by
  classical
  have h_loc_3325 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  set Z := (prime_support x).filter fun v => v ∉ T ∧ v.valuation F x < 1
  set P := (prime_support x).filter fun v => v ∉ T ∧ 1 < v.valuation F x
  set O := (prime_support (x - 1)).filter fun v => v ∉ T ∧ v.valuation F (x - 1) < 1
  have hsub : logarithmicRadical_1 x ≤ finite_prime_weight (T ∪ Z ∪ P ∪ O) := by
    refine log_radical_le_of_support_subset _ fun v wed_100 => ?_
    by_cases h_loc_17048 : v ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h_loc_17048))
    rcases ne_or_eq (v.valuation F x) 1 with h | h
    · rcases h.lt_or_gt with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(mem_valuation_support_iff hx0).2 h.ne, h_loc_17048, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(mem_valuation_support_iff hx0).2 h.ne', h_loc_17048, h⟩))
    · have eva_108 : v.valuation F (x - 1) ≠ 1 := wed_100.resolve_left (not_not.2 h)
      have hle : v.valuation F (x - 1) ≤ 1 :=
        (v.valuation F).map_sub_le h.le (map_one (v.valuation F)).le
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(mem_valuation_support_iff h_loc_3325).2 eva_108, h_loc_17048, lt_of_le_of_ne hle eva_108⟩)
  have int_109 : (p : ℝ) * finite_prime_weight Z ≤ ht x := prime_weight_mul_le_height hx0 Z p fun v wed_100 => by
    obtain ⟨-, h_loc_17048, hlt⟩ := Finset.mem_filter.1 wed_100
    exact house_zero_2 v h_loc_17048 hlt
  have hP : (r : ℝ) * finite_prime_weight P ≤ ht x := by
    rw [← height_axioms_inv]
    refine prime_weight_mul_le_height (inv_ne_zero hx0) P r fun v wed_100 => ?_
    obtain ⟨-, h_loc_17048, hlt⟩ := Finset.mem_filter.1 wed_100
    rw [map_inv₀, WithZero.exp_neg]
    exact inv_anti₀ WithZero.exp_pos (h_loc_23654 v h_loc_17048 hlt)
  have hO : (q : ℝ) * finite_prime_weight O ≤ ht (x - 1) := prime_weight_mul_le_height h_loc_3325 O q fun v wed_100 => by
    obtain ⟨-, h_loc_17048, hlt⟩ := Finset.mem_filter.1 wed_100
    exact bounded_field_representation_one v h_loc_17048 hlt
  have hZ' : finite_prime_weight Z ≤ ht x / p := (le_div_iff₀' (by exact_mod_cast hp)).2 int_109
  have hP' : finite_prime_weight P ≤ ht x / r := (le_div_iff₀' (by exact_mod_cast hr)).2 hP
  have h_loc_12522 : finite_prime_weight O ≤ ht (x - 1) / q := (le_div_iff₀' (by exact_mod_cast hq)).2 hO
  have h1 := ideal_bound_union_le (T ∪ Z ∪ P) O
  have h2 := ideal_bound_union_le (T ∪ Z) P
  have h3 := ideal_bound_union_le T Z
  linarith

end Corollaries_1
