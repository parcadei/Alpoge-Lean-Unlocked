module
public import P.ValuationEqExpNegOfOrderEq_M16539
public import P.HeightOneNormBound_M99019

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

section Count
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem count_span_singleton_eq_place_order {x : L} (hx : x ≠ 0) :
    count L w (spanSingleton (𝓞 L)⁰ x) = placeOrder_1 w x := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ x
  have hd : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hn : n ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have h : spanSingleton (𝓞 L)⁰ (IsLocalization.mk' L n d) =
      spanSingleton (𝓞 L)⁰ ((algebraMap (𝓞 L) L d)⁻¹) * ((Ideal.span {n} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, IsFractionRing.mk'_eq_div, div_eq_mul_inv,
      mul_comm]
  rw [count_well_defined L w (spanSingleton_ne_zero_iff.2 hx) h]
  unfold placeOrder_1
  rw [HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
    WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero, WithZero.log_exp, WithZero.log_exp]
  ring

theorem count_le_place_order {I : FractionalIdeal (𝓞 L)⁰ L} {x : L} (hx : x ∈ I) (hx0 : x ≠ 0) :
    count L w I ≤ placeOrder_1 w x := by
  rw [← count_span_singleton_eq_place_order w hx0]
  exact count_mono L w (spanSingleton_ne_zero_iff.2 hx0) (spanSingleton_le_iff_mem.2 hx)

end Count

section Regular
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {O : Subalgebra (𝓞 L) K}

theorem regular_on_add {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn_1 L O ω₁) (h₂ : RegularOn_1 L O ω₂) :
    RegularOn_1 L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem regular_on_smul {x : K} {ω : ⋀[K]^g Ω[K⁄L]} (hx : x ∈ O) (h : RegularOn_1 L O ω) :
    RegularOn_1 L O (x • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => x * a j, f, fun j => ⟨mul_mem hx (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

end Regular

theorem number_field_prime_condition_holds_2 : ideal_count_le_place_order_of_regular_smul := by
  intro L K _ _ _ _ g ω I hI0 h_arg_4531 w
  classical
  by_contra hcon
  push_neg at hcon
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have h_ne_zero_699 : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have h_loc_16021 : I * W⁻¹ ≠ 0 := mul_ne_zero hI0 (inv_ne_zero h_ne_zero_699)
  have h_loc_23007 : count L w (I * W⁻¹) = count L w I - 1 := by
    rw [count_mul L w hI0 (inv_ne_zero h_ne_zero_699), count_inv, count_self]
    ring
  have hIJ : I ≤ I * W⁻¹ := by
    have h1 : (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ W⁻¹ := by
      simpa using inv_anti_mono h_ne_zero_699 one_ne_zero coeIdeal_le_one
    calc I = I * 1 := (mul_one I).symm
      _ ≤ I * W⁻¹ := mul_right_mono h1
  have eva_108 : I * W⁻¹ ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [h_loc_23007] at this
    omega
  obtain ⟨c', h_arg_9767, h_loc_21971⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ eva_108.symm)
  apply h_loc_21971
  have hmem : c' ∈ (I : Set L) := by
    rw [h_arg_4531]
    intro O eval2_smul_of_is_homogeneous hint
    by_cases hO : ∀ y ∈ W⁻¹, algebraMap L K y ∈ O
    · refine FractionalIdeal.mul_induction_on h_arg_9767 ?_ ?_
      · intro x hx y hy
        have hxI : x ∈ smoothMultipliers_1 L (𝓞 L) ω := by
          rw [← h_arg_4531]
          exact hx
        rw [map_mul, mul_comm, mul_smul]
        exact regular_on_smul (hO y hy) (hxI O eval2_smul_of_is_homogeneous hint)
      · intro a b ha hb
        rw [map_add, add_smul]
        exact regular_on_add ha hb
    · push_neg at hO
      obtain ⟨y, hy, h_mem_1530⟩ := hO
      have h_loc_11385 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
        have key := number_ring_factorization.height_one_norm_bound L w ((valuation_subring_of_subalgebra O eval2_smul_of_is_homogeneous.1).comap (algebraMap L K))
          (fun r => hint r) (fun r hr x hx hrx => h_mem_1530 ?_)
        · exact fun c => key c
        · have hyr := (mem_inv_iff h_ne_zero_699).1 hy (r : L) ((mem_coeIdeal _).2 ⟨r, hr, rfl⟩)
          obtain ⟨s, hs⟩ := (mem_one_iff _).1 hyr
          have : y = (y * r) * x := by rw [mul_assoc, hrx, mul_one]
          rw [this, map_mul, ← hs]
          exact mul_mem (hint s) hx
      obtain ⟨h_mem_1919, h_arg_1016, hreg, hlt⟩ := hcon O eval2_smul_of_is_homogeneous h_loc_11385
      have h_ne_zero_1184 : c' ≠ 0 := fun h => h_loc_21971 (h ▸ zero_mem _)
      have hle := count_le_place_order w h_arg_9767 h_ne_zero_1184
      have hq : algebraMap L K (c' / h_mem_1919) ∈ O := (h_loc_11385 _).2 ((valuation_le_one_iff_of_lies_above w (div_ne_zero h_ne_zero_1184 h_arg_1016)).2
        (by rw [div_eq_mul_inv, place_order_mul_1 _ h_ne_zero_1184 (inv_ne_zero h_arg_1016), place_order_inv_1]; omega))
      have heq : algebraMap L K c' • ω = algebraMap L K (c' / h_mem_1919) • (algebraMap L K h_mem_1919 • ω) := by
        rw [smul_smul, ← map_mul, div_mul_cancel₀ _ h_arg_1016]
      rw [heq]
      exact regular_on_smul hq hreg
  exact hmem

end w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
