module
public import P.ValuationLtOneOfInvNotMem_M18382

public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem valuation_lt_one_of_inv_not_mem (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h


private theorem x_loc_5.valuation_overring_eq_of_discrete {F' : Type} [Field F']
    {A W : ValuationSubring F'} [IsDiscreteValuationRing A] (h : A ≤ W) (hW : W ≠ ⊤) :
    W = A := by
  by_contra eva_108
  obtain ⟨x, hxW, hxA⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h (Ne.symm eva_108))
  apply hW
  rw [eq_top_iff]
  intro y _
  by_cases hyA : y ∈ A
  · exact h hyA
  have hx0 : x ≠ 0 := fun e => hxA (e ▸ A.zero_mem)
  have hy0 : y ≠ 0 := fun e => hyA (e ▸ A.zero_mem)
  have ha : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
  have hb : y⁻¹ ∈ A := (A.mem_or_inv_mem y).resolve_left hyA
  have hamax : (⟨x⁻¹, ha⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, wed_100⟩ := isUnit_iff_exists_inv.1 hu
    apply hxA
    have hv' : x⁻¹ * (v : F') = 1 := congrArg Subtype.val wed_100
    have : x = v := by
      field_simp at hv'
      exact hv'.symm
    rw [this]
    exact v.2
  have analytic_polynomial_condition_of_special_linear : (⟨y⁻¹, hb⟩ : A) ≠ 0 := fun e => inv_ne_zero hy0 (congrArg Subtype.val e)
  have h_loc_1568 : (⟨x⁻¹, ha⟩ : A) ∈ (Ideal.span {(⟨y⁻¹, hb⟩ : A)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hPb, hP⟩
    have hP0 : P ≠ ⊥ := fun e => analytic_polynomial_condition_of_special_linear (by
      have := hPb (Ideal.mem_span_singleton_self _)
      rwa [e, Ideal.mem_bot] at this)
    rw [IsLocalRing.eq_maximalIdeal (hP.isMaximal hP0)]
    exact hamax
  obtain ⟨n, hn⟩ := h_loc_1568
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hc' : (c : F') * y⁻¹ = x⁻¹ ^ n := congrArg Subtype.val hc
  have hy : y = c * x ^ n := by
    rw [inv_pow] at hc'
    field_simp at hc'
    linear_combination (exp := 1) -hc'
  rw [hy]
  exact W.mul_mem _ _ (h c.2) (W.pow_mem hxW n)


private theorem inv_not_mem_of_valuation_lt_one_1 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : O.valuation x < 1) : x⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le]
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).2 h

open Polynomial IntermediateField in
private theorem minpoly_coefficient_valuation_transfer (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_le_5627 : F ≤ M) [FiniteDimensional F (extendScalars h_le_5627)]
    (z : extendScalars h_le_5627) (hI : ∀ i, ((minpoly F z).coeff i : K) ∈ O) (hz : (z : K) ∈ O) :
    ((Algebra.norm F z : F) : K) ∈ O ∧
      ((z : K)⁻¹ ∉ O → ((Algebra.norm F z : F) : K)⁻¹ ∉ O) := by
  have hint : IsIntegral F z := .of_finite F z
  set g := minpoly F z with h_arg_11927
  have hN : Algebra.norm F z = ((-1) ^ g.natDegree * g.coeff 0) ^
      Module.finrank F⟮z⟯ (extendScalars h_le_5627) := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen,
      minpoly_gen, adjoin.powerBasis_dim]
  set k := Module.finrank F⟮z⟯ (extendScalars h_le_5627) with h_arg_1200
  have hcoe : ((Algebra.norm F z : F) : K) = ((-1) ^ g.natDegree * (g.coeff 0 : K)) ^ k := by
    rw [hN]
    push_cast
    rfl
  have hm1 : (-1 : K) ^ g.natDegree ∈ O := pow_mem (neg_mem (one_mem O)) _
  refine ⟨?_, fun hz' => ?_⟩
  · rw [hcoe]
    exact pow_mem (O.mul_mem _ _ hm1 (hI 0)) k
  have h_loc_8439 : (z : K) ≠ 0 := fun h => hz' (by rw [h, inv_zero]; exact O.zero_mem)
  have h_loc_12225 := valuation_lt_one_of_inv_not_mem O h_loc_8439 hz'
  have hg : aeval (z : K) g = 0 := by
    have h2 := congrArg (IntermediateField.val (extendScalars h_le_5627)) (minpoly.aeval F z)
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h2
  have hq : aeval (z : K) g.divX ∈ O := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (by rw [coeff_divX]; exact hI (i + 1)) (pow_mem hz i)
  have hg0 : (g.coeff 0 : K) = -(aeval (z : K) g.divX * z) := by
    have h3 := congrArg (aeval (z : K)) (divX_mul_X_add g)
    rw [map_add, map_mul, aeval_X, aeval_C, hg] at h3
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h3
  have height_cons_one_le_sum : O.valuation (g.coeff 0 : K) < 1 := by
    rw [hg0, Valuation.map_neg, map_mul]
    calc _ ≤ 1 * O.valuation (z : K) := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
      _ < 1 := by rwa [one_mul]
  have hk : k ≠ 0 := Module.finrank_pos.ne'
  have h_loc_8973 : z ≠ 0 := fun h => h_loc_8439 (by rw [h]; rfl)
  have : Module.Free F (extendScalars h_le_5627) := Module.Free.of_divisionRing _ _
  have lie_103 : ((Algebra.norm F z : F) : K) ≠ 0 := fun h =>
    (Algebra.norm_ne_zero_iff.2 h_loc_8973) (Subtype.val_injective (h.trans rfl))
  refine inv_not_mem_of_valuation_lt_one_1 O lie_103 ?_
  rw [hcoe, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  exact pow_lt_one₀ zero_le height_cons_one_le_sum hk


open IntermediateField in
private theorem henselian_comap_finite_extension (hU : valuation_unique_of_henselian_comap)
    (F M : IntermediateField L' K) (O : ValuationSubring K) (h_le_5627 : F ≤ M)
    [IsDiscreteValuationRing (O.comap (algebraMap F K))]
    (h_arg_7099 : HenselianLocalRing (O.comap (algebraMap F K)))
    [FiniteDimensional F (extendScalars h_le_5627)] (z : extendScalars h_le_5627) (hz : (z : K) ∈ O)
    (i : ℕ) :
    ((minpoly F z).coeff i : K) ∈ O := by
  set A := O.comap (algebraMap F K) with h_arg_14139
  let : Algebra A (extendScalars h_le_5627) :=
    ((algebraMap F (extendScalars h_le_5627)).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F (extendScalars h_le_5627) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set W₁ := O.comap (algebraMap (extendScalars h_le_5627) K) with hW₁
  have h_loc_257 : W₁.comap (algebraMap F (extendScalars h_le_5627)) = A := by
    ext x
    rfl
  have hzi : IsIntegral A z := by
    by_contra hni
    have h_le_1228 : IsIntegrallyClosedIn (integralClosure A (extendScalars h_le_5627)).toSubring
        (extendScalars h_le_5627) :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure A (extendScalars h_le_5627)) _)
    obtain ⟨V, h_subset_63, hzV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A (extendScalars h_le_5627)).toSubring) (x := z) hni
    have h_loc_752 : A ≤ V.comap (algebraMap F (extendScalars h_le_5627)) := fun a ha =>
      h_subset_63 (isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))
    have h_ne_50 : V.comap (algebraMap F (extendScalars h_le_5627)) ≠ ⊤ := by
      intro htop
      apply hzV
      have h_le_6571 : ∀ x : F, algebraMap F (extendScalars h_le_5627) x ∈ V := fun x => by
        have : x ∈ V.comap (algebraMap F (extendScalars h_le_5627)) := htop ▸ trivial
        exact this
      let φ : F →+* V := (algebraMap F (extendScalars h_le_5627)).codRestrict V.toSubring h_le_6571
      have hint : IsIntegral F z := .of_finite F z
      have h_mem_1161 : IsIntegral V z := by
        refine ⟨(minpoly F z).map φ, (minpoly.monic hint).map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        exact minpoly.aeval F z
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)
        (K := extendScalars h_le_5627)).1 h_mem_1161
      rw [← hy]
      exact y.2
    have h_le_2823 := x_loc_5.valuation_overring_eq_of_discrete h_loc_752 h_ne_50
    have halg : Algebra.IsAlgebraic F (extendScalars h_le_5627) := Algebra.IsAlgebraic.of_finite _ _
    have h_loc_22534 : HenselianLocalRing (W₁.comap (algebraMap F (extendScalars h_le_5627))) := by
      rw [h_loc_257]
      exact h_arg_7099
    have hWV := hU F (extendScalars h_le_5627) halg W₁ V h_loc_22534 (h_loc_257.trans h_le_2823.symm)
    apply hzV
    rw [← hWV]
    exact hz
  have stable_subspace_of_commuting_span := minpoly.isIntegrallyClosed_eq_field_fractions' F hzi
  rw [stable_subspace_of_commuting_span, Polynomial.coeff_map]
  exact ((minpoly A z).coeff i).2


theorem valuation_extension_condition_valid : valuation_mem_iff_norm_mem_reduction := by
  unfold valuation_mem_iff_norm_mem_reduction valuation_mem_iff_norm_mem
  intro hU L' K _ _ _ F M O h_le_5627 h_loc_6526 h_arg_7099 hfd z
  have hI : ∀ w : IntermediateField.extendScalars h_le_5627, (w : K) ∈ O →
      ∀ i, ((minpoly F w).coeff i : K) ∈ O := fun w hw i =>
    henselian_comap_finite_extension hU F M O h_le_5627 h_arg_7099 w hw i
  constructor
  · intro hz
    exact (minpoly_coefficient_valuation_transfer F M O h_le_5627 z (hI z hz) hz).1
  · intro hN
    by_contra hz
    have h_loc_8439 : z ≠ 0 := fun e => hz (by rw [e]; exact O.zero_mem)
    have hw : ((z⁻¹ : IntermediateField.extendScalars h_le_5627) : K) ∈ O := by
      rw [IntermediateField.coe_inv]
      exact (O.mem_or_inv_mem _).resolve_left hz
    have hw' : ((z⁻¹ : IntermediateField.extendScalars h_le_5627) : K)⁻¹ ∉ O := by
      rw [IntermediateField.coe_inv, inv_inv]
      exact hz
    have h2 := (minpoly_coefficient_valuation_transfer F M O h_le_5627 z⁻¹ (hI _ hw) hw).2 hw'
    apply h2
    have h_loc_3586 : Algebra.norm F z⁻¹ = (Algebra.norm F z)⁻¹ := by
      have : Algebra.norm F z⁻¹ * Algebra.norm F z = 1 := by
        rw [← map_mul, inv_mul_cancel₀ h_loc_8439, map_one]
      exact eq_inv_of_mul_eq_one_left this
    rw [h_loc_3586, IntermediateField.coe_inv, inv_inv]
    exact hN


end w_arith.AbelianHeights_1
