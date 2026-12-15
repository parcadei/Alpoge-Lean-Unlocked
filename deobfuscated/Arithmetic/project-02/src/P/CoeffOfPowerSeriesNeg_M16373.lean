import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

theorem coeff_of_power_series_neg {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem constant_coeff_aeval_add_X {k : Type} [Field k] (p : k[X]) (a : k) :
    PowerSeries.constantCoeff (aeval (PowerSeries.C a + PowerSeries.X) p) = p.eval a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

theorem laurent_quotient_coeff {k K : Type} [Field k] [Field K] [Algebra k K] (p : k[X]) (x y : K)
    (a b : k) (j : K →ₐ[k] k⸨X⸩) (h : point_coordinate_condition j x y a b) :
    (∀ n < 0, (j (aeval x p / y)).coeff n = 0) ∧ (j (aeval x p / y)).coeff 0 = p.eval a / b := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set w := (j y).powerSeriesPart with hw
  have hwy : HahnSeries.ofPowerSeries ℤ k w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have hpx : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k (aeval (PowerSeries.C a + PowerSeries.X) p) := by
    rw [← Polynomial.aeval_algHom_apply, hxs]
    generalize PowerSeries.C a + PowerSeries.X = q0
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, map_mul, map_pow]
      congr 1
  have hb' : PowerSeries.constantCoeff w ≠ 0 := hw0 ▸ hb
  have h_le_8739 : j (aeval x p / y) = HahnSeries.ofPowerSeries ℤ k
      (aeval (PowerSeries.C a + PowerSeries.X) p * w⁻¹) := by
    rw [map_div₀, hpx, map_mul, div_eq_mul_inv]
    congr 1
    rw [← hwy]
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hb', map_one]
  refine ⟨fun n hn => h_le_8739 ▸ coeff_of_power_series_neg _ n hn, ?_⟩
  rw [h_le_8739]
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (aeval (PowerSeries.C a + PowerSeries.X) p * w⁻¹) 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    hw0, constant_coeff_aeval_add_X, div_eq_mul_inv]

theorem derivative_add_single_one {k : Type} [Field k] (padic_field_derivation : Derivation k k⸨X⸩ k⸨X⸩)
    (hD0 : ∀ f, padic_field_derivation f = LaurentSeries.derivative k f) (a : k) :
    LaurentSeries.derivative k (algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  rw [← hD0, map_add, padic_field_derivation.map_algebraMap, zero_add, hD0]
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : n + 1 ≠ 1 := by omega
    simp [h1, hn, HahnSeries.coeff_one]

theorem mem_span_derivative_products {k : Type} [Field k] (A : Subalgebra k k⸨X⸩) {α β : k⸨X⸩} (hα : α ∈ A)
    (hβ : β ∈ A) : α * LaurentSeries.derivative k β ∈ Submodule.span A
      (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) := by
  have h : LaurentSeries.derivative k β =
      ∏ i : Fin 1, LaurentSeries.derivative k ((fun _ => (⟨β, hβ⟩ : A)) i).1 := by simp
  rw [h]
  exact Submodule.smul_mem _ (⟨α, hα⟩ : A) (Submodule.subset_span ⟨_, rfl⟩)

theorem exists_valuation_localization {K : Type} [Field K] (B : Subring K) [IsDedekindDomain B]
    (hfr : ∀ f : K, ∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) (m : Ideal B) [m.IsMaximal] :
    ∃ O : ValuationSubring K, B ≤ O.toSubring ∧ ∀ f ∈ O, ∃ s : B, s ∉ m ∧ f * s ∈ B := by
  by_cases hm : m = ⊥
  · refine ⟨⊤, fun _ _ => trivial, fun f _ => ?_⟩
    obtain ⟨c, hc, hc0, hcf⟩ := hfr f
    refine ⟨⟨c, hc⟩, ?_, by rwa [mul_comm]⟩
    rw [hm, Ideal.mem_bot]
    intro h
    exact hc0 (congrArg Subtype.val h)
  · set L := (LocalSubring.ofPrime B m).toSubring
    have : IsDiscreteValuationRing L :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hm L
    have : IsFractionRing L K := by
      refine IsFractionRing.of_field L K fun z => ?_
      obtain ⟨c, hc, hc0, hcz⟩ := hfr z
      refine ⟨⟨c * z, LocalSubring.le_ofPrime B m hcz⟩, ⟨c, LocalSubring.le_ofPrime B m hc⟩, ?_⟩
      change z = c * z / c
      field_simp
    let O : ValuationSubring K :=
      { toSubring := L
        mem_or_inv_mem' := fun f => (ValuationRing.isInteger_or_isInteger L f).imp
          (fun ⟨y, hy⟩ => hy ▸ y.2) (fun ⟨y, hy⟩ => hy ▸ y.2) }
    refine ⟨O, LocalSubring.le_ofPrime B m, fun f hf => ?_⟩
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective m.primeCompl (⟨f, hf⟩ : L)
    have hs := IsLocalization.mk'_spec L r s
    simp only at h
    rw [h] at hs
    have hs' : f * ((s : B) : K) = (r : K) := congrArg Subtype.val hs
    exact ⟨s, s.2, hs' ▸ r.2⟩

theorem number_field_valuation_3 : arithmetic_valuation_condition_15 := by
  intro e generalized_eigenvector_mul rev res k K _ _ _ _ g G p x y a b j hG hH hgen h_loc_14065 hp
  obtain ⟨padic_field_derivation, hD0⟩ := generalized_eigenvector_mul k
  have h_loc_20671 := laurent_quotient_coeff p x y a b j h_loc_14065
  refine ⟨⟨h_loc_20671.1, ?_⟩, h_loc_20671.2⟩
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, h_loc_14065.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨φ, h_loc_5430, h_arg_4036⟩ := e.dedekind_condition_6 k K g j hgen ht
  have h_loc_14387 : φ ∉ (algebraMap k K).range := by
    rintro ⟨c, rfl⟩
    rw [AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, HahnSeries.order_C] at h_arg_4036
    exact lt_irrefl _ h_arg_4036
  obtain ⟨trace_bound_of_entry_bounds, hfd, -⟩ := hgen.2 φ h_loc_14387
  obtain ⟨-, h_loc_17024, h_loc_19293, -⟩ := e.closure k K φ trace_bound_of_entry_bounds hfd
  set B : Subring K := (integralClosure (Algebra.adjoin k {φ}) K).toSubring with h_arg_4920
  have : IsDedekindDomain B := h_loc_17024
  have h_mem_1976 : ∀ f ∈ B, regular_at_laurent_place j f := by
    intro f hf P hk hP
    have h_loc_16527 : φ ∈ P := h_loc_5430 P hk hP
    have hsub : ∀ r ∈ Algebra.adjoin k {φ}, r ∈ P := by
      intro r hr
      refine Algebra.adjoin_induction (fun z hz => ?_) (fun c => hk c)
        (fun _ _ _ _ h1 h2 => P.add_mem _ _ h1 h2) (fun _ _ _ _ h1 h2 => P.mul_mem _ _ h1 h2) hr
      rw [Set.mem_singleton_iff.mp hz]
      exact h_loc_16527
    obtain ⟨q, hqm, h_loc_5649⟩ := (hf : IsIntegral (Algebra.adjoin k {φ}) f)
    let ι := (algebraMap (Algebra.adjoin k {φ}) K).codRestrict P.toSubring fun r => hsub r.1 r.2
    have hcomp : (algebraMap P K).comp ι = algebraMap (Algebra.adjoin k {φ}) K :=
      RingHom.ext fun _ => rfl
    have hint : IsIntegral P f :=
      ⟨q.map ι, hqm.map ι, by rw [Polynomial.eval₂_map, hcomp]; exact h_loc_5649⟩
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hw]
    exact w.2
  have hBA : ∀ f ∈ B, j f ∈ regular_away_from_pole_algebra j := fun f hf =>
    ((e.absolute_value_extension_laws k K g j hgen ht).1 (j f)).2 ⟨f, h_mem_1976 f hf, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ B := fun c =>
    (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k {φ})
      (algebraMap (Algebra.adjoin k {φ}) K (algebraMap k _ c)))
  have hfr : ∀ f : K, ∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B := by
    intro f
    obtain ⟨c, hc, hc0, hcf⟩ := h_loc_19293 f
    exact ⟨c, (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k {φ})
      (algebraMap (Algebra.adjoin k {φ}) K ⟨c, hc⟩)), hc0, hcf⟩
  set A := regular_away_from_pole_algebra j
  set S := Submodule.span A
    (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) with hS
  set η := j (aeval x p / y) with hη
  let I : Ideal B :=
    { carrier := {c | j c * η ∈ S}
      add_mem' := fun {c d} hc hd => by
        simp only [Set.mem_ofPred_eq, Subring.coe_add, map_add, add_mul] at hc hd ⊢
        exact S.add_mem hc hd
      zero_mem' := by simp
      smul_mem' := fun c d hd => by
        show j ((c * d : B) : K) * η ∈ S
        rw [Subring.coe_mul, map_mul, mul_assoc]
        exact S.smul_mem (⟨j c, hBA c c.2⟩ : A) hd }
  suffices h1 : (1 : B) ∈ I by
    have h_loc_21736 : j ((1 : B) : K) * η ∈ S := h1
    simpa using h_loc_21736
  by_contra h1
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal ((Ideal.ne_top_iff_one I).mpr h1)
  obtain ⟨O, h_loc_21923, h_mem_1786⟩ := exists_valuation_localization B hfr m
  have eval2_smul_of_is_homogeneous : ∀ (c : k) (w : k⸨X⸩), algebraMap k k⸨X⸩ c * w = c • w := by
    intro c w
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul]
  let _ : Module K k⸨X⸩ := Module.compHom k⸨X⸩ j.toRingHom
  have : IsScalarTower k K k⸨X⸩ := ⟨fun c f z => by
    show j (c • f) * z = c • (j f * z)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc, eval2_smul_of_is_homogeneous]⟩
  let D : Derivation k K k⸨X⸩ := Derivation.mk' (padic_field_derivation.toLinearMap.comp j.toLinearMap)
    fun f h => by
      show padic_field_derivation (j (f * h)) = j f * padic_field_derivation (j h) + j h * padic_field_derivation (j f)
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hD : ∀ f, D f = LaurentSeries.derivative k (j f) := fun f => by rw [← hD0]; rfl
  have h_loc_5765 : ∀ H : k[X], H.Separable → indexed_coordinate_family_condition (1 : k) H := by
    intro H hH
    obtain ⟨u, v, huv⟩ := hH
    exact Ideal.mem_span_pair.mpr ⟨u, v, by rw [huv, map_one]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply h_loc_14065.2.2.2
    rw [← h_loc_14065.2.2.1, map_zero, HahnSeries.coeff_zero]
  obtain ⟨α, hα, β, hβ, u, hu, v, wed_100, -, -, heq⟩ := res k K k⸨X⸩ D O g G p 1 x y
    (fun c => h_loc_21923 (hk c)) hG.2.2.1.le hp (h_loc_5765 G hG.2.1) (h_loc_5765 _ (rev k K g G hG).1) hy0 hH.2.1
  have heq' : η = j α * LaurentSeries.derivative k (j u) +
      j β * LaurentSeries.derivative k (j v) := by
    have h2 : j (algebraMap k K 1 * aeval x p / y) * D x = j α * D u + j β * D v := heq
    rw [hD, hD, hD, h_loc_14065.1, derivative_add_single_one padic_field_derivation hD0, map_one, one_mul, mul_one] at h2
    exact h2
  obtain ⟨uniform_bound_self_adjoint_integral_matrix, hsa, h_loc_24293⟩ := h_mem_1786 α hα
  obtain ⟨exists_subst_hom_preserving_constant, qua_113, h_le_7586⟩ := h_mem_1786 β hβ
  obtain ⟨exists_injective_matrix_extension, finite_family_of_valuation_bound, huB⟩ := h_mem_1786 u hu
  obtain ⟨sum_mul_map_sub_sum, intermediate_field_valuation_condition_holds_3, h_loc_21411⟩ := h_mem_1786 v wed_100
  have hc : uniform_bound_self_adjoint_integral_matrix * exists_subst_hom_preserving_constant * exists_injective_matrix_extension ^ 2 * sum_mul_map_sub_sum ^ 2 ∈ m.primeCompl :=
    mul_mem (mul_mem (mul_mem hsa qua_113) (pow_mem finite_family_of_valuation_bound 2)) (pow_mem intermediate_field_valuation_condition_holds_3 2)
  apply hc
  apply hIm
  show j ((uniform_bound_self_adjoint_integral_matrix * exists_subst_hom_preserving_constant * exists_injective_matrix_extension ^ 2 * sum_mul_map_sub_sum ^ 2 : B) : K) * η ∈ S
  have h_loc_14607 : LaurentSeries.derivative k (j u * j exists_injective_matrix_extension) =
      j u * LaurentSeries.derivative k (j exists_injective_matrix_extension) + j exists_injective_matrix_extension * LaurentSeries.derivative k (j u) := by
    rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
  have h_loc_17076 : LaurentSeries.derivative k (j v * j sum_mul_map_sub_sum) =
      j v * LaurentSeries.derivative k (j sum_mul_map_sub_sum) + j sum_mul_map_sub_sum * LaurentSeries.derivative k (j v) := by
    rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
  have key : j ((uniform_bound_self_adjoint_integral_matrix * exists_subst_hom_preserving_constant * exists_injective_matrix_extension ^ 2 * sum_mul_map_sub_sum ^ 2 : B) : K) * η =
      j exists_subst_hom_preserving_constant * j sum_mul_map_sub_sum ^ 2 * j (α * uniform_bound_self_adjoint_integral_matrix) * j exists_injective_matrix_extension * LaurentSeries.derivative k (j (u * exists_injective_matrix_extension)) -
        j exists_subst_hom_preserving_constant * j sum_mul_map_sub_sum ^ 2 * j (α * uniform_bound_self_adjoint_integral_matrix) * j (u * exists_injective_matrix_extension) * LaurentSeries.derivative k (j exists_injective_matrix_extension) +
      (j uniform_bound_self_adjoint_integral_matrix * j exists_injective_matrix_extension ^ 2 * j (β * exists_subst_hom_preserving_constant) * j sum_mul_map_sub_sum * LaurentSeries.derivative k (j (v * sum_mul_map_sub_sum)) -
        j uniform_bound_self_adjoint_integral_matrix * j exists_injective_matrix_extension ^ 2 * j (β * exists_subst_hom_preserving_constant) * j (v * sum_mul_map_sub_sum) * LaurentSeries.derivative k (j sum_mul_map_sub_sum)) := by
    rw [heq']
    simp only [Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, h_loc_14607, h_loc_17076]
    ring
  rw [key]
  refine S.add_mem (S.sub_mem ?_ ?_) (S.sub_mem ?_ ?_) <;> apply mem_span_derivative_products <;>
    repeat (first | apply Subalgebra.mul_mem | apply pow_mem)
  all_goals first | exact hBA _ (SetLike.coe_mem _) | exact hBA _ ‹_› |
    exact pow_mem (hBA _ (SetLike.coe_mem _)) 2

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
