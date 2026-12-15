import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace dedekind_valuation_bound_1

open PolynomialLinearAlgebra_1 IntermediateField
open scoped LaurentSeries

theorem order_coeff_ne_zero {R : Type} [Zero R] {x : HahnSeries ℤ R} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hx

theorem order_nonneg_iff {R : Type} [Zero R] (x : HahnSeries ℤ R) :
    0 ≤ x.order ↔ ∀ n < 0, x.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hlt
    exact order_coeff_ne_zero hx (h _ hlt)

theorem order_map_inv_1 {F : Type} [Field F] {x : F⸨X⸩} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

section
variable (k k' : Type) [Field k] [Field k'] [Algebra k k']

def map_laurent_coefficients : k⸨X⸩ →ₐ[k] k'⸨X⸩ where
  toFun x := x.map (algebraMap k k')
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    ext n
    have := congrArg (fun s : k'⸨X⸩ => s.coeff n)
      (HahnSeries.map_mul (Γ := ℤ) ((algebraMap k k' : k →+* k') : k →ₙ+* k')
        (x := x) (y := y))
    exact this
  map_zero' := by
    ext
    simp
  map_add' x y := by
    ext
    simp
  commutes' a := by
    ext n
    have h1 : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
      rw [HahnSeries.algebraMap_apply']
      simp
    have h2 : (algebraMap k k'⸨X⸩ a) = HahnSeries.C (algebraMap k k' a) := by
      rw [HahnSeries.algebraMap_apply']
      simp [PowerSeries.algebraMap_apply]
    rw [h1, h2, HahnSeries.map_coeff, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp

theorem laurent_algebra_map_eq_constant_1 (a : k) :
    algebraMap k k'⸨X⸩ a = HahnSeries.C (algebraMap k k' a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply]

theorem coeff_laurent_base_change (x : k⸨X⸩) (n : ℤ) :
    (map_laurent_coefficients k k' x).coeff n = algebraMap k k' (x.coeff n) := rfl

theorem order_map_extension (x : k⸨X⸩) : (map_laurent_coefficients k k' x).order = x.order := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : map_laurent_coefficients k k' x ≠ 0 := by
    intro h
    apply order_coeff_ne_zero hx
    have := congrArg (fun s : k'⸨X⸩ => s.coeff x.order) h
    simpa [coeff_laurent_base_change] using this
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [coeff_laurent_base_change]
    simpa using order_coeff_ne_zero hx
  · by_contra hlt
    push Not at hlt
    have := order_coeff_ne_zero hx'
    rw [coeff_laurent_base_change, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero] at this
    exact this rfl

def polynomial_constant_hom : k' →ₐ[k] k'⸨X⸩ where
  toRingHom := algebraMap k' k'⸨X⸩
  commutes' a := by
    change algebraMap k' k'⸨X⸩ (algebraMap k k' a) = algebraMap k k'⸨X⸩ a
    rw [laurent_algebra_map_eq_constant_1 k' k', laurent_algebra_map_eq_constant_1 k k']
    simp

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K'] [Algebra.IsPushout k K k' K']

def lift (j : K →ₐ[k] k⸨X⸩) : K' →ₐ[k'] k'⸨X⸩ :=
  { (Algebra.pushoutDesc K' ((map_laurent_coefficients k k').comp j) (polynomial_constant_hom k k')
      (fun _ _ => mul_comm _ _)).toRingHom with
    commutes' := fun a => by
      have := Algebra.pushoutDesc_right K' ((map_laurent_coefficients k k').comp j) (polynomial_constant_hom k k')
        (fun _ _ => mul_comm _ _) a
      convert this using 1
      rfl }

theorem map_constant_series (j : K →ₐ[k] k⸨X⸩) (f : K) :
    lift (K' := K') j (algebraMap K K' f) = map_laurent_coefficients k k' (j f) :=
  Algebra.pushoutDesc_left K' ((map_laurent_coefficients k k').comp j) (polynomial_constant_hom k k') _ f

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

omit [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'] in
theorem integral_linear_combination_criterion (j : K →ₐ[k] k⸨X⸩) (J : K' →ₐ[k'] k'⸨X⸩)
    (blo_104 : ∀ f, J (algebraMap K K' f) = map_laurent_coefficients k k' (j f)) {ι : Type}
    (b : Module.Basis ι k k') (s : Finset ι) (c : ι → K)
    (h : 0 ≤ (J (∑ i ∈ s, algebraMap K K' (c i) * algebraMap k' K' (b i))).order) :
    ∀ i ∈ s, 0 ≤ (j (c i)).order := by
  rw [order_nonneg_iff] at h
  have key : ∀ n < 0, ∀ i ∈ s, (j (c i)).coeff n = 0 := by
    intro n hn
    have h1 := h n hn
    have h2 : ∑ i ∈ s, (j (c i)).coeff n • b i = 0 := by
      rw [← h1, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, blo_104, AlgHom.commutes, laurent_algebra_map_eq_constant_1 k' k', HahnSeries.C_apply,
        HahnSeries.coeff_mul_single_zero, coeff_laurent_base_change, Algebra.smul_def]
      simp
    exact linearIndependent_iff'.mp b.linearIndependent s _ h2
  intro i hi
  rw [order_nonneg_iff]
  exact fun n hn => key n hn i hi

theorem valuation_base_change_of_order_one [Algebra.IsPushout k K k' K'] [Algebra.IsAlgebraic k k'] (j : K →ₐ[k] k⸨X⸩)
    (J : K' →ₐ[k'] k'⸨X⸩) (blo_104 : ∀ f, J (algebraMap K K' f) = map_laurent_coefficients k k' (j f)) (z : K)
    (hz : (j z).order = 1) (W : ValuationSubring K')
    (hW : ∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) (f : K') :
    f ∈ W ↔ 0 ≤ (J f).order := by
  have hk : ∀ a : k, algebraMap k K' a ∈ W := by
    intro a
    rw [IsScalarTower.algebraMap_apply k K K', hW, AlgHom.commutes]
    rw [laurent_algebra_map_eq_constant_1 k k, HahnSeries.order_C]
  have hk' : ∀ a : k', algebraMap k' K' a ∈ W := by
    intro a
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := k) a
    let φ : k →+* W :=
      { toFun := fun c => ⟨algebraMap k K' c, hk c⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x y)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x y) }
    have hcomp : (algebraMap W K').comp φ = algebraMap k K' := by
      ext c
      rfl
    have hint : IsIntegral W (algebraMap k' K' a) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def,
        Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, hpa, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  have hle : ∀ f, 0 ≤ (J f).order → f ∈ W := by
    intro f hf
    let b := Module.Basis.ofVectorSpace k k'
    let B := (Algebra.IsPushout.out (R := k) (S := K) (R' := k') (S' := K')).basis b
    have hB : ∀ i, B i = algebraMap k' K' (b i) := fun i => by
      rw [IsBaseChange.basis_apply]
      rfl
    have hf' : f = ∑ i ∈ (B.repr f).support,
        algebraMap K K' (B.repr f i) * algebraMap k' K' (b i) := by
      conv_lhs => rw [← B.linearCombination_repr f]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Algebra.smul_def, hB]
    rw [hf'] at hf ⊢
    have hc := integral_linear_combination_criterion j J blo_104 b _ _ hf
    exact sum_mem fun i hi => mul_mem ((hW _).2 (hc i hi)) (hk' _)
  refine ⟨fun h_mem_1994 => ?_, hle f⟩
  by_contra hneg
  push Not at hneg
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hneg
  have h_loc_7022 : (J (algebraMap K K' z)).order = 1 := by
    rw [blo_104, order_map_extension, hz]
  have h_loc_8439 : J (algebraMap K K' z) ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at h_loc_7022
    exact absurd h_loc_7022 (by norm_num)
  have h_loc_14495 : j z ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hz
    exact absurd hz (by norm_num)
  have h_ne_zero_1153 : J f ≠ 0 := (map_ne_zero J).2 eq_zero_of_rat_mul_integral
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (J f).order = -(n : ℤ) := ⟨(-(J f).order).toNat, by omega⟩
  have hg0 : J (f * algebraMap K K' z ^ n) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero h_ne_zero_1153 (pow_ne_zero _ h_loc_8439)
  have hg : (J (f * algebraMap K K' z ^ n)).order = 0 := by
    rw [map_mul, map_pow, HahnSeries.order_mul h_ne_zero_1153 (pow_ne_zero _ h_loc_8439), HahnSeries.order_pow,
      h_loc_7022, hn]
    simp
  have hgi : (f * algebraMap K K' z ^ n)⁻¹ ∈ W :=
    hle _ (by rw [map_inv₀, order_map_inv_1 hg0, hg, neg_zero])
  have hmem : algebraMap K K' (z ^ n)⁻¹ ∈ W := by
    have : algebraMap K K' (z ^ n)⁻¹ = f * (f * algebraMap K K' z ^ n)⁻¹ := by
      rw [map_inv₀, map_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ eq_zero_of_rat_mul_integral, one_mul]
    rw [this]
    exact mul_mem h_mem_1994 hgi
  rw [hW, map_inv₀, map_pow, order_map_inv_1 (pow_ne_zero _ h_loc_14495), HahnSeries.order_pow, hz] at hmem
  simp at hmem
  omega

end

theorem field_growth_of_pole (hG : ValuationGrowthHypotheses) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (hK : IsFunctionField_1 k K) (j : K →ₐ[k] k⸨X⸩) {φ : K} (hφ : Field.regular_at_laurent_place j φ)
    (h_arg_11675 : (j φ).order < 0) (hφt : Transcendental k φ) (f : K) :
    Field.regular_at_laurent_place j f ↔ f ∈ exists_seq_lift_with_algebraic_extension k φ := by
  have hfin : FiniteDimensional k⟮φ⟯ K := (hG.finite_index_condition_42 k K hK.1).1 φ hφt
  obtain ⟨-, h_loc_17024, h_loc_19293, -, -⟩ := hG.closure k K φ hφt hfin
  have h_loc_15005 := (hG.valuation_submodule_condition_4 k K hK.1 φ hφt).2.1
  have hφc : φ ∈ exists_seq_lift_with_algebraic_extension k φ := by
    show IsIntegral _ φ
    exact isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ}))
  constructor
  · intro hf
    let A : Subring K := (exists_seq_lift_with_algebraic_extension k φ).toSubring
    have : IsDedekindDomain A := h_loc_17024
    have : IsFractionRing A K := by
      refine IsFractionRing.of_field A K fun x => ?_
      obtain ⟨c, hc, hc0, hcx⟩ := h_loc_19293 x
      have h_loc_24499 : c ∈ exists_seq_lift_with_algebraic_extension k φ := by
        show IsIntegral _ c
        exact isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {φ}))
      refine ⟨⟨c * x, hcx⟩, ⟨c, h_loc_24499⟩, ?_⟩
      exact (mul_div_cancel_left₀ x hc0).symm
    refine (hG.dedekind_condition_7 K A ‹_› ‹_›).1 A le_rfl f fun W hW => ?_
    exact hf W (fun a => hW (Subalgebra.algebraMap_mem (exists_seq_lift_with_algebraic_extension k φ) a)) ⟨φ, hW hφc, h_arg_11675⟩
  · intro hf P hP hy
    exact (h_loc_15005 P hP).2 (hφ P hP hy) hf

theorem prime_specialization_of_uniformizer : number_field_abs_of_growth_and_height := by
  intro hG h_loc_9028 k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hgen j hz
  obtain ⟨h_loc_12400, hK', ring_hom_ext_of_surjective_mod⟩ := hG.algebra_condition_7 k K k' K' hK halg hgen
  have := h_loc_12400
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  obtain ⟨z, hz⟩ := hz
  let J : K' →ₐ[k'] k'⸨X⸩ := lift j
  have blo_104 : ∀ f, J (algebraMap K K' f) = map_laurent_coefficients k k' (j f) := map_constant_series j
  have hW : ∀ W : ValuationSubring K', (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) →
      ∀ f, f ∈ W ↔ 0 ≤ (J f).order := fun W hW f => valuation_base_change_of_order_one j J blo_104 z hz W hW f
  have h_loc_8429 : rational_bivariate_degree_condition k K _ := ((hG.algebra_extension_condition k K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨φ, hφ, h_arg_11675⟩ := hG.dedekind_condition_6 k K _ j h_loc_8429 ⟨z, hz⟩
  have hPL := (hG.absolute_value_extension_laws k K _ j h_loc_8429 ⟨z, hz⟩).2
  have hφt : Transcendental k φ := by
    intro h_arg_6528
    obtain ⟨c, hc⟩ := hK.2 φ h_arg_6528
    rw [← hc, AlgHom.commutes, laurent_algebra_map_eq_constant_1 k k, HahnSeries.order_C] at h_arg_11675
    exact lt_irrefl _ h_arg_11675
  have hφ' : Field.regular_at_laurent_place J (algebraMap K K' φ) := by
    intro P hP hy
    obtain ⟨y, h_loc_22316, hy⟩ := hy
    have hQ : ∀ a : k, algebraMap k K a ∈ P.comap (algebraMap K K') := fun a => by
      show algebraMap K K' (algebraMap k K a) ∈ P
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
      exact hP _
    by_cases hex : ∃ y ∈ P.comap (algebraMap K K'), (j y).order < 0
    · exact hφ _ hQ hex
    · push Not at hex
      have hQW : ∀ f, algebraMap K K' f ∈ P ↔ 0 ≤ (j f).order := fun f =>
        ⟨fun h => hex f h, fun h => hPL _ hQ hex f h⟩
      exact absurd ((hW P hQW y).1 h_loc_22316) (not_le.2 hy)
  have h_lt_419 : (J (algebraMap K K' φ)).order < 0 := by
    rw [blo_104, order_map_extension]
    exact h_arg_11675
  have h_loc_4515 : {f | Field.regular_at_laurent_place J f} = (exists_seq_lift_with_algebraic_extension k' (algebraMap K K' φ) : Set K') :=
    Set.ext fun f => field_growth_of_pole hG hK' J hφ' h_lt_419 (ring_hom_ext_of_surjective_mod φ hφt).1 f
  have h_loc_4613 : {f | Field.regular_at_laurent_place j f} = (exists_seq_lift_with_algebraic_extension k φ : Set K) :=
    Set.ext fun f => field_growth_of_pole hG hK j hφ h_arg_11675 hφt f
  have nonvanishing_on_closed_ball_of_frequently := h_loc_9028 k K k' K' hK halg hgen φ hφt
  refine ⟨J, fun f => blo_104 f, ?_, hW⟩
  show Algebra.adjoin k' (J '' {f | Field.regular_at_laurent_place J f}) = Algebra.adjoin k'
    ((fun y : k⸨X⸩ => y.map (algebraMap k k')) ''
      (Algebra.adjoin k (j '' {f | Field.regular_at_laurent_place j f})))
  rw [h_loc_4515, h_loc_4613, nonvanishing_on_closed_ball_of_frequently]
  have e1 : Algebra.adjoin k (j '' (exists_seq_lift_with_algebraic_extension k φ : Set K)) = (exists_seq_lift_with_algebraic_extension k φ).map j := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq]
  have e2 : ∀ T : Set K', Algebra.adjoin k' (J '' (Algebra.adjoin k' T : Set K')) =
      Algebra.adjoin k' (J '' T) := fun T => by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq, AlgHom.map_adjoin]
  rw [e1, e2, Subalgebra.coe_map, Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ => blo_104 x

end dedekind_valuation_bound_1

theorem dedekind_valuation_bound_1 : number_field_abs_of_growth_and_height := by
  exact dedekind_valuation_bound_1.prime_specialization_of_uniformizer

end w_arith.SmoothCurve_1
