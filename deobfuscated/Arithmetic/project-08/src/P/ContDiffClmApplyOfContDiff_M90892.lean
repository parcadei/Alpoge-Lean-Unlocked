import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace valued_field_polynomial_property

open Polynomial

section Digits

variable {k R : Type} [Field k] [CommRing R] (ι : k →+* R) (ϖ : R)
  (hd : ∀ x : R, ∃ c : k, ϖ ∣ x - ι c)

def filtered_sign_index (x : R) : k := (hd x).choose

theorem uniformizer_dvd_sub_digit (x : R) : ϖ ∣ x - ι (filtered_sign_index ι ϖ hd x) := (hd x).choose_spec

def con_101 (x : R) : R := (uniformizer_dvd_sub_digit ι ϖ hd x).choose

theorem monic_plane_model_lift_succ (x : R) : x - ι (filtered_sign_index ι ϖ hd x) = ϖ * con_101 ι ϖ hd x :=
  (uniformizer_dvd_sub_digit ι ϖ hd x).choose_spec

def exists_nonzero_coeff_expansion (n : ℕ) (x : R) : k := filtered_sign_index ι ϖ hd ((con_101 ι ϖ hd)^[n] x)

theorem residue_index_of_dvd_sub (hϖ : ¬IsUnit ϖ) {x : R} {a : k} (h : ϖ ∣ x - ι a) :
    filtered_sign_index ι ϖ hd x = a := by
  by_contra eva_108
  have h2 : ϖ ∣ ι (a - filtered_sign_index ι ϖ hd x) := by
    have := dvd_sub (uniformizer_dvd_sub_digit ι ϖ hd x) h
    rw [map_sub]
    convert this using 1
    ring
  exact hϖ (isUnit_of_dvd_unit h2 ((sub_ne_zero.2 (Ne.symm eva_108)).isUnit.map ι))

def specializes_to_endomorphism_polynomial (x : R) : PowerSeries k := PowerSeries.mk fun n => exists_nonzero_coeff_expansion ι ϖ hd n x

theorem matrix_row_evaluation_scale (x : R) (i : ℕ) :
    PowerSeries.coeff i (specializes_to_endomorphism_polynomial ι ϖ hd x) = exists_nonzero_coeff_expansion ι ϖ hd i x :=
  PowerSeries.coeff_mk _ _

theorem exists_dual_tangent_expansion (n : ℕ) (x : R) :
    x = (PowerSeries.trunc n (specializes_to_endomorphism_polynomial ι ϖ hd x)).eval₂ ι ϖ + ϖ ^ n * (con_101 ι ϖ hd)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PowerSeries.trunc_succ, eval₂_add, eval₂_monomial, Function.iterate_succ_apply',
      matrix_row_evaluation_scale]
    have := monic_plane_model_lift_succ ι ϖ hd ((con_101 ι ϖ hd)^[n] x)
    unfold exists_nonzero_coeff_expansion
    linear_combination ih + ϖ ^ n * this

variable [IsDomain R]

theorem expansion_coeff_eq_2 (hϖ : ¬IsUnit ϖ) (h_ne_zero_1094 : ϖ ≠ 0) : ∀ (n : ℕ) (x : R) (p : k[X]) (y : R),
    x = p.eval₂ ι ϖ + ϖ ^ n * y → ∀ i < n, exists_nonzero_coeff_expansion ι ϖ hd i x = p.coeff i := by
  intro n
  induction n with
  | zero => intro x p y _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro x p y hx i hi
    have hp : p.eval₂ ι ϖ = ϖ * p.divX.eval₂ ι ϖ + ι (p.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    have h1 : x - ι (p.coeff 0) = ϖ * (p.divX.eval₂ ι ϖ + ϖ ^ n * y) := by
      rw [hx, hp]; ring
    have has_matrix_derivative_at_ratio : filtered_sign_index ι ϖ hd x = p.coeff 0 := residue_index_of_dvd_sub ι ϖ hd hϖ ⟨_, h1⟩
    have hs : con_101 ι ϖ hd x = p.divX.eval₂ ι ϖ + ϖ ^ n * y := by
      apply mul_left_cancel₀ h_ne_zero_1094
      rw [← monic_plane_model_lift_succ, has_matrix_derivative_at_ratio, h1]
    rcases i with _ | i
    · exact has_matrix_derivative_at_ratio
    · have := ih (con_101 ι ϖ hd x) p.divX y hs i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_divX] at this
      unfold exists_nonzero_coeff_expansion
      rw [Function.iterate_succ_apply]
      exact this

variable (hϖ : ¬IsUnit ϖ) (h_ne_zero_1094 : ϖ ≠ 0)
include hϖ h_ne_zero_1094

theorem expansion_constant (c : k) : specializes_to_endomorphism_polynomial ι ϖ hd (ι c) = PowerSeries.C c := by
  ext i
  rw [matrix_row_evaluation_scale,
    expansion_coeff_eq_2 ι ϖ hd hϖ h_ne_zero_1094 (i + 1) (ι c) (Polynomial.C c) 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_C, PowerSeries.coeff_C]

theorem eval_uniformizer_eq_variable : specializes_to_endomorphism_polynomial ι ϖ hd ϖ = PowerSeries.X := by
  ext i
  rw [matrix_row_evaluation_scale, expansion_coeff_eq_2 ι ϖ hd hϖ h_ne_zero_1094 (i + 1) ϖ Polynomial.X 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem endomorphism_polynomial_eval_add (x y : R) :
    specializes_to_endomorphism_polynomial ι ϖ hd (x + y) = specializes_to_endomorphism_polynomial ι ϖ hd x + specializes_to_endomorphism_polynomial ι ϖ hd y := by
  ext i
  have hx := exists_dual_tangent_expansion ι ϖ hd (i + 1) x
  have hy := exists_dual_tangent_expansion ι ϖ hd (i + 1) y
  have := expansion_coeff_eq_2 ι ϖ hd hϖ h_ne_zero_1094 (i + 1) (x + y)
    (PowerSeries.trunc (i + 1) (specializes_to_endomorphism_polynomial ι ϖ hd x) + PowerSeries.trunc (i + 1) (specializes_to_endomorphism_polynomial ι ϖ hd y))
    ((con_101 ι ϖ hd)^[i + 1] x + (con_101 ι ϖ hd)^[i + 1] y)
    (by rw [eval₂_add]; linear_combination hx + hy) i (Nat.lt_succ_self i)
  rw [map_add]
  simp only [matrix_row_evaluation_scale] at this ⊢
  rw [this, Polynomial.coeff_add]
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte, matrix_row_evaluation_scale]

theorem endomorphism_polynomial_eval_mul (x y : R) :
    specializes_to_endomorphism_polynomial ι ϖ hd (x * y) = specializes_to_endomorphism_polynomial ι ϖ hd x * specializes_to_endomorphism_polynomial ι ϖ hd y := by
  ext i
  have hx := exists_dual_tangent_expansion ι ϖ hd (i + 1) x
  have hy := exists_dual_tangent_expansion ι ϖ hd (i + 1) y
  set a := PowerSeries.trunc (i + 1) (specializes_to_endomorphism_polynomial ι ϖ hd x)
  set b := PowerSeries.trunc (i + 1) (specializes_to_endomorphism_polynomial ι ϖ hd y)
  set s := (con_101 ι ϖ hd)^[i + 1] x
  set t := (con_101 ι ϖ hd)^[i + 1] y
  have := expansion_coeff_eq_2 ι ϖ hd hϖ h_ne_zero_1094 (i + 1) (x * y) (a * b)
    (a.eval₂ ι ϖ * t + s * b.eval₂ ι ϖ + ϖ ^ (i + 1) * s * t)
    (by rw [eval₂_mul]; linear_combination y * hx + (a.eval₂ ι ϖ + ϖ ^ (i + 1) * s) * hy)
    i (Nat.lt_succ_self i)
  rw [matrix_row_evaluation_scale, this, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_self i),
    ← Polynomial.coe_mul, Polynomial.coeff_coe]

def J : R →+* PowerSeries k where
  toFun := specializes_to_endomorphism_polynomial ι ϖ hd
  map_one' := by simpa using expansion_constant ι ϖ hd hϖ h_ne_zero_1094 1
  map_mul' := endomorphism_polynomial_eval_mul ι ϖ hd hϖ h_ne_zero_1094
  map_zero' := by simpa using expansion_constant ι ϖ hd hϖ h_ne_zero_1094 0
  map_add' := endomorphism_polynomial_eval_add ι ϖ hd hϖ h_ne_zero_1094

end Digits

end valued_field_polynomial_property

namespace valued_field_polynomial_property

open scoped LaurentSeries

section ideal_growth_bound

variable {k : Type} [Field k]

theorem order_nonneg_of_mem_adjoin (g : PowerSeries k) : 0 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  by_cases hg : g = 0
  · simp [hg]
  · have eva_108 : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    by_contra hlt
    have hlt := not_le.1 hlt
    exact (mt HahnSeries.coeff_order_eq_zero.1 eva_108) (by simp [PowerSeries.coeff_coe, hlt])

theorem one_le_order_of_constant_zero (g : PowerSeries k) (hg : g ≠ 0) (h0 : PowerSeries.coeff 0 g = 0) :
    1 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  have eva_108 : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  rw [HahnSeries.le_order_iff_forall eva_108]
  intro j hj
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have : j = 0 := by omega
    subst this
    simpa using h0

theorem order_add_order_inv (x : k⸨X⸩) (hx : x ≠ 0) : x.order + x⁻¹.order = 0 := by
  rw [← HahnSeries.order_mul hx (inv_ne_zero hx), mul_inv_cancel₀ hx, HahnSeries.order_one]

def finite_place_subring (k : Type) [Field k] : ValuationSubring k⸨X⸩ where
  carrier := {x | 0 ≤ x.order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a = 0
    · simp [h]
    by_cases h' : b = 0
    · simp [h']
    rw [HahnSeries.order_mul h h']
    omega
  one_mem' := by simp [HahnSeries.order_one]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a + b = 0
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_ofPred_eq]
    by_cases h : x = 0
    · simp [h]
    have := order_add_order_inv x h
    omega

theorem mem_finite_place_subring_iff (x : k⸨X⸩) : x ∈ finite_place_subring k ↔ 0 ≤ x.order := Iff.rfl

end ideal_growth_bound

theorem inv_mem_of_is_unit {K : Type} [Field K] {P : ValuationSubring K} {a : P}
    (h : IsUnit a) : (a : K)⁻¹ ∈ P := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : (a : K) * b = 1 := by exact_mod_cast congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact b.2

end valued_field_polynomial_property

namespace valued_field_polynomial_property

open scoped LaurentSeries

theorem algebra_map_laurent_series {k : Type} [Field k] (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

theorem order_algebra_map_nonneg {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (c : k) :
    0 ≤ (j.toRingHom (algebraMap k K c)).order := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [algebra_map_laurent_series, HahnSeries.order_C]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_place_of_laurent_embedding (j : K →ₐ[k] k⸨X⸩) :
    ∃ P ∈ exists_finsupp_finite_place_exponents k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  refine ⟨(finite_place_subring k).comap j.toRingHom, ⟨fun c => ?_, fun y hy => ?_⟩, fun f => Iff.rfl⟩
  · exact order_algebra_map_nonneg j c
  · set c := (j y).coeff 0
    set z := y - algebraMap k K c
    have hz : z ∈ (finite_place_subring k).comap j.toRingHom := sub_mem hy (by
      exact order_algebra_map_nonneg j c)
    refine ⟨c, ?_⟩
    change ((finite_place_subring k).comap j.toRingHom).valuation z < 1
    by_cases h_loc_8439 : z = 0
    · rw [h_loc_8439, map_zero]; exact zero_lt_one
    have h := ((finite_place_subring k).comap j.toRingHom).valuation_lt_one_iff ⟨z, hz⟩
    simp only at h
    refine h.1 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hinv := inv_mem_of_is_unit hu
    simp only [ValuationSubring.mem_comap, mem_finite_place_subring_iff] at hinv hz
    have h_loc_6635 : (j.toRingHom z) ≠ 0 := by simpa using h_loc_8439
    have hc0 : (j.toRingHom z).coeff 0 = 0 := by
      simp [z, c, HahnSeries.coeff_sub, algebra_map_laurent_series, HahnSeries.C_apply]
    have h1 : 1 ≤ (j.toRingHom z).order := by
      rw [HahnSeries.le_order_iff_forall h_loc_6635]
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h2 | h2
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h2 hz)
      · rw [h2]; exact hc0
    have := order_add_order_inv _ h_loc_6635
    rw [map_inv₀] at hinv
    omega

end valued_field_polynomial_property

namespace valued_field_polynomial_property

open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_normalized_laurent_embedding (P : ValuationSubring K) (hP : P ∈ exists_finsupp_finite_place_exponents k K)
    [IsDiscreteValuationRing P] :
    ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  obtain ⟨hk, hres⟩ := hP
  let ι : k →+* P := (algebraMap k K).codRestrict P hk
  obtain ⟨ϖ, hirr⟩ := IsDiscreteValuationRing.exists_irreducible P
  have hϖ : ¬IsUnit ϖ := hirr.not_isUnit
  have h_ne_zero_1094 : ϖ ≠ 0 := hirr.ne_zero
  have hmax : ∀ x : P, x ∈ IsLocalRing.maximalIdeal P ↔ ϖ ∣ x := fun x => by
    rw [hirr.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hd : ∀ x : P, ∃ c : k, ϖ ∣ x - ι c := by
    intro x
    obtain ⟨c, hc⟩ := hres x x.2
    refine ⟨c, (hmax _).1 ((P.valuation_lt_one_iff _).2 ?_)⟩
    simpa [ι] using hc
  let CommutingMultiplicative := J ι ϖ hd hϖ h_ne_zero_1094
  have h_loc_6516 : CommutingMultiplicative ϖ = PowerSeries.X := eval_uniformizer_eq_variable ι ϖ hd hϖ h_ne_zero_1094
  have h_mem_999 : ∀ c, CommutingMultiplicative (ι c) = PowerSeries.C c := expansion_constant ι ϖ hd hϖ h_ne_zero_1094
  have h0 : ∀ x, PowerSeries.coeff 0 (CommutingMultiplicative x) = filtered_sign_index ι ϖ hd x := fun x => by
    show PowerSeries.coeff 0 (specializes_to_endomorphism_polynomial ι ϖ hd x) = _
    rw [matrix_row_evaluation_scale]
    rfl
  have hinj : Function.Injective CommutingMultiplicative := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra eva_108
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible eva_108 hirr
    rw [map_mul, map_pow, h_loc_6516] at hx
    have hc := PowerSeries.coeff_mul_X_pow (CommutingMultiplicative u) n 0
    rw [zero_add, hx, map_zero, h0] at hc
    have h_loc_17015 := uniformizer_dvd_sub_digit ι ϖ hd u
    rw [← hc, map_zero, sub_zero] at h_loc_17015
    exact hϖ (isUnit_of_dvd_unit h_loc_17015 u.isUnit)
  let g : P →+* k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).comp CommutingMultiplicative
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let ad_intertwine_mul_vec : K →+* k⸨X⸩ := IsFractionRing.lift hg
  have h_loc_17545 : ∀ x : P, ad_intertwine_mul_vec (x : K) = g x := fun x => IsFractionRing.lift_algebraMap hg x
  let j : K →ₐ[k] k⸨X⸩ :=
    { ad_intertwine_mul_vec with
      commutes' := fun c => by
        change ad_intertwine_mul_vec ((ι c : P) : K) = _
        rw [h_loc_17545, RingHom.comp_apply, h_mem_999, HahnSeries.ofPowerSeries_C, algebra_map_laurent_series] }
  have hj : ∀ f, j f = ad_intertwine_mul_vec f := fun _ => rfl
  refine ⟨j, ⟨(ϖ : K), ?_⟩, fun f => ⟨fun hf' => ?_, fun hf => ?_⟩⟩
  · rw [hj, h_loc_17545, RingHom.comp_apply, h_loc_6516, HahnSeries.ofPowerSeries_X,
      HahnSeries.order_single one_ne_zero]
  · by_contra hf
    have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hf (h ▸ P.zero_mem)
    have hfi : f⁻¹ ∈ P := (P.mem_or_inv_mem f).resolve_left hf
    let y : P := ⟨f⁻¹, hfi⟩
    have hy0 : y ≠ 0 := fun h => inv_ne_zero eq_zero_of_rat_mul_integral (congrArg Subtype.val h)
    have h_loc_99 : ¬IsUnit y := fun hu => hf (by simpa [y] using inv_mem_of_is_unit hu)
    have hdy : filtered_sign_index ι ϖ hd y = 0 := residue_index_of_dvd_sub ι ϖ hd hϖ (by
      rw [map_zero, sub_zero]
      exact (hmax y).1 ((IsLocalRing.mem_maximalIdeal _).2 h_loc_99))
    have h1 : 1 ≤ (j f⁻¹).order := by
      change 1 ≤ (ad_intertwine_mul_vec ((y : P) : K)).order
      rw [h_loc_17545, RingHom.comp_apply]
      exact one_le_order_of_constant_zero _ (fun h => hy0 (hinj (by rw [h, map_zero]))) (by rw [h0, hdy])
    have := order_add_order_inv (j f) ((map_ne_zero j).2 eq_zero_of_rat_mul_integral)
    rw [← map_inv₀] at this
    omega
  · change 0 ≤ (ad_intertwine_mul_vec ((⟨f, hf⟩ : P) : K)).order
    rw [h_loc_17545, RingHom.comp_apply]
    exact order_nonneg_of_mem_adjoin _

end valued_field_polynomial_property

theorem valued_field_polynomial_property : valuation_rings_and_laurent_series_embeddings := by
  intro k K _ _ _
  exact ⟨fun P hP _ => valued_field_polynomial_property.exists_normalized_laurent_embedding P hP,
    fun j => valued_field_polynomial_property.exists_place_of_laurent_embedding j⟩

end w_arith.SmoothCurve_1
