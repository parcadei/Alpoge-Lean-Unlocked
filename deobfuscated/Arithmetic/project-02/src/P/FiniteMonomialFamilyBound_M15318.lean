import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace base_hypothesis_1

lemma non_102 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma abs_102 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := non_102 w m
  have hn := non_102 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma map_101 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (theta_coordinate_products t).map f = theta_coordinate_products (f t) := by
  simp [theta_coordinate_products, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma short_vector_bound_eq_one (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma eva_107 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (wed_100 : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have even_theta_relations_of_arithmetic_data : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have h_loc_2374 : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have h_le_5982 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra eva_108
  have h_lt_964 : O.valuation (t : L) < 1 := lt_of_le_of_ne h_le_5982 eva_108
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h_lt_964
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) wed_100
  rw [h_loc_2374, h2] at h3
  exact lt_irrefl _ h3

lemma cub_100 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma app_100 {a ap K C0 B L zero_free_polydisc_iff_ring_bifiltration : ℝ} (hap : ap = max a 0) (h_arg_7990 : 0 ≤ zero_free_polydisc_iff_ring_bifiltration)
    (hps : zero_free_polydisc_iff_ring_bifiltration ≤ K + 3 * L) (h_loc_15676 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (hei_109 : 3 * L - C0 ≤ a * zero_free_polydisc_iff_ring_bifiltration + B) : False := by
  have h_le_1616 : 0 ≤ ap := hap ▸ le_max_right _ _
  have spe_100 : a * zero_free_polydisc_iff_ring_bifiltration ≤ ap * (K + 3 * L) :=
    calc a * zero_free_polydisc_iff_ring_bifiltration ≤ ap * zero_free_polydisc_iff_ring_bifiltration := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) h_arg_7990
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps h_le_1616
  nlinarith


lemma is_algebraic_of_countable_orbit_1 (q : ℚ) : algebraMap ℚ ℚ⸨X⸩ q = HahnSeries.single 0 q := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_apply]

lemma derivative_rat_add_variable (q : ℚ) :
    LaurentSeries.derivative ℚ (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, is_algebraic_of_countable_orbit_1]
  simp only [HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single, HahnSeries.coeff_one]
  rcases lt_trichotomy n 0 with h | h | h
  · have h2 : n + 1 ≠ 1 := by omega
    by_cases h0 : n + 1 = 0
    · simp [h0, h.ne]
    · simp [h0, h2, h.ne]
  · subst h; simp
  · have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 ≠ 1 := by omega
    simp [h1, h2, h.ne']

lemma order_zero_of_constant_coeff_ne_zero {z : ℚ⸨X⸩} (h0 : z.coeff 0 ≠ 0) (hn : ∀ n < 0, z.coeff n = 0) :
    z ≠ 0 ∧ z.order = 0 := by
  have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  refine ⟨hz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  by_contra hlt
  exact hz (HahnSeries.coeff_order_eq_zero.1 (hn _ (lt_of_not_ge hlt)))

lemma rat_constant_order_and_coeff {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q).order = 0 ∧ (algebraMap ℚ ℚ⸨X⸩ q).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q).coeff n = if n = 0 then q else 0 := by
    intro n; rw [is_algebraic_of_countable_orbit_1, HahnSeries.coeff_single]; convert rfl
  have h := order_zero_of_constant_coeff_ne_zero (z := algebraMap ℚ ℚ⸨X⸩ q) (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma rat_add_variable_order_and_coeff {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1 ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).order = 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff n =
      (if n = 0 then q else 0) + if n = 1 then 1 else 0 := by
    intro n
    rw [is_algebraic_of_countable_orbit_1, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    convert rfl
  have h := order_zero_of_constant_coeff_ne_zero (z := algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1)
    (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne, show n ≠ 1 by omega])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma order_zero_mul_coeff_zero {u v : ℚ⸨X⸩} (hu : u ≠ 0) (wed_100 : v ≠ 0) (hu0 : u.order = 0)
    (height_cons_one_le_sum : v.order = 0) :
    u * v ≠ 0 ∧ (u * v).order = 0 ∧ (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  have h : u.leadingCoeff * v.leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hu) (HahnSeries.leadingCoeff_ne_zero.2 wed_100)
  have hc := HahnSeries.coeff_mul_order_add_order u v
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hu0, height_cons_one_le_sum, add_zero] at hc
  exact ⟨mul_ne_zero hu wed_100, by rw [HahnSeries.order_mul_of_ne_zero h, hu0, height_cons_one_le_sum, add_zero], hc⟩

lemma order_zero_div_coeff_zero {u v : ℚ⸨X⸩} (hu : u ≠ 0) (wed_100 : v ≠ 0) (hu0 : u.order = 0)
    (height_cons_one_le_sum : v.order = 0) :
    u / v ≠ 0 ∧ (u / v).order = 0 ∧ (u / v).coeff 0 = u.coeff 0 / v.coeff 0 := by
  have hw : u / v ≠ 0 := div_ne_zero hu wed_100
  have e : u / v * v = u := div_mul_cancel₀ u wed_100
  have ho : (u / v).order = 0 := by
    have h : (u / v).leadingCoeff * v.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hw) (HahnSeries.leadingCoeff_ne_zero.2 wed_100)
    have := HahnSeries.order_mul_of_ne_zero h
    rw [e, hu0, height_cons_one_le_sum, add_zero] at this
    exact this.symm
  have hc := (order_zero_mul_coeff_zero hw wed_100 ho height_cons_one_le_sum).2.2
  rw [e] at hc
  have hv1 : v.coeff 0 ≠ 0 := fun h => wed_100 (HahnSeries.coeff_order_eq_zero.1 (by rw [height_cons_one_le_sum]; exact h))
  refine ⟨hw, ho, ?_⟩
  rw [hc, mul_div_cancel_right₀ _ hv1]

lemma projective_coordinate_of_separable {G : ℚ[X]} (h : G.Separable) (r : ℚ) : indexed_coordinate_family_condition r G := by
  obtain ⟨u, v, huv⟩ := h
  unfold indexed_coordinate_family_condition
  rw [Ideal.mem_span_pair]
  exact ⟨C r * u, C r * v, by rw [mul_assoc, mul_assoc, ← mul_add, huv, mul_one]⟩

lemma local_slope_comparison (e : SlopeComparisonHypotheses) (loc : comparison_map_specialization_condition) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ}
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (hg : rational_bivariate_degree_condition ℚ K g) (hs : ∃ s, (j s).order = 1) (G p : ℚ[X]) (x y : K)
    (a : ℚ) (h_loc_13677 : j x = algebraMap ℚ _ a + HahnSeries.single 1 1) (hy : y ≠ 0)
    (hyx : y ^ 2 = aeval x G) (hG : PointTransferHypotheses 2 G) (hp : p.natDegree ≤ 1) :
    laurent_approximation 1 (regular_away_from_pole_algebra j) (j (aeval x p / y)) := by
  apply loc ℚ K g j hg hs
  intro O hO
  obtain ⟨padic_field_derivation, hD0⟩ := e.leibniz ℚ
  let _ : Algebra K ℚ⸨X⸩ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℚ⸨X⸩ := ⟨fun r k m => by
    change j (r • k) * m = r • (j k * m)
    rw [Genus_1.laurent_series_smul_eq_mul, Algebra.smul_def, map_mul, j.commutes, mul_assoc]⟩
  have hj : ∀ z, algebraMap K ℚ⸨X⸩ z = j z := fun z => rfl
  let D : Derivation ℚ K ℚ⸨X⸩ := padic_field_derivation.compAlgebraMap K
  have hD : ∀ f, D f = LaurentSeries.derivative ℚ (j f) := fun f => hD0 (j f)
  have hsep := (e.reverse ℚ ℚ 2 G hG).1
  obtain ⟨a1, harnack_imaginary_part, evr_100, hb1, u, hu, v, wed_100, -, -, h⟩ := e.radical_valuation_data ℚ K ℚ⸨X⸩ D O 2 G p 1 x y hO
    (by rw [hG.2.2.1]) (by omega) (projective_coordinate_of_separable hG.2.1 1) (projective_coordinate_of_separable hsep 1) hy hyx
  have h' : j (aeval x p / y) = j a1 * LaurentSeries.derivative ℚ (j u) +
      j evr_100 * LaurentSeries.derivative ℚ (j v) := by
    rw [hD, hD, hD, h_loc_13677, derivative_rat_add_variable, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at h
    simpa [hj] using h
  rw [h']
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨a1, harnack_imaginary_part, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨evr_100, hb1, v, wed_100, rfl⟩)

def derivation_of_leibniz {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    Derivation ℤ L L where
  toFun := d
  map_add' := d.map_add
  map_smul' n a := map_zsmul d n a
  map_one_eq_zero' := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    show d 1 = 0
    linear_combination -h
  leibniz' a b := by simp [hd, smul_eq_mul]

lemma valuation_derivation_estimate {R : ℕ} (h_le_6475 : ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (theta_coordinate_products t) →
        valuation_subring_derivation_condition O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → valuation_subring_derivation_condition O D x y (R / y * D x)))
    {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (O : ValuationSubring L)
    (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0) (hyx : y ^ 2 = aeval x (theta_coordinate_products t)) :
    (∃ u ∈ Subfield.closure {x, y}, O.valuation (R * x / y * d x) ≤ O.valuation (d u / u)) ∧
      (O.valuation t = 1 → ∃ u ∈ Subfield.closure {x, y},
        O.valuation (R / y * d x) ≤ O.valuation (d u / u)) :=
  h_le_6475 t L (derivation_of_leibniz d hd) O x y ht hy hyx

lemma alg_hom_map_aeval_int {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] (j : K →ₐ[ℚ] L) (x : K)
    (P : ℤ[X]) : j (aeval x P) = aeval (j x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  refine (Polynomial.hom_eval₂ P (algebraMap ℤ K) j.toRingHom x).trans ?_
  congr 1
  exact RingHom.ext_int _ _

lemma closure_pair_le_regular_closure (e : SlopeComparisonHypotheses) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : rational_bivariate_degree_condition ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) :
    Subfield.closure {j x, j y} ≤ Subfield.closure (regular_away_from_pole_algebra j : Set ℚ⸨X⸩) := by
  have key : ∀ f : K, j f ∈ Subfield.closure (regular_away_from_pole_algebra j : Set ℚ⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (e.card_mul_error_le ℚ K g j hg hs).2.2 f
    have h1 : j c ∈ regular_away_from_pole_algebra j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regular_away_from_pole_algebra j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have e1 : j f = j (c * f) / j c := by
      rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero j).2 hc0)]
    rw [e1]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  rw [Subfield.closure_le]
  rintro z (rfl | rfl)
  · exact key x
  · exact key y

lemma finite_monomial_family_bound (e : SlopeComparisonHypotheses) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : rational_bivariate_degree_condition ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) (η : ℚ⸨X⸩)
    (v : AbsoluteValue ℚ ℝ)
    (h : ∀ O : ValuationSubring ℚ⸨X⸩, (∀ a, algebraMap ℚ ℚ⸨X⸩ a ∈ O ↔ v a ≤ 1) →
      ∃ u ∈ Subfield.closure {j x, j y},
        O.valuation η ≤ O.valuation (LaurentSeries.derivative ℚ u / u)) :
    series_approximation_condition 1 (regular_away_from_pole_algebra j) η v := by
  intro O hO
  obtain ⟨u, hu, hle⟩ := h O hO
  exact ⟨u, closure_pair_le_regular_closure e j hg hs x y hu, by rwa [pow_one]⟩

lemma valuation_rat_lt_one {O : ValuationSubring ℚ⸨X⸩} {v : AbsoluteValue ℚ ℝ}
    (hO : ∀ q, algebraMap ℚ ℚ⸨X⸩ q ∈ O ↔ v q ≤ 1) {q : ℚ} (hq : q ≠ 0) (h : v q < 1) :
    O.valuation (algebraMap ℚ ℚ⸨X⸩ q) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : O.valuation (algebraMap ℚ ℚ⸨X⸩ q⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hc
  have h2 := (hO q⁻¹).1 ((O.valuation_le_one_iff _).1 h1)
  rw [map_inv₀] at h2
  have wed_100 : 0 < v q := v.pos hq
  have := (inv_le_one₀ wed_100).1 h2
  linarith

end base_hypothesis_1

theorem number_field_absolute_value_bound_43 : absolute_height_condition_27 := by
  intro e loc h_arg_4562 law two cof n hn a ha b B hF
  obtain ⟨R, hlo_118, h_le_6475⟩ := e.extension_valuation_estimate
  obtain ⟨c, t₀, hc0, h_loc_18941⟩ := e.extended_norm_bound
  obtain ⟨padic_field_derivation, hD0⟩ := e.leibniz ℚ
  have hg2 : 2 ≤ 2 * n + 1 - n.gcd 4 := by
    have := Nat.gcd_le_left 4 hn
    omega
  set g := 2 * n + 1 - n.gcd 4 with hg
  set ap := max a 0 with hap
  have h_lt_1064 : ap < 1 := max_lt ha one_pos
  have h_le_1616 : 0 ≤ ap := le_max_right _ _
  set K0 : ℝ := Real.log (small g) + Real.log 6 + Real.log n with hK0
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 + Real.log n with analytic_geometry
  have h_lt_936 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K0 + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨s, hsj⟩ : ∃ s : ℕ, s = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ s := ⟨_, rfl⟩
  have h_loc_6798 : s < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have h_le_843 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have exc_101 : t₀ ≤ t := by omega
  have h_loc_6864 : Real.log t = s * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have h_loc_15676 : C0 + ap * K0 + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [h_loc_6864]
    have : (j₁ : ℝ) ≤ s := by rw [hsj]; push_cast; linarith
    nlinarith
  have orbit_height : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow s (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨-, habs, h_loc_1563, h_le_2133⟩ := e.radical_extension t a' h_le_843 rfl
  have h_loc_8926 : (13 : ℚ) ≤ t := by exact_mod_cast h_le_843
  have h_lt_1251 : a' ≠ 0 := by
    rw [ha']
    exact div_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))
  have h_le_2970 : a' - 1 ≠ 0 := fun h => by rw [h, abs_zero] at h_loc_1563; norm_num at h_loc_1563
  obtain ⟨K, _, _, x, y, j, map_polynomial_family_comp, hyx, ⟨h_loc_13677, hyo, hyc, h_ne_zero_1195⟩, exists_weighted_homogeneous_monic_relation, hgen, h_loc_10644⟩ :=
    cof n t a' hn h_le_843 rfl
  have hs1 : ∃ s, (j s).order = 1 := ⟨x - algebraMap ℚ K a', by
    rw [map_sub, h_loc_13677, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyc
    exact h_ne_zero_1195 hyc.symm
  have h_ne_zero_995 : j y ≠ 0 := (map_ne_zero j).2 hy0
  set G : ℚ[X] := (theta_coordinate_products (t : ℤ)).map (Int.castRingHom ℚ) with hG
  have h_loc_2815 : G = theta_coordinate_products (t : ℚ) := by rw [hG, base_hypothesis_1.map_101]; simp
  have h_loc_21843 : PointTransferHypotheses 2 G := by
    rw [h_loc_2815]
    refine (e.radical_extension_eq ℚ (t : ℚ) (by norm_num)).1 ?_
    have h1 : (0 : ℚ) < t := by linarith
    have h2 : (0 : ℚ) < t + 1 := by linarith
    have h3 : (0 : ℚ) < 3 * t - 1 := by linarith
    have h4 : (0 : ℚ) < t - 3 := by linarith
    exact (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne'
  have h_loc_5688 : y ^ 2 = aeval x G := by
    rw [hyx, hG, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  obtain ⟨hA, hlo_168⟩ := e.exists_filtered_section_of_degree_zero ℚ K g j (by omega) hgen hs1
  have h_loc_20130 : (13 : ℤ) ≤ t := by exact_mod_cast h_le_843
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have first_period_eq : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have h_le_2947 : 0 < small g := Nat.factorial_pos _
  have h_loc_4778 : (n : ℤ) * ((small g : ℤ) * M) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (mul_ne_zero (by exact_mod_cast h_le_2947.ne') first_period_eq.ne')
  obtain ⟨S, hS, hS0, h_le_7875⟩ := e.tuple_prime_support ℚ _ h_loc_4778
  have hS' : ∀ w ∉ S, GoodReduction_1 g (regular_away_from_pole_algebra j) w.1 := by
    intro w hw
    obtain ⟨hwn, h_mem_588⟩ := base_hypothesis_1.abs_102 w n _ (hS w hw)
    obtain ⟨eval2_smul_of_is_homogeneous, h_mem_1975⟩ := base_hypothesis_1.abs_102 w (small g) M h_mem_588
    have height_ratio_le : 78 ∣ small g := by
      unfold small
      refine Nat.dvd_factorial (by norm_num) ?_
      calc 78 ≤ 10 ^ 4 := by norm_num
        _ ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small g : ℤ) := by exact_mod_cast height_ratio_le
    have h_loc_12147 := eval2_smul_of_is_homogeneous
    rw [hq] at eval2_smul_of_is_homogeneous
    have h_loc_20323 := (base_hypothesis_1.abs_102 w 78 q eval2_smul_of_is_homogeneous).1
    have h_loc_18032 := base_hypothesis_1.abs_102 w 6 13 (by norm_num at h_loc_20323 ⊢; exact h_loc_20323)
    have mem_base_of_mem_dvr_localizations : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := h_loc_18032.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have h_le_5332 : w (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3)))
        = 1 := by
      have eval_zero_combination_eq_sq : (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3))) =
          ((6 : ℤ) : ℚ) * ((n : ℤ) : ℚ) * ((((t : ℕ) : ℤ) : ℚ) * ((M : ℤ) : ℚ)) := by
        rw [hM]; push_cast; ring
      rw [eval_zero_combination_eq_sq, map_mul, map_mul, map_mul, h_loc_18032.1, hwn, mem_base_of_mem_dvr_localizations, h_mem_1975]; norm_num
    rw [Int.cast_natCast] at h_loc_12147
    exact hlo_168 w h_loc_12147 (h_loc_10644 w h_le_5332)
  have h_loc_2306 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) (regular_away_from_pole_algebra j) S hA hS' 1 one_pos
  set sc : ℚ := (t : ℚ) / (c * n) with aev_102
  have h_le_6229 : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h_loc_4055 : (0 : ℚ) < n := by exact_mod_cast hn
  have hne_108 : sc ≠ 0 := (div_pos (by linarith) (mul_pos h_le_6229 h_loc_4055)).ne'
  set p0 : ℚ[X] := C sc * (X - 1) with hp0
  set θ := j (aeval x (C (R : ℚ)) / y) with hθ
  set θ' := j (aeval x (C (R : ℚ) * X) / y) with h_loc_10794
  set eta_pos := j (aeval x p0 / y) with hlt_103
  have h_loc_4871 : θ = algebraMap ℚ ℚ⸨X⸩ R / j y := by
    rw [hθ, map_div₀, aeval_C, AlgHom.commutes]
  have h_loc_9842 : θ' = algebraMap ℚ ℚ⸨X⸩ R * j x / j y := by
    rw [h_loc_10794, map_div₀, map_mul, aeval_C, aeval_X, map_mul, AlgHom.commutes]
  have h_loc_8763 : eta_pos = algebraMap ℚ ℚ⸨X⸩ sc *
      (algebraMap ℚ ℚ⸨X⸩ (a' - 1) + HahnSeries.single 1 1) / j y := by
    rw [hlt_103, hp0, map_div₀, map_mul, aeval_C, map_sub, aeval_X, map_one, map_mul,
      AlgHom.commutes, map_sub, map_one, h_loc_13677, (algebraMap ℚ ℚ⸨X⸩).map_sub a' 1,
      (algebraMap ℚ ℚ⸨X⸩).map_one]
    ring
  obtain ⟨hR1, h_le_389, h_loc_21996⟩ := base_hypothesis_1.rat_constant_order_and_coeff (q := (R : ℚ)) (by exact_mod_cast hlo_118)
  obtain ⟨hx1, hx2, hx3⟩ := base_hypothesis_1.rat_add_variable_order_and_coeff h_lt_1251
  obtain ⟨coordinate_height_bound_one, hz2, hz3⟩ := base_hypothesis_1.rat_add_variable_order_and_coeff h_le_2970
  obtain ⟨h_ne_zero_630, h_loc_2198, h_le_4633⟩ := base_hypothesis_1.rat_constant_order_and_coeff hne_108
  have h_loc_23885 : θ.coeff 0 = R / map_polynomial_family_comp := by
    rw [h_loc_4871, (base_hypothesis_1.order_zero_div_coeff_zero hR1 h_ne_zero_995 h_le_389 hyo).2.2, h_loc_21996, hyc]
  have h_loc_16490 : θ'.coeff 0 = R * a' / map_polynomial_family_comp := by
    obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := base_hypothesis_1.order_zero_mul_coeff_zero hR1 hx1 h_le_389 hx2
    rw [h_loc_9842, h_loc_13677, (base_hypothesis_1.order_zero_div_coeff_zero m1 h_ne_zero_995 dot_product_singleton_words hyo).2.2, ad_cube_apply_eq_ad_apply, h_loc_21996, hx3, hyc]
  have commute_of_commute_minpoly : eta_pos.coeff 0 = sc * (a' - 1) / map_polynomial_family_comp := by
    obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := base_hypothesis_1.order_zero_mul_coeff_zero h_ne_zero_630 coordinate_height_bound_one h_loc_2198 hz2
    rw [h_loc_8763, (base_hypothesis_1.order_zero_div_coeff_zero m1 h_ne_zero_995 dot_product_singleton_words hyo).2.2, ad_cube_apply_eq_ad_apply, h_le_4633, hz3, hyc]
  have h_ne_zero_695 : eta_pos.coeff 0 ≠ 0 := by
    rw [commute_of_commute_minpoly]; exact div_ne_zero (mul_ne_zero hne_108 h_le_2970) h_ne_zero_1195
  have mat_106 : ∀ p : ℚ[X], p.natDegree ≤ 1 → laurent_approximation 1 (regular_away_from_pole_algebra j) (j (aeval x p / y)) :=
    fun p hp => base_hypothesis_1.local_slope_comparison e loc j hgen hs1 G p x y a' h_loc_13677 hy0 h_loc_5688 h_loc_21843 hp
  have h_loc_12015 : ∀ σ : ℚ →+* ℂ, laurent_embedding_condition_1 1 (regular_away_from_pole_algebra j) eta_pos σ := by
    intro σ
    refine h_arg_4562 ℚ K g G p0 x y a' map_polynomial_family_comp j σ hgen ⟨h_loc_13677, hyo, hyc, h_ne_zero_1195⟩ h_loc_5688 ?_
    have hps : p0.map σ = C ((n : ℂ)⁻¹) * (C ((t : ℂ) / c) * (X - 1)) := by
      rw [hp0, aev_102, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, map_div₀, map_mul, map_natCast, map_natCast, map_natCast,
        ← mul_assoc, ← C_mul]
      congr 2
      ring
    have h_le_3485 : G.map σ = theta_coordinate_products (t : ℂ) := by
      rw [h_loc_2815, base_hypothesis_1.map_101, map_natCast]
    rw [exists_weighted_homogeneous_monic_relation, hps, h_le_3485, law.1 _ _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))]
    have h1 : ‖(n : ℂ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      rw [enorm_inv (by exact_mod_cast hn.ne'), enorm_eq_nnnorm, Complex.nnnorm_natCast,
        ENNReal.coe_natCast]
    have h2 : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    calc _ = 4 * paired_integrals_eq_diagonal (C ((t : ℂ) / c) * (X - 1)) (theta_coordinate_products (t : ℂ)) *
          ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ 2 := by rw [h1]; push_cast; ring
      _ ≤ 1 := by rw [h2, one_pow, mul_one]; exact h_loc_18941 t exc_101
  let exists_continuous_polynomial_divided_difference : ℚ⸨X⸩ →+ ℚ⸨X⸩ := (LaurentSeries.derivative ℚ).toAddMonoidHom
  have h_diff_20 : ∀ u v : ℚ⸨X⸩, exists_continuous_polynomial_divided_difference (u * v) = u * exists_continuous_polynomial_divided_difference v + v * exists_continuous_polynomial_divided_difference u := by
    intro u v
    have := padic_field_derivation.leibniz u v
    rw [hD0, hD0, hD0, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h_loc_20163 : exists_continuous_polynomial_divided_difference (j x) = 1 := by rw [h_loc_13677]; exact base_hypothesis_1.derivative_rat_add_variable a'
  have hint : ∀ v : FinitePlace ℚ, (v a' < 1 → series_approximation_condition 1 (regular_away_from_pole_algebra j) θ v.1) ∧
      series_approximation_condition 1 (regular_away_from_pole_algebra j) θ' v.1 := by
    intro v
    refine ⟨fun wed_100 => base_hypothesis_1.finite_monomial_family_bound e j hgen hs1 x y θ v.1 fun O hO => ?_,
      base_hypothesis_1.finite_monomial_family_bound e j hgen hs1 x y θ' v.1 fun O hO => ?_⟩
    · have hl := (base_hypothesis_1.valuation_derivation_estimate h_le_6475 exists_continuous_polynomial_divided_difference h_diff_20 O (t : ℤ) (j x) (j y) orbit_height h_ne_zero_995
        (by rw [← map_pow, hyx, base_hypothesis_1.alg_hom_map_aeval_int])).2
        (base_hypothesis_1.eva_107 O t h_le_843 a' rfl (base_hypothesis_1.valuation_rat_lt_one hO h_lt_1251 wed_100))
      rw [h_loc_20163, mul_one] at hl
      rw [h_loc_4871, map_natCast]
      exact hl
    · have hl := (base_hypothesis_1.valuation_derivation_estimate h_le_6475 exists_continuous_polynomial_divided_difference h_diff_20 O (t : ℤ) (j x) (j y) orbit_height h_ne_zero_995
        (by rw [← map_pow, hyx, base_hypothesis_1.alg_hom_map_aeval_int])).1
      rw [h_loc_20163, mul_one] at hl
      rw [h_loc_9842, map_natCast]
      exact hl
  have hb := two ℚ (regular_away_from_pole_algebra j) (fun _ => eta_pos) θ θ' map_polynomial_family_comp a' R _ h_ne_zero_1195 hlo_118
    (fun v => ⟨mat_106 p0 (by rw [hp0]; compute_degree!), h_ne_zero_695, fun σ _ => h_loc_12015 σ⟩)
    (mat_106 _ (by compute_degree!)) (mat_106 _ (by compute_degree!)) h_loc_23885 h_loc_16490 hint h_loc_2306
  have h_loc_9397 : eta_pos.coeff 0 * map_polynomial_family_comp = sc * (a' - 1) := by rw [commute_of_commute_minpoly, div_mul_cancel₀ _ h_ne_zero_1195]
  simp only [h_loc_9397, Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr,
    Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique,
    base_hypothesis_1.short_vector_bound_eq_one, Rat.infinitePlace_apply] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h_le_6537 : (13 : ℝ) ≤ t := by exact_mod_cast h_le_843
  have h_le_4149 : (0 : ℝ) < t := by linarith only [h_le_6537]
  have h_loc_20111 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c + Real.log n) ≤
      Real.log ((|sc * (a' - 1)| : ℚ) : ℝ) := by
    have h_loc_9582 : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 h_loc_1563
    have hx : (t : ℝ) / (8 * c * n) ≤ ((|sc * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|sc * (a' - 1)| : ℚ) = sc * |a' - 1| by
        rw [abs_mul, abs_of_pos (by rw [aev_102]; positivity : (0 : ℚ) < sc)]]
      push_cast at h_loc_9582 ⊢
      rw [aev_102]
      push_cast
      calc (t : ℝ) / (8 * c * n) = t / (c * n) * (1 / 8) := by field_simp
        _ ≤ t / (c * n) * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div h_le_4149.ne' (by positivity), Real.log_mul (by positivity) hnR.ne',
      Real.log_mul (by norm_num) hc.ne'] at this
  have h_lt_54 : (0 : ℝ) < small g := by exact_mod_cast h_le_2947
  obtain ⟨h_arg_7817, h_le_4610⟩ := base_hypothesis_1.cub_100 h_le_6537
  have hnn : (((n : ℤ) * ((small g : ℤ) * M) : ℤ) : ℝ) =
      (n : ℝ) * ((small g : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3))) := by
    rw [hM]; push_cast; ring
  have hps : finite_place_set_weight (S : Set (FinitePlace ℚ)) ≤ K0 + 3 * Real.log t := by
    have h := h_le_7875
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnn,
      abs_of_pos (mul_pos hnR (mul_pos h_lt_54 h_arg_7817)), Real.log_mul hnR.ne' (mul_pos h_lt_54 h_arg_7817).ne',
      Real.log_mul h_lt_54.ne' h_arg_7817.ne'] at h
    rw [hK0]; linarith only [h, h_le_4610]
  rw [h_loc_20111, sub_zero] at hb
  exact base_hypothesis_1.app_100 hap hS0 hps h_loc_15676
    (by linarith only [hb, h_le_2133, hlg, analytic_geometry])

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
