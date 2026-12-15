import P.ValuationOperatorBounds_M03121

noncomputable section

namespace w_arith.LevelSeven_1.Field

open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

namespace integral_specialization_cases

def valuation_over_complex {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) : Prop :=
  Place_1 ℂ v ∧ ∃ t, sum_109 (v t) = 1

def finite_place_curve_condition (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L]
    [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∃ cl : Valuation L Γ → Fin 4 × Fin 7,
    (∀ v ∈ T, (cl v).2 = 0 ∨ sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y (cl v).1)) = (cl v).2) ∧
    ∑ v ∈ T, 84 / encard_ge_of_short_vector (cl v).2 + 168 * Φ.totalDegree < ∑ v ∈ T, 84 * (sum_109 (v (Polynomial.aeval x f))).toNat

theorem valuation_of_unit_differences {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {y : L} (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) :
    ∀ P : Polynomial k, P ≠ 0 → P.natDegree = n → v (Polynomial.aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [Polynomial.aeval_C]; exact hk _ (Polynomial.C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) q0, Polynomial.natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem valuation_of_transcendental_extension {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {t : L} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) :
    ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => valuation_of_unit_differences v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ symmetric_shear_conjugation
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => symmetric_shear_conjugation (Subtype.ext (by simp [e]))
  have abv_100 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := abv_100
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [Polynomial.C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, Polynomial.aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have h7 : v (Polynomial.aeval t Q.divX) ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have h_loc_9582 := h5 (Q.coeff 0) fun z => hd (Polynomial.X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at h_loc_9582
  exact (mul_lt_one_of_lt_of_le h1 h7).ne h_loc_9582

theorem curve_points_nonempty {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : IsCurveFunctionField k L) :
    (poi_100 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (Polynomial.aeval t : Polynomial k →ₐ[k] L).range.toSubring := ⟨t, Polynomial.X, Polynomial.aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * Polynomial.aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨Polynomial.X * P - 1, fun z => by simpa using congrArg (Polynomial.eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨Polynomial.C c, Polynomial.aeval_C t c⟩
  refine ⟨B, h3, fun y hy => valuation_of_transcendental_extension B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem finite_dimensional_change_parameter_1 {F L : Type} [Field F] [Field L] [Algebra F L] (t₀ t : L)
    (h₀ : Transcendental F t₀) (hfd : FiniteDimensional F⟮t₀⟯ L)
    (ht : Transcendental F t) :
    FiniteDimensional F⟮t⟯ L := by
  have h1 : IsAlgebraic F⟮t₀⟯ t := Algebra.IsAlgebraic.isAlgebraic t
  have halg : IsAlgebraic F⟮t⟯ t₀ :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton (R := F) (A := L) (B := L) h₀ ht
      (isAlgebraic_adjoin_iff.mp h1))
  let h_loc_22402 := IntermediateField.restrictScalars F F⟮t⟯⟮t₀⟯
  let h_loc_7651 := IntermediateField.restrictScalars F F⟮t₀⟯⟮t⟯
  let : Algebra F⟮t⟯ h_loc_22402 := F⟮t⟯⟮t₀⟯.algebra
  let : Module F⟮t⟯ h_loc_22402 := Algebra.toModule
  let : SMul F⟮t⟯ h_loc_22402 := Algebra.toSMul
  let : Algebra F⟮t₀⟯ h_loc_7651 := F⟮t₀⟯⟮t⟯.algebra
  let : Module F⟮t₀⟯ h_loc_7651 := Algebra.toModule
  let : SMul F⟮t₀⟯ h_loc_7651 := Algebra.toSMul
  have : FiniteDimensional F⟮t⟯ h_loc_22402 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional h_loc_22402 L := by
    unfold h_loc_22402
    rw [adjoin_simple_comm]
    have : IsScalarTower F⟮t₀⟯ h_loc_7651 L := isScalarTower_mid' F⟮t₀⟯⟮t⟯
    exact .right F⟮t₀⟯ h_loc_7651 L
  have : IsScalarTower F⟮t⟯ h_loc_22402 L := isScalarTower_mid' F⟮t⟯⟮t₀⟯
  exact .trans F⟮t⟯ h_loc_22402 L

theorem exists_integral_closure_aeval {L : Type} [Field L] [Algebra ℂ L] (t : L) (q : Polynomial ℂ) :
    ∃ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q := by
  refine ⟨⟨algebraMap (Algebra.adjoin ℂ {t}) L
    ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
    (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩, ?_⟩
  rfl

theorem eq_one_of_log_order_zero_2 {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  unfold eta_100 at hl
  unfold sum_109 at ho
  rw [dif_neg h0] at hl ho
  rw [← WithZero.coe_unzero h0]
  have : WithZero.unzero h0 = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [this]
  rfl

theorem valuation_complex_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  eq_one_of_log_order_zero_2 (v.ne_zero_iff.2 ((map_ne_zero (algebraMap ℂ L)).2 hc)) (wed_100.1 _) (wed_100.2 c)

theorem valuation_smul_le {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (c : ℂ) (x : L) : v (c • x) ≤ v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Algebra.smul_def, v.map_mul, valuation_complex_eq_one wed_100 hc, one_mul]

theorem aeval_value_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {x : L} (hx : v x ≤ 1) (p : Polynomial ℂ) : v (Polynomial.aeval x p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le (fun i _ => ?_)
  exact (valuation_smul_le wed_100 _ _).trans (by rw [v.map_pow]; exact pow_le_one' hx _)

theorem parameter_le_one_of_aeval_lt {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (t : L) (q : Polynomial ℂ) (hq : 0 < q.natDegree) (h_le_85 : v (Polynomial.aeval t q) < 1) :
    v t ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have exc_101 : v t ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hei_109 : v (∑ i ∈ Finset.range q.natDegree, q.coeff i • t ^ i) < v t ^ q.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ exc_101) (fun i hi => ?_)
    refine (valuation_smul_le wed_100 _ _).trans_lt ?_
    rw [v.map_pow]
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (q.coeff q.natDegree • t ^ q.natDegree) = v t ^ q.natDegree := by
    rw [Algebra.smul_def, v.map_mul, v.map_pow, valuation_complex_eq_one wed_100]
    · rw [one_mul]
    · exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt hq)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, v.map_add_eq_of_lt_right (htop ▸ hei_109),
    htop] at h_le_85
  exact absurd h_le_85 (not_lt.2 (one_lt_pow' h hq.ne').le)

theorem integral_closure_value_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {t : L} (mem_base_of_mem_dvr_localizations : v t ≤ 1) (b : integralClosure (Algebra.adjoin ℂ {t}) L) : v b ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin ℂ {t}, v (a : L) ≤ 1 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact aeval_value_le_one wed_100 mem_base_of_mem_dvr_localizations p
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := (b.2 : IsIntegral _ (b : L))
  by_contra h
  rw [not_le] at h
  have analytic_polynomial_condition_of_special_linear : v b ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hn : p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.Monic.natDegree_eq_zero projection_intertwines_matrix] at hn
    simp [hn] at hp
  have hei_109 : v (∑ i ∈ Finset.range p.natDegree,
      algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff i) * (b : L) ^ i) < v b ^ p.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ analytic_polynomial_condition_of_special_linear) (fun i hi => ?_)
    rw [v.map_mul, v.map_pow]
    refine (mul_le_of_le_one_left' (hA _)).trans_lt ?_
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff p.natDegree) *
      (b : L) ^ p.natDegree) = v b ^ p.natDegree := by
    rw [projection_intertwines_matrix.coeff_natDegree, map_one, one_mul, v.map_pow]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hp
  have := v.map_add_eq_of_lt_right (htop ▸ hei_109)
  rw [hp, htop, v.map_zero] at this
  exact pow_ne_zero _ analytic_polynomial_condition_of_special_linear this.symm

theorem aeval_small_parameter_bound {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) (v : Valuation L Γ)
    (wed_100 : valuation_over_complex v) (h_le_85 : v (Polynomial.aeval t q) < 1) :
    (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) ∧
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧ P ≠ ⊥ ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ b ∈ P := by
  have tan_101 : 0 < q.natDegree := Irreducible.natDegree_pos hq
  have mem_base_of_mem_dvr_localizations := parameter_le_one_of_aeval_lt wed_100.1 t q tan_101 h_le_85
  have hB := integral_closure_value_le_one wed_100.1 mem_base_of_mem_dvr_localizations
  refine ⟨hB, ?_⟩
  obtain ⟨normalized_inverse_data_of_eval, hbq⟩ := exists_integral_closure_aeval t q
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra eva_108
    rw [not_or] at eva_108
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 eva_108.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 eva_108.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro h
    have hm : normalized_inverse_data_of_eval ∈ P := by
      show v (normalized_inverse_data_of_eval : L) < 1
      rw [hbq]
      exact h_le_85
    rw [h, Ideal.mem_bot] at hm
    apply ht
    refine ⟨q, hq.ne_zero, ?_⟩
    rw [← hbq, hm]
    rfl
  · intro b hb
    show v (b : L) < 1
    rw [hb]
    exact h_le_85


theorem integral_closure_adjoin_dedekind {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) :
    IsDedekindDomain (Algebra.adjoin ℂ {t}) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin ℂ {t}) L) ∧
    IsFractionRing (integralClosure (Algebra.adjoin ℂ {t}) L) L ∧
    Module.Finite (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) := by
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have : IsPrincipalIdealRing (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hA : IsDedekindDomain (Algebra.adjoin ℂ {t}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable ℂ⟮t⟯ L := inferInstance
  exact ⟨hA, IsIntegralClosure.isDedekindDomain (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.finite (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _⟩

theorem exists_local_uniformizer {B : Type} [CommRing B] [IsDedekindDomain B] (P : Ideal B)
    [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ p₀ ∈ P, p₀ ≠ 0 ∧ ∀ a : B, a ≠ 0 → ∃ n : ℕ, ∃ c d : B, c ∉ P ∧ d ∉ P ∧ a * d = c * p₀ ^ n := by
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP0 _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨p₀, s₀⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  have hirr : Irreducible (algebraMap B (Localization.AtPrime P) p₀) := by
    have h1 : algebraMap B (Localization.AtPrime P) p₀ =
        ϖ * algebraMap B (Localization.AtPrime P) s₀ := by
      simp only at hs
      rw [← hs, IsLocalization.mk'_spec]
    rw [h1]
    exact (irreducible_mul_isUnit (IsLocalization.map_units _ s₀)).2 hϖ
  refine ⟨p₀, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), ?_⟩
  · by_contra h
    exact hirr.not_isUnit (IsLocalization.map_units _ (⟨p₀, h⟩ : P.primeCompl))
  · intro a ha
    have ha' : algebraMap B (Localization.AtPrime P) a ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 ha
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective P.primeCompl (u : Localization.AtPrime P)
    simp only at hcd
    refine ⟨n, c, d, ?_, d.2, ?_⟩
    · intro hc
      have hu' : IsUnit (IsLocalization.mk' (Localization.AtPrime P) c d) := hcd ▸ u.isUnit
      exact ((IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime P) P c d).1 hu') hc
    · apply hinj
      rw [map_mul, map_mul, map_pow, hu, ← hcd, mul_right_comm, IsLocalization.mk'_spec]

theorem eq_of_log_and_order {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : eta_100 γ = eta_100 δ)
    (ho : sum_109 γ = sum_109 δ) : γ = δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  unfold eta_100 at hl
  unfold sum_109 at ho
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · exact hl
  · exact neg_inj.1 ho

theorem order_zpow {γ : Γ} (hγ : γ ≠ 0) (k : ℤ) : sum_109 (γ ^ k) = k * sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  rw [← WithZero.coe_zpow]
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe, toAdd_zpow]
  show -(k • (ofLex (Multiplicative.toAdd a))).2 = k * -(ofLex (Multiplicative.toAdd a)).2
  rw [Prod.smul_snd, smul_eq_mul, mul_neg]

theorem order_pos_of_log_zero {γ : Γ} (hγ : γ ≠ 0) (h1 : γ < 1) (hl : eta_100 γ = 0) : 0 < sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold eta_100 at hl
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  have h2 : Multiplicative.toAdd a < 0 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
    exact h1
  have h3 := Prod.Lex.lt_iff.1 h2
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero] at h3
  rcases h3 with h3 | ⟨-, h3⟩
  · exact absurd h3 (lt_irrefl _)
  · exact neg_pos.2 h3

theorem order_one_5 : sum_109 (1 : Γ) = 0 := by
  unfold sum_109
  rw [dif_neg one_ne_zero]
  rfl

theorem exists_prime_center {L : Type} [Field L] [Algebra ℂ L] {t : L} {v : Valuation L Γ}
    (hB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) :
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ∈ P ↔ v b < 1 := by
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra eva_108
    rw [not_or] at eva_108
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 eva_108.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 eva_108.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem valuation_comparison_of_center {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (v w : Valuation L Γ) (wed_100 : valuation_over_complex v) (hw : valuation_over_complex w)
    (h_loc_21411 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1)
    (hwB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, w b ≤ 1)
    (hc : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ w b < 1) : v = w := by
  obtain ⟨-, h_loc_16078, h_le_5518, -⟩ := integral_closure_adjoin_dedekind t ht hfd
  obtain ⟨P, hPp, h_mem_1051⟩ := exists_prime_center h_loc_21411
  have h_loc_2631 : ∀ b, b ∈ P ↔ w b < 1 := fun b => (h_mem_1051 b).trans (hc b)
  have hu : ∀ b, b ∉ P → v b = 1 ∧ w b = 1 := fun b hb =>
    ⟨le_antisymm (h_loc_21411 b) (not_lt.1 (fun h => hb ((h_mem_1051 b).2 h))),
      le_antisymm (hwB b) (not_lt.1 (fun h => hb ((h_loc_2631 b).2 h)))⟩
  have hP0 : P ≠ ⊥ := by
    intro hP
    obtain ⟨t₁, ht₁⟩ := wed_100.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) t₁
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [sum_109] at ht₁
    · have hva := (hu a (by rw [hP, Ideal.mem_bot]; exact ha0)).1
      have hvb := (hu b (by rw [hP, Ideal.mem_bot]; exact analytic_polynomial_condition_of_special_linear)).1
      have : v (algebraMap _ L a / algebraMap _ L b) = 1 := by
        rw [map_div₀]
        exact (div_eq_one_iff_eq
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact one_ne_zero)).2
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact hva)
      rw [this, order_one_5] at ht₁
      exact zero_ne_one ht₁
  have : P.IsPrime := hPp
  obtain ⟨p₀, hp₀, h_lt_233, hrep⟩ := exists_local_uniformizer P hP0
  have ten_101 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 →
      ∃ n : ℕ, v b = v p₀ ^ n ∧ w b = w p₀ ^ n := by
    intro b hb
    obtain ⟨n, c, d, hc', hd', h⟩ := hrep b hb
    have h' : (b : L) * d = c * (p₀ : L) ^ n := by
      have := congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h
      push_cast at this
      exact this
    refine ⟨n, ?_, ?_⟩
    · have := congrArg v h'
      rw [v.map_mul, v.map_mul, v.map_pow, (hu d hd').1, (hu c hc').1, mul_one, one_mul] at this
      exact this
    · have := congrArg w h'
      rw [w.map_mul, w.map_mul, w.map_pow, (hu d hd').2, (hu c hc').2, mul_one, one_mul] at this
      exact this
  have h_lt_49 : ∀ x : L, x ≠ 0 → ∃ k : ℤ, v x = v p₀ ^ k ∧ w x = w p₀ ^ k := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) x
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn1, hn2⟩ := ten_101 a ha0
    obtain ⟨m, hm1, par_101⟩ := ten_101 b analytic_polynomial_condition_of_special_linear
    have height_cons_one_le_sum : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast h_lt_233)
    have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast h_lt_233)
    refine ⟨(n : ℤ) - m, ?_, ?_⟩
    · rw [map_div₀, zpow_sub₀ height_cons_one_le_sum, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn1 hm1
    · rw [map_div₀, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn2 par_101
  have height_cons_one_le_sum : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast h_lt_233)
  have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast h_lt_233)
  have finite_criterion_of_specialization : ∀ u : Valuation L Γ, valuation_over_complex u → u (p₀ : L) ≠ 0 → u (p₀ : L) < 1 →
      (∀ x : L, x ≠ 0 → ∃ k : ℤ, u x = u p₀ ^ k) → sum_109 (u p₀) = 1 := by
    intro u hu' h0 h1 hz
    obtain ⟨t₁, ht₁⟩ := hu'.2
    have exc_101 : t₁ ≠ 0 := by
      rintro rfl
      simp [sum_109] at ht₁
    obtain ⟨k, hk⟩ := hz t₁ exc_101
    rw [hk, order_zpow h0] at ht₁
    have hpos := order_pos_of_log_zero h0 h1 (hu'.1.1 _)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht₁ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hg : v (p₀ : L) = w (p₀ : L) := by
    refine eq_of_log_and_order height_cons_one_le_sum hw0 (by rw [wed_100.1.1, hw.1.1]) ?_
    rw [finite_criterion_of_specialization v wed_100 height_cons_one_le_sum ((h_mem_1051 p₀).1 hp₀) (fun x hx => (h_lt_49 x hx).imp fun _ h => h.1),
      finite_criterion_of_specialization w hw hw0 ((h_loc_2631 p₀).1 hp₀) (fun x hx => (h_lt_49 x hx).imp fun _ h => h.2)]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := h_lt_49 x hx
    rw [val_151, valuation_condition_of_analytic_hypotheses, hg]

def integer_lex_embedding : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem value_embedding_monotone_1 : Monotone integer_lex_embedding := by
  intro a b h
  show toLex ((0 : ℝ), Multiplicative.toAdd a) ≤ toLex ((0 : ℝ), Multiplicative.toAdd b)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem log_map_eq_zero (y : WithZero (Multiplicative ℤ)) :
    eta_100 (WithZero.map' integer_lex_embedding y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [eta_100]
  | coe a =>
    rw [WithZero.map'_coe]
    unfold eta_100
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
    rfl

theorem order_coe_multiplicative (a : Multiplicative ℤ) :
    sum_109 (WithZero.map' integer_lex_embedding (a : WithZero (Multiplicative ℤ))) =
      -Multiplicative.toAdd a := by
  rw [WithZero.map'_coe]
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem le_one_iff_order_nonneg {γ : Γ} (hγ : γ ≠ 0) (hl : eta_100 γ = 0) : γ ≤ 1 ↔ 0 ≤ sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold eta_100 at hl
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  show Multiplicative.toAdd a ≤ 0 ↔ _
  rw [Prod.Lex.le_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem lt_one_iff_order_pos {γ : Γ} (hγ : γ ≠ 0) (hl : eta_100 γ = 0) : γ < 1 ↔ 0 < sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold eta_100 at hl
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd a < 0 ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem exists_complex_place_of_prime {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ v : Valuation L Γ, valuation_over_complex v ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 ∧ (v b < 1 ↔ b ∈ P)) ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
        b ∈ P ^ n ↔ (n : ℤ) ≤ sum_109 (v b)) := by
  obtain ⟨-, h_loc_16078, h_le_5518, -⟩ := integral_closure_adjoin_dedekind t ht hfd
  let P' : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    ⟨P, hP, hP0⟩
  let v : Valuation L Γ := (IsDedekindDomain.HeightOneSpectrum.valuation L P').map
    (WithZero.map' integer_lex_embedding) (WithZero.map'_mono value_embedding_monotone_1)
  have hlg : ∀ x, eta_100 (v x) = 0 := fun x => log_map_eq_zero _
  have h_loc_21411 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
      v b = WithZero.map' integer_lex_embedding (P'.intValuation b) := fun b => by
    show WithZero.map' integer_lex_embedding (IsDedekindDomain.HeightOneSpectrum.valuation L P'
      (algebraMap _ L b)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have ten_101 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
      b ∈ P ^ n ↔ (n : ℤ) ≤ sum_109 (v b) := by
    intro b hb n
    have h0 : P'.intValuation b ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero P' b hb
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h0
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P' b n, h_loc_21411, ← ha,
      order_coe_multiplicative, WithZero.exp, WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
    simp only [toAdd_ofAdd]
    omega
  have h_loc_21280 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → v b ≠ 0 := fun b hb =>
    v.ne_zero_iff.2 (by exact_mod_cast hb)
  have hle : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [le_one_iff_order_nonneg (h_loc_21280 b hb) (hlg _)]
      have := (ten_101 b hb 0).1 (by simp)
      exact_mod_cast this
  refine ⟨v, ⟨⟨hlg, fun c => ?_⟩, ?_⟩, fun b => ⟨hle b, ?_⟩, ten_101⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [sum_109]
    · obtain ⟨b₁, hb₁⟩ := exists_integral_closure_aeval t (Polynomial.C c)
      obtain ⟨b₂, hb₂⟩ := exists_integral_closure_aeval t (Polynomial.C c⁻¹)
      rw [Polynomial.aeval_C] at hb₁ hb₂
      have h1 : v (algebraMap ℂ L c) ≤ 1 := hb₁ ▸ hle b₁
      have h2 : v (algebraMap ℂ L c⁻¹) ≤ 1 := hb₂ ▸ hle b₂
      have h3 : v (algebraMap ℂ L c) * v (algebraMap ℂ L c⁻¹) = 1 := by
        rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
      have h4 : v (algebraMap ℂ L c) = 1 :=
        le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)
      rw [h4, order_one_5]
  · obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer L P'
    refine ⟨π, ?_⟩
    show sum_109 (WithZero.map' integer_lex_embedding _) = 1
    rw [hπ, WithZero.exp, order_coe_multiplicative]
    simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [lt_one_iff_order_pos (h_loc_21280 b hb) (hlg _), ← pow_one P, ten_101 b hb 1]
      simp only [Nat.cast_one]
      omega


def ideal_degree {L : Type} [Field L] [Algebra ℂ L] {t : L}
    (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)) : ℕ :=
  letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P)

theorem prime_residue_algebra {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    FiniteDimensional ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  obtain ⟨-, h_loc_16078, -, hfin⟩ := integral_closure_adjoin_dedekind t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have hA : Algebra.FiniteType ℂ (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.FiniteType.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hB : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    Algebra.FiniteType.trans hA (Module.Finite.finiteType _)
  have hQ : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P)
  exact finite_of_finite_type_of_isJacobsonRing ℂ _

set_option maxHeartbeats 800000 in
theorem exists_prime_factorization {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) :
    ∃ Ps : Finset (Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)),
      ∃ e : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) → ℕ,
      (∀ P, P ∈ Ps ↔ P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      (∀ P ∈ Ps, ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ e P ∧ b ∉ P ^ (e P + 1)) ∧
      ∑ P ∈ Ps, e P * ideal_degree P =
        finrank ℂ⟮t⟯ L * q.natDegree := by
  obtain ⟨hDA, h_loc_16078, h_le_5518, hfin⟩ := integral_closure_adjoin_dedekind t ht hfd
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have hAB : Function.Injective
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) :=
    fun x y h => Subtype.ext
      (congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h)
  let add_le_pow_add_succ : Algebra.adjoin ℂ {t} := ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) t) := transcendental_iff_injective.1 ht
  let φ : Polynomial ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ {t} :=
    (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t).symm)
  have h_mem_332 : φ q = add_le_pow_add_succ := rfl
  let is_term_of_coordinate_selection : Ideal (Algebra.adjoin ℂ {t}) := Ideal.span {add_le_pow_add_succ}
  have h_mem_2162 : is_term_of_coordinate_selection = Ideal.map φ (Ideal.span {q}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hmax : is_term_of_coordinate_selection.IsMaximal := h_mem_2162 ▸ Ideal.map_isMaximal_of_equiv φ
  have tan_101 : add_le_pow_add_succ ≠ 0 := fun h => ht ⟨q, hq.ne_zero, congrArg Subtype.val h⟩
  have hp0 : is_term_of_coordinate_selection ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact tan_101
  have hsum := Ideal.sum_ramification_inertia (integralClosure (Algebra.adjoin ℂ {t}) L)
    ℂ⟮t⟯ L hp0
  have h_loc_5107 : finrank ℂ (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) = q.natDegree := by
    rw [← (Ideal.quotientEquivAlg (Ideal.span {q}) is_term_of_coordinate_selection φ h_mem_2162).toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero)
  have h_loc_18040 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
      b = algebraMap _ _ add_le_pow_add_succ := fun b hb => Subtype.ext hb
  have h_loc_237 : Ideal.map
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) is_term_of_coordinate_selection =
        Ideal.span {algebraMap _ _ add_le_pow_add_succ} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap : ∀ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime →
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) →
      is_term_of_coordinate_selection = Ideal.comap (algebraMap _ _) P := by
    intro P hP hq'
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hq' _ rfl
  have hmem : ∀ P,
      P ∈ IsDedekindDomain.primesOverFinset is_term_of_coordinate_selection (integralClosure (Algebra.adjoin ℂ {t}) L) ↔
        P.IsPrime ∧ P ≠ ⊥ ∧ ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
        (b : L) = Polynomial.aeval t q → b ∈ P := by
    intro P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    show P.IsPrime ∧ P.LiesOver is_term_of_coordinate_selection ↔ _
    rw [Ideal.liesOver_iff]
    constructor
    · rintro ⟨hP, hlo⟩
      refine ⟨hP, ?_, ?_⟩
      · rintro rfl
        apply hp0
        rw [hlo]
        exact Ideal.comap_bot_of_injective _ hAB
      · intro b hb
        rw [h_loc_18040 b hb]
        have : add_le_pow_add_succ ∈ Ideal.under (Algebra.adjoin ℂ {t}) P := hlo ▸ Ideal.mem_span_singleton_self add_le_pow_add_succ
        exact this
    · rintro ⟨hP, -, hq'⟩
      exact ⟨hP, hcomap P hP hq'⟩
  have he : ∀ P ∈ IsDedekindDomain.primesOverFinset is_term_of_coordinate_selection (integralClosure (Algebra.adjoin ℂ {t}) L),
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ is_term_of_coordinate_selection.ramificationIdx' P ∧ b ∉ P ^ (is_term_of_coordinate_selection.ramificationIdx' P + 1) := by
    intro P hP b hb
    obtain ⟨hPp, hP0, -⟩ := (hmem P).1 hP
    rw [h_loc_18040 b hb]
    have commuting_matrix_polynomial_relation : ∀ n, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) is_term_of_coordinate_selection ≤ P ^ n ↔ algebraMap _ _ add_le_pow_add_succ ∈ P ^ n :=
      fun n => by rw [h_loc_237, Ideal.span_singleton_le_iff_mem]
    obtain ⟨v, -, -, h_loc_21870⟩ := exists_complex_place_of_prime t ht hfd P hPp hP0
    have analytic_polynomial_condition_of_special_linear :
        algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) add_le_pow_add_succ ≠ 0 :=
      fun h => tan_101 (hAB (h.trans (map_zero _).symm))
    have noe_100 : ∃ n, ∀ k, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) is_term_of_coordinate_selection ≤ P ^ k → k ≤ n :=
      ⟨(sum_109 (v (algebraMap _ (integralClosure (Algebra.adjoin ℂ {t}) L) add_le_pow_add_succ))).toNat, fun k hk => by
        have := (h_loc_21870 _ analytic_polynomial_condition_of_special_linear k).1 ((commuting_matrix_polynomial_relation k).1 hk)
        omega⟩
    refine ⟨(commuting_matrix_polynomial_relation _).1 Ideal.le_pow_ramificationIdx', fun h => ?_⟩
    have h2 := Nat.find_spec noe_100 _ ((commuting_matrix_polynomial_relation _).2 h)
    rw [← Ideal.ramificationIdx'_eq_find noe_100] at h2
    omega
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset is_term_of_coordinate_selection (integralClosure (Algebra.adjoin ℂ {t}) L),
      ideal_degree P = is_term_of_coordinate_selection.inertiaDeg' P * q.natDegree := by
    intro P hP
    let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
    show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = _
    obtain ⟨hPp, hP0, hq'⟩ := (hmem P).1 hP
    have hc := (hcomap P hPp hq').symm
    have : P.IsMaximal := hPp.isMaximal hP0
    let : Field (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) := Ideal.Quotient.field is_term_of_coordinate_selection
    unfold Ideal.inertiaDeg'
    rw [dif_pos hc]
    let : Algebra (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap hc.ge
    let : SMul (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toSMul
    let : Module (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toModule
    let : Algebra ℂ (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) := Algebra.toModule
    have : Module.Free ℂ (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) := Module.Free.of_divisionRing ℂ _
    have : Module.Free (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Module.Free.of_divisionRing _ _
    have : IsScalarTower ℂ (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection)
        (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [← Module.finrank_mul_finrank ℂ (Algebra.adjoin ℂ {t} ⧸ is_term_of_coordinate_selection), h_loc_5107, mul_comm]
  refine ⟨IsDedekindDomain.primesOverFinset is_term_of_coordinate_selection (integralClosure (Algebra.adjoin ℂ {t}) L),
    fun P => is_term_of_coordinate_selection.ramificationIdx' P, hmem, he, ?_⟩
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [hf P hP, mul_assoc]

theorem prime_degree_eq_one {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) : ideal_degree P = 1 := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  have hfin := prime_residue_algebra t ht hfd P hP hP0
  obtain ⟨-, h_loc_16078, -, -⟩ := integral_closure_adjoin_dedekind t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have : Module.Free ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Module.Free.of_divisionRing ℂ _
  have : Algebra.IsIntegral ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.IsIntegral.of_finite ℂ _
  show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = 1
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem exists_finite_places_over_point {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (t : L)
    (ht : Transcendental ℂ t) (a : ℂ) :
    FiniteDimensional ℂ⟮t⟯ L ∧ ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ valuation_over_complex v ∧ v (t - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (sum_109 (v (t - algebraMap ℂ L a))).toNat = finrank ℂ⟮t⟯ L := by
  have hq : Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
  have h_loc_5649 : Polynomial.aeval t (Polynomial.X - Polynomial.C a) = t - algebraMap ℂ L a := by
    simp
  rw [← h_loc_5649]
  obtain ⟨⟨t₀, h₀, h_arg_12340⟩, -⟩ := hL
  have hfd : FiniteDimensional ℂ⟮t⟯ L := finite_dimensional_change_parameter_1 t₀ t h₀ h_arg_12340 ht
  refine ⟨hfd, ?_⟩
  obtain ⟨Ps, e, hPs, he, hsum⟩ := exists_prime_factorization t ht hfd _ hq
  obtain ⟨normalized_inverse_data_of_eval, hbq⟩ := exists_integral_closure_aeval t (Polynomial.X - Polynomial.C a)
  have analytic_polynomial_condition_of_special_linear : normalized_inverse_data_of_eval ≠ 0 := by
    intro h
    apply ht
    refine ⟨_, hq.ne_zero, ?_⟩
    rw [← hbq, h]
    rfl
  have hex := fun P (hP : P ∈ Ps) =>
    exists_complex_place_of_prime t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1
  choose! V hV using hex
  refine ⟨Ps.image V, ?_, ?_⟩
  · intro v
    constructor
    · intro wed_100
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 wed_100
      refine ⟨(hV P hP).1, ?_⟩
      rw [← hbq]
      exact ((hV P hP).2.1 normalized_inverse_data_of_eval).2.2 (((hPs P).1 hP).2.2 normalized_inverse_data_of_eval hbq)
    · rintro ⟨wed_100, h_le_85⟩
      obtain ⟨h_loc_21411, P, hPp, hP0, h_loc_3991, hc⟩ := aeval_small_parameter_bound t ht hfd _ hq v wed_100 h_le_85
      have hP : P ∈ Ps := (hPs P).2 ⟨hPp, hP0, h_loc_3991⟩
      refine Finset.mem_image.2 ⟨P, hP, ?_⟩
      refine valuation_comparison_of_center t ht hfd (V P) v (hV P hP).1 wed_100
        (fun b => ((hV P hP).2.1 b).1) h_loc_21411 ?_
      intro b
      rw [((hV P hP).2.1 b).2, hc b]
  · rw [Finset.sum_image]
    · rw [Polynomial.natDegree_X_sub_C, mul_one] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [prime_degree_eq_one t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1, mul_one]
      obtain ⟨h1, h2⟩ := he P hP normalized_inverse_data_of_eval hbq
      have shifted_commutator_sandwich_eq_zero := ((hV P hP).2.2 normalized_inverse_data_of_eval analytic_polynomial_condition_of_special_linear (e P)).1 h1
      have mul_106 : ¬ ((e P + 1 : ℕ) : ℤ) ≤ sum_109 (V P normalized_inverse_data_of_eval) := fun h =>
        h2 (((hV P hP).2.2 normalized_inverse_data_of_eval analytic_polynomial_condition_of_special_linear (e P + 1)).2 h)
      rw [← hbq]
      omega
    · intro P hP P' hP' h_le_4700
      ext b
      rw [← ((hV P hP).2.1 b).2, ← ((hV P' hP').2.1 b).2, h_le_4700]

theorem eq_one_of_zero_coordinates_1 (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  have : Multiplicative.toAdd a = toLex (0, 0) := by
    apply_fun ofLex
    ext <;> simp [hl, ho]
  rw [← WithZero.coe_one]; congr 1

theorem lt_one_iff_positive_order (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) : γ < 1 ↔ 0 < sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, ← toLex_ofLex (Multiplicative.toAdd a),
      Prod.Lex.toLex_lt_toLex]
  simp [hl]

theorem place_constant_eq_one_1 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : Place_1 ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  eq_one_of_zero_coordinates_1 _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hc) (wed_100.1 _) (wed_100.2 c)

theorem top_specialization_degree_le (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ degreeOf 1 Φ := by
  rw [(homogeneousComponent Φ.totalDegree Φ).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  apply monomial_le_degreeOf
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm

def bivariate_equiv_iterated : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans ((finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1))))

theorem specialization_first_variable : bivariate_equiv_iterated (X 0) = Polynomial.C Polynomial.X := by
  have h : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [bivariate_equiv_iterated, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_left]
  rw [h, finSuccEquiv_X_succ]
  simp [uniqueAlgEquiv_apply]

theorem bivariate_to_poly_second_var : bivariate_equiv_iterated (X 1) = Polynomial.X := by
  simp only [bivariate_equiv_iterated, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]

theorem nat_degree_eq_second_degree (P : MvPolynomial (Fin 2) ℂ) :
    (bivariate_equiv_iterated P).natDegree = degreeOf 1 P := by
  simp only [bivariate_equiv_iterated, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective (AlgEquiv.injective _), natDegree_finSuccEquiv]
  have := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa using this

theorem exists_constant_top_coeff (P : MvPolynomial (Fin 2) ℂ) (h : P.totalDegree ≤ degreeOf 1 P) :
    ∃ c : ℂ, (bivariate_equiv_iterated P).coeff (degreeOf 1 P) = Polynomial.C c := by
  simp only [bivariate_equiv_iterated, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  set Q := finSuccEquiv ℂ 1 (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P)
  by_cases h0 : Q.coeff (degreeOf 1 P) = 0
  · exact ⟨0, by simp [h0]⟩
  have h1 : (Q.coeff (degreeOf 1 P)).totalDegree + degreeOf 1 P ≤
      (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le _ _ h0
  have h2 : (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree ≤ P.totalDegree :=
    totalDegree_rename_le _ _
  have h3 : (Q.coeff (degreeOf 1 P)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h3
  refine ⟨(Q.coeff (degreeOf 1 P)).coeff 0, ?_⟩
  rw [h3]
  simp [uniqueAlgEquiv_apply]

theorem iterated_eval_eq_bivariate_eval {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y (bivariate_equiv_iterated Q) =
      aeval ![x, y] Q := by
  have : (Polynomial.eval₂RingHom (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y).comp
      (bivariate_equiv_iterated : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)) =
      (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := bivariate_equiv_iterated.commutes r
      simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] at h
      simp [h]
    · intro i
      fin_cases i
      · simp [specialization_first_variable]
      · simp [bivariate_to_poly_second_var]
  exact RingHom.congr_fun this Q

theorem irreducible_curve_transcendental_coordinate {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (hirr : Irreducible Φ)
    (hinf : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (x y : L) (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (h0 : aeval ![x, y] Φ = 0) :
    finrank ℂ⟮x⟯ L = Φ.totalDegree := by
  have h_loc_18111 : degreeOf 1 Φ = Φ.totalDegree :=
    le_antisymm (degreeOf_le_totalDegree _ _) (hinf ▸ top_specialization_degree_le Φ)
  set Ψ := bivariate_equiv_iterated Φ with hΨ
  have h_le_4836 : Ψ.natDegree = Φ.totalDegree := by rw [hΨ, nat_degree_eq_second_degree, h_loc_18111]
  obtain ⟨c, hc⟩ := exists_constant_top_coeff Φ h_loc_18111.ge
  have hlc : Ψ.leadingCoeff = Polynomial.C c := by
    rw [Polynomial.leadingCoeff, h_le_4836, ← h_loc_18111]; exact hc
  have h_irred_39 : Irreducible Ψ := (MulEquiv.irreducible_iff bivariate_equiv_iterated).2 hirr
  have hc0 : c ≠ 0 := by
    intro h
    apply h_irred_39.ne_zero
    rw [← Polynomial.leadingCoeff_eq_zero, hlc, h, Polynomial.C_0]
  set h_loc_24029 := Polynomial.C (Polynomial.C c⁻¹) * Ψ with h_mono_7
  have h_monic_17 : h_loc_24029.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1])
  have h_irred_36 : Irreducible h_loc_24029 := (irreducible_isUnit_mul
    (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc0))))).2 h_irred_39
  have hG : Irreducible (h_loc_24029.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (h_monic_17.irreducible_iff_irreducible_map_fraction_map).1 h_irred_36
  set φ := RatFunc.algEquivOfTranscendental x hx
  set P := (h_loc_24029.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingEquiv.toRingHom with hP
  have hPirr : Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.toRingEquiv)).2 hG
  have h_monic_43 : P.Monic := (h_monic_17.map _).map _
  have hPdeg : P.natDegree = Φ.totalDegree := by
    rw [(h_monic_17.map _).natDegree_map, h_monic_17.natDegree_map, h_mono_7,
      Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.2 (inv_ne_zero hc0)), h_le_4836]
  have h_loc_15097 : Polynomial.aeval y P = 0 := by
    have hg : (algebraMap ℂ⟮x⟯ L).comp ((φ.toRingEquiv.toRingHom).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
        (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, φ, RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    rw [hP, Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg, h_mono_7,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hΨ, iterated_eval_eq_bivariate_eval, h0, mul_zero]
  have stable_subspace_of_commuting_span : P = minpoly ℂ⟮x⟯ y := minpoly.eq_of_irreducible_of_monic hPirr h_loc_15097 h_monic_43
  have hint : IsIntegral ℂ⟮x⟯ y := ⟨P, h_monic_43, h_loc_15097⟩
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hxy]; trivial
    have hle := IntermediateField.adjoin_le_subfield ℂ {x, y}
      (K := (IntermediateField.adjoin ℂ⟮x⟯ {y}).toSubfield) ?_ ?_
    · exact hle hz
    · rintro _ ⟨c, rfl⟩
      exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem ⟨algebraMap ℂ L c,
        ℂ⟮x⟯.algebraMap_mem c⟩
    · intro w hw
      rcases hw with h | h
      · rw [h]; exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem (AdjoinSimple.gen ℂ x)
      · rw [Set.mem_singleton_iff.mp h]; exact IntermediateField.subset_adjoin _ _ rfl
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← stable_subspace_of_commuting_span,
    hPdeg]

theorem exists_finite_places_at_infinity (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) :
    ∃ T : Finset (Valuation L Γ), (∀ v, v ∈ T ↔ valuation_over_complex v ∧ v (Polynomial.aeval x f) < 1) ∧
      (∀ v ∈ T, 1 ≤ sum_109 (v (Polynomial.aeval x f))) ∧
      ∑ v ∈ T, (sum_109 (v (Polynomial.aeval x f))).toNat = Φ.totalDegree * f.natDegree := by
  obtain ⟨hL, hx, hxy, h_loc_3015, -⟩ := hP.field
  have hrank : finrank ℂ⟮x⟯ L = Φ.totalDegree :=
    irreducible_curve_transcendental_coordinate Φ hP.minimal_relation_of_independent_eval.1 (hP.inf _ rfl).1 x y hx hxy h_loc_3015
  set definable_polynomial_system := f.map (Int.castRingHom ℂ) with hfC
  have hfx : Polynomial.aeval x f = Polynomial.aeval x definable_polynomial_system := by
    rw [hfC, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hsep : definable_polynomial_system.Separable := by
    have h := hP.cover.1.1.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from RingHom.ext_int _ _] at h
  have eq_zero_of_rat_mul_integral : definable_polynomial_system ≠ 0 := fun h => Polynomial.not_separable_zero (h ▸ hsep)
  have hnd : definable_polynomial_system.roots.Nodup := Polynomial.nodup_roots hsep
  set S := definable_polynomial_system.roots.toFinset with hS
  have hcard : S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hfC,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
  have height_bound_prod : definable_polynomial_system = Polynomial.C definable_polynomial_system.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := definable_polynomial_system) IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hfv : ∀ v : Valuation L Γ, Place_1 ℂ v →
      v (Polynomial.aeval x f) = ∏ a ∈ S, v (x - algebraMap ℂ L a) := by
    intro v wed_100
    rw [hfx, height_bound_prod, map_mul, Polynomial.aeval_C, map_mul,
      place_constant_eq_one_1 v wed_100 _ (Polynomial.leadingCoeff_ne_zero.2 eq_zero_of_rat_mul_integral), one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hA : ∀ a : ℂ, ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ valuation_over_complex v ∧ v (x - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (sum_109 (v (x - algebraMap ℂ L a))).toNat = finrank ℂ⟮x⟯ L :=
    fun a => (exists_finite_places_over_point hL x hx a).2
  choose ConstantSectionPresentation h_loc_2425 using hA
  have bounded_field_representation_one : ∀ a b : ℂ, a ≠ b → ∀ v : Valuation L Γ, Place_1 ℂ v →
      v (x - algebraMap ℂ L a) < 1 → v (x - algebraMap ℂ L b) = 1 := by
    intro a b hab v wed_100 h
    have hc := place_constant_eq_one_1 v wed_100 (a - b) (sub_ne_zero.2 hab)
    have e : x - algebraMap ℂ L b = algebraMap ℂ L (a - b) + (x - algebraMap ℂ L a) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h), hc]
  have h_mem_1766 : ∀ a ∈ S, ∀ v ∈ ConstantSectionPresentation a, v (Polynomial.aeval x f) = v (x - algebraMap ℂ L a) := by
    intro a ha v wed_100
    obtain ⟨h_le_8635, hva⟩ := ((h_loc_2425 a).1 v).1 wed_100
    rw [hfv v h_le_8635.1, ← Finset.mul_prod_erase S _ ha, Finset.prod_eq_one, mul_one]
    intro b hb
    exact bounded_field_representation_one a b (Finset.ne_of_mem_erase hb).symm v h_le_8635.1 hva
  have hmem : ∀ v, v ∈ S.biUnion ConstantSectionPresentation ↔ valuation_over_complex v ∧ v (Polynomial.aeval x f) < 1 := by
    intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, wed_100⟩
      refine ⟨(((h_loc_2425 a).1 v).1 wed_100).1, ?_⟩
      rw [h_mem_1766 a ha v wed_100]
      exact (((h_loc_2425 a).1 v).1 wed_100).2
    · rintro ⟨h_le_8635, hlt⟩
      rw [hfv v h_le_8635.1] at hlt
      by_contra hno
      simp only [not_exists, not_and] at hno
      have h1 : 1 ≤ ∏ a ∈ S, v (x - algebraMap ℂ L a) := Finset.one_le_prod fun a ha =>
        not_lt.1 fun h => hno a ha (((h_loc_2425 a).1 v).2 ⟨h_le_8635, h⟩)
      exact absurd hlt (not_lt.2 h1)
  have hdisj : (S : Set ℂ).PairwiseDisjoint ConstantSectionPresentation := by
    intro a _ b _ eva_108
    refine Finset.disjoint_left.2 fun v wed_100 hv' => ?_
    obtain ⟨h_le_8635, hva⟩ := ((h_loc_2425 a).1 v).1 wed_100
    exact (((h_loc_2425 b).1 v).1 hv').2.ne (bounded_field_representation_one a b eva_108 v h_le_8635.1 hva)
  refine ⟨S.biUnion ConstantSectionPresentation, hmem, fun v wed_100 => ?_, ?_⟩
  · obtain ⟨h_le_8635, hlt⟩ := (hmem v).1 wed_100
    have eva_108 : v (Polynomial.aeval x f) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, hfx]
      exact fun h => hx ⟨definable_polynomial_system, eq_zero_of_rat_mul_integral, h⟩
    have := (lt_one_iff_positive_order _ eva_108 (h_le_8635.1.1 _)).1 hlt
    omega
  · rw [Finset.sum_biUnion hdisj]
    have hq : ∀ a ∈ S, ∑ v ∈ ConstantSectionPresentation a, (sum_109 (v (Polynomial.aeval x f))).toNat =
        finrank ℂ⟮x⟯ L := by
      intro a ha
      rw [← (h_loc_2425 a).2]
      exact Finset.sum_congr rfl fun v wed_100 => by rw [h_mem_1766 a ha v wed_100]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hcard, hrank, mul_comm]

def integer_value_group_element (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_order_embedding_of_level_zero (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) : γ = integer_value_group_element (sum_109 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold eta_100 at hl
  unfold sum_109 integer_value_group_element
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg] at hl ⊢
  congr 1
  rw [← hl]
  rfl

theorem order_value_le_iff (a b : ℤ) : integer_value_group_element a ≤ integer_value_group_element b ↔ b ≤ a := by
  unfold integer_value_group_element
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem order_embedding_mul (a b : ℤ) :
    integer_value_group_element a * integer_value_group_element b = integer_value_group_element (a + b) := by
  unfold integer_value_group_element
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  apply ofLex.injective
  simp
  try ring

theorem order_embedding_zero : integer_value_group_element 0 = 1 := by
  unfold integer_value_group_element
  simp
  rfl

theorem unit_scale_pow (k : ℕ) : integer_value_group_element 1 ^ k = integer_value_group_element k := by
  induction k with
  | zero => simp [order_embedding_zero]
  | succ k ih => rw [pow_succ, ih, order_embedding_mul]; push_cast; rfl

theorem place_eq_embedding_order {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : Place_1 ℂ v)
    (x : L) (hx : x ≠ 0) : v x = integer_value_group_element (sum_109 (v x)) :=
  eq_order_embedding_of_level_zero _ ((Valuation.ne_zero_iff v).mpr hx) (wed_100.1 x)

theorem complex_place_constant_eq_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : Place_1 ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [place_eq_embedding_order v wed_100 _ ((map_ne_zero (algebraMap ℂ L)).mpr hc), wed_100.2 c, order_embedding_zero]

theorem place_complex_constant_le_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (wed_100 : Place_1 ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [complex_place_constant_eq_one v wed_100 c hc]

theorem uniformizer_value {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : Place_1 ℂ v)
    (π : L) (hπ : sum_109 (v π) = 1) : π ≠ 0 ∧ v π = integer_value_group_element 1 := by
  have h0 : π ≠ 0 := by
    rintro rfl
    simp [sum_109] at hπ
  exact ⟨h0, by rw [place_eq_embedding_order v wed_100 π h0, hπ]⟩

theorem value_le_uniformizer_of_lt_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : Place_1 ℂ v)
    (π : L) (hπ : sum_109 (v π) = 1) (x : L) (hx : v x < 1) : v x ≤ v π := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨n, hn⟩ : ∃ n, v x = integer_value_group_element n := ⟨_, place_eq_embedding_order v wed_100 x h0⟩
  rw [(uniformizer_value v wed_100 π hπ).2, hn, order_value_le_iff]
  rw [hn, ← order_embedding_zero] at hx
  have : ¬ n ≤ 0 := fun h => (not_le.mpr hx) ((order_value_le_iff _ _).mpr h)
  omega

theorem exists_uniformizer_pow_le_value {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : Place_1 ℂ v)
    (π : L) (hπ : sum_109 (v π) = 1) (x : L) (hx : x ≠ 0) : ∃ c : ℕ, v π ^ c ≤ v x := by
  obtain ⟨n, hn⟩ : ∃ n, v x = integer_value_group_element n := ⟨_, place_eq_embedding_order v wed_100 x hx⟩
  refine ⟨n.toNat, ?_⟩
  rw [(uniformizer_value v wed_100 π hπ).2, unit_scale_pow, hn, order_value_le_iff]
  omega

theorem uniformizer_pow_antitone {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (wed_100 : Place_1 ℂ v) (π : L) (hπ : sum_109 (v π) = 1) (a b : ℕ) (hab : a ≤ b) :
    v π ^ b ≤ v π ^ a := by
  rw [(uniformizer_value v wed_100 π hπ).2, unit_scale_pow, unit_scale_pow, order_value_le_iff]
  exact_mod_cast hab

theorem uniformizer_lt_one_1 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (wed_100 : Place_1 ℂ v) (π : L) (hπ : sum_109 (v π) = 1) : v π < 1 := by
  rw [(uniformizer_value v wed_100 π hπ).2, ← order_embedding_zero]
  refine lt_of_le_of_ne ((order_value_le_iff _ _).mpr (by norm_num)) (fun e => ?_)
  have := (order_value_le_iff 0 1).mp e.ge
  omega

def complex_place_subalgebra {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : Place_1 ℂ v) :
    Subalgebra ℂ L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := place_complex_constant_le_one v wed_100 c

theorem place_aeval_le_one_1 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (wed_100 : Place_1 ℂ v) (x : L) (hx : v x ≤ 1) (g : Polynomial ℂ) :
    v (Polynomial.aeval x g) ≤ 1 := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : complex_place_subalgebra v wed_100) g).2
  have e : ((Polynomial.aeval (⟨x, hx⟩ : complex_place_subalgebra v wed_100) g : complex_place_subalgebra v wed_100) : L) =
      Polynomial.aeval x g :=
    (Polynomial.aeval_algHom_apply (complex_place_subalgebra v wed_100).val _ g).symm
  rw [← e]
  exact h

def iterated_eval_hom {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) :
    Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.aeval p0).toRingHom y

theorem iterated_eval_hom_constant {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) (g : Polynomial ℂ) :
    iterated_eval_hom p0 y (Polynomial.C g) = Polynomial.aeval p0 g := by
  simp [iterated_eval_hom]

theorem map_iterated_eval {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (p0 y : A) (P : Polynomial (Polynomial ℂ)) :
    φ (iterated_eval_hom p0 y P) = iterated_eval_hom (φ p0) (φ y) P := by
  show φ.toRingHom (Polynomial.eval₂ (Polynomial.aeval p0).toRingHom y P) =
    Polynomial.eval₂ (Polynomial.aeval (φ p0)).toRingHom (φ y) P
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp

theorem valuation_iterated_eval_le_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (wed_100 : Place_1 ℂ v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) (P : Polynomial (Polynomial ℂ)) :
    v (iterated_eval_hom x y P) ≤ 1 := by
  have h := (iterated_eval_hom (⟨x, hx⟩ : complex_place_subalgebra v wed_100) ⟨y, hy⟩ P).2
  have e := map_iterated_eval (complex_place_subalgebra v wed_100).val ⟨x, hx⟩ ⟨y, hy⟩ P
  have e2 : iterated_eval_hom x y P =
      ((iterated_eval_hom (⟨x, hx⟩ : complex_place_subalgebra v wed_100) ⟨y, hy⟩ P : complex_place_subalgebra v wed_100) : L) :=
    e.symm
  rw [e2]
  exact h

theorem iterated_eval_lipschitz {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (wed_100 : Place_1 ℂ v) (p0 x y : L) (hp : v p0 ≤ 1) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : Polynomial (Polynomial ℂ)) :
    v (iterated_eval_hom p0 x P - iterated_eval_hom p0 y P) ≤ v (x - y) := by
  set O := complex_place_subalgebra v wed_100
  let f : Polynomial ℂ →+* O := (Polynomial.aeval (⟨p0, hp⟩ : O)).toRingHom
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : O) ⟨y, hy⟩ (P.map f)
  have e : ∀ z : O, iterated_eval_hom p0 (z : L) P = (((P.map f).eval z : O) : L) := by
    intro z
    have := map_iterated_eval O.val ⟨p0, hp⟩ z P
    rw [← Polynomial.eval₂_eq_eval_map]
    exact this.symm
  have e1 := e ⟨x, hx⟩
  have e2 := e ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, ← Subalgebra.coe_sub, hk, Subalgebra.coe_mul, map_mul]
  exact mul_le_of_le_one_right' k.2

theorem exists_polynomial_uniformizer_approximation {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (wed_100 : Place_1 ℂ v) (π : L) (hπ : sum_109 (v π) = 1)
    (hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1) (N : ℕ) :
    ∀ w, v w ≤ 1 → ∃ U : Polynomial ℂ, v (w - Polynomial.aeval π U) ≤ v π ^ N := by
  obtain ⟨uniformizer_ne_zero_1, -⟩ := uniformizer_value v wed_100 π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr uniformizer_ne_zero_1)
  induction N with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw⟩
  | succ N ih =>
    intro w hw
    obtain ⟨g, hg⟩ := hres w hw
    have hle := value_le_uniformizer_of_lt_one v wed_100 π hπ _ hg
    have h_mem_2161 : π * ((w - algebraMap ℂ L g) / π) = w - algebraMap ℂ L g := by
      field_simp
    have hw' : v ((w - algebraMap ℂ L g) / π) ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, h_mem_2161, mul_one]
      exact hle
    obtain ⟨U, hU⟩ := ih _ hw'
    refine ⟨Polynomial.C g + Polynomial.X * U, ?_⟩
    have e : w - Polynomial.aeval π (Polynomial.C g + Polynomial.X * U) =
        π * ((w - algebraMap ℂ L g) / π - Polynomial.aeval π U) := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, h_mem_2161]
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl hU

theorem derivative_order_lower_bound_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (wed_100 : Place_1 ℂ v) (π : L) (hπ : sum_109 (v π) = 1) :
    ∀ N : ℕ, ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ v π ^ (N + 1) →
      v (Polynomial.aeval π (Polynomial.derivative G)) ≤ v π ^ N := by
  obtain ⟨uniformizer_ne_zero_1, -⟩ := uniformizer_value v wed_100 π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr uniformizer_ne_zero_1)
  have hϖ := uniformizer_lt_one_1 v wed_100 π hπ
  have hint : ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ 1 :=
    fun G => place_aeval_le_one_1 v wed_100 π (le_of_lt hϖ) G
  intro N
  induction N with
  | zero =>
    intro G _
    simpa using hint _
  | succ n ih =>
    intro G hG
    have h_mem_1416 := Polynomial.X_mul_divX_add G
    have exi_115 : Polynomial.aeval π G =
        π * Polynomial.aeval π G.divX + algebraMap ℂ L (G.coeff 0) := by
      conv_lhs => rw [← h_mem_1416]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have has_deriv_at_radial_eval : Polynomial.derivative G =
        G.divX + Polynomial.X * Polynomial.derivative G.divX := by
      conv_lhs => rw [← h_mem_1416]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, one_mul, add_zero]
    have h_loc_10858 : v π ^ (n + 1 + 1) ≤ v π := by
      simpa using uniformizer_pow_antitone v wed_100 π hπ 1 (n + 1 + 1) (by omega)
    have h0 : G.coeff 0 = 0 := by
      by_contra hc
      have e : algebraMap ℂ L (G.coeff 0) =
          Polynomial.aeval π G - π * Polynomial.aeval π G.divX := by
        rw [exi_115]
        ring
      have h1 : v (algebraMap ℂ L (G.coeff 0)) < 1 := by
        rw [e]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (hG.trans h_loc_10858) hϖ) ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hϖ
      rw [complex_place_constant_eq_one v wed_100 _ hc] at h1
      exact lt_irrefl _ h1
    have h1 : v (Polynomial.aeval π G.divX) ≤ v π ^ (n + 1) := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, ← pow_succ']
      have e : π * Polynomial.aeval π G.divX = Polynomial.aeval π G := by
        rw [exi_115, h0, map_zero, add_zero]
      rw [e]
      exact hG
    have h2 := ih G.divX h1
    rw [has_deriv_at_radial_eval, map_add, map_mul, Polynomial.aeval_X]
    refine (v.map_add _ _).trans (max_le h1 ?_)
    rw [map_mul, pow_succ']
    exact mul_le_mul' le_rfl h2

theorem derivation_iterated_eval_chain_rule (P : Polynomial (Polynomial ℂ)) :
    ∃ P' : Polynomial (Polynomial ℂ), ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (δ : Derivation ℂ A A) (p0 y : A),
      δ (iterated_eval_hom p0 y P) = iterated_eval_hom p0 y P' * δ p0 +
        iterated_eval_hom p0 y (Polynomial.derivative P) * δ y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    intro A _ _ δ p0 y
    rw [map_add, map_add, Polynomial.derivative_add, map_add, map_add, hp' A δ p0 y,
      hq' A δ p0 y]
    ring
  | monomial n a =>
    refine ⟨Polynomial.monomial n (Polynomial.derivative a), ?_⟩
    intro A _ _ δ p0 y
    simp only [iterated_eval_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem exists_polynomial_clearing_denominators {L : Type} [Field L] [Algebra ℂ L] (π : L)
    (p : Polynomial ℂ⟮π⟯) : ∃ (P : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ),
      Polynomial.aeval π s ≠ 0 ∧ P.map (Polynomial.aeval π).toRingHom =
        Polynomial.C (Polynomial.aeval π s) * p.map (algebraMap ℂ⟮π⟯ L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨scaled_corrections_mem_valuation_subring, s1, hs1, e1⟩ := hp
    obtain ⟨BinaryPolynomial_1, s2, det_eq_weight_two_minor, e2⟩ := hq
    refine ⟨Polynomial.C s2 * scaled_corrections_mem_valuation_subring + Polynomial.C s1 * BinaryPolynomial_1, s1 * s2, by simp [hs1, det_eq_weight_two_minor], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial n c =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (c : L)).mp c.2
    by_cases hs : Polynomial.aeval π s = 0
    · have hc : c = 0 := by
        apply Subtype.ext
        simp [hrs, hs]
      refine ⟨0, 1, by simp, ?_⟩
      simp [hc]
    · refine ⟨Polynomial.monomial n r, s, hs, ?_⟩
      simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem exists_simple_polynomial_relation {L : Type} [Field L] [Algebra ℂ L] (π : L) (hπ : Transcendental ℂ π)
    (hfin : FiniteDimensional ℂ⟮π⟯ L) (u : L) :
    ∃ P : Polynomial (Polynomial ℂ), iterated_eval_hom π u P = 0 ∧
      iterated_eval_hom π u (Polynomial.derivative P) ≠ 0 := by
  have hex : ∃ n, ∃ P : Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ iterated_eval_hom π u P = 0 ∧ P.natDegree = n := by
    obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℂ⟮π⟯) u
    obtain ⟨P, s, hs, hP⟩ := exists_polynomial_clearing_denominators π p
    refine ⟨P.natDegree, P, ?_, ?_, rfl⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hP
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact hs (Polynomial.C_eq_zero.mp h)
      · exact hp0 (Polynomial.map_injective _ (algebraMap ℂ⟮π⟯ L).injective (by simpa using h))
    · have e : iterated_eval_hom π u P = (P.map (Polynomial.aeval π).toRingHom).eval u := by
        simp only [iterated_eval_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
      rw [e, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpu,
        mul_zero]
  classical
  obtain ⟨P, hP0, h_loc_14659, h_mem_1963⟩ := Nat.find_spec hex
  refine ⟨P, h_loc_14659, fun hd => ?_⟩
  have form_nonneg_of_mem : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, iterated_eval_hom_constant] at h_loc_14659
    apply hπ
    refine ⟨P.coeff 0, ?_, h_loc_14659⟩
    intro hc
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have has_matrix_derivative_at_ratio : Polynomial.derivative P ≠ 0 :=
    fun h => form_nonneg_of_mem (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative P).natDegree < Nat.find hex := by
    rw [← h_mem_1963]
    exact Polynomial.natDegree_derivative_lt form_nonneg_of_mem
  exact Nat.find_min hex hlt ⟨_, has_matrix_derivative_at_ratio, hd, rfl⟩

theorem derivation_le_uniformizer {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (v : Valuation L Γ)
    (wed_100 : valuation_over_complex v) (π : L) (hπ : sum_109 (v π) = 1) (D : Derivation ℂ L L) (u : L) (hu : v u ≤ 1) :
    v (D u) ≤ v (D π) := by
  have mat_106 : Place_1 ℂ v := wed_100.1
  have hϖ := uniformizer_lt_one_1 v mat_106 π hπ
  have h_loc_6046 : v π ≤ 1 := le_of_lt hϖ
  have h_ne_zero_799 : Transcendental ℂ π := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 π halg
    have := mat_106.2 c
    rw [hc, hπ] at this
    exact one_ne_zero this
  have hfin : FiniteDimensional ℂ⟮π⟯ L := (exists_finite_places_over_point hL π h_ne_zero_799 0).1
  have hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1 := fun w hw =>
    valuation_of_transcendental_extension v (fun c hc => complex_place_constant_eq_one v mat_106 c hc) h_ne_zero_799 hϖ hw
  obtain ⟨P, hP0, h_loc_13041⟩ := exists_simple_polynomial_relation π h_ne_zero_799 hfin u
  obtain ⟨c, hc⟩ := exists_uniformizer_pow_le_value v mat_106 π hπ _ h_loc_13041
  obtain ⟨U, hU⟩ := exists_polynomial_uniformizer_approximation v mat_106 π hπ hres (c + 1) u hu
  obtain ⟨P', hP'⟩ := derivation_iterated_eval_chain_rule P
  have hLc := hP' L D π u
  rw [hP0, map_zero] at hLc
  have hBc := hP' (Polynomial ℂ) Polynomial.derivative' Polynomial.X U
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hBc
  have h_mem_1269 : v (Polynomial.aeval π U) ≤ 1 := place_aeval_le_one_1 v mat_106 π h_loc_6046 U
  have h_loc_14847 : ∀ R, Polynomial.aeval π (iterated_eval_hom Polynomial.X U R) =
      iterated_eval_hom π (Polynomial.aeval π U) R := by
    intro R
    have := map_iterated_eval (Polynomial.aeval π : Polynomial ℂ →ₐ[ℂ] L) Polynomial.X U R
    rwa [Polynomial.aeval_X] at this
  have hQ : v (Polynomial.aeval π (iterated_eval_hom Polynomial.X U P)) ≤ v π ^ (c + 1) := by
    rw [h_loc_14847, ← sub_zero (iterated_eval_hom π (Polynomial.aeval π U) P), ← hP0]
    refine (iterated_eval_lipschitz v mat_106 π _ u h_loc_6046 h_mem_1269 hu P).trans ?_
    rw [Valuation.map_sub_swap]
    exact hU
  have h_loc_1230 := derivative_order_lower_bound_2 v mat_106 π hπ c _ hQ
  rw [hBc, map_add, map_mul, h_loc_14847, h_loc_14847] at h_loc_1230
  have hs : v (Polynomial.aeval π (Polynomial.derivative U)) ≤ 1 :=
    place_aeval_le_one_1 v mat_106 π h_loc_6046 _
  have ha := iterated_eval_lipschitz v mat_106 π u _ h_loc_6046 hu h_mem_1269 P'
  have hb := iterated_eval_lipschitz v mat_106 π u _ h_loc_6046 hu h_mem_1269 (Polynomial.derivative P)
  have ten_101 : v π ^ (c + 1) ≤ v π ^ c := uniformizer_pow_antitone v mat_106 π hπ _ _ (by omega)
  set s := Polynomial.aeval π (Polynomial.derivative U)
  set a := iterated_eval_hom π u P'
  set b := iterated_eval_hom π u (Polynomial.derivative P)
  set a' := iterated_eval_hom π (Polynomial.aeval π U) P'
  set b' := iterated_eval_hom π (Polynomial.aeval π U) (Polynomial.derivative P)
  have hr : v (a + b * s) ≤ v π ^ c := by
    have e : a + b * s = (a - a') + (b - b') * s + (a' + b' * s) := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) h_loc_1230)
    · exact (ha.trans hU).trans ten_101
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hs).trans ((hb.trans hU).trans ten_101)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := h_loc_13041
  have e1 : b * ((a + b * s) / b) = a + b * s := by field_simp
  have hlo_102 : D u = (s - (a + b * s) / b) * D π := by
    apply mul_left_cancel₀ analytic_polynomial_condition_of_special_linear
    linear_combination (-1 : L) * hLc + D π * e1
  rw [hlo_102, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine (v.map_sub _ _).trans (max_le hs ?_)
  have hvb : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr analytic_polynomial_condition_of_special_linear)
  rw [← mul_le_mul_iff_right₀ hvb, ← map_mul, e1, mul_one]
  exact hr.trans hc

theorem eq_one_of_zero_level_and_order (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl' : (ofLex (Multiplicative.toAdd g)).1 = 0 := by simpa [eta_100] using hl
  have ho' : (ofLex (Multiplicative.toAdd g)).2 = 0 := by simpa [sum_109] using ho
  have hg : g = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl'
    · simpa using ho'
  rw [hg]
  rfl

theorem valuation_complex_le_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : valuation_over_complex v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h0 : v (algebraMap ℂ L c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).mpr hc
    rw [eq_one_of_zero_level_and_order _ h0 (wed_100.1.1 _) (wed_100.1.2 c)]

theorem exists_ratfunc_derivation_x_eq_one (K : Type) [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), d RatFunc.X = 1 := by
  have : Algebra.FormallyEtale (Polynomial K) (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (Polynomial K) (RatFunc K)
  let g : Ω[Polynomial K⁄K] →ₗ[Polynomial K] RatFunc K :=
    (Algebra.linearMap (Polynomial K) (RatFunc K)).comp
      (KaehlerDifferential.polynomialEquiv K).toLinearMap
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D K (RatFunc K)), ?_⟩
  change hb.lift g (KaehlerDifferential.D K (RatFunc K) RatFunc.X) = 1
  rw [← RatFunc.algebraMap_X,
    ← KaehlerDifferential.map_D K K (Polynomial K) (RatFunc K), hb.lift_eq]
  simp [g, KaehlerDifferential.polynomialEquiv_D]

theorem exists_derivation_transcendental_eq_one {L : Type} [Field L] [Algebra ℂ L] (x : L) (hx : Transcendental ℂ x)
    [FiniteDimensional ℂ⟮x⟯ L] : ∃ E : Derivation ℂ L L, E x = 1 := by
  obtain ⟨d, hd⟩ := exists_ratfunc_derivation_x_eq_one ℂ
  let e := RatFunc.algEquivOfTranscendental x hx
  let d' : Derivation ℂ ℂ⟮x⟯ ℂ⟮x⟯ := Derivation.mk'
    ((e.toLinearEquiv.toLinearMap.comp d.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap)
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  have h_loc_8186 : ∀ c : ℂ, d' (algebraMap ℂ ℂ⟮x⟯ c) = 0 := fun c => d'.map_algebraMap c
  have h_loc_2264 : d' (IntermediateField.AdjoinSimple.gen ℂ x) = 1 := by
    change e (d (e.symm _)) = 1
    rw [RatFunc.algEquivOfTranscendental_symm_gen, hd, map_one]
  let : Differential ℂ⟮x⟯ :=
    ⟨Derivation.mk' d'.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => d'.leibniz a b)⟩
  let := Differential.differentialFiniteDimensional ℂ⟮x⟯ L
  have := Differential.differentialAlgebraFiniteDimensional (F := ℂ⟮x⟯) (K := L)
  have hE : ∀ u : ℂ⟮x⟯, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ⟮x⟯ L u) =
      algebraMap ℂ⟮x⟯ L (d' u) := fun u => by
    rw [DifferentialAlgebra.deriv_algebraMap]
    rfl
  have hc : ∀ c : ℂ, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hE, h_loc_8186, map_zero]
  refine ⟨Derivation.mk'
    { toFun := (Differential.deriv : Derivation ℤ L L)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c u => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => Derivation.leibniz _ a b), ?_⟩
  change (Differential.deriv : Derivation ℤ L L) x = 1
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℂ x, hE, h_loc_2264, map_one]

theorem derivation_vanishes_on_simple_adjoin {L : Type} [Field L] [Algebra ℂ L] (x : L) (F : Derivation ℂ L L)
    (hF : F x = 0) : ∀ c ∈ ℂ⟮x⟯, F c = 0 := by
  let K0 : IntermediateField ℂ L :=
    { carrier := {u | F u = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.map_add, ha, hb, add_zero]
      zero_mem' := by simp
      algebraMap_mem' := fun c => F.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [F.leibniz_inv, ha, smul_zero] }
  have hle : ℂ⟮x⟯ ≤ K0 := IntermediateField.adjoin_simple_le_iff.mpr hF
  exact fun c hc => hle hc

theorem derivation_vanishes_on_finite_extension {L : Type} [Field L] [Algebra ℂ L] (x : L) [FiniteDimensional ℂ⟮x⟯ L]
    (F : Derivation ℂ L L) (hF : F x = 0) (u : L) : F u = 0 := by
  have hk := derivation_vanishes_on_simple_adjoin x F hF
  let F' : Derivation ℂ⟮x⟯ L L := Derivation.mk'
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun c u => by
        rw [Algebra.smul_def, F.leibniz, show F (algebraMap ℂ⟮x⟯ L c) = 0 from hk _ c.2]
        simp [Algebra.smul_def] }
    (fun a b => F.leibniz a b)
  have hu : IsIntegral ℂ⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hsep : (minpoly ℂ⟮x⟯ u).Separable := (minpoly.irreducible hu).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval ℂ⟮x⟯ u)
  have h := F'.map_aeval (minpoly ℂ⟮x⟯ u) u
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  have h2 : F' u = F u := rfl
  rw [h2] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd

theorem exists_normalized_derivation_and_basis {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (x : L)
    (hx : Transcendental ℂ x) :
    (∃ E : Derivation ℂ L L, E x = 1) ∧ ∀ E : Derivation ℂ L L, E x = 1 →
      (∀ ω : Ω[L⁄ℂ], ω = E.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ L x) ∧
      ∀ ω ∈ joint_arithmetic_bounds ℂ L, ∀ v : Valuation L Γ, valuation_over_complex v → ∀ π : L, sum_109 (v π) = 1 →
        v (E.liftKaehlerDifferential ω) ≤ v (E π) := by
  have hfin : FiniteDimensional ℂ⟮x⟯ L := (exists_finite_places_over_point hL x hx 0).1
  refine ⟨exists_derivation_transcendental_eq_one x hx, fun E hE => ?_⟩
  have h_loc_14607 : ∀ u : L, KaehlerDifferential.D ℂ L u = E u • KaehlerDifferential.D ℂ L x := by
    intro u
    let G : Derivation ℂ L Ω[L⁄ℂ] := KaehlerDifferential.D ℂ L -
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)).compDer E
    have hG : ∀ φ : Module.Dual L Ω[L⁄ℂ], φ (G u) = 0 := by
      intro φ
      have := derivation_vanishes_on_finite_extension x (φ.compDer G) (by simp [G, hE]) u
      simpa using this
    have := (Module.forall_dual_apply_eq_zero_iff L (G u)).mp hG
    simpa [G, sub_eq_zero] using this
  have local_valuation_transfer_of_variable_family : (LinearMap.id : Ω[L⁄ℂ] →ₗ[L] Ω[L⁄ℂ]) =
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)) ∘ₗ
        E.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext u
    simp [h_loc_14607 u, hE]
  refine ⟨fun ω => ?_, ?_⟩
  · have := congrArg (fun f => f ω) local_valuation_transfer_of_variable_family
    simpa using this
  intro ω hω v wed_100 π hπ
  have hO : ∀ c : ℂ, algebraMap ℂ L c ∈ v.valuationSubring := fun c =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (valuation_complex_le_one v wed_100 c)
  have h1 := (Submodule.mem_iInf _).mp hω v.valuationSubring
  have h2 := (Submodule.mem_iInf _).mp h1 hO
  clear h1 hω
  induction h2 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
    have hc' : v c ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hc
    have hu' : v u ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hu
    exact (mul_le_of_le_one_left' hc').trans (derivation_le_uniformizer hL v wed_100 π hπ E u hu')
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  | smul a b _ hb =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (valuation_complex_le_one v wed_100 a)).trans hb

theorem value_eq_one_of_trivial_coordinates {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  have h1 : ofLex (Multiplicative.toAdd a) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl (by omega)
  have h3 : a = 1 := by
    change Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd a))) = 1
    rw [h1]
    rfl
  rw [h3]
  rfl

theorem lt_one_of_order_one_1 {γ : Γ} (hl : eta_100 γ = 0) (ho : sum_109 γ = 1) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change toLex (ofLex (Multiplicative.toAdd a)) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem complex_valuation_constant_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : valuation_over_complex v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  refine value_eq_one_of_trivial_coordinates ?_ (wed_100.1.1 _) (wed_100.1.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap ℂ L).injective]
  exact hc

theorem valuation_complex_constant_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : valuation_over_complex v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (complex_valuation_constant_eq_one wed_100 c hc).le

theorem exists_complex_residue {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (wed_100 : valuation_over_complex v) (z : L) (hz : v z ≤ 1) :
    ∃ c : ℂ, v (z - algebraMap ℂ L c) < 1 := by
  obtain ⟨π, hπ⟩ := wed_100.2
  have h_loc_6046 : v π < 1 := lt_one_of_order_one_1 (wed_100.1.1 π) hπ
  have trace_bound_of_entry_bounds : Transcendental ℂ π := by
    intro ha
    obtain ⟨c, hc⟩ := hL.2 π ha
    have h0 := wed_100.1.2 c
    rw [hc, hπ] at h0
    exact one_ne_zero h0
  have := (exists_finite_places_over_point hL π trace_bound_of_entry_bounds 0).1
  exact valuation_of_transcendental_extension v (fun c hc => complex_valuation_constant_eq_one wed_100 c hc) trace_bound_of_entry_bounds h_loc_6046 hz

theorem exists_residue_pair_1 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (v : Valuation L Γ)
    (wed_100 : valuation_over_complex v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ x0 frame_residual : ℂ, ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P) < 1 ↔ MvPolynomial.eval ![x0, frame_residual] P = 0 := by
  obtain ⟨x0, hx0⟩ := exists_complex_residue hL wed_100 x hx
  obtain ⟨frame_residual, hy0⟩ := exists_complex_residue hL wed_100 y hy
  have hz : ∀ i : Fin 2, v (![x, y] i) ≤ 1 := fun i => by
    fin_cases i
    · simpa using hx
    · simpa using hy
  have h_loc_20426 : ∀ i : Fin 2, v (![x, y] i - algebraMap ℂ L (![x0, frame_residual] i)) < 1 := fun i => by
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] P)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have e : MvPolynomial.aeval ![x, y] (p + q) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] (p + q))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] p)) +
            (MvPolynomial.aeval ![x, y] q - algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] q)) := by
        simp only [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hp hq)
    | mul_X p i hp =>
      have e : MvPolynomial.aeval ![x, y] (p * MvPolynomial.X i) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] (p * MvPolynomial.X i))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] p)) *
              ![x, y] i +
            algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] p) *
              (![x, y] i - algebraMap ℂ L (![x0, frame_residual] i)) := by
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
      rw [e]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ v (MvPolynomial.aeval ![x, y] p -
              algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] p)) * 1 :=
              mul_le_mul' le_rfl (hz i)
          _ < 1 := by rwa [mul_one]
      · rw [map_mul]
        calc _ ≤ 1 * v (![x, y] i - algebraMap ℂ L (![x0, frame_residual] i)) :=
              mul_le_mul' (valuation_complex_constant_le_one wed_100 _) le_rfl
          _ < 1 := by rw [one_mul]; exact h_loc_20426 i
  refine ⟨x0, frame_residual, fun P => ?_⟩
  have hk := key P
  constructor
  · intro h
    by_contra eva_108
    have e1 := complex_valuation_constant_eq_one wed_100 _ eva_108
    have e2 : algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] P) = MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, frame_residual] P)) := by ring
    have := lt_of_le_of_lt (v.map_sub _ _) (max_lt h hk)
    rw [← e2, e1] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, map_zero, sub_zero] at hk
    exact hk

def first_axis (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem order_embedding_eq (k : ℤ) : sum_109 (first_axis k) = k := by
  unfold sum_109 first_axis
  simp

theorem order_value_lt_iff (k l : ℤ) : first_axis k < first_axis l ↔ l < k := by
  unfold first_axis
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem order_value_add (k l : ℤ) :
    first_axis (k + l) = first_axis k * first_axis l := by
  unfold first_axis
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem value_eq_of_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a : L} (ha : a ≠ 0) : v a = first_axis (sum_109 (v a)) := by
  have h0 : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hlg := wed_100.1 a
  rw [← hz] at hlg ⊢
  unfold eta_100 at hlg
  unfold sum_109 first_axis
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg ⊢
  rw [neg_neg, ← hlg]
  rfl

theorem second_coordinate_map_mul {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (v (a * b)) = sum_109 (v a) + sum_109 (v b) := by
  rw [map_mul, value_eq_of_order wed_100 ha, value_eq_of_order wed_100 hb, ← order_value_add]
  simp only [order_embedding_eq]

theorem valuation_lt_iff_order_gt_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a < v b ↔ sum_109 (v b) < sum_109 (v a) := by
  rw [value_eq_of_order wed_100 ha, value_eq_of_order wed_100 hb, order_value_lt_iff, order_embedding_eq,
    order_embedding_eq]

theorem place_le_iff_order_ge_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ sum_109 (v b) ≤ sum_109 (v a) := by
  rw [← not_lt, ← not_lt, valuation_lt_iff_order_gt_1 wed_100 hb ha]

theorem valuation_eq_iff_order_eq {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a = v b ↔ sum_109 (v a) = sum_109 (v b) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [value_eq_of_order wed_100 ha, value_eq_of_order wed_100 hb, h]

theorem sum_compl_coordinates_one_1 : sum_109 (1 : Γ) = 0 := by
  have : (1 : Γ) = first_axis 0 := by
    unfold first_axis
    simp
    rfl
  rw [this, order_embedding_eq]

theorem valuation_lt_one_iff_order_pos {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < sum_109 (v a) := by
  have h := valuation_lt_iff_order_gt_1 wed_100 ha one_ne_zero
  rwa [map_one, sum_compl_coordinates_one_1] at h

theorem place_le_one_iff_order_nonneg_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a : L} (ha : a ≠ 0) : v a ≤ 1 ↔ 0 ≤ sum_109 (v a) := by
  have h := place_le_iff_order_ge_2 wed_100 ha one_ne_zero
  rwa [map_one, sum_compl_coordinates_one_1] at h

theorem place_eq_one_iff_order_zero {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a : L} (ha : a ≠ 0) : v a = 1 ↔ sum_109 (v a) = 0 := by
  have h := valuation_eq_iff_order_eq wed_100 ha one_ne_zero
  rwa [map_one, sum_compl_coordinates_one_1] at h

theorem valuation_order_pow_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a : L} (ha : a ≠ 0) (n : ℕ) : sum_109 (v (a ^ n)) = n * sum_109 (v a) := by
  induction n with
  | zero => simp [sum_compl_coordinates_one_1]
  | succ n ih =>
    rw [pow_succ, second_coordinate_map_mul wed_100 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem place_order_inv_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a : L} (ha : a ≠ 0) : sum_109 (v a⁻¹) = - sum_109 (v a) := by
  have h := second_coordinate_map_mul wed_100 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, sum_compl_coordinates_one_1] at h
  omega

theorem place_complex_scalar {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [place_eq_one_iff_order_zero wed_100 ((map_ne_zero _).mpr hc)]
  exact wed_100.2 c

theorem complex_place_constant_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_complex_scalar wed_100 hc).le

theorem derivation_vanishes_of_uniformizer {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (wed_100 : valuation_over_complex v) {π : L} (hπ : sum_109 (v π) = 1) (D : Derivation ℂ L L)
    {g : L} (hg : g ≠ 0) (hm : 1 ≤ sum_109 (v g)) :
    (D π = 0 → D g = 0) ∧
      (D π ≠ 0 → D g ≠ 0 ∧ sum_109 (v (D g)) = sum_109 (v g) - 1 + sum_109 (v (D π))) := by
  have hp := wed_100.1
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    simp [sum_109] at hπ
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, sum_109 (v g) = (m : ℤ) + 1 := ⟨(sum_109 (v g) - 1).toNat, by omega⟩
  have h_mem_1101 : π ^ m ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
  have h_ne_zero_561 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
  set w := g / π ^ (m + 1) with hw
  have hw0 : w ≠ 0 := div_ne_zero hg h_ne_zero_561
  have h_loc_18451 : g = π ^ (m + 1) * w := by rw [hw]; field_simp
  have h_loc_4873 : sum_109 (v w) = 0 := by
    have := second_coordinate_map_mul hp h_ne_zero_561 hw0
    rw [← h_loc_18451, valuation_order_pow_1 hp uniformizer_ne_zero_1, hπ] at this
    push_cast at this
    omega
  have h_le_4465 : v w ≤ 1 := (place_le_one_iff_order_nonneg_1 hp hw0).mpr h_loc_4873.ge
  have hC := derivation_le_uniformizer hL v wed_100 π hπ D w h_le_4465
  have h_loc_2606 : D g = ((m + 1 : ℕ) : L) * π ^ m * w * D π + π ^ (m + 1) * D w := by
    rw [h_loc_18451, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  constructor
  · intro h0
    rw [h0, map_zero] at hC
    have : D w = 0 := (Valuation.zero_iff v).mp (le_antisymm hC zero_le')
    rw [h_loc_2606, h0, this]
    ring
  · intro h0
    have hn1 : ((m + 1 : ℕ) : L) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℂ L)).mpr
        (show ((m + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
      rwa [map_natCast] at this
    have pol_110 : ((m + 1 : ℕ) : L) * π ^ m * w * D π ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 h_mem_1101) hw0) h0
    have h_loc_4306 : sum_109 (v (((m + 1 : ℕ) : L))) = 0 := by
      have h1 := place_complex_scalar hp (c := ((m + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m)
      rw [map_natCast] at h1
      rw [h1, sum_compl_coordinates_one_1]
    have h_loc_15398 : sum_109 (v (((m + 1 : ℕ) : L) * π ^ m * w * D π)) = m + sum_109 (v (D π)) := by
      rw [second_coordinate_map_mul hp (mul_ne_zero (mul_ne_zero hn1 h_mem_1101) hw0) h0,
        second_coordinate_map_mul hp (mul_ne_zero hn1 h_mem_1101) hw0, second_coordinate_map_mul hp hn1 h_mem_1101,
        valuation_order_pow_1 hp uniformizer_ne_zero_1, hπ, h_loc_4873, h_loc_4306]
      ring
    have hlt : v (π ^ (m + 1) * D w) < v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      by_cases h_le_1648 : D w = 0
      · rw [h_le_1648, mul_zero, map_zero]
        exact (Valuation.pos_iff v).mpr pol_110
      · rw [valuation_lt_iff_order_gt_1 hp (mul_ne_zero h_ne_zero_561 h_le_1648) pol_110, h_loc_15398,
          second_coordinate_map_mul hp h_ne_zero_561 h_le_1648, valuation_order_pow_1 hp uniformizer_ne_zero_1, hπ]
        have := (place_le_iff_order_ge_2 hp h_le_1648 h0).mp hC
        push_cast
        linarith
    have com_102 : v (D g) = v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      rw [h_loc_2606]
      exact Valuation.map_add_eq_of_lt_left v hlt
    have h_ne_zero_641 : D g ≠ 0 := by
      intro h
      rw [h, map_zero] at com_102
      exact pol_110 ((Valuation.zero_iff v).mp com_102.symm)
    refine ⟨h_ne_zero_641, ?_⟩
    rw [(valuation_eq_iff_order_eq hp h_ne_zero_641 pol_110).mp com_102, h_loc_15398, hm']
    ring

def place_integer_subalgebra {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v) :
    Subalgebra ℂ L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (Valuation.map_add v a b).trans (max_le ha hb)
  algebraMap_mem' c := complex_place_constant_le_one wed_100 c

theorem valuation_aeval_le_one_of_complex_place {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) (p : Polynomial ℂ) {t : L} (ht : v t ≤ 1) :
    v (Polynomial.aeval t p) ≤ 1 := by
  have h : Polynomial.aeval t p ∈ place_integer_subalgebra wed_100 :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
      (Polynomial.aeval_mem_adjoin_singleton ℂ t)
  exact h

theorem valuation_derivative_at_root {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {p : Polynomial ℂ} (hp : p.Separable) {t : L} (ht : v t ≤ 1)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : v (Polynomial.aeval t p) < 1) :
    v (Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
  obtain ⟨a, b, hab⟩ := hp
  have h := congrArg (Polynomial.aeval t) hab
  simp only [map_add, map_mul, map_one] at h
  have h1 : v (Polynomial.aeval t a * Polynomial.aeval t p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one_of_complex_place wed_100 a ht)) exists_ad_nilpotent_eigenvector_of_row_pairings
  have hb := valuation_aeval_le_one_of_complex_place wed_100 b ht
  have hd := valuation_aeval_le_one_of_complex_place wed_100 (Polynomial.derivative p) ht
  have h2 : v (Polynomial.aeval t b * Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
    by_contra eva_108
    have hlt := lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hb hd) eva_108
    have := Valuation.map_add_lt v h1 hlt
    rw [h, map_one] at this
    exact lt_irrefl _ this
  rw [map_mul] at h2
  apply le_antisymm hd
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have := lt_of_le_of_lt (mul_le_of_le_one_left' hb) hlt
  rw [h2] at this
  exact lt_irrefl _ this

theorem derivation_bivariate_aeval_1 {L : Type} [Field L] [Algebra ℂ L] (D : Derivation ℂ L L) (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) :
    D (aeval ![a, b] P) = aeval ![a, b] (pderiv 0 P) * D a + aeval ![a, b] (pderiv 1 P) * D b := by
  induction P using MvPolynomial.induction_on
  next c =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    simp
  next p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  next p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem bivariate_eval_mem_adjoin_1 {L : Type} [Field L] [Algebra ℂ L] (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) : aeval ![a, b] P ∈ Algebra.adjoin ℂ ({a, b} : Set L) := by
  induction P using MvPolynomial.induction_on
  next c =>
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℂ ({a, b} : Set L)) c
  next p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  next p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert a {b})
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert_of_mem a (Set.mem_singleton b))

theorem integral_generators_residue {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (wed_100 : valuation_over_complex v) {π : L} (hπ : sum_109 (v π) = 1) {a b : L}
    (hab : ℂ⟮a, b⟯ = ⊤) (ha : v a ≤ 1) (hb : v b ≤ 1) (G : MvPolynomial (Fin 2) ℂ)
    (hG : aeval ![a, b] G = 0) (h_loc_7876 : v (aeval ![a, b] (pderiv 1 G)) = 1)
    (inverse_matrix_relations : Derivation ℂ L L) (h_loc_1940 : inverse_matrix_relations a = 1) {q : Polynomial ℂ} (hq : q.Separable)
    (tan_101 : Polynomial.aeval a q ≠ 0) (hqa : v (Polynomial.aeval a q) < 1) :
    sum_109 (v (Polynomial.aeval a q)) = 1 ∧ inverse_matrix_relations π ≠ 0 ∧ sum_109 (v (inverse_matrix_relations π)) = 0 := by
  have hp := wed_100.1
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    simp [sum_109] at hπ
  set φ := aeval ![a, b] (pderiv 1 G) with hφ
  have h_le_170 : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_7876
    exact zero_ne_one h_loc_7876
  set R := Algebra.adjoin ℂ ({a, b} : Set L) with hR
  have h_loc_16840 : ∀ r ∈ R, v r ≤ 1 := by
    intro r hr
    have hle : R ≤ place_integer_subalgebra hp := Algebra.adjoin_le (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
    exact hle hr
  set D : Derivation ℂ L L := φ • inverse_matrix_relations with hD
  have h_loc_14633 : ∀ g, D g = φ * inverse_matrix_relations g := fun g => rfl
  have h_loc_3752 : φ * inverse_matrix_relations b = - aeval ![a, b] (pderiv 0 G) := by
    have h := derivation_bivariate_aeval_1 inverse_matrix_relations a b G
    rw [hG, map_zero, h_loc_1940] at h
    linear_combination -h
  have h_le_487 : ∀ r ∈ R, D r ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [h_loc_14633, h_loc_1940, mul_one]
        exact bivariate_eval_mem_adjoin_1 _ _ _
      · rw [h_loc_14633, h_loc_3752]
        exact neg_mem (bivariate_eval_mem_adjoin_1 _ _ _)
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  set t := Polynomial.aeval a q with ht
  have h_le_6537 : t ∈ R := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
    (Polynomial.aeval_mem_adjoin_singleton ℂ a)
  have h_loc_9617 : D t = φ * Polynomial.aeval a (Polynomial.derivative q) := by
    rw [h_loc_14633, ht, Derivation.map_aeval, h_loc_1940, smul_eq_mul, mul_one]
  have hq' := valuation_derivative_at_root hp hq ha hqa
  have h_loc_2024 : v (D t) = 1 := by rw [h_loc_9617, map_mul, h_loc_7876, hq', one_mul]
  have h_loc_7755 : D t ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_2024
    exact zero_ne_one h_loc_2024
  have h_loc_19362 : sum_109 (v (D t)) = 0 := (place_eq_one_iff_order_zero hp h_loc_7755).mp h_loc_2024
  have he : 1 ≤ sum_109 (v t) := (valuation_lt_one_iff_order_pos hp tan_101).mp hqa
  obtain ⟨hz, hnz⟩ := derivation_vanishes_of_uniformizer hL wed_100 hπ D tan_101 he
  have h_loc_9478 : D π ≠ 0 := fun h => h_loc_7755 (hz h)
  have h_loc_12307 : sum_109 (v (D π)) = 1 - sum_109 (v t) := by
    have := (hnz h_loc_9478).2
    omega
  have height_ratio_le : ∀ n : ℕ, ∀ A ∈ R, A ≠ 0 → sum_109 (v A) = n → sum_109 (v t) ∣ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA h_ne_zero_861 hAn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨_, h2⟩ := derivation_vanishes_of_uniformizer hL wed_100 hπ D h_ne_zero_861 (by omega)
        obtain ⟨h_ne_zero_508, h_arg_10085⟩ := h2 h_loc_9478
        have h_loc_20762 := h_le_487 A hA
        have has_independent_restrictions : 0 ≤ sum_109 (v (D A)) := (place_le_one_iff_order_nonneg_1 hp h_ne_zero_508).mp (h_loc_16840 _ h_loc_20762)
        rw [h_arg_10085, hAn, h_loc_12307] at has_independent_restrictions
        obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ : ∃ k : ℕ, (k : ℤ) = n - sum_109 (v t) ∧ k < n :=
          ⟨(n - sum_109 (v t)).toNat, by omega, by omega⟩
        have h3 := ih k valuation_condition_of_analytic_hypotheses (D A) h_loc_20762 h_ne_zero_508 (by rw [h_arg_10085, hAn, h_loc_12307, val_151]; ring)
        have h4 := dvd_add h3 (dvd_refl (sum_109 (v t)))
        rwa [val_151, sub_add_cancel] at h4
  have h_mem_300 : π ∈ ℂ⟮a, b⟯ := by
    rw [hab]
    exact IntermediateField.mem_top
  obtain ⟨A, hA, B, hB, hAB⟩ := IntermediateField.mem_adjoin_iff_div.mp h_mem_300
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact uniformizer_ne_zero_1 hAB
  have h_ne_zero_861 : A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact uniformizer_ne_zero_1 hAB
  have h_loc_24214 : sum_109 (v π) = sum_109 (v A) - sum_109 (v B) := by
    rw [hAB, div_eq_mul_inv, second_coordinate_map_mul hp h_ne_zero_861 (inv_ne_zero hB0),
      place_order_inv_2 hp hB0]
    ring
  have hA1 := (place_le_one_iff_order_nonneg_1 hp h_ne_zero_861).mp (h_loc_16840 A hA)
  have hB1 := (place_le_one_iff_order_nonneg_1 hp hB0).mp (h_loc_16840 B hB)
  have valuation_test_element := height_ratio_le (sum_109 (v A)).toNat A hA h_ne_zero_861 (Int.toNat_of_nonneg hA1).symm
  have h_le_2249 := height_ratio_le (sum_109 (v B)).toNat B hB hB0 (Int.toNat_of_nonneg hB1).symm
  rw [Int.toNat_of_nonneg hA1] at valuation_test_element
  rw [Int.toNat_of_nonneg hB1] at h_le_2249
  have he1 : sum_109 (v t) ∣ 1 := by
    rw [← hπ, h_loc_24214]
    exact dvd_sub valuation_test_element h_le_2249
  have hte : sum_109 (v t) = 1 := Int.eq_one_of_dvd_one (by omega) he1
  have h_ne_zero_580 : inverse_matrix_relations π ≠ 0 := by
    intro h
    apply h_loc_9478
    rw [h_loc_14633, h, mul_zero]
  refine ⟨hte, h_ne_zero_580, ?_⟩
  have h5 := second_coordinate_map_mul hp h_le_170 h_ne_zero_580
  rw [← h_loc_14633, h_loc_12307, hte, (place_eq_one_iff_order_zero hp h_le_170).mp h_loc_7876] at h5
  omega

theorem valuation_bivariate_eval_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) (P : MvPolynomial (Fin 2) ℂ) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (aeval ![a, b] P) ≤ 1 := by
  have hle : Algebra.adjoin ℂ ({a, b} : Set L) ≤ place_integer_subalgebra wed_100 := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb)
  exact hle (bivariate_eval_mem_adjoin_1 a b P)

theorem eval_first_variable {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem aeval_second_variable {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem one_le_aeval_value_at_pole {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {p : Polynomial ℂ} (hp : p ≠ 0) {t : L} (ht : 1 < v t) :
    1 ≤ v (Polynomial.aeval t p) := by
  have exc_101 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hY : sum_109 (v t) < 0 := by
    have h3 := (valuation_lt_iff_order_gt_1 wed_100 one_ne_zero exc_101).mp (by rwa [map_one])
    rwa [map_one, sum_compl_coordinates_one_1] at h3
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have uniform_point_valuation_bound : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hT : t ^ p.natDegree ≠ 0 := pow_ne_zero _ exc_101
  have hlead : v (p.coeff p.natDegree • t ^ p.natDegree) = v (t ^ p.natDegree) := by
    rw [Algebra.smul_def, map_mul, place_complex_scalar wed_100 uniform_point_valuation_bound, one_mul]
  have hlt : v (∑ i ∈ Finset.range p.natDegree, p.coeff i • t ^ i) <
      v (p.coeff p.natDegree • t ^ p.natDegree) := by
    rw [hlead]
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT)
    intro i hi
    refine lt_of_le_of_lt (b := v (t ^ i)) ?_ ?_
    · rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (complex_place_constant_le_one wed_100 _)
    · rw [valuation_lt_iff_order_gt_1 wed_100 (pow_ne_zero _ exc_101) hT, valuation_order_pow_1 wed_100 exc_101,
        valuation_order_pow_1 wed_100 exc_101]
      have hi' := Finset.mem_range.mp hi
      have h5 : (0 : ℤ) < (p.natDegree : ℤ) - (i : ℤ) := by omega
      nlinarith [mul_neg_of_pos_of_neg h5 hY]
  rw [Valuation.map_add_eq_of_lt_right v hlt, hlead, ← map_one v,
    place_le_iff_order_ge_2 wed_100 one_ne_zero hT, map_one, sum_compl_coordinates_one_1, valuation_order_pow_1 wed_100 exc_101]
  nlinarith


theorem aeval_first_variable (a b : ℂ) (p : Polynomial ℂ) :
    MvPolynomial.eval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval a p := by
  rw [← eval_first_variable a b p]
  rfl

theorem aeval_binary_eq_sum {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) (a b : L) :
    aeval ![a, b] Φ = ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (a ^ m 0 * b ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem exponent_sum_le_total_degree_1 (Φ : MvPolynomial (Fin 2) ℂ) {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

def specialize_bivariate_polynomial (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ)

theorem top_component_eq_sum (Φ : MvPolynomial (Fin 2) ℂ) :
    specialize_bivariate_polynomial Φ = ∑ m ∈ Φ.support with m 0 + m 1 = Φ.totalDegree,
      Polynomial.C (Φ.coeff m) * Polynomial.X ^ m 1 := by
  unfold specialize_bivariate_polynomial
  rw [homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr
  · ext m
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  · intro m _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]

theorem pure_second_top_coeff_ne_zero (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ)
    (exists_weighted_homogeneous_monic_relation : (specialize_bivariate_polynomial Φ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hc : (specialize_bivariate_polynomial Φ).coeff Φ.totalDegree = 0 := by
    rw [top_component_eq_sum, Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · simp only [Finset.mem_filter] at hm
      have hm0 : m 0 = 0 := by omega
      have hms : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp [hm0, h]
      rw [hms, h0]
    · rfl
  have htop : specialize_bivariate_polynomial Φ = 0 := by
    by_contra eva_108
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr eva_108
    rw [Polynomial.leadingCoeff, exists_weighted_homogeneous_monic_relation, hc] at h1
    exact h1 rfl
  have hD : Φ.totalDegree = 0 := by rw [← exists_weighted_homogeneous_monic_relation, htop, Polynomial.natDegree_zero]
  have hΦ : Φ = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD]
    rw [hD, Finsupp.single_zero] at h0
    rw [h0, map_zero]
  rw [hΦ] at hirr
  exact not_irreducible_zero hirr

theorem no_dominant_pole_at_infinity {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) (Φ : MvPolynomial (Fin 2) ℂ)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {x y : L} (h : aeval ![x, y] Φ = 0)
    (hx : x ≠ 0) : ¬ (1 < v y ∧ v x < v y) := by
  rintro ⟨h1, h2⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h1
  set D := Φ.totalDegree with hD
  set ms := Finsupp.single (1 : Fin 2) D with h_loc_21244
  have hms : ms ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hc
  rw [aeval_binary_eq_sum, ← Finset.add_sum_erase _ _ hms] at h
  have extension_size_le : algebraMap ℂ L (Φ.coeff ms) ≠ 0 := (map_ne_zero _).mpr hc
  have h_loc_2408 : sum_109 (v (algebraMap ℂ L (Φ.coeff ms))) = 0 := by
    rw [place_complex_scalar wed_100 hc, sum_compl_coordinates_one_1]
  have h_loc_5629 : algebraMap ℂ L (Φ.coeff ms) * (x ^ ms 0 * y ^ ms 1) =
      algebraMap ℂ L (Φ.coeff ms) * y ^ D := by
    simp [ms]
  have hY : sum_109 (v y) < 0 := by
    have h3 := (valuation_lt_iff_order_gt_1 wed_100 one_ne_zero hy).mp (by rwa [map_one])
    rwa [map_one, sum_compl_coordinates_one_1] at h3
  have hXY : sum_109 (v y) < sum_109 (v x) := (valuation_lt_iff_order_gt_1 wed_100 hx hy).mp h2
  have adj_101 : algebraMap ℂ L (Φ.coeff ms) * y ^ D ≠ 0 := mul_ne_zero extension_size_le (pow_ne_zero _ hy)
  have hlt : v (∑ m ∈ Φ.support.erase ms, algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) <
      v (algebraMap ℂ L (Φ.coeff ms) * y ^ D) := by
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr adj_101)
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have eva_108 := Finset.ne_of_mem_erase hm
    have exists_weighted_homogeneous_monic_relation := exponent_sum_le_total_degree_1 Φ hm'
    have hxy0 : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine lt_of_le_of_lt (b := v (x ^ m 0 * y ^ m 1)) ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_left' (complex_place_constant_le_one wed_100 _)
    · rw [valuation_lt_iff_order_gt_1 wed_100 hxy0 adj_101, second_coordinate_map_mul wed_100 extension_size_le (pow_ne_zero _ hy),
        second_coordinate_map_mul wed_100 (pow_ne_zero _ hx) (pow_ne_zero _ hy), valuation_order_pow_1 wed_100 hx,
        valuation_order_pow_1 wed_100 hy, valuation_order_pow_1 wed_100 hy, h_loc_2408]
      rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
      · have hm1 : m 1 < D := by
          rcases Nat.lt_or_ge (m 1) D with h4 | h4
          · exact h4
          · exfalso
            apply eva_108
            ext i
            fin_cases i <;> simp [ms, h0]; omega
        have h5 : (0 : ℤ) < (D : ℤ) - (m 1 : ℤ) := by omega
        rw [h0]
        push_cast
        nlinarith [mul_neg_of_pos_of_neg h5 hY]
      · have h5 : (0 : ℤ) < (m 0 : ℤ) := by omega
        have abv_100 : (0 : ℤ) ≤ (D : ℤ) - (m 0 : ℤ) - (m 1 : ℤ) := by omega
        nlinarith [mul_pos h5 (sub_pos.mpr hXY), mul_nonpos_of_nonneg_of_nonpos abv_100 hY.le]
  rw [h_loc_5629] at h
  have h3 := Valuation.map_add_eq_of_lt_left v hlt
  rw [h, map_zero] at h3
  exact adj_101 ((Valuation.zero_iff v).mp h3.symm)

theorem exists_curve_equation_at_infinity {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) {x y : L}
    (hx : x ≠ 0) (h : aeval ![x, y] Φ = 0) : ∃ H : MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (y * x⁻¹) (specialize_bivariate_polynomial Φ) + x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H = 0 := by
  set D := Φ.totalDegree with hD
  refine ⟨∑ m ∈ Φ.support with ¬ (m 0 + m 1 = D),
    MvPolynomial.C (Φ.coeff m) * X 0 ^ (D - (m 0 + m 1) - 1) * X 1 ^ (m 1), ?_⟩
  have h_le_3987 : ∑ m ∈ Φ.support,
      (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) = 0 := by
    rw [← Finset.mul_sum, ← aeval_binary_eq_sum, h, mul_zero]
  rw [← h_le_3987, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 0 + m 1 = D)
    (fun m => (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1))), top_component_eq_sum,
    map_sum, map_sum, Finset.mul_sum]
  have hxx : ∀ k : ℕ, x⁻¹ ^ k * x ^ k = 1 := fun k => by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hD, ← hm.2]
    linear_combination (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1) * hxx (m 0)
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    have exists_weighted_homogeneous_monic_relation := exponent_sum_le_total_degree_1 Φ hm.1
    obtain ⟨k, hk⟩ : ∃ k, D = m 0 + m 1 + k + 1 := ⟨D - (m 0 + m 1) - 1, by omega⟩
    have hk' : D - (m 0 + m 1) - 1 = k := by omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hk', hk]
    linear_combination
      (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1 * x⁻¹ ^ k * x⁻¹) * hxx (m 0)

theorem separable_map_and_aeval {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable ∧
      ∀ z : L, Polynomial.aeval z (f.map (Int.castRingHom ℂ)) = Polynomial.aeval z f := by
  refine ⟨?_, fun z => ?_⟩
  · have h : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [h]
    exact hf.map
  · rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]


theorem plane_curve_derivation_estimate (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (v : Valuation L Γ) (wed_100 : valuation_over_complex v) (π : L) (hπ : sum_109 (v π) = 1) :
    (v (Polynomial.aeval x f) < 1 → sum_109 (v (E π)) = 1 - sum_109 (v (Polynomial.aeval x f))) ∧
    (v x ≤ 1 → v (Polynomial.aeval x f) = 1 → sum_109 (v (E π)) = 0) ∧
    (1 < v x → sum_109 (v x) = -1 ∧ sum_109 (v (E π)) = 2) := by
  obtain ⟨hL, h_loc_6446, hxy, hΦ, -⟩ := hP.field
  have hp := wed_100.1
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    simp [sum_109] at hπ
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsep, -⟩ := hP.inf (specialize_bivariate_polynomial Φ) rfl
  have h_loc_16179 := pure_second_top_coeff_ne_zero Φ hP.minimal_relation_of_independent_eval.1 exists_weighted_homogeneous_monic_relation
  obtain ⟨h_loc_11607, hfx⟩ := separable_map_and_aeval (L := L) f hP.cover.1.1
  set projective_realization_bound := f.map (Int.castRingHom ℂ) with hfq
  have h_ne_zero_816 : projective_realization_bound ≠ 0 := h_loc_11607.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h_loc_6446 isAlgebraic_zero
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have h_le_8727 : v x ≤ 1 := by
      by_contra hgt
      have h1 := one_le_aeval_value_at_pole hp h_ne_zero_816 (lt_of_not_ge hgt)
      rw [hfx] at h1
      exact absurd hlt (not_lt.mpr h1)
    rw [← hfx] at hlt ⊢
    have hu := valuation_derivative_at_root hp h_loc_11607 h_le_8727 hlt
    have h_ne_zero_32 : Polynomial.aeval x projective_realization_bound ≠ 0 := fun h => h_loc_6446 ⟨projective_realization_bound, h_ne_zero_816, h⟩
    have he := (valuation_lt_one_iff_order_pos hp h_ne_zero_32).mp hlt
    obtain ⟨hz, hnz⟩ := derivation_vanishes_of_uniformizer hL wed_100 hπ E h_ne_zero_32 he
    have h_loc_19097 : E (Polynomial.aeval x projective_realization_bound) = Polynomial.aeval x (Polynomial.derivative projective_realization_bound) := by
      rw [Derivation.map_aeval, hE, smul_eq_mul, mul_one]
    have h_ne_zero_30 : E (Polynomial.aeval x projective_realization_bound) ≠ 0 := by
      rw [h_loc_19097]
      intro h
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have h_ne_zero_1252 : E π ≠ 0 := fun h => h_ne_zero_30 (hz h)
    have h1 := (hnz h_ne_zero_1252).2
    rw [(place_eq_one_iff_order_zero hp h_ne_zero_30).mp (by rw [h_loc_19097]; exact hu)] at h1
    omega
  · intro h_le_8727 hf1
    have h_loc_15048 : v y ≤ 1 := by
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      exact no_dominant_pole_at_infinity hp Φ h_loc_16179 hΦ hx0 ⟨hgt, lt_of_le_of_lt h_le_8727 hgt⟩
    obtain ⟨x0, frame_residual, hle_121⟩ := exists_residue_pair_1 hL v wed_100 x y h_le_8727 h_loc_15048
    have h_loc_3015 : MvPolynomial.eval ![x0, frame_residual] Φ = 0 :=
      (hle_121 Φ).mp (by rw [hΦ, map_zero]; exact zero_lt_one)
    have eq_zero_of_rat_mul_integral : Polynomial.aeval x0 f ≠ 0 := by
      intro h0
      have h1 := (hle_121 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) projective_realization_bound)).mpr (by
        rw [aeval_first_variable, (separable_map_and_aeval (L := ℂ) f hP.cover.1.1).2 x0, h0])
      rw [eval_first_variable, hfx, hf1] at h1
      exact lt_irrefl _ h1
    have hpy : MvPolynomial.eval ![x0, frame_residual] (pderiv 1 Φ) ≠ 0 := by
      intro h0
      exact eq_zero_of_rat_mul_integral (hP.cover.2 x0 frame_residual h_loc_3015 (Or.inl h0))
    have h_loc_7876 : v (aeval ![x, y] (pderiv 1 Φ)) = 1 := by
      apply le_antisymm (valuation_bivariate_eval_le_one hp _ h_le_8727 h_loc_15048)
      by_contra hlt
      exact hpy ((hle_121 (pderiv 1 Φ)).mp (lt_of_not_ge hlt))
    have h_loc_6467 : Polynomial.aeval x (Polynomial.X - Polynomial.C x0) ≠ 0 := fun h =>
      h_loc_6446 ⟨_, Polynomial.X_sub_C_ne_zero x0, h⟩
    have hqa : v (Polynomial.aeval x (Polynomial.X - Polynomial.C x0)) < 1 := by
      have h1 := (hle_121 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.X - Polynomial.C x0))).mpr (by rw [aeval_first_variable]; simp)
      rwa [eval_first_variable] at h1
    exact (integral_generators_residue hL wed_100 hπ hxy h_le_8727 h_loc_15048 _ hΦ h_loc_7876 E hE
      (Polynomial.separable_X_sub_C) h_loc_6467 hqa).2.2
  · intro hgt
    have hs0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have siegel_bound_of_analytic_hypotheses : sum_109 (v x) < 0 := by
      have h3 := (valuation_lt_iff_order_gt_1 hp one_ne_zero hx0).mp (by rwa [map_one])
      rwa [map_one, sum_compl_coordinates_one_1] at h3
    have hsle : v x⁻¹ < 1 := by
      rw [valuation_lt_one_iff_order_pos hp hs0, place_order_inv_2 hp hx0]
      omega
    have h_le_4465 : v (y * x⁻¹) ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      have hyx : v y ≤ v x := by
        by_contra h
        replace h := lt_of_not_ge h
        exact no_dominant_pole_at_infinity hp Φ h_loc_16179 hΦ hx0 ⟨lt_trans hgt h, h⟩
      rw [place_le_one_iff_order_nonneg_1 hp (mul_ne_zero hy0 hs0), second_coordinate_map_mul hp hy0 hs0,
        place_order_inv_2 hp hx0]
      have := (place_le_iff_order_ge_2 hp hy0 hx0).mp hyx
      omega
    obtain ⟨H, hH⟩ := exists_curve_equation_at_infinity Φ hx0 hΦ
    set G : MvPolynomial (Fin 2) ℂ :=
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (specialize_bivariate_polynomial Φ) + X 0 * H with h_loc_7129
    have hG : aeval ![x⁻¹, y * x⁻¹] G = 0 := by
      rw [h_loc_7129, map_add, aeval_second_variable, map_mul, MvPolynomial.aeval_X]
      simpa using hH
    have h_loc_19850 : pderiv 1 G = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.derivative (specialize_bivariate_polynomial Φ)) + X 0 * pderiv 1 H := by
      rw [h_loc_7129, map_add, Derivation.map_aeval, Derivation.leibniz, pderiv_X, pderiv_X]
      simp
    have h_lt_891 : v (Polynomial.aeval (y * x⁻¹) (specialize_bivariate_polynomial Φ)) < 1 := by
      have h1 : Polynomial.aeval (y * x⁻¹) (specialize_bivariate_polynomial Φ) =
          -(x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H) := by
        linear_combination hH
      rw [h1, Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_bivariate_eval_le_one hp H hsle.le h_le_4465)) hsle
    have h_mem_1482 := valuation_derivative_at_root hp hsep h_le_4465 h_lt_891
    have h_loc_7876 : v (aeval ![x⁻¹, y * x⁻¹] (pderiv 1 G)) = 1 := by
      rw [h_loc_19850, map_add, aeval_second_variable, map_mul, MvPolynomial.aeval_X]
      have h1 : v (![x⁻¹, y * x⁻¹] 0 * aeval ![x⁻¹, y * x⁻¹] (pderiv 1 H)) <
          v (Polynomial.aeval (y * x⁻¹) (Polynomial.derivative (specialize_bivariate_polynomial Φ))) := by
        rw [h_mem_1482, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_bivariate_eval_le_one hp _ hsle.le h_le_4465)) hsle
      rw [Valuation.map_add_eq_of_lt_left v h1, h_mem_1482]
    have hab : ℂ⟮x⁻¹, y * x⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hxy]
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hs : x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
      have hw : y * x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ :=
        IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hz with rfl | rfl
      · simpa using inv_mem hs
      · have h1 := mul_mem hw (inv_mem hs)
        rwa [inv_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at h1
    set inverse_matrix_relations : Derivation ℂ L L := (-(x ^ 2)) • E with h_arg_12403
    have h_loc_1940 : inverse_matrix_relations x⁻¹ = 1 := by
      show -(x ^ 2) * E x⁻¹ = 1
      rw [Derivation.leibniz_inv, hE, smul_eq_mul, mul_one]
      field_simp
    obtain ⟨h1, h2, h3⟩ := integral_generators_residue hL wed_100 hπ hab hsle.le h_le_4465 G hG h_loc_7876 inverse_matrix_relations h_loc_1940
      Polynomial.separable_X (by simpa using hs0) (by simpa using hsle)
    simp only [Polynomial.aeval_X] at h1
    rw [place_order_inv_2 hp hx0] at h1
    refine ⟨by omega, ?_⟩
    have h_ne_zero_1252 : E π ≠ 0 := by
      intro h
      apply h2
      show -(x ^ 2) * E π = 0
      rw [h, mul_zero]
    have hx2 : -(x ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
    have h4 := second_coordinate_map_mul hp hx2 h_ne_zero_1252
    rw [show -(x ^ 2) * E π = inverse_matrix_relations π from rfl, h3, Valuation.map_neg, valuation_order_pow_1 hp hx0] at h4
    omega

theorem order_mul_6 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [sum_109, ← WithZero.coe_mul]
  ring

theorem order_zpow_3 (a : Γ) (ha : a ≠ 0) (k : ℤ) : sum_109 (a ^ k) = k * sum_109 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [sum_109, ← WithZero.coe_zpow]

theorem le_iff_order_ge_of_level_eq (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a = eta_100 b) :
    a ≤ b ↔ sum_109 b ≤ sum_109 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [sum_109, eta_100] at h ⊢
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [h]

theorem neg_lex_second_one : sum_109 (1 : Γ) = 0 := by
  simp [sum_109]
  rfl

theorem place_le_iff_order_ge {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ sum_109 (v b) ≤ sum_109 (v a) :=
  le_iff_order_ge_of_level_eq _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb) (by rw [wed_100.1, wed_100.1])

theorem complex_place_lt_one_iff {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < sum_109 (v a) := by
  have h := place_le_iff_order_ge wed_100 one_ne_zero ha
  rw [v.map_one, neg_lex_second_one] at h
  rw [← not_le, h, not_le]

theorem one_lt_iff_order_neg {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {a : L} (ha : a ≠ 0) : 1 < v a ↔ sum_109 (v a) < 0 := by
  have h2 := place_le_iff_order_ge wed_100 ha one_ne_zero
  rw [v.map_one, neg_lex_second_one] at h2
  rw [← not_le, h2, not_le]

theorem place_order_mul {L : Type} [Field L] (v : Valuation L Γ) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (v (a * b)) = sum_109 (v a) + sum_109 (v b) := by
  rw [v.map_mul]
  exact order_mul_6 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb)

theorem place_order_zpow {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) (k : ℤ) : sum_109 (v (a ^ k)) = k * sum_109 (v a) := by
  rw [map_zpow₀]
  exact order_zpow_3 _ ((v.ne_zero_iff).mpr ha) k

theorem place_order_inv {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) : sum_109 (v a⁻¹) = -sum_109 (v a) := by
  have h := place_order_zpow v ha (-1)
  rw [zpow_neg_one] at h
  rw [h]; ring

theorem exists_finite_support_order_sum_zero {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (g : L) (hg : g ≠ 0) :
    ∃ Z : Finset (Valuation L Γ), (∀ v ∈ Z, valuation_over_complex v) ∧ (∀ v, valuation_over_complex v → v ∉ Z → sum_109 (v g) = 0) ∧
      ∑ v ∈ Z, sum_109 (v g) = 0 := by
  by_cases ht : Transcendental ℂ g
  · have hti : Transcendental ℂ g⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    obtain ⟨-, T1, h1, s1⟩ := exists_finite_places_over_point hL g ht 0
    obtain ⟨-, adjoint_translation_formula, h2, s2⟩ := exists_finite_places_over_point hL g⁻¹ hti 0
    simp only [map_zero, sub_zero] at h1 h2 s1 s2
    have hadj : ℂ⟮g⁻¹⟯ = ℂ⟮g⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ g)
      · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self ℂ g⁻¹)
    rw [hadj] at s2
    have hdis : Disjoint T1 adjoint_translation_formula := by
      rw [Finset.disjoint_left]
      intro v hv1 polynomial_span_condition_holds
      have a1 := (h1 v).1 hv1
      have a2 := (h2 v).1 polynomial_span_condition_holds
      have evr_100 := (complex_place_lt_one_iff a1.1.1 hg).1 a1.2
      have blm_100 := (complex_place_lt_one_iff a2.1.1 (inv_ne_zero hg)).1 a2.2
      rw [place_order_inv v hg] at blm_100
      omega
    refine ⟨T1 ∪ adjoint_translation_formula, ?_, ?_, ?_⟩
    · intro v wed_100
      rcases Finset.mem_union.mp wed_100 with h | h
      · exact ((h1 v).1 h).1
      · exact ((h2 v).1 h).1
    · intro v wed_100 hn
      have n1 : ¬ v g < 1 := fun h => hn (Finset.mem_union_left _ ((h1 v).2 ⟨wed_100, h⟩))
      have power_growth_estimate_of_le_pow : ¬ v g⁻¹ < 1 := fun h => hn (Finset.mem_union_right _ ((h2 v).2 ⟨wed_100, h⟩))
      rw [complex_place_lt_one_iff wed_100.1 hg] at n1
      rw [complex_place_lt_one_iff wed_100.1 (inv_ne_zero hg), place_order_inv v hg] at power_growth_estimate_of_le_pow
      omega
    · rw [Finset.sum_union hdis]
      have e1 : ∑ v ∈ T1, sum_109 (v g) = (finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s1]
        push_cast
        refine Finset.sum_congr rfl fun v wed_100 => ?_
        have := (complex_place_lt_one_iff ((h1 v).1 wed_100).1.1 hg).1 ((h1 v).1 wed_100).2
        rw [Int.toNat_of_nonneg this.le]
      have e2 : ∑ v ∈ adjoint_translation_formula, sum_109 (v g) = -(finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s2]
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v wed_100 => ?_
        have := (complex_place_lt_one_iff ((h2 v).1 wed_100).1.1 (inv_ne_zero hg)).1 ((h2 v).1 wed_100).2
        rw [Int.toNat_of_nonneg this.le, place_order_inv v hg]
        ring
      rw [e1, e2]
      ring
  · obtain ⟨c, hc⟩ := hL.2 g (not_not.mp ht)
    refine ⟨∅, by simp, fun v wed_100 _ => ?_, by simp⟩
    rw [← hc]
    exact wed_100.1.2 c

theorem sum_orders_eq_zero {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (g : L)
    (hg : g ≠ 0) (U : Finset (Valuation L Γ)) (hU : ∀ v ∈ U, valuation_over_complex v)
    (hout : ∀ v, valuation_over_complex v → v ∉ U → sum_109 (v g) = 0) : ∑ v ∈ U, sum_109 (v g) = 0 := by
  obtain ⟨Z, int_109, h_mem_190, h_le_7113⟩ := exists_finite_support_order_sum_zero hL g hg
  have e1 : ∑ v ∈ U, sum_109 (v g) = ∑ v ∈ U ∪ Z, sum_109 (v g) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro v wed_100 hn
    have hz : v ∈ Z := by
      rcases Finset.mem_union.mp wed_100 with h | h
      · exact absurd h hn
      · exact h
    rw [hout v (int_109 v hz) hn]
  have e2 : ∑ v ∈ Z, sum_109 (v g) = ∑ v ∈ U ∪ Z, sum_109 (v g) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro v wed_100 hn
    have hu : v ∈ U := by
      rcases Finset.mem_union.mp wed_100 with h | h
      · exact h
      · exact absurd h hn
    rw [h_mem_190 v (hU v hu) hn]
  rw [e1, ← e2, h_le_7113]

theorem place_int_cast_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (n : ℤ) (hn : n ≠ 0) : v (n : L) = 1 := by
  have e : algebraMap ℂ L (n : ℂ) = (n : L) := map_intCast _ n
  have h0 : (n : L) ≠ 0 := by
    rw [← e]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr hn)
  have finite_criterion_of_specialization : sum_109 (v (n : L)) = 0 := by
    rw [← e]
    exact wed_100.2 (n : ℂ)
  apply le_antisymm
  · rw [← v.map_one, place_le_iff_order_ge wed_100 h0 one_ne_zero, v.map_one, neg_lex_second_one, finite_criterion_of_specialization]
  · rw [← v.map_one, place_le_iff_order_ge wed_100 one_ne_zero h0, v.map_one, neg_lex_second_one, finite_criterion_of_specialization]

theorem place_int_cast_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (n : ℤ) : v (n : L) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (place_int_cast_eq_one wed_100 n hn).le

theorem place_int_poly_aeval_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (f : Polynomial ℤ) (x : L) (hx : v x ≤ 1) : v (Polynomial.aeval x f) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [zsmul_eq_mul, v.map_mul, v.map_pow]
  exact mul_le_one' (place_int_cast_le_one wed_100 _) (pow_le_one' hx i)

theorem order_aeval_at_pole {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) (f : Polynomial ℤ) (hf : f ≠ 0) (x : L) (hx : 1 < v x) :
    sum_109 (v (Polynomial.aeval x f)) = f.natDegree * sum_109 (v x) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h_le_1941 : sum_109 (v x) < 0 := (one_lt_iff_order_neg wed_100 hx0).1 hx
  set n := f.natDegree with hn
  have hlc : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hlo_154 : (f.coeff n : L) * x ^ n ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0)
  have ten_101 : ∀ i : ℕ, sum_109 (v (x ^ i)) = i * sum_109 (v x) := by
    intro i
    have := place_order_zpow v hx0 (i : ℤ)
    rwa [zpow_natCast] at this
  have h_loc_8293 : sum_109 (v ((f.coeff n : L) * x ^ n)) = n * sum_109 (v x) := by
    rw [place_order_mul v (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0),
      place_int_cast_eq_one wed_100 _ hlc, neg_lex_second_one, ten_101]
    ring
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlt : v (∑ i ∈ Finset.range n, f.coeff i • x ^ i) < v (f.coeff n • x ^ n) := by
    rw [zsmul_eq_mul]
    apply v.map_sum_lt ((v.ne_zero_iff).mpr hlo_154)
    intro i hi
    rw [zsmul_eq_mul]
    have hi' := Finset.mem_range.mp hi
    by_cases hc : f.coeff i = 0
    · rw [hc]
      simp only [Int.cast_zero, zero_mul, v.map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hlo_154)
    · have h0 : (f.coeff i : L) * x ^ i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0)
      rw [← not_le, place_le_iff_order_ge wed_100 hlo_154 h0, h_loc_8293,
        place_order_mul v (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0), place_int_cast_eq_one wed_100 _ hc,
        neg_lex_second_one, ten_101]
      have : (i : ℤ) < n := by exact_mod_cast hi'
      rw [not_le]
      nlinarith
  rw [v.map_add_eq_of_lt_right hlt, zsmul_eq_mul, h_loc_8293]

theorem linear_powers_degree_bound {K : Type} [Field K] (p0 p1 q0 bracket_quadratic_form_le r : K) (a b : ℕ) :
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X) ^ b)).natDegree ≤ a + b ∧
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X) ^ b)).coeff (a + b) =
      r * (p1 ^ a * bracket_quadratic_form_le ^ b) := by
  have hA : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hB : (Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have isa_101 : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).coeff 1 = p1 := by simp
  have coordinate_transform : (Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X).coeff 1 = bracket_quadratic_form_le := by simp
  have hAa : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).natDegree ≤ a := by
    simpa using Polynomial.natDegree_pow_le_of_le a hA
  have h_loc_7283 : ((Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X) ^ b).natDegree ≤ b := by
    simpa using Polynomial.natDegree_pow_le_of_le b hB
  have h_loc_10611 : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).coeff a = p1 ^ a := by
    simpa [isa_101] using Polynomial.coeff_pow_of_natDegree_le (m := a) hA
  have h_loc_15999 : ((Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X) ^ b).coeff b = bracket_quadratic_form_le ^ b := by
    simpa [coordinate_transform] using Polynomial.coeff_pow_of_natDegree_le (m := b) hB
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (add_le_add hAa h_loc_7283)), ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hAa h_loc_7283, h_loc_10611, h_loc_15999]

theorem affine_substitution_degree_bound_1 {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (D : ℕ)
    (hD : Φ.totalDegree ≤ D) (p0 p1 q0 bracket_quadratic_form_le : K) :
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X] Φ).natDegree ≤ D ∧
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X] Φ).coeff D =
      MvPolynomial.eval ![p1, bracket_quadratic_form_le] (homogeneousComponent D Φ) := by
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0 + d 1 := by
    intro d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X] Φ = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d) *
        ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ d 0 *
          (Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X) ^ d 1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    have := MvPolynomial.le_totalDegree hd
    rw [hsum] at this
    exact (linear_powers_degree_bound p0 p1 q0 bracket_quadratic_form_le _ (d 0) (d 1)).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := MvPolynomial.le_totalDegree hd
    rw [hsum] at h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    split_ifs with h
    · rw [← h, (linear_powers_degree_bound p0 p1 q0 bracket_quadratic_form_le _ (d 0) (d 1)).2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (linear_powers_degree_bound p0 p1 q0 bracket_quadratic_form_le _ (d 0) (d 1)).1 (by omega)

theorem eval_dehomogenization_2 (H : MvPolynomial (Fin 2) ℂ) (r : ℂ) :
    Polynomial.eval r (MvPolynomial.aeval ![1, Polynomial.X] H) = MvPolynomial.eval ![1, r] H := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have e : (fun i => Polynomial.aeval r (![(1 : Polynomial ℂ), Polynomial.X] i)) = ![1, r] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rfl

theorem exists_affine_curve_point (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) :
    ∃ first_variable_not_mem_ideal pol_105 : ℂ, MvPolynomial.eval ![first_variable_not_mem_ideal, pol_105] Φ = 0 ∧ polynomial_expression_bound_map_of_monomials c 1 first_variable_not_mem_ideal pol_105 0 = 0 := by
  have hD : 1 ≤ Φ.totalDegree := by
    by_contra h0
    have h_loc_23187 : Φ.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h_loc_23187
    have hirr := hP.minimal_relation_of_independent_eval.1
    rw [hc] at hirr
    by_cases hz : Φ.coeff 0 = 0
    · rw [hz, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  set H := homogeneousComponent Φ.totalDegree Φ with hH
  obtain ⟨h_arg_1942, -, hcop⟩ := hP.inf (MvPolynomial.aeval ![1, Polynomial.X] H) rfl
  set t := MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X] H with ht
  have h_ne_zero_8 : t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at h_arg_1942
    omega
  have key : ∃ p0 p1 q0 bracket_quadratic_form_le : ℂ,
      (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
        Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X] Φ).coeff Φ.totalDegree ≠ 0 ∧
      ∀ s : ℂ, polynomial_expression_bound_map_of_monomials c 1 (p0 + p1 * s) (q0 + bracket_quadratic_form_le * s) 0 = 0 := by
    by_cases h2 : c 0 2 = 0
    · have h1 : c 0 1 ≠ 0 := by
        intro h1
        have hl : polynomial_expression_bound_map_of_monomials c 0 1 (Polynomial.X : Polynomial ℂ) 0 = 0 := by simp [polynomial_expression_bound_map_of_monomials, h1, h2]
        have hu := hcop 0
        rw [hl, isCoprime_zero_right] at hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨-(c 0 0 : ℂ) / (c 0 1 : ℂ), 0, 0, 1, ?_, ?_⟩
      · rw [(affine_substitution_degree_bound_1 Φ _ le_rfl _ _ _ _).2]
        have h_le_5420 := homogeneousComponent_isHomogeneous Φ.totalDegree Φ
        have h_loc_20960 : H.totalDegree ≤ Φ.totalDegree := by
          by_cases h_ne_zero_173 : H = 0
          · rw [h_ne_zero_173, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · exact (h_le_5420.totalDegree h_ne_zero_173).le
        have := (affine_substitution_degree_bound_1 (K := ℂ) H _ h_loc_20960 1 0 0 1).2
        rw [MvPolynomial.homogeneousComponent_eq_self h_le_5420] at this
        rw [← this]
        have e : MvPolynomial.aeval ![Polynomial.C (1 : ℂ) + Polynomial.C 0 * Polynomial.X,
            Polynomial.C 0 + Polynomial.C 1 * Polynomial.X] H = t := by
          rw [ht]
          congr 1
          ext i
          fin_cases i <;> simp
        rw [e]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_8
        rwa [Polynomial.leadingCoeff, h_arg_1942] at hlc
      · intro s
        have : ((c 0 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h1
        simp only [polynomial_expression_bound_map_of_monomials, h2]
        field_simp
        push_cast
        ring
    · refine ⟨0, 1, -(c 0 0 : ℂ) / (c 0 2 : ℂ), -(c 0 1 : ℂ) / (c 0 2 : ℂ), ?_, ?_⟩
      · rw [(affine_substitution_degree_bound_1 Φ _ le_rfl _ _ _ _).2]
        obtain ⟨u, w, huw⟩ := hcop 0
        intro h0
        have := congrArg (Polynomial.eval (-(c 0 1 : ℂ) / (c 0 2 : ℂ))) huw
        have h2' : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ht, eval_dehomogenization_2,
          hH, h0] at this
        simp only [polynomial_expression_bound_map_of_monomials, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
          mul_one] at this
        field_simp at this
        ring_nf at this
        simp at this
      · intro s
        have : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        simp only [polynomial_expression_bound_map_of_monomials]
        field_simp
        ring
  obtain ⟨p0, p1, q0, bracket_quadratic_form_le, co_mul_vec_eq_map_of_real_mul_vec, coefficient_linear_map_3⟩ := key
  set g := MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
    Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X] Φ with hg
  have hgd : g.natDegree = Φ.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (affine_substitution_degree_bound_1 Φ _ le_rfl _ _ _ _).1 co_mul_vec_eq_map_of_real_mul_vec
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, Polynomial.natDegree_zero] at hgd
    omega
  obtain ⟨t0, exc_101⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hg0, hgd]
    exact_mod_cast (by omega : Φ.totalDegree ≠ 0))
  refine ⟨p0 + p1 * t0, q0 + bracket_quadratic_form_le * t0, ?_, coefficient_linear_map_3 t0⟩
  rw [Polynomial.IsRoot, hg, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at exc_101
  have e : (fun i => Polynomial.aeval t0 (![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C bracket_quadratic_form_le * Polynomial.X] i)) = ![p0 + p1 * t0, q0 + bracket_quadratic_form_le * t0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at exc_101
  exact exc_101

theorem curve_polynomial_nat_degree_pos (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) : 0 < f.natDegree := by
  obtain ⟨first_variable_not_mem_ideal, pol_105, h1, h2⟩ := exists_affine_curve_point n c f Φ x y hP
  have hx := hP.cover.2 first_variable_not_mem_ideal pol_105 h1 (Or.inr ⟨0, h2⟩)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  by_contra h0
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
  rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx
  rw [hx, map_zero] at hc
  exact eq_zero_of_rat_mul_integral hc

theorem curve_at_infinity_derivation_estimate (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_over_complex v ∧ v (Polynomial.aeval x f) < 1)
    (φ : L) (hφ : φ ≠ 0) (S : Finset (Valuation L Γ)) (m : Valuation L Γ → ℤ)
    (hS : ∀ v ∈ S, valuation_over_complex v) (hm : ∀ v, v ∉ S → m v = 0)
    (hreg : ∀ v, valuation_over_complex v → ∀ π : L, sum_109 (v π) = 1 → v φ ≤ v (π ^ m v * E π)) :
    2 * (Φ.totalDegree : ℤ) + ∑ v ∈ S, m v ≤ ∑ v ∈ T, (sum_109 (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hxt : Transcendental ℂ x := hP.field.2.1
  have hx0 : x ≠ 0 := hxt.ne_zero
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  have is_unit_of_matrix_base_change : f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (algebraMap ℤ ℂ))).2 eq_zero_of_rat_mul_integral
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h
    apply hxt
    refine ⟨f.map (algebraMap ℤ ℂ), is_unit_of_matrix_base_change, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  have exists_weighted_homogeneous_monic_relation := curve_polynomial_nat_degree_pos n c f Φ x y hP
  have uniformizer_ne_zero_1 : ∀ (v : Valuation L Γ) (π : L), sum_109 (v π) = 1 → π ≠ 0 := by
    rintro v π h rfl
    simp [sum_109] at h
  obtain ⟨hypersurface_coefficients, h_loc_23508, h_arg_14782, -⟩ := exists_finite_support_order_sum_zero hL x hx0
  set P := hypersurface_coefficients.filter (fun v => 1 < v x) with h_loc_20177
  have hP' : ∀ v, v ∈ P ↔ valuation_over_complex v ∧ 1 < v x := by
    intro v
    rw [h_loc_20177, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h_loc_23508 v h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hn
      have h3 := h_arg_14782 v h1 hn
      have h4 := (one_lt_iff_order_neg h1.1 hx0).1 h2
      omega
  have h_mem_1447 : ∀ v ∈ P, sum_109 (v x) = -1 := by
    intro v wed_100
    obtain ⟨hv1, polynomial_span_condition_holds⟩ := (hP' v).1 wed_100
    obtain ⟨π, hπ⟩ := hv1.2
    exact ((plane_curve_derivation_estimate n c f Φ x y hP E hE v hv1 π hπ).2.2 polynomial_span_condition_holds).1
  have hPf : ∀ v ∈ P, sum_109 (v (Polynomial.aeval x f)) = -(f.natDegree : ℤ) := by
    intro v wed_100
    rw [order_aeval_at_pole ((hP' v).1 wed_100).1.1 f eq_zero_of_rat_mul_integral x ((hP' v).1 wed_100).2, h_mem_1447 v wed_100]
    ring
  have h_lt_438 : ∀ v ∈ T, 0 < sum_109 (v (Polynomial.aeval x f)) := fun v wed_100 =>
    (complex_place_lt_one_iff ((hT v).1 wed_100).1.1 hfx).1 ((hT v).1 wed_100).2
  have hdis : Disjoint T P := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := h_lt_438 v h1
    rw [hPf v h2] at this
    omega
  have hunit : ∀ v, valuation_over_complex v → v ∉ T → v ∉ P → v x ≤ 1 ∧ v (Polynomial.aeval x f) = 1 := by
    intro v wed_100 h1 h2
    have hx1 : v x ≤ 1 := not_lt.mp fun h => h2 ((hP' v).2 ⟨wed_100, h⟩)
    refine ⟨hx1, le_antisymm (place_int_poly_aeval_le_one wed_100.1 f x hx1) ?_⟩
    exact not_lt.mp fun h => h1 ((hT v).2 ⟨wed_100, h⟩)
  have h_ne_zero_462 : ∀ v ∈ T ∪ P, valuation_over_complex v := by
    intro v wed_100
    rcases Finset.mem_union.mp wed_100 with h | h
    · exact ((hT v).1 h).1
    · exact ((hP' v).1 h).1
  have h_loc_16559 := sum_orders_eq_zero hL _ hfx (T ∪ P) h_ne_zero_462 (by
    intro v wed_100 hn
    rw [Finset.mem_union, not_or] at hn
    rw [(hunit v wed_100 hn.1 hn.2).2, neg_lex_second_one])
  have h_mem_962 : ∑ v ∈ P, sum_109 (v (Polynomial.aeval x f)) = ∑ v ∈ P, -(f.natDegree : ℤ) :=
    Finset.sum_congr rfl fun v wed_100 => by rw [hPf v wed_100]
  rw [Finset.sum_union hdis, h_mem_962] at h_loc_16559
  obtain ⟨T', hT', -, hsum'⟩ := exists_finite_places_at_infinity n c f Φ x y hP
  have h_loc_10516 : T' = T := Finset.ext fun v => by rw [hT', hT]
  subst h_loc_10516
  have h_mem_2520 : ∑ v ∈ T', sum_109 (v (Polynomial.aeval x f)) = (Φ.totalDegree : ℤ) * f.natDegree := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hsum'
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v wed_100 => ?_
    rw [Int.toNat_of_nonneg (h_lt_438 v wed_100).le]
  have h_loc_1950 : (P.card : ℤ) = Φ.totalDegree := by
    have e : ∑ v ∈ P, -(f.natDegree : ℤ) = -(f.natDegree : ℤ) * P.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h_mem_2520, e] at h_loc_16559
    have hd : (0 : ℤ) < f.natDegree := by exact_mod_cast exists_weighted_homogeneous_monic_relation
    have : (f.natDegree : ℤ) * ((Φ.totalDegree : ℤ) - P.card) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  obtain ⟨h_arg_8689, h_arg_9961, h_arg_14453, -⟩ := exists_finite_support_order_sum_zero hL φ hφ
  set U := S ∪ (T' ∪ P) ∪ h_arg_8689 with h_arg_1752
  have hU : ∀ v ∈ U, valuation_over_complex v := by
    intro v wed_100
    rcases Finset.mem_union.mp wed_100 with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS v h
      · exact h_ne_zero_462 v h
    · exact h_arg_9961 v h
  have h_loc_18500 := sum_orders_eq_zero hL φ hφ U hU (fun v wed_100 hn => h_arg_14453 v wed_100 fun h =>
    hn (Finset.mem_union_right _ h))
  let w : Valuation L Γ → ℤ := fun v =>
    (if v ∈ T' then 1 - sum_109 (v (Polynomial.aeval x f)) else 0) + (if v ∈ P then 2 else 0)
  have h_loc_5629 : ∀ v ∈ U, m v + w v ≤ sum_109 (v φ) := by
    intro v wed_100
    have hv1 := hU v wed_100
    obtain ⟨π, hπ⟩ := hv1.2
    have hπ' := uniformizer_ne_zero_1 v π hπ
    have h := hreg v hv1 π hπ
    have h_loc_1940 : E π ≠ 0 := by
      intro h0
      rw [h0, mul_zero, v.map_zero, le_zero_iff, v.zero_iff] at h
      exact hφ h
    have eva_108 : π ^ m v * E π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ') h_loc_1940
    rw [place_le_iff_order_ge hv1.1 hφ eva_108, place_order_mul v (zpow_ne_zero _ hπ') h_loc_1940,
      place_order_zpow v hπ', hπ] at h
    obtain ⟨constraint_indicator_product, joint_observable_filtration, binary_cubic_value_1⟩ := plane_curve_derivation_estimate n c f Φ x y hP E hE v hv1 π hπ
    have hw : w v = sum_109 (v (E π)) := by
      by_cases h1 : v ∈ T'
      · have h2 : v ∉ P := Finset.disjoint_left.mp hdis h1
        simp only [w, h1, h2, ite_true, ite_false, add_zero]
        rw [constraint_indicator_product ((hT v).1 h1).2]
      · by_cases h2 : v ∈ P
        · simp only [w, h1, h2, ite_true, ite_false, zero_add]
          rw [(binary_cubic_value_1 ((hP' v).1 h2).2).2]
        · simp only [w, h1, h2, ite_false, add_zero]
          obtain ⟨hx1, hf1⟩ := hunit v hv1 h1 h2
          rw [joint_observable_filtration hx1 hf1]
    rw [hw]
    linarith
  have hsub : ∀ {A : Finset (Valuation L Γ)}, A ⊆ U → ∀ g : Valuation L Γ → ℤ,
      ∑ v ∈ U, (if v ∈ A then g v else 0) = ∑ v ∈ A, g v := by
    intro A hA g
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
  have hSU : S ⊆ U := fun v h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hTU : T' ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have h_loc_16544 : P ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have h_loc_8925 : ∑ v ∈ U, m v = ∑ v ∈ S, m v := by
    symm
    apply Finset.sum_subset hSU
    intro v _ hn
    rw [hm v hn]
  have h_mem_1579 : ∑ v ∈ U, w v = ∑ v ∈ T', (1 - sum_109 (v (Polynomial.aeval x f))) +
      ∑ v ∈ P, (2 : ℤ) := by
    simp only [w, Finset.sum_add_distrib]
    rw [hsub hTU, hsub h_loc_16544]
  have h_le_3987 : ∑ v ∈ U, (m v + w v) ≤ ∑ v ∈ U, sum_109 (v φ) := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_add_distrib, h_loc_8925, h_mem_1579, h_loc_18500, Finset.sum_const, nsmul_eq_mul] at h_le_3987
  have shifted_commutator_sandwich_eq_zero : ∑ v ∈ T', (sum_109 (v (Polynomial.aeval x f)) - 1) =
      -∑ v ∈ T', (1 - sum_109 (v (Polynomial.aeval x f))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [shifted_commutator_sandwich_eq_zero]
  linarith

def integer_weight_map (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem order_of_integer (n : ℤ) : sum_109 (integer_weight_map n) = n := by
  unfold sum_109 integer_weight_map
  rw [dif_neg WithZero.coe_ne_zero]
  simp

theorem order_section_mul (m n : ℤ) :
    integer_weight_map m * integer_weight_map n = integer_weight_map (m + n) := by
  unfold integer_weight_map
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex (((0 : ℝ), -m) + ((0 : ℝ), -n)) = _
  simp only [Prod.mk_add_mk, add_zero]
  ring_nf

theorem discrete_value_zero : integer_weight_map 0 = 1 := by
  unfold integer_weight_map
  simp
  rfl

theorem scale_le_iff_ge (m n : ℤ) : integer_weight_map m ≤ integer_weight_map n ↔ n ≤ m := by
  unfold integer_weight_map
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem value_lt_iff_exponent_gt (m n : ℤ) : integer_weight_map m < integer_weight_map n ↔ n < m := by
  rw [lt_iff_not_ge, scale_le_iff_ge]
  omega

theorem eq_order_section_of_level_zero (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) : γ = integer_weight_map (sum_109 γ) := by
  unfold eta_100 at hl
  unfold sum_109 integer_weight_map
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  have hx : ∀ q : ℝ ×ₗ ℤ, (ofLex q).1 = 0 → q = toLex ((0 : ℝ), (ofLex q).2) := by
    intro q hq
    rw [← hq]
    rfl
  exact congrArg Multiplicative.ofAdd (hx _ hl)

theorem unit_order_zero : sum_109 (1 : Γ) = 0 := by
  rw [← discrete_value_zero, order_of_integer]

theorem sum_compl_coordinates_zero : sum_109 (0 : Γ) = 0 := by
  unfold sum_109
  simp

theorem valuation_eq_of_order {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {g : L} (hg : g ≠ 0) : v g = integer_weight_map (sum_109 (v g)) :=
  eq_order_section_of_level_zero _ ((Valuation.ne_zero_iff v).2 hg) (wed_100.1 g)

theorem place_order_mul_2 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    sum_109 (v (g * h)) = sum_109 (v g) + sum_109 (v h) := by
  rw [map_mul, valuation_eq_of_order wed_100 hg, valuation_eq_of_order wed_100 hh, order_section_mul, order_of_integer,
    order_of_integer, order_of_integer]

theorem order_pow_2 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {g : L} (hg : g ≠ 0) (n : ℕ) : sum_109 (v (g ^ n)) = n * sum_109 (v g) := by
  induction n with
  | zero => simp [unit_order_zero]
  | succ k ih =>
    rw [pow_succ, place_order_mul_2 wed_100 (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem order_valuation_inv {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {g : L} (hg : g ≠ 0) : sum_109 (v g⁻¹) = - sum_109 (v g) := by
  have h := place_order_mul_2 wed_100 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one] at h
  have h1 := unit_order_zero
  omega

theorem value_le_iff_order_ge {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ sum_109 (v h) ≤ sum_109 (v g) := by
  rw [valuation_eq_of_order wed_100 hg, valuation_eq_of_order wed_100 hh, scale_le_iff_ge, order_of_integer,
    order_of_integer]

theorem valuation_lt_iff_order_gt {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g < v h ↔ sum_109 (v h) < sum_109 (v g) := by
  rw [valuation_eq_of_order wed_100 hg, valuation_eq_of_order wed_100 hh, value_lt_iff_exponent_gt, order_of_integer,
    order_of_integer]

theorem valuation_le_one_iff_order_nonneg_2 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ sum_109 (v g) := by
  rw [valuation_eq_of_order wed_100 hg, ← discrete_value_zero, scale_le_iff_ge, order_of_integer]

theorem lt_one_iff_order_pos_2 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {g : L} (hg : g ≠ 0) : v g < 1 ↔ 0 < sum_109 (v g) := by
  rw [valuation_eq_of_order wed_100 hg, ← discrete_value_zero, value_lt_iff_exponent_gt, order_of_integer]

theorem place_base_nonzero_eq_one {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) {q : K} (hq : q ≠ 0) : v (algebraMap K L q) = 1 := by
  rw [valuation_eq_of_order wed_100 ((map_ne_zero _).2 hq), wed_100.2 q, discrete_value_zero]

theorem place_apply_algebra_map_le_one {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) (q : K) : v (algebraMap K L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [place_base_nonzero_eq_one wed_100 hq]

theorem place_int_cast_le_one_1 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (wed_100 : Place_1 K v) (c : ℤ) : v (c : L) ≤ 1 := by
  have h := place_apply_algebra_map_le_one wed_100 (c : K)
  rwa [map_intCast] at h

theorem valuation_eq_one_of_sum_eq_zero {K L : Type} [Field K] [Field L] [Algebra K L]
    {v : Valuation L Γ} (wed_100 : Place_1 K v) {g : L} (hg : g ≠ 0) (h : sum_109 (v g) = 0) : v g = 1 := by
  rw [valuation_eq_of_order wed_100 hg, h, discrete_value_zero]

theorem valuation_aeval_le_one_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) (P : Polynomial ℂ) {r : L} (hr : v r ≤ 1) :
    v (Polynomial.aeval r P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (place_apply_algebra_map_le_one wed_100 _) (pow_le_one' hr i)

theorem generator_minor_det_ne_zero (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = polynomial_expression_bound_map_of_monomials c z x y) :
    Matrix.det (fun i j : Fin 3 => c (Fin.castSucc i) j) ≠ 0 := by
  obtain ⟨map_zeta_ratio_inv_action, x1, mixed_anticommutator_eq_scaled_delta, h1⟩ := hon ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨determinant_product_equations_of_fintype, deformed_anticommutator, y2, h2⟩ := hon ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨unit_equation_ratio_height_le, cubic_parameter_bound, h_le_4472, h3⟩ := hon ![0, 0, 1, -1] (by simp [Fin.sum_univ_four])
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  let P : Matrix (Fin 3) (Fin 3) ℤ := fun j k => ![![map_zeta_ratio_inv_action, x1, mixed_anticommutator_eq_scaled_delta], ![determinant_product_equations_of_fintype, deformed_anticommutator, y2], ![unit_equation_ratio_height_le, cubic_parameter_bound, h_le_4472]] k j
  have h_le_5717 : B * P = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
    ext i k
    have e1 := congrFun h1 (Fin.castSucc i)
    have e2 := congrFun h2 (Fin.castSucc i)
    have spe_100 := congrFun h3 (Fin.castSucc i)
    simp only [polynomial_expression_bound_map_of_monomials] at e1 e2 spe_100
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [B, P] at e1 e2 spe_100 ⊢ <;> linarith
  have dif_105 : B.det * P.det = 1 := by
    rw [← Matrix.det_mul, h_le_5717, Matrix.det_fin_three]
    simp
  intro h
  change B.det = 0 at h
  rw [h, zero_mul] at dif_105
  exact zero_ne_one dif_105

theorem exists_nonzero_frame_coordinate (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = polynomial_expression_bound_map_of_monomials c z x y)
    (K : Type) [Field K] [CharZero K] (x0 frame_residual : K) : ∃ i, polynomial_expression_bound_map_of_monomials c 1 x0 frame_residual i ≠ 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := generator_minor_det_ne_zero c hon
  by_contra szp_100
  simp only [not_exists, ne_eq, not_not] at szp_100
  let parameter_matrix_3 : Matrix (Fin 3) (Fin 3) K := fun i j => (c (Fin.castSucc i) j : K)
  have hBK : (Int.castRingHom K).mapMatrix B = parameter_matrix_3 := by
    ext i j
    rfl
  have hK : parameter_matrix_3.det ≠ 0 := by
    rw [← hBK, ← RingHom.map_det]
    simpa using hB
  have wed_100 : Matrix.mulVec parameter_matrix_3 ![1, x0, frame_residual] = 0 := by
    ext i
    have := szp_100 (Fin.castSucc i)
    simp only [polynomial_expression_bound_map_of_monomials] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, parameter_matrix_3]
    fin_cases i <;> simpa using this
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hK wed_100) 0
  simp at h0

theorem constant_frame_coordinates_constraint (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = polynomial_expression_bound_map_of_monomials c z x y)
    {L : Type} [Field L] [Algebra ℂ L] (x y g : L) (hg : g ≠ 0) (a : Fin 4 → ℂ)
    (ha : ∀ i, polynomial_expression_bound_map_of_monomials c 1 x y i = algebraMap ℂ L (a i) * g) : ∃ q : ℂ, x = algebraMap ℂ L q := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := generator_minor_det_ne_zero c hon
  let A := B.adjugate
  have hAB : A * B = B.det • (1 : Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul B
  let u : Fin 3 → L := ![1, x, y]
  have hl : ∀ k, polynomial_expression_bound_map_of_monomials c 1 x y (Fin.castSucc k) = ∑ j, (B k j : L) * u j := by
    intro k
    simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_three, B, u]
  have h_le_7886 : ∀ r j, ∑ k, (A r k : L) * (B k j : L) = if r = j then (B.det : L) else 0 := by
    intro r j
    have e := congrFun (congrFun hAB r) j
    rw [Matrix.mul_apply] at e
    have e' := congrArg (fun z : ℤ => (z : L)) e
    simp only [Int.cast_sum, Int.cast_mul] at e'
    rw [e']
    simp [Matrix.one_apply]
  have key : ∀ r, ∑ k, (A r k : L) * polynomial_expression_bound_map_of_monomials c 1 x y (Fin.castSucc k) = (B.det : L) * u r := by
    intro r
    simp_rw [hl, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h_le_7886]
    simp
  let α : Fin 3 → ℂ := fun r => ∑ k, (A r k : ℂ) * a (Fin.castSucc k)
  have hα : ∀ r, algebraMap ℂ L (α r) * g = (B.det : L) * u r := by
    intro r
    rw [← key r]
    simp only [α, map_sum, map_mul, map_intCast, Finset.sum_mul, ha, mul_assoc]
  have h0 := hα 0
  have h1 := hα 1
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hd : (B.det : L) ≠ 0 := by exact_mod_cast hB
  have ha0 : algebraMap ℂ L (α 0) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h0
    exact hd h0.symm
  refine ⟨α 1 / α 0, ?_⟩
  rw [map_div₀, eq_div_iff ha0]
  apply mul_right_cancel₀ hg
  linear_combination x * h0 - h1

theorem one_le_total_degree_of_irreducible_2 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  rw [hC] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.2 hq).map C)

theorem bivariate_monomial_degree (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem top_second_coeff_ne_zero (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : PlaneCurveAtInfinity n c f Φ L x y) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hpos := one_le_total_degree_of_irreducible_2 Φ hP.minimal_relation_of_independent_eval.1
  have exists_weighted_homogeneous_monic_relation := (hP.inf _ rfl).1
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [homogeneousComponent_apply, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have hm1 : m 1 < Φ.totalDegree := by
      rw [bivariate_monomial_degree] at hm
      by_contra hc
      have hm0 : m 0 = 0 := by omega
      apply hm.1
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp <;> omega
      rw [this, h0]
    calc (algebraMap ℂ (Polynomial ℂ) (Φ.coeff m) * Polynomial.X ^ m 1).natDegree
        ≤ m 1 := by
          rw [Polynomial.algebraMap_apply]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem curve_pole_comparison (Φ : MvPolynomial (Fin 2) ℂ)
    (hlead : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (wed_100 : Place_1 ℂ v) (x y : L) (hx : x ≠ 0) (hΦ : aeval ![x, y] Φ = 0)
    (h1 : 1 < v y) (h2 : v x < v y) : False := by
  set de := Φ.totalDegree with hde
  set ms : Fin 2 →₀ ℕ := Finsupp.single 1 de with hms
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_of_ge zero_le h1
  have h_mem_2506 : sum_109 (v y) < 0 := by
    have := (valuation_lt_iff_order_gt wed_100 one_ne_zero hy).1 (by rwa [map_one])
    rwa [map_one, unit_order_zero] at this
  have h_lt_1097 : sum_109 (v y) < sum_109 (v x) := (valuation_lt_iff_order_gt wed_100 hx hy).1 h2
  let t : (Fin 2 →₀ ℕ) → L := fun m => algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)
  have hsum : aeval ![x, y] Φ = ∑ m ∈ Φ.support, t m := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [t, Fin.prod_univ_two]
  have h_mem_523 : ms ∈ Φ.support := MvPolynomial.mem_support_iff.2 hlead
  have finite_criterion_of_specialization : ∀ m, Φ.coeff m ≠ 0 →
      t m ≠ 0 ∧ sum_109 (v (t m)) = m 0 * sum_109 (v x) + m 1 * sum_109 (v y) := by
    intro m hm
    have eva_108 : algebraMap ℂ L (Φ.coeff m) ≠ 0 := (map_ne_zero _).2 hm
    have h0 : sum_109 (v (algebraMap ℂ L (Φ.coeff m))) = 0 := wed_100.2 (Φ.coeff m)
    have hxy : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine ⟨mul_ne_zero eva_108 hxy, ?_⟩
    rw [place_order_mul_2 wed_100 eva_108 hxy, place_order_mul_2 wed_100 (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      order_pow_2 wed_100 hx, order_pow_2 wed_100 hy, h0, zero_add]
  obtain ⟨height_comparison_of_auxiliary_hypotheses, hto⟩ := finite_criterion_of_specialization ms (MvPolynomial.mem_support_iff.1 h_mem_523)
  have hlt : v (∑ m ∈ Φ.support.erase ms, t m) < v (t ms) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff v).2 height_comparison_of_auxiliary_hypotheses)
    intro m hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at hm
    obtain ⟨hmn, hmo⟩ := finite_criterion_of_specialization m hm.2
    rw [valuation_lt_iff_order_gt wed_100 hmn height_comparison_of_auxiliary_hypotheses, hto, hmo]
    have con_105 : m 0 + m 1 ≤ de := by
      have := le_totalDegree (MvPolynomial.mem_support_iff.2 hm.2)
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    have h_le_2147 : ((m 0 : ℕ) : ℤ) + (m 1 : ℕ) ≤ (de : ℤ) := by exact_mod_cast con_105
    have e1 : ((ms 0 : ℕ) : ℤ) = 0 := by simp [ms]
    have e2 : ((ms 1 : ℕ) : ℤ) = de := by simp [ms]
    rw [e1, e2]
    by_cases h0 : m 0 = 0
    · have h_loc_21736 : m 1 < de := by
        by_contra hc
        apply hm.1
        ext i
        fin_cases i <;> simp [ms] <;> omega
      have h_loc_7385 : ((m 1 : ℕ) : ℤ) < de := by exact_mod_cast h_loc_21736
      rw [h0]
      push_cast
      nlinarith
    · have h_loc_23187 : (1 : ℤ) ≤ ((m 0 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_le_mul_of_nonneg_left h_lt_1097.le (by omega : (0 : ℤ) ≤ ((m 0 : ℕ) : ℤ)),
        mul_nonneg (by omega : (0 : ℤ) ≤ (de : ℤ)     - (m 0 : ℕ) - (m 1 : ℕ))
          (by omega : (0 : ℤ) ≤ - sum_109 (v y))]
  have height_cons_one_le_sum : v (aeval ![x, y] Φ) = v (t ms) := by
    rw [hsum, ← Finset.add_sum_erase _ _ h_mem_523, Valuation.map_add_eq_of_lt_left _ hlt]
  rw [hΦ, map_zero] at height_cons_one_le_sum
  exact (Valuation.ne_zero_iff v).2 height_comparison_of_auxiliary_hypotheses height_cons_one_le_sum.symm

theorem leading_form_small_at_infinity (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (wed_100 : Place_1 ℂ v) (x y : L) (hΦ : aeval ![x, y] Φ = 0) (hx : x ≠ 0)
    (hs : v x⁻¹ < 1) (hr : v (y / x) ≤ 1) :
    v (Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
  set de := Φ.totalDegree with hde
  set r := y / x with h_arg_5195
  have hy : y = r * x := by rw [h_arg_5195]; field_simp
  set T : (Fin 2 →₀ ℕ) → L :=
    fun m => algebraMap ℂ L (Φ.coeff m) * r ^ (m 1) * x⁻¹ ^ (de - (m 0 + m 1)) with hT
  have exists_weighted_homogeneous_monic_relation : ∀ m ∈ Φ.support, m 0 + m 1 ≤ de := by
    intro m hm
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hsum : x ^ de * ∑ m ∈ Φ.support, T m = 0 := by
    rw [← hΦ]
    conv_rhs => rw [Φ.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := exists_weighted_homogeneous_monic_relation m hm
    obtain ⟨k, hk⟩ : ∃ k, de = m 0 + m 1 + k := ⟨de - (m 0 + m 1), by omega⟩
    rw [hk, show m 0 + m 1 + k - (m 0 + m 1) = k by omega, hy, mul_pow, inv_pow]
    field_simp
    ring
  have h_loc_544 : ∑ m ∈ Φ.support, T m = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hx)
  have htop : Polynomial.aeval r
      (aeval ![1, Polynomial.X] (homogeneousComponent de Φ) : Polynomial ℂ) =
      ∑ m ∈ Φ.support with m.degree = de, T m := by
    rw [homogeneousComponent_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have par_101 : m 0 + m 1 = de := by
      have := (Finset.mem_filter.1 hm).2
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, par_101, Nat.sub_self, pow_zero, mul_one]
    simp
  have h_mem_588 : v (∑ m ∈ Φ.support with ¬ m.degree = de, T m) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro m hm
    obtain ⟨hm1, par_101⟩ := Finset.mem_filter.1 hm
    have hlt : m 0 + m 1 < de := by
      have h := exists_weighted_homogeneous_monic_relation m hm1
      have : m.degree = m 0 + m 1 := by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    simp only [hT, map_mul, map_pow]
    have h1 : v (algebraMap ℂ L (Φ.coeff m)) * v r ^ (m 1) ≤ 1 :=
      mul_le_one' (place_apply_algebra_map_le_one wed_100 _) (pow_le_one' hr _)
    have h2 : v x⁻¹ ^ (de - (m 0 + m 1)) < 1 := pow_lt_one' hs (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hsplit := Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m.degree = de) T
  rw [h_loc_544, ← htop] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit, Valuation.map_neg]
  exact h_mem_588

theorem curve_coordinate_bounds_at_pole (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : PlaneCurveAtInfinity n c f Φ L x y) {v : Valuation L Γ} (wed_100 : Place_1 ℂ v) (hx : 1 < v x) :
    ∀ j, v (polynomial_expression_bound_map_of_monomials c 1 x y j) = v x := by
  have hΦ := hP.field.2.2.2.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxo : sum_109 (v x) < 0 :=
    lt_of_not_ge fun h => (not_le.2 hx) ((valuation_le_one_iff_order_nonneg_2 wed_100 hx0).2 h)
  have hs : v x⁻¹ < 1 := (lt_one_iff_order_pos_2 wed_100 (inv_ne_zero hx0)).2 (by
    rw [order_valuation_inv wed_100 hx0]
    omega)
  have hyx : v y ≤ v x := by
    by_contra h
    push Not at h
    exact curve_pole_comparison Φ (top_second_coeff_ne_zero n c f Φ x y hP) wed_100 x y hx0 hΦ (lt_trans hx h) h
  have hr : v (y / x) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [div_eq_mul_inv, valuation_le_one_iff_order_nonneg_2 wed_100 (mul_ne_zero hy0 (inv_ne_zero hx0)),
      place_order_mul_2 wed_100 hy0 (inv_ne_zero hx0), order_valuation_inv wed_100 hx0]
    have := (value_le_iff_order_ge wed_100 hy0 hx0).1 hyx
    omega
  intro j
  have htop := leading_form_small_at_infinity Φ wed_100 x y hΦ hx0 hs hr
  obtain ⟨A, B, hAB⟩ := (hP.inf _ rfl).2.2 j
  have he := congrArg (Polynomial.aeval (y / x)) hAB
  simp only [map_add, map_mul, map_one] at he
  have hl : Polynomial.aeval (y / x) (polynomial_expression_bound_map_of_monomials c (0 : Polynomial ℂ) 1 Polynomial.X j) =
      (c j 1 : L) + (c j 2 : L) * (y / x) := by
    simp [polynomial_expression_bound_map_of_monomials]
  rw [hl] at he
  set l := (c j 1 : L) + (c j 2 : L) * (y / x) with h_arg_66
  have hA := valuation_aeval_le_one_1 wed_100 A hr
  have hB := valuation_aeval_le_one_1 wed_100 B hr
  have h1 : v (Polynomial.aeval (y / x) A * Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hA) htop
  have h2 : v (Polynomial.aeval (y / x) B * l) = 1 := by
    have : Polynomial.aeval (y / x) B * l = 1 + -(Polynomial.aeval (y / x) A *
        Polynomial.aeval (y / x)
          (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) := by
      rw [← he]
      ring
    rw [this, Valuation.map_add_eq_of_lt_left, map_one]
    rw [Valuation.map_neg, map_one]
    exact h1
  have level_ne_one : v l ≤ 1 := by
    rw [h_arg_66]
    apply Valuation.map_add_le v (place_int_cast_le_one_1 wed_100 _)
    rw [map_mul]
    exact mul_le_one' (place_int_cast_le_one_1 wed_100 _) hr
  have hlv : v l = 1 := by
    refine le_antisymm level_ne_one ?_
    rw [map_mul] at h2
    calc (1 : Γ) = v (Polynomial.aeval (y / x) B) * v l := h2.symm
      _ ≤ v l := mul_le_of_le_one_left' hB
  have coefficient_linear_map_3 : polynomial_expression_bound_map_of_monomials c 1 x y j = x * (l + (c j 0 : L) * x⁻¹) := by
    simp only [polynomial_expression_bound_map_of_monomials, h_arg_66]
    field_simp
    ring
  rw [coefficient_linear_map_3, map_mul, Valuation.map_add_eq_of_lt_left, hlv, mul_one]
  rw [hlv, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_int_cast_le_one_1 wed_100 _)) hs

theorem map_aeval_first_variable {A : Type} [CommRing A] (φ : MvPolynomial (Fin 2) ℂ →+* A)
    (f : Polynomial ℤ) :
    φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) = Polynomial.aeval (φ (X 0)) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom (X 0) f).symm

theorem curve_coordinate_bounds_at_finite_place (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : PlaneCurveAtInfinity n c f Φ L x y) (v : Valuation L Γ) (wed_100 : valuation_over_complex v) (hx : v x ≤ 1) :
    (∀ i, v (polynomial_expression_bound_map_of_monomials c 1 x y i) ≤ 1) ∧ (∃ j, v (polynomial_expression_bound_map_of_monomials c 1 x y j) = 1) ∧
      (∀ i, v (polynomial_expression_bound_map_of_monomials c 1 x y i) < 1 → v (Polynomial.aeval x f) < 1) := by
  have mat_106 : Place_1 ℂ v := wed_100.1
  have hx0 : x ≠ 0 := fun h => hP.field.2.1 (h ▸ isAlgebraic_zero)
  have hy : v y ≤ 1 := by
    by_contra hy
    replace hy := not_le.1 hy
    exact curve_pole_comparison Φ (top_second_coeff_ne_zero n c f Φ x y hP) mat_106 x y hx0 hP.field.2.2.2.1 hy
      (lt_of_le_of_lt hx hy)
  have hle : ∀ i, v (polynomial_expression_bound_map_of_monomials c 1 x y i) ≤ 1 := by
    intro i
    unfold polynomial_expression_bound_map_of_monomials
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [mul_one]; exact place_int_cast_le_one_1 mat_106 _
    · rw [map_mul]; exact mul_le_one' (place_int_cast_le_one_1 mat_106 _) hx
    · rw [map_mul]; exact mul_le_one' (place_int_cast_le_one_1 mat_106 _) hy
  obtain ⟨x0, frame_residual, hE⟩ := exists_residue_pair_1 hP.field.1 v wed_100 x y hx hy
  have coefficient_linear_map_3 : ∀ i, v (polynomial_expression_bound_map_of_monomials c 1 x y i) < 1 ↔ polynomial_expression_bound_map_of_monomials c 1 x0 frame_residual i = 0 := by
    intro i
    have h := hE (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1)
    simpa [polynomial_expression_bound_map_of_monomials] using h
  have h_loc_3015 : eval ![x0, frame_residual] Φ = 0 := by
    have h := (hE Φ).1
    rw [hP.field.2.2.2.1, map_zero] at h
    exact h zero_lt_one
  have h_le_4646 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := map_aeval_first_variable (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom f
    simpa using h
  have hfC : eval ![x0, frame_residual] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x0 f := by
    have h := map_aeval_first_variable (eval ![x0, frame_residual]) f
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := exists_nonzero_frame_coordinate c hP.exists_theta_mem_mul_with_smul_identity ℂ x0 frame_residual
    exact ⟨j, le_antisymm (hle j) (not_lt.1 fun h => hj ((coefficient_linear_map_3 j).1 h))⟩
  · intro i hi
    have h0 : Polynomial.aeval x0 f = 0 := hP.cover.2 x0 frame_residual h_loc_3015 (Or.inr ⟨i, (coefficient_linear_map_3 i).1 hi⟩)
    have h := (hE (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)).2
    rw [hfC, h_le_4646] at h
    exact h h0

theorem plane_curve_infinity_estimate (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_over_complex v ∧ v (Polynomial.aeval x f) < 1) :
    (∀ v, valuation_over_complex v → ∀ i, 1 ≤ valuation_pow_degree_le_of_total_degree_le v (polynomial_expression_bound_map_of_monomials c 1 x y) i →
      v ∈ T ∧ valuation_pow_degree_le_of_total_degree_le v (polynomial_expression_bound_map_of_monomials c 1 x y) i = sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y i))) ∧
    (¬ four_integer_conditions ℂ (polynomial_expression_bound_map_of_monomials c 1 x y) (fun _ e => e = 0 ∨ 7 ≤ e) →
      ∃ v ∈ T, ∃ i, 1 ≤ sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y i)) ∧ sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y i)) ≤ 6) ∧
    ∃ i j, Transcendental ℂ (polynomial_expression_bound_map_of_monomials c 1 x y i / polynomial_expression_bound_map_of_monomials c 1 x y j) := by
  have h_loc_7392 := hP.field
  have hx0 : x ≠ 0 := fun h => h_loc_7392.2.1 (h ▸ isAlgebraic_zero)
  have eva_108 : ∀ i, polynomial_expression_bound_map_of_monomials c 1 x y i ≠ 0 := h_loc_7392.2.2.2.2.2.1
  have hnA : ∀ v : Valuation L Γ, ∃ j, n746359 v (polynomial_expression_bound_map_of_monomials c 1 x y) = v (polynomial_expression_bound_map_of_monomials c 1 x y j) := by
    intro v
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (polynomial_expression_bound_map_of_monomials c 1 x y i))
    exact ⟨j, hj⟩
  have h_loc_23654 : ∀ v : Valuation L Γ, Place_1 ℂ v → ∀ i, 1 < v x → valuation_pow_degree_le_of_total_degree_le v (polynomial_expression_bound_map_of_monomials c 1 x y) i = 0 := by
    intro v wed_100 i hx
    have h := curve_coordinate_bounds_at_pole n c f Φ x y hP wed_100 hx
    obtain ⟨j, hj⟩ := hnA v
    unfold valuation_pow_degree_le_of_total_degree_le
    rw [hj, h i, h j, sub_self]
  have bounded_field_representation_one : ∀ v : Valuation L Γ, (∀ i, v (polynomial_expression_bound_map_of_monomials c 1 x y i) ≤ 1) →
      (∃ j, v (polynomial_expression_bound_map_of_monomials c 1 x y j) = 1) → n746359 v (polynomial_expression_bound_map_of_monomials c 1 x y) = 1 := by
    intro v hle ⟨j, hj⟩
    refine le_antisymm (Finset.sup_le fun i _ => hle i) ?_
    rw [← hj]
    exact Finset.le_sup (f := fun i => v (polynomial_expression_bound_map_of_monomials c 1 x y i)) (Finset.mem_univ j)
  have hfo : ∀ v, valuation_over_complex v → v x ≤ 1 → ∀ i,
      valuation_pow_degree_le_of_total_degree_le v (polynomial_expression_bound_map_of_monomials c 1 x y) i = sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y i)) ∧ 0 ≤ sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y i)) ∧
        (1 ≤ sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y i)) → v ∈ T) := by
    intro v wed_100 hx i
    obtain ⟨hle, hj, hf⟩ := curve_coordinate_bounds_at_finite_place n c f Φ x y hP v wed_100 hx
    refine ⟨?_, (valuation_le_one_iff_order_nonneg_2 wed_100.1 (eva_108 i)).1 (hle i), fun h1 =>
      (hT v).2 ⟨wed_100, hf i ((lt_one_iff_order_pos_2 wed_100.1 (eva_108 i)).2 (by omega))⟩⟩
    unfold valuation_pow_degree_le_of_total_degree_le
    rw [bounded_field_representation_one v hle hj, unit_order_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v wed_100 i hi
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, -, h3⟩ := hfo v wed_100 hx i
      exact ⟨h3 (by omega), h1⟩
    · have := h_loc_23654 v wed_100.1 i (not_le.1 hx)
      omega
  · intro hW
    simp only [four_integer_conditions, not_forall, not_or, not_le] at hW
    obtain ⟨v, wed_100, ht, i, mul_vec_mem_kernel, h_arg_12908⟩ := hW
    have hnp : valuation_over_complex v := ⟨wed_100, ht⟩
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hfo v hnp hx i
      rw [h1] at mul_vec_mem_kernel h_arg_12908
      exact ⟨v, h3 (by omega), i, by omega, by omega⟩
    · have := h_loc_23654 v wed_100 i (not_le.1 hx)
      omega
  · by_contra hno
    simp only [not_exists] at hno
    have ha : ∀ i, ∃ a : ℂ, polynomial_expression_bound_map_of_monomials c 1 x y i = algebraMap ℂ L a * polynomial_expression_bound_map_of_monomials c 1 x y 0 := by
      intro i
      have dependent_of_height_axioms : IsAlgebraic ℂ (polynomial_expression_bound_map_of_monomials c 1 x y i / polynomial_expression_bound_map_of_monomials c 1 x y 0) := by
        have h := hno i 0
        unfold Transcendental at h
        exact not_not.1 h
      obtain ⟨a, ha⟩ := h_loc_7392.1.2 _ dependent_of_height_axioms
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ (eva_108 0)]⟩
    choose a ha using ha
    obtain ⟨q, hq⟩ := constant_frame_coordinates_constraint c hP.exists_theta_mem_mul_with_smul_identity x y _ (eva_108 0) a ha
    exact h_loc_7392.2.1 (hq ▸ isAlgebraic_algebraMap q)

theorem aeval_mem_valuation_subring_of_constants_mem {L : Type} [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) (q : Polynomial ℂ) {x : L} (hx : x ∈ O) :
    Polynomial.aeval x q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hO c) (pow_mem hx n)

theorem mem_of_sq_mem_1 {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ^ 2 ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact zero_mem O
    · have : x = x ^ 2 * x⁻¹ := by field_simp
      rw [this]; exact mul_mem hx h

theorem valuation_lt_one_of_inv_not_mem_3 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ∈ O)
    (hx' : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  rw [map_inv₀] at hx'
  refine lt_of_le_of_ne hx fun h => hx' ?_
  rw [h, inv_one]

theorem valuation_eq_one_of_inv_mem_2 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ O) (hx' : x⁻¹ ∈ O) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  have h1 : (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := by
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  refine le_antisymm hx ?_
  calc (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := h1
    _ ≤ 1 * O.valuation x := mul_le_mul_left hx' _
    _ = O.valuation x := one_mul _

theorem aeval_low_degree_expansion {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ)
    (exists_weighted_homogeneous_monic_relation : p.natDegree = 3) (x : L) :
    Polynomial.aeval x p = algebraMap ℂ L (p.coeff 0) + algebraMap ℂ L (p.coeff 1) * x +
      algebraMap ℂ L (p.coeff 2) * x ^ 2 + algebraMap ℂ L (p.coeff 3) * x ^ 3 ∧
    Polynomial.aeval x (Polynomial.derivative p) = algebraMap ℂ L (p.coeff 1) +
      2 * algebraMap ℂ L (p.coeff 2) * x + 3 * algebraMap ℂ L (p.coeff 3) * x ^ 2 := by
  have hp : p = ∑ i ∈ Finset.range 4, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, exists_weighted_homogeneous_monic_relation]
  constructor
  · conv_lhs => rw [hp]
    simp [Finset.sum_range_succ]
  · conv_lhs => rw [hp]
    have h2 : (algebraMap ℂ L) 2 = 2 := map_ofNat _ 2
    simp [Finset.sum_range_succ]
    linear_combination (x ^ 2 * algebraMap ℂ L (p.coeff 3)) * h2

theorem quadratic_curve_differential_relation {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (exists_weighted_homogeneous_monic_relation : p.natDegree = 3) (hz : z ≠ 0)
    (h_lt_49 : z ^ 2 = Polynomial.aeval t p)
    (hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t)
    (O : ValuationSubring L) (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) :
    ∃ c ∈ O, ∃ u ∈ O, z⁻¹ • KaehlerDifferential.D ℂ L t = c • KaehlerDifferential.D ℂ L u := by
  have hmem : ∀ x, x ∈ O ↔ O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff x).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h2 : (2 : L) ∈ O := by have h := hO 2; rwa [map_ofNat] at h
  have h_le_6587 : (2 : L) ≠ 0 := two_ne_zero
  set P' := Polynomial.aeval t (Polynomial.derivative p) with hP'
  by_cases ht : t ∈ O
  · have h_mem_1253 : z ∈ O := mem_of_sq_mem_1 O (h_lt_49 ▸ aeval_mem_valuation_subring_of_constants_mem O hO p ht)
    by_cases hzi : z⁻¹ ∈ O
    · exact ⟨z⁻¹, hzi, t, ht, rfl⟩
    have h_loc_12225 := valuation_lt_one_of_inv_not_mem_3 O h_mem_1253 hzi
    obtain ⟨a, b, hab⟩ : IsCoprime p (Polynomial.derivative p) :=
      PerfectField.separable_iff_squarefree.mpr hp
    have exi_115 := congrArg (Polynomial.aeval t) hab
    simp only [map_add, map_mul, map_one] at exi_115
    rw [← h_lt_49, ← hP'] at exi_115
    have ha := (hmem _).1 (aeval_mem_valuation_subring_of_constants_mem O hO a ht)
    have hb := (hmem _).1 (aeval_mem_valuation_subring_of_constants_mem O hO b ht)
    have h_mem_938 := (hmem _).1 (aeval_mem_valuation_subring_of_constants_mem O hO (Polynomial.derivative p) ht)
    have hv1 : O.valuation P' = 1 := by
      by_contra eva_108
      have hlt : O.valuation P' < 1 := lt_of_le_of_ne h_mem_938 eva_108
      have h1 : O.valuation (Polynomial.aeval t a * z ^ 2) < 1 := by
        rw [map_mul, map_pow]
        calc _ ≤ 1 * O.valuation z ^ 2 := mul_le_mul_left ha _
          _ < 1 := by rw [one_mul]; exact pow_lt_one' h_loc_12225 two_ne_zero
      have h2 : O.valuation (Polynomial.aeval t b * P') < 1 := by
        rw [map_mul]
        calc _ ≤ 1 * O.valuation P' := mul_le_mul_left hb _
          _ < 1 := by rw [one_mul]; exact hlt
      have := O.valuation.map_add_lt h1 h2
      rw [exi_115, map_one] at this
      exact lt_irrefl _ this
    have h_ne_zero_1206 : P' ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine ⟨2 * P'⁻¹, mul_mem h2 ?_, z, h_mem_1253, ?_⟩
    · rw [hmem, map_inv₀, hv1, inv_one]
    · have e : (2 * P'⁻¹) • KaehlerDifferential.D ℂ L z =
          (z⁻¹ * P'⁻¹) • ((2 * z) • KaehlerDifferential.D ℂ L z) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, hK, smul_smul]; congr 1; field_simp
  ·
    have hti : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    have exc_101 : t ≠ 0 := by rintro rfl; exact ht (zero_mem O)
    have hvs : O.valuation t⁻¹ < 1 := valuation_lt_one_of_inv_not_mem_3 O hti (by rwa [inv_inv])
    have hp0 : p ≠ 0 := by rintro rfl; simp at exists_weighted_homogeneous_monic_relation
    have hc3 : p.coeff 3 ≠ 0 := by
      rw [← exists_weighted_homogeneous_monic_relation]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad, h_le_873⟩ := aeval_low_degree_expansion (L := L) p exists_weighted_homogeneous_monic_relation t
    set a0 := algebraMap ℂ L (p.coeff 0)
    set a1 := algebraMap ℂ L (p.coeff 1)
    set a2 := algebraMap ℂ L (p.coeff 2)
    set a3 := algebraMap ℂ L (p.coeff 3) with analytic_germ_condition_holds
    set s := t⁻¹ with hs
    have h_le_6051 : O.valuation a3 = 1 := by
      refine valuation_eq_one_of_inv_mem_2 O ?_ (hO _) ?_
      · rw [analytic_germ_condition_holds]; exact (map_ne_zero _).mpr hc3
      · rw [analytic_germ_condition_holds, ← map_inv₀]; exact hO _
    have h_loc_18716 : ∀ w ∈ O, O.valuation (s * w) < 1 := by
      intro w hw
      rw [map_mul, mul_comm]
      calc _ ≤ 1 * O.valuation s := mul_le_mul_left ((hmem _).1 hw) _
        _ < 1 := by rw [one_mul]; exact hvs
    have hi : ∀ i, algebraMap ℂ L (p.coeff i) ∈ O := fun i => hO _
    set A := a3 + s * (a2 + s * (a1 + s * a0)) with hA
    set B := -a3 + s * (s * (a1 + s * (2 * a0))) with hB
    have h_lt_65 : O.valuation A = 1 := by
      rw [hA, O.valuation.map_add_eq_of_lt_left, h_le_6051]
      rw [h_le_6051]; refine h_loc_18716 _ (add_mem (hi 2) (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (hi 0)))))
    have h_loc_21411 : O.valuation B = 1 := by
      rw [hB, O.valuation.map_add_eq_of_lt_left, O.valuation.map_neg, h_le_6051]
      rw [O.valuation.map_neg, h_le_6051]; refine h_loc_18716 _ (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (mul_mem h2 (hi 0)))))
    have h_ne_zero_861 : A ≠ 0 := by intro h; rw [h, map_zero] at h_lt_65; exact zero_ne_one h_lt_65
    have hB0 : B ≠ 0 := by intro h; rw [h, map_zero] at h_loc_21411; exact zero_ne_one h_loc_21411
    have h_le_8091 : A⁻¹ ∈ O := by rw [hmem, map_inv₀, h_lt_65, inv_one]
    have hBi : B⁻¹ ∈ O := by rw [hmem, map_inv₀, h_loc_21411, inv_one]
    have h_analytic_18 : z ^ 2 = t ^ 3 * A := by
      rw [h_lt_49, parabolic_lie_automorphism_exp_of_nilpotent_ad, hA, hs]; field_simp; ring
    have hQ : 2 * z ^ 2 - t * P' = t ^ 3 * B := by
      rw [h_lt_49, parabolic_lie_automorphism_exp_of_nilpotent_ad, hP', h_le_873, hB, hs]; field_simp; ring
    have hu : t * z⁻¹ ∈ O := by
      apply mem_of_sq_mem_1
      have : (t * z⁻¹) ^ 2 = s * A⁻¹ := by
        rw [hs, mul_pow, inv_pow, h_analytic_18]; field_simp
      rw [this]; exact mul_mem hti h_le_8091
    refine ⟨2 * A * B⁻¹, mul_mem (mul_mem h2 (add_mem (hi 3) (mul_mem hti
      (add_mem (hi 2) (mul_mem hti (add_mem (hi 1) (mul_mem hti (hi 0)))))))) hBi,
      t * z⁻¹, hu, ?_⟩
    have hDz : KaehlerDifferential.D ℂ L z = ((2 * z)⁻¹ * P') • KaehlerDifferential.D ℂ L t := by
      rw [← smul_smul, ← hK, smul_smul, inv_mul_cancel₀ (mul_ne_zero h_le_6587 hz), one_smul]
    rw [Derivation.leibniz, Derivation.leibniz_inv, hDz, smul_smul, smul_smul, ← add_smul,
      smul_smul]
    congr 1
    have htP : t * P' = 2 * (t ^ 3 * A) - t ^ 3 * B := by rw [← hQ, h_analytic_18]; ring
    have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have h_loc_20404 : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have key : 2 * A * B⁻¹ * (z⁻¹ - t * P' * z⁻¹ ^ 3 / 2) = z⁻¹ := by
      linear_combination (-A * B⁻¹ * z⁻¹ ^ 3) * htP + (2 * A * B⁻¹ * z⁻¹ ^ 3 - z⁻¹ ^ 3) * h_analytic_18 +
        (t ^ 3 * A * z⁻¹ ^ 3) * h_loc_20404 + (1 - 2 * A * B⁻¹) * z⁻¹ * (z * z⁻¹ + 1) * hw
    linear_combination -key

theorem curve_function_field_of_polynomial_point {L : Type} [Field L] [Algebra ℂ L] {p : Polynomial ℂ} {t z : L}
    (hD : polynomial_point_condition p t z) : IsCurveFunctionField ℂ L := by
  refine ⟨⟨t, hD.1, FiniteDimensional.of_finrank_pos (by rw [hD.2.2.2]; norm_num)⟩, fun x hx => ?_⟩
  have : FiniteDimensional ℂ ℂ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen ℂ x)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hc, IntermediateField.AdjoinSimple.algebraMap_gen]

theorem regular_nonzero_curve_differential {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (exists_weighted_homogeneous_monic_relation : p.natDegree = 3) (hD : polynomial_point_condition p t z) :
    z⁻¹ • KaehlerDifferential.D ℂ L t ∈ joint_arithmetic_bounds ℂ L ∧ z⁻¹ • KaehlerDifferential.D ℂ L t ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at exists_weighted_homogeneous_monic_relation
  have hz : z ≠ 0 := by
    rintro rfl
    apply hD.1
    exact ⟨p, hp0, by rw [← hD.2.2.1]; ring⟩
  have hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t := by
    rw [← Derivation.map_aeval, ← hD.2.2.1, Derivation.leibniz_pow, mul_smul, two_smul,
      two_smul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [joint_arithmetic_bounds, Submodule.mem_iInf]
    intro O
    rw [Submodule.mem_iInf]
    intro hO
    apply Submodule.subset_span
    obtain ⟨c, hc, u, hu, h⟩ := quadratic_curve_differential_relation p t z hp exists_weighted_homogeneous_monic_relation hz hD.2.2.1 hK O hO
    exact ⟨c, hc, u, hu, h⟩
  · obtain ⟨E, hE⟩ := (exists_normalized_derivation_and_basis (curve_function_field_of_polynomial_point hD) t hD.1).1
    intro h0
    have := congrArg E.liftKaehlerDifferential h0
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hE, map_zero, smul_eq_mul,
      mul_one] at this
    exact hz (inv_eq_zero.mp this)

def second_axis (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_value_section_neg_order (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) :
    γ = second_axis (-sum_109 γ) := by
  unfold eta_100 at hl
  unfold sum_109 second_axis
  rw [dif_neg h0] at hl ⊢
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  rw [neg_neg, ← hl]
  simp

theorem int_value_le_iff (k l : ℤ) : second_axis k ≤ second_axis l ↔ k ≤ l := by
  unfold second_axis
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem scale_mul_eq_scale_add (k l : ℤ) :
    second_axis k * second_axis l = second_axis (k + l) := by
  unfold second_axis
  rw [← WithZero.coe_mul, ← ofAdd_add]
  show ((Multiplicative.ofAdd (toLex ((0 : ℝ) + 0, k + l)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    _
  rw [zero_add]

theorem value_zero_exponent : second_axis 0 = 1 := rfl

theorem value_exponent_injective (k l : ℤ) (h : second_axis k = second_axis l) : k = l :=
  le_antisymm ((int_value_le_iff k l).1 h.le) ((int_value_le_iff l k).1 h.ge)

theorem curve_exceptional_places_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_over_complex v ∧ v (Polynomial.aeval x f) < 1) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry ℂ L) :
    2 * (Φ.totalDegree : ℤ) < ∑ v ∈ T, (sum_109 (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hx := hP.field.2.1
  have hD0 := exists_normalized_derivation_and_basis hL x hx
  obtain ⟨E, hE⟩ := hD0.1
  have hD := hD0.2 E hE
  have hg' : 2 ≤ finrank ℂ (joint_arithmetic_bounds ℂ L) := hg
  obtain ⟨omega_inl, h1⟩ : ∃ omega_inl : joint_arithmetic_bounds ℂ L, omega_inl ≠ 0 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℂ) (0 : joint_arithmetic_bounds ℂ L) (fun w => ⟨0, by simp [h w]⟩)
    omega
  obtain ⟨weight_middle_variable, h2⟩ : ∃ weight_middle_variable : joint_arithmetic_bounds ℂ L, ∀ c : ℂ, c • omega_inl ≠ weight_middle_variable := by
    by_contra h
    push Not at h
    have := finrank_le_one omega_inl h
    omega
  set h_loc_3617 := E.liftKaehlerDifferential (omega_inl : Ω[L⁄ℂ]) with hφ1
  set h_mem_2215 := E.liftKaehlerDifferential (weight_middle_variable : Ω[L⁄ℂ]) with hφ2
  have e1 : (omega_inl : Ω[L⁄ℂ]) = h_loc_3617 • KaehlerDifferential.D ℂ L x := hD.1 omega_inl
  have e2 : (weight_middle_variable : Ω[L⁄ℂ]) = h_mem_2215 • KaehlerDifferential.D ℂ L x := hD.1 weight_middle_variable
  have h_ne_zero_1178 : h_loc_3617 ≠ 0 := by
    intro h
    apply h1
    ext1
    rw [e1, h, zero_smul]
    simp
  have h_ne_zero_1041 : h_mem_2215 ≠ 0 := by
    intro h
    apply h2 0
    ext1
    rw [e2, h, zero_smul]
    simp
  set ψ := h_mem_2215 / h_loc_3617 with hψ
  have h_lt_119 : ψ ≠ 0 := div_ne_zero h_ne_zero_1041 h_ne_zero_1178
  have h_measurable_40 : h_loc_3617 * ψ = h_mem_2215 := by
    rw [hψ]
    field_simp
  have h_loc_9247 : ∀ c : ℂ, algebraMap ℂ L c ≠ ψ := by
    intro c hc
    apply h2 c
    ext1
    rw [Submodule.coe_smul, e1, e2, ← h_measurable_40, ← hc, mul_comm, mul_smul, algebraMap_smul]
  have ht : Transcendental ℂ ψ⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 ψ (by simpa using halg.inv)
    exact h_loc_9247 c hc
  have hA := exists_finite_places_over_point hL ψ⁻¹ ht 0
  have := hA.1
  obtain ⟨T', hT', hsum⟩ := hA.2
  have hpos : 0 < finrank ℂ⟮ψ⁻¹⟯ L := Module.finrank_pos
  have eva_108 : ∑ v ∈ T', (sum_109 (v (ψ⁻¹ - algebraMap ℂ L 0))).toNat ≠ 0 := by
    rw [hsum]
    omega
  obtain ⟨v0, h_arg_14562, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  obtain ⟨hN, hlt⟩ := (hT' v0).1 h_arg_14562
  rw [map_zero, sub_zero] at hlt
  have hG := curve_at_infinity_derivation_estimate n c f Φ x y hP E hE T hT h_loc_3617 h_ne_zero_1178 {v0}
    (fun v => if v = v0 then 1 else 0) (by simpa using hN) (fun v wed_100 => by simp at wed_100; simp [wed_100]) ?_
  · simp only [Finset.sum_singleton, ite_true] at hG
    omega
  intro v wed_100 π hπ
  by_cases h_loc_23247 : v = v0
  · subst h_loc_23247
    simp only [ite_true, zpow_one, map_mul]
    have double_block_equiv_1 : v h_mem_2215 ≤ v (E π) := hD.2 _ weight_middle_variable.2 v wed_100 π hπ
    have h_ne_zero_1252 : E π ≠ 0 := by
      intro h
      rw [h, map_zero] at double_block_equiv_1
      exact h_ne_zero_1041 ((Valuation.zero_iff v).1 (le_antisymm double_block_equiv_1 zero_le))
    have h_loc_11465 : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      simp [sum_109] at hπ
    have r : ∀ g : L, g ≠ 0 → v g = second_axis (-sum_109 (v g)) := fun g hg =>
      eq_value_section_neg_order _ ((Valuation.ne_zero_iff v).2 hg) (hN.1.1 g)
    have m1 : v h_loc_3617 * v ψ = v h_mem_2215 := by rw [← map_mul, h_measurable_40]
    have ad_cube_apply_eq_ad_apply : v ψ⁻¹ * v ψ = 1 := by rw [← map_mul, inv_mul_cancel₀ h_lt_119, map_one]
    rw [r h_loc_3617 h_ne_zero_1178, r ψ h_lt_119, r h_mem_2215 h_ne_zero_1041, scale_mul_eq_scale_add] at m1
    rw [r ψ⁻¹ (inv_ne_zero h_lt_119), r ψ h_lt_119, scale_mul_eq_scale_add, ← value_zero_exponent] at ad_cube_apply_eq_ad_apply
    rw [r ψ⁻¹ (inv_ne_zero h_lt_119), ← value_zero_exponent, lt_iff_not_ge, int_value_le_iff] at hlt
    rw [r h_mem_2215 h_ne_zero_1041, r (E π) h_ne_zero_1252, int_value_le_iff] at double_block_equiv_1
    rw [r h_loc_3617 h_ne_zero_1178, r π h_loc_11465, r (E π) h_ne_zero_1252, hπ, scale_mul_eq_scale_add, int_value_le_iff]
    have bracket_quadratic_form_le := value_exponent_injective _ _ m1
    have eva_104 := value_exponent_injective _ _ ad_cube_apply_eq_ad_apply
    omega
  · simp only [h_loc_23247, ite_false, zpow_zero, one_mul]
    exact hD.2 _ omega_inl.2 v wed_100 π hπ

theorem quotient_lt_of_index_ne_zero (a : Fin 7) (ha : a ≠ 0) : 84 / encard_ge_of_short_vector a < 84 := by
  revert ha; revert a; decide

theorem curve_exceptional_places_estimate (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_over_complex v ∧ v (Polynomial.aeval x f) < 1) (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (exists_weighted_homogeneous_monic_relation : p.natDegree = 3) (hD : polynomial_point_condition p t z)
    (hW : ¬ four_integer_conditions ℂ (polynomial_expression_bound_map_of_monomials c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e) :
    finite_place_curve_condition c f Φ x y T := by
  obtain ⟨hL, hx, -⟩ := hP.field
  obtain ⟨⟨E, hE⟩, h_le_7677⟩ := exists_normalized_derivation_and_basis hL x hx
  obtain ⟨hne_103, h_loc_9630⟩ := h_le_7677 E hE
  obtain ⟨hω, h_loc_968⟩ := regular_nonzero_curve_differential p t z hp exists_weighted_homogeneous_monic_relation hD
  set ω := z⁻¹ • KaehlerDifferential.D ℂ L t with h_arg_2217
  have hφ : E.liftKaehlerDifferential ω ≠ 0 := by
    intro h0
    apply h_loc_968
    rw [hne_103 ω, h0, zero_smul]
  have hG := curve_at_infinity_derivation_estimate n c f Φ x y hP E hE T hT (E.liftKaehlerDifferential ω) hφ ∅
    (fun _ => 0) (fun v wed_100 => by simp at wed_100) (fun _ _ => rfl)
    (fun v wed_100 π hπ => by simpa using h_loc_9630 ω hω v wed_100 π hπ)
  simp only [Finset.sum_empty, add_zero] at hG
  obtain ⟨T', hT', h_loc_10579, -⟩ := exists_finite_places_at_infinity n c f Φ x y hP
  have h_loc_10516 : T' = T := by
    ext v; rw [hT', hT]
  subst h_loc_10516
  obtain ⟨v0, height_cons_one_le_sum, i, h1, abv_100⟩ := (plane_curve_infinity_estimate n c f Φ x y hP T' hT).2.1 hW
  let a0 : Fin 7 := ⟨(sum_109 (v0 (polynomial_expression_bound_map_of_monomials c 1 x y i))).toNat, by omega⟩
  have ha0 : a0 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [a0] at this; omega
  refine ⟨fun v => if v = v0 then (i, a0) else (0, 0), ?_, ?_⟩
  · intro v _
    by_cases wed_100 : v = v0
    · right; subst wed_100; simp [a0]; omega
    · left; simp [wed_100]
  · have hle : ∀ v ∈ T', 84 / encard_ge_of_short_vector (if v = v0 then (i, a0) else (0, 0)).2 ≤ 84 :=
      fun v _ => Nat.div_le_self 84 _
    have hlt : ∃ v ∈ T', 84 / encard_ge_of_short_vector (if v = v0 then (i, a0) else (0, 0)).2 < 84 := by
      refine ⟨v0, height_cons_one_le_sum, ?_⟩
      have e : (if v0 = v0 then (i, a0) else ((0 : Fin 4), (0 : Fin 7))) = (i, a0) := by simp
      rw [e]
      exact quotient_lt_of_index_ne_zero a0 ha0
    have hs := Finset.sum_lt_sum hle hlt
    have key : ∀ v ∈ T', ((84 * (sum_109 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (sum_109 (v (Polynomial.aeval x f)) - 1) := by
      intro v wed_100
      have h1 := h_loc_10579 v wed_100
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T', 84 * (sum_109 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        ((∑ v ∈ T', 84 : ℕ) : ℤ) + 84 * ∑ v ∈ T', (sum_109 (v (Polynomial.aeval x f)) - 1) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    have hs' : ((∑ v ∈ T', 84 / encard_ge_of_short_vector (if v = v0 then (i, a0) else (0, 0)).2 : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 : ℕ) : ℤ) := by exact_mod_cast hs
    have goal : ((∑ v ∈ T', 84 / encard_ge_of_short_vector (if v = v0 then (i, a0) else (0, 0)).2 +
        168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 * (sum_109 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [hz]; push_cast at hs' ⊢; linarith
    exact_mod_cast goal

def integer_value_1 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem order_scale (k : ℤ) : sum_109 (integer_value_1 k) = k := by
  simp [integer_value_1, sum_109]

theorem integer_group_element_ne_zero (k : ℤ) : integer_value_1 k ≠ 0 := by
  simp [integer_value_1]

theorem value_add_exponents (a b : ℤ) :
    integer_value_1 (a + b) = integer_value_1 a * integer_value_1 b := by
  simp only [integer_value_1, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_rev, add_comm]

theorem scale_zero : integer_value_1 0 = 1 := by
  simp [integer_value_1]; rfl

theorem order_power_le_iff (a b : ℤ) : integer_value_1 a ≤ integer_value_1 b ↔ b ≤ a := by
  simp only [integer_value_1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨by trivial, by omega⟩

theorem eq_order_power_of_level_zero (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) : γ = integer_value_1 (sum_109 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl ⊢
  simp only [integer_value_1, neg_neg]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_ofAdd]
  apply ofLex.injective
  ext
  · simpa using hl
  · simp

theorem valuation_eq_scale_of_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {g : L} (hg : g ≠ 0) : v g = integer_value_1 (sum_109 (v g)) :=
  eq_order_power_of_level_zero _ ((Valuation.ne_zero_iff v).mpr hg) (wed_100.1 g)

theorem order_valuation_mul {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    sum_109 (v (g * h)) = sum_109 (v g) + sum_109 (v h) := by
  have h1 := valuation_eq_scale_of_order wed_100 hg
  have h2 := valuation_eq_scale_of_order wed_100 hh
  rw [map_mul]
  generalize sum_109 (v g) = A at h1 ⊢
  generalize sum_109 (v h) = B at h2 ⊢
  rw [h1, h2, ← value_add_exponents, order_scale]

theorem valuation_le_iff_order_ge_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ sum_109 (v h) ≤ sum_109 (v g) := by
  have h1 := valuation_eq_scale_of_order wed_100 hg
  have h2 := valuation_eq_scale_of_order wed_100 hh
  generalize sum_109 (v g) = A at h1 ⊢
  generalize sum_109 (v h) = B at h2 ⊢
  rw [h1, h2, order_power_le_iff]

theorem value_order_one : sum_109 (1 : Γ) = 0 := by
  rw [← scale_zero, order_scale]

theorem place_le_one_iff_order_nonneg {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ sum_109 (v g) := by
  have := valuation_le_iff_order_ge_1 wed_100 hg one_ne_zero
  rwa [map_one, value_order_one] at this

theorem valuation_unit_iff_order_zero {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {g : L} (hg : g ≠ 0) : v g = 1 ↔ sum_109 (v g) = 0 := by
  constructor
  · intro h; rw [h, value_order_one]
  · intro h; rw [valuation_eq_scale_of_order wed_100 hg, h, scale_zero]

theorem complex_constant_value {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [valuation_unit_iff_order_zero wed_100 (by
    intro h; apply hq; exact (algebraMap ℂ L).injective (by rw [h, map_zero]))]
  exact wed_100.2 q

theorem aeval_ne_zero_of_transcendental_1 {L : Type} [Field L] [Algebra ℂ L] {t : L} (ht : Transcendental ℂ t)
    {g : Polynomial ℂ} (hg : g ≠ 0) : Polynomial.aeval t g ≠ 0 :=
  fun h => ht ⟨g, hg, h⟩

theorem place_smul_le_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) (q : ℂ) (u : L) : v (q • u) ≤ v u := by
  rw [Algebra.smul_def, map_mul]
  by_cases hq : q = 0
  · simp [hq]
  · rw [complex_constant_value wed_100 hq, one_mul]

theorem valuation_aeval_le_one_of_place {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {t : L} (mem_base_of_mem_dvr_localizations : v t ≤ 1) (g : Polynomial ℂ) : v (Polynomial.aeval t g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  refine (place_smul_le_1 wed_100 _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' mem_base_of_mem_dvr_localizations i

theorem aeval_value_le_pow_nat_degree {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {t : L} (mem_base_of_mem_dvr_localizations : 1 ≤ v t) (g : Polynomial ℂ) :
    v (Polynomial.aeval t g) ≤ v t ^ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  refine (place_smul_le_1 wed_100 _ _).trans ?_
  rw [map_pow]
  exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem aeval_value_eq_pow_nat_degree {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {t : L} (mem_base_of_mem_dvr_localizations : 1 < v t) {g : Polynomial ℂ} (hg : g ≠ 0) :
    v (Polynomial.aeval t g) = v t ^ g.natDegree := by
  have hlead : v (Polynomial.aeval t (Polynomial.C g.leadingCoeff * Polynomial.X ^ g.natDegree))
      = v t ^ g.natDegree := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
      complex_constant_value wed_100 (Polynomial.leadingCoeff_ne_zero.mpr hg), one_mul]
  have hlt : v (Polynomial.aeval t g.eraseLead) < v t ^ g.natDegree := by
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (aeval_value_le_pow_nat_degree wed_100 mem_base_of_mem_dvr_localizations.le _).trans_lt (pow_lt_pow_right₀ mem_base_of_mem_dvr_localizations h)
    · rw [h, map_zero, map_zero]
      exact pow_pos (zero_lt_one.trans mem_base_of_mem_dvr_localizations) _
  conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
  rw [map_add, v.map_add_eq_of_lt_right (hlead ▸ hlt), hlead]

theorem valuation_aeval_of_not_dvd {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {t : L} (mem_base_of_mem_dvr_localizations : v t ≤ 1) {π g : Polynomial ℂ} (hπ : Irreducible π)
    (uniformizer_valuation_lt_one : v (Polynomial.aeval t π) < 1) (hg : ¬ π ∣ g) : v (Polynomial.aeval t g) = 1 := by
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hπ).mpr hg
  have h1 := congrArg (Polynomial.aeval t) huw
  simp only [map_add, map_mul, map_one] at h1
  refine le_antisymm (valuation_aeval_le_one_of_place wed_100 mem_base_of_mem_dvr_localizations g) (not_lt.mp fun hlt => ?_)
  have hA : v (Polynomial.aeval t u * Polynomial.aeval t π) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t u) * v (Polynomial.aeval t π)
        ≤ 1 * v (Polynomial.aeval t π) :=
          mul_le_mul_of_nonneg_right (valuation_aeval_le_one_of_place wed_100 mem_base_of_mem_dvr_localizations u) zero_le'
      _ = v (Polynomial.aeval t π) := one_mul _
      _ < 1 := uniformizer_valuation_lt_one
  have hB : v (Polynomial.aeval t w * Polynomial.aeval t g) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t w) * v (Polynomial.aeval t g)
        ≤ 1 * v (Polynomial.aeval t g) :=
          mul_le_mul_of_nonneg_right (valuation_aeval_le_one_of_place wed_100 mem_base_of_mem_dvr_localizations w) zero_le'
      _ = v (Polynomial.aeval t g) := one_mul _
      _ < 1 := hlt
  have := v.map_add (Polynomial.aeval t u * Polynomial.aeval t π)
    (Polynomial.aeval t w * Polynomial.aeval t g)
  rw [h1, map_one] at this
  exact absurd (this.trans_lt (max_lt hA hB)) (lt_irrefl 1)

theorem order_aeval_at_irreducible {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {t : L} (trace_bound_of_entry_bounds : Transcendental ℂ t) (mem_base_of_mem_dvr_localizations : v t ≤ 1) {π : Polynomial ℂ}
    (hπ : Irreducible π) (h_loc_6046 : sum_109 (v (Polynomial.aeval t π)) = 1) {g : Polynomial ℂ}
    (hg : g ≠ 0) (k : ℕ) : π ^ k ∣ g ↔ (k : ℤ) ≤ sum_109 (v (Polynomial.aeval t g)) := by
  have uniformizer_ne_zero_1 : Polynomial.aeval t π ≠ 0 := aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds hπ.ne_zero
  have uniformizer_valuation_lt_one : v (Polynomial.aeval t π) < 1 := by
    refine lt_of_le_of_ne (valuation_aeval_le_one_of_place wed_100 mem_base_of_mem_dvr_localizations π) fun h => ?_
    rw [valuation_unit_iff_order_zero wed_100 uniformizer_ne_zero_1] at h
    omega
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.cast_zero, true_iff]
    exact (place_le_one_iff_order_nonneg wed_100 (aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds hg)).mp (valuation_aeval_le_one_of_place wed_100 mem_base_of_mem_dvr_localizations g)
  | succ k ih =>
    constructor
    · rintro ⟨q, rfl⟩
      have hq : π ^ k * q ≠ 0 := by
        intro h0; apply hg; rw [pow_succ, mul_assoc, mul_comm π, ← mul_assoc, h0, zero_mul]
      have e1 : π ^ (k + 1) * q = π * (π ^ k * q) := by ring
      rw [e1, map_mul, order_valuation_mul wed_100 uniformizer_ne_zero_1 (aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds hq), h_loc_6046]
      have := (ih hq).mp (dvd_mul_right _ _)
      push_cast; omega
    · intro hk
      have h_loc_17015 : π ∣ g := by
        by_contra hn
        have := (valuation_unit_iff_order_zero wed_100 (aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds hg)).mp (valuation_aeval_of_not_dvd wed_100 mem_base_of_mem_dvr_localizations hπ uniformizer_valuation_lt_one hn)
        omega
      obtain ⟨g1, rfl⟩ := h_loc_17015
      have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      rw [map_mul, order_valuation_mul wed_100 uniformizer_ne_zero_1 (aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds hg1), h_loc_6046] at hk
      have := (ih hg1).mpr (by push_cast at hk ⊢; omega)
      rw [pow_succ, mul_comm (π ^ k) π]
      exact mul_dvd_mul_left π this


theorem order_power_pow (k : ℤ) (n : ℕ) : integer_value_1 k ^ n = integer_value_1 (n * k) := by
  induction n with
  | zero => simp [scale_zero]
  | succ n ih => rw [pow_succ, ih, ← value_add_exponents]; push_cast; ring_nf

theorem order_aeval_at_simple_pole {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {t : L} (mem_base_of_mem_dvr_localizations : 1 < v t) (finite_criterion_of_specialization : sum_109 (v t) = -1) {g : Polynomial ℂ}
    (hg : g ≠ 0) : sum_109 (v (Polynomial.aeval t g)) = -(g.natDegree : ℤ) := by
  have exc_101 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at mem_base_of_mem_dvr_localizations
    exact not_lt.mpr zero_le' mem_base_of_mem_dvr_localizations
  rw [aeval_value_eq_pow_nat_degree wed_100 mem_base_of_mem_dvr_localizations hg, valuation_eq_scale_of_order wed_100 exc_101, finite_criterion_of_specialization, order_power_pow, order_scale]
  ring

theorem transcendental_of_adjoin_eq_top_1 {L : Type} [Field L] [Algebra ℂ L] {t x : L} (hx : Transcendental ℂ x)
    (ht : ℂ⟮t⟯ = ⊤) : Transcendental ℂ t := by
  intro halg
  have h1 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  exact hx (IntermediateField.isAlgebraic_iff.mp (h1.isAlgebraic ⟨x, hxm⟩))

theorem place_lt_one_iff_order_pos_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {g : L} (hg : g ≠ 0) : v g < 1 ↔ 1 ≤ sum_109 (v g) := by
  have h := valuation_le_iff_order_ge_1 wed_100 one_ne_zero hg
  rw [map_one, value_order_one] at h
  constructor
  · intro hlt
    have := mt h.mpr (not_le.mpr hlt)
    omega
  · intro h1
    exact not_le.mp fun hle => by have := h.mp hle; omega


theorem derivation_generator_ne_zero {L : Type} [Field L] [Algebra ℂ L] {t x : L} (ht : ℂ⟮t⟯ = ⊤)
    (E : Derivation ℂ L L) (hE : E x = 1) : E t ≠ 0 := by
  intro h0
  have hx : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  have hz : ∀ p : Polynomial ℂ, E (Polynomial.aeval t p) = 0 := by
    intro p; rw [Derivation.map_aeval, h0, smul_zero]
  have h1 : E x = 0 := by rw [hrs, Derivation.leibniz_div, hz, hz]; simp
  rw [hE] at h1
  exact one_ne_zero h1


theorem exists_primitive_polynomial_coordinates {L : Type} [Field L] [Algebra ℂ L] {t : L} (trace_bound_of_entry_bounds : Transcendental ℂ t)
    (ht : ℂ⟮t⟯ = ⊤) (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ (U : Fin 4 → Polynomial ℂ) (h : L), h ≠ 0 ∧ (∀ i, ℓ i = h * Polynomial.aeval t (U i)) ∧
      ∀ π : Polynomial ℂ, Irreducible π → ∃ i, ¬ π ∣ U i := by
  classical
  have hmem : ∀ i, ∃ r s : Polynomial ℂ,
      ℓ i = Polynomial.aeval t r / Polynomial.aeval t s := by
    intro i
    have : ℓ i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff ℂ (ℓ i)).mp this
  choose P Q hPQ using hmem
  have hQ : ∀ i, Polynomial.aeval t (Q i) ≠ 0 := by
    intro i h0
    apply hℓ i
    rw [hPQ i, h0, div_zero]
  set D : Polynomial ℂ := ∏ j, Q j with hD
  have h_loc_9617 : Polynomial.aeval t D ≠ 0 := by
    rw [hD, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
  set U' : Fin 4 → Polynomial ℂ := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hU'
  have h_loc_8998 : ∀ i, ℓ i * Polynomial.aeval t D = Polynomial.aeval t (U' i) := by
    intro i
    rw [hD, hU', map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => Polynomial.aeval t (Q j)) (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  obtain ⟨U, hUg, dedekind_valuation⟩ := Finset.extract_gcd U' Finset.univ_nonempty
  set g := Finset.univ.gcd U' with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := (Finset.gcd_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    have h2 := h_loc_8998 0
    rw [this, map_zero] at h2
    exact mul_ne_zero (hℓ 0) h_loc_9617 h2
  have hgt : Polynomial.aeval t g ≠ 0 := aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds hg0
  refine ⟨U, Polynomial.aeval t g / Polynomial.aeval t D, div_ne_zero hgt h_loc_9617, ?_, ?_⟩
  · intro i
    have h2 := h_loc_8998 i
    rw [hUg i (Finset.mem_univ i), map_mul] at h2
    field_simp
    rw [h2]
  · intro π hπ
    by_contra szp_100
    push_neg at szp_100
    have : π ∣ Finset.univ.gcd U := Finset.dvd_gcd fun i _ => szp_100 i
    rw [dedekind_valuation] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)


theorem coordinate_exponent_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) (μ : ℤ) (hμ : ∃ j, sum_109 (v (ℓ j)) = μ)
    (hle : ∀ j, μ ≤ sum_109 (v (ℓ j))) (i : Fin 4) : valuation_pow_degree_le_of_total_degree_le v ℓ i = sum_109 (v (ℓ i)) - μ := by
  obtain ⟨j, hj⟩ := hμ
  have hsup : n746359 v ℓ = v (ℓ j) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [valuation_le_iff_order_ge_1 wed_100 (hℓ k) (hℓ j), hj]
      exact hle k
    · exact Finset.le_sup (f := fun k => v (ℓ k)) (Finset.mem_univ j)
  show sum_109 (v (ℓ i)) - sum_109 (n746359 v ℓ) = sum_109 (v (ℓ i)) - μ
  rw [hsup, hj]

theorem exists_least_bounded_positive_order (o : Fin 4 → ℤ) : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 7 ∧ (a ≤ 6 → ∃ i, o i = a) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → (a : ℤ) ≤ o i := by
  by_cases h : ∃ i, 1 ≤ o i ∧ o i ≤ 6
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => 1 ≤ o i ∧ o i ≤ 6) o ⟨i, by simp [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj stable_subspace_of_commuting_span
    refine ⟨(o j).toNat, by omega, by omega, fun _ => ⟨j, by omega⟩, fun k val_151 h_loc_13566 => ?_⟩
    have := stable_subspace_of_commuting_span k ⟨val_151, h_loc_13566⟩
    omega
  · push_neg at h
    refine ⟨7, by omega, le_refl _, fun h7 => by omega, fun i hi1 h_le_3753 => ?_⟩
    have := h i hi1
    omega

theorem exists_minimal_bounded_positive_order (o : Fin 4 → ℤ) : ∃ p : Fin 4 × Fin 7, (p.2 = 0 ∨ o p.1 = p.2) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → p.2 ≠ 0 ∧ (p.2 : ℤ) ≤ o i := by
  obtain ⟨a, harnack_imaginary_part, h_le_5614, hex, hle⟩ := exists_least_bounded_positive_order o
  by_cases abv_100 : a ≤ 6
  · obtain ⟨i, hi⟩ := hex abv_100
    refine ⟨(i, ⟨a, by omega⟩), Or.inr (by simpa using hi), fun k val_151 h_loc_13566 => ⟨?_, ?_⟩⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    · simpa using hle k val_151 h_loc_13566
  · refine ⟨(0, 0), Or.inl rfl, fun k val_151 h_loc_13566 => ?_⟩
    have := hle k val_151 h_loc_13566
    omega

theorem ramification_weight_bound (a b : Fin 7) (ha : a ≠ 0) (hab : a ≤ b) :
    10 * (7 - ((b : ℕ) : ℤ)) + 12 ≤ 84 - ((84 / encard_ge_of_short_vector a : ℕ) : ℤ) := by
  revert a b; decide


theorem irreducible_complex_nat_degree_eq_one {π : Polynomial ℂ} (hπ : Irreducible π) : π.natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hπ)

theorem exists_place_at_scalar {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (trace_bound_of_entry_bounds : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) (a : ℂ) :
    ∃ v : Valuation L Γ, valuation_over_complex v ∧ v t ≤ 1 ∧ v (t - algebraMap ℂ L a) < 1 ∧
      sum_109 (v (t - algebraMap ℂ L a)) = 1 := by
  obtain ⟨-, T, hT, hsum⟩ := exists_finite_places_over_point hL t trace_bound_of_entry_bounds a
  have hfr : Module.finrank ℂ⟮t⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
  rw [hfr] at hsum
  have ha0 : t - algebraMap ℂ L a ≠ 0 := fun h0 =>
    trace_bound_of_entry_bounds ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [h0]⟩
  obtain ⟨v, wed_100⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨h_le_8635, h_loc_23293⟩ := (hT v).mp wed_100
  have h_loc_1724 : 1 ≤ sum_109 (v (t - algebraMap ℂ L a)) := (place_lt_one_iff_order_pos_1 h_le_8635.1 ha0).mp h_loc_23293
  have hle : (sum_109 (v (t - algebraMap ℂ L a))).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (sum_109 (v (t - algebraMap ℂ L a))).toNat)
      (fun _ _ => Nat.zero_le _) wed_100
  have mem_base_of_mem_dvr_localizations : v t ≤ 1 := by
    have e : t = (t - algebraMap ℂ L a) + algebraMap ℂ L a := by ring
    rw [e]
    refine v.map_add_le h_loc_23293.le ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [complex_constant_value h_le_8635.1 ha]
  exact ⟨v, h_le_8635, mem_base_of_mem_dvr_localizations, h_loc_23293, by omega⟩

theorem exists_place_at_irreducible {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (trace_bound_of_entry_bounds : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) {π : Polynomial ℂ} (hπ : Irreducible π) :
    ∃ v : Valuation L Γ, valuation_over_complex v ∧ v t ≤ 1 ∧ v (Polynomial.aeval t π) < 1 ∧
      sum_109 (v (Polynomial.aeval t π)) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root π (Polynomial.degree_pos_of_irreducible hπ).ne'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have h_loc_10071 : IsUnit q := (hπ.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨u, hu, h_le_2856⟩ := Polynomial.isUnit_iff.mp h_loc_10071
  obtain ⟨v, h_le_8635, mem_base_of_mem_dvr_localizations, hlt, finite_criterion_of_specialization⟩ := exists_place_at_scalar hL trace_bound_of_entry_bounds ht a
  have hu0 : u ≠ 0 := hu.ne_zero
  have com_102 : v (Polynomial.aeval t π) = v (t - algebraMap ℂ L a) := by
    rw [hq, ← h_le_2856, map_mul, Polynomial.aeval_C, map_mul, complex_constant_value h_le_8635.1 hu0, mul_one]
    simp
  exact ⟨v, h_le_8635, mem_base_of_mem_dvr_localizations, com_102 ▸ hlt, com_102 ▸ finite_criterion_of_specialization⟩

theorem exists_unique_place_at_infinity {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (trace_bound_of_entry_bounds : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) :
    ∃ w : Valuation L Γ, valuation_over_complex w ∧ 1 < w t ∧ sum_109 (w t) = -1 ∧
      ∀ v : Valuation L Γ, valuation_over_complex v → 1 < v t → v = w := by
  have h_loc_1143 : Transcendental ℂ t⁻¹ := fun h => trace_bound_of_entry_bounds (IsAlgebraic.inv_iff.mp h)
  obtain ⟨-, T, hT, hsum⟩ := exists_finite_places_over_point hL t⁻¹ h_loc_1143 0
  have ht' : ℂ⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hfr : Module.finrank ℂ⟮t⁻¹⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht'
  rw [hfr] at hsum
  simp only [map_zero, sub_zero] at hT hsum
  have exc_101 : t ≠ 0 := by
    rintro rfl
    exact trace_bound_of_entry_bounds (isAlgebraic_zero)
  have hti : t⁻¹ ≠ 0 := inv_ne_zero exc_101
  have h_loc_5629 : ∀ v ∈ T, 1 ≤ (sum_109 (v t⁻¹)).toNat := by
    intro v wed_100
    obtain ⟨h_le_8635, h_loc_23293⟩ := (hT v).mp wed_100
    have h1 := (place_lt_one_iff_order_pos_1 h_le_8635.1 hti).mp h_loc_23293
    omega
  obtain ⟨w, hw⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have huniq : ∀ v ∈ T, v = w := by
    intro v wed_100
    by_contra eva_108
    have hsub : ({v, w} : Finset (Valuation L Γ)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact wed_100
      · exact hw
    have := Finset.sum_le_sum_of_subset (f := fun v => (sum_109 (v t⁻¹)).toNat) hsub
    rw [Finset.sum_pair eva_108, hsum] at this
    have := h_loc_5629 v wed_100
    have := h_loc_5629 w hw
    omega
  have h_le_4465 : (sum_109 (w t⁻¹)).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (sum_109 (v t⁻¹)).toNat) (fun _ _ => Nat.zero_le _) hw
  obtain ⟨h_le_5601, h_loc_20890⟩ := (hT w).mp hw
  have h_loc_11075 : sum_109 (w t⁻¹) = 1 := by
    have := (place_lt_one_iff_order_pos_1 h_le_5601.1 hti).mp h_loc_20890
    omega
  have h_lt_859 : ∀ v : Valuation L Γ, Place_1 ℂ v → sum_109 (v t) = -sum_109 (v t⁻¹) := by
    intro v wed_100
    have := order_valuation_mul wed_100 exc_101 hti
    rw [mul_inv_cancel₀ exc_101, map_one, value_order_one] at this
    omega
  have hwt : sum_109 (w t) = -1 := by rw [h_lt_859 w h_le_5601.1, h_loc_11075]
  refine ⟨w, h_le_5601, ?_, hwt, ?_⟩
  · have := (place_le_one_iff_order_nonneg h_le_5601.1 exc_101).not.mpr (by omega)
    exact not_le.mp this
  · intro v h_le_8635 hvt
    apply huniq v
    rw [hT v]
    refine ⟨h_le_8635, ?_⟩
    rw [place_lt_one_iff_order_pos_1 h_le_8635.1 hti]
    have : ¬ 0 ≤ sum_109 (v t) := fun h => absurd ((place_le_one_iff_order_nonneg h_le_8635.1 exc_101).mpr h) (not_le.mpr hvt)
    have := h_lt_859 v h_le_8635.1
    omega

theorem curve_place_count_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : PlaneCurveAtInfinity n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_over_complex v ∧ v (Polynomial.aeval x f) < 1) (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (h_arg_1447 : fourteen_le_nat_degree_add_of_seventh_pow_dvd ℂ) :
    finite_place_curve_condition c f Φ x y T := by
  classical
  have hL : IsCurveFunctionField ℂ L := hP.field.1
  have trace_bound_of_entry_bounds : Transcendental ℂ t := transcendental_of_adjoin_eq_top_1 hP.field.2.1 ht
  obtain ⟨w, h_le_5601, hw1, h_arg_854, hwu⟩ := exists_unique_place_at_infinity hL trace_bound_of_entry_bounds ht
  obtain ⟨E, h_loc_4299⟩ := (exists_normalized_derivation_and_basis hL x hP.field.2.1).1
  obtain ⟨h_arg_6043, h_ne_zero_134, h_le_7047⟩ := hP.field.2.2.2.2
  obtain ⟨U, h, log_height_linear_family, hU, hcop⟩ := exists_primitive_polynomial_coordinates trace_bound_of_entry_bounds ht (polynomial_expression_bound_map_of_monomials c 1 x y) h_ne_zero_134
  have h_loc_10578 : ∀ i, U i ≠ 0 := fun i h0 => h_ne_zero_134 i (by rw [hU i, h0, map_zero, mul_zero])
  have h_loc_1684 : ∑ i, U i = 0 := by
    by_contra eva_108
    apply aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds eva_108
    have h2 : h * Polynomial.aeval t (∑ i, U i) = 0 := by
      rw [map_sum, Finset.mul_sum, ← h_arg_6043]
      exact Finset.sum_congr rfl fun i _ => (hU i).symm
    exact (mul_eq_zero.mp h2).resolve_left log_height_linear_family
  have h_loc_12483 : ∀ i j, i ≠ j → U i + U j ≠ 0 := by
    intro i j hij h0
    apply h_le_7047 i j hij
    rw [hU i, hU j, ← mul_add, ← map_add, h0, map_zero, mul_zero]
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (U i).natDegree)
  set exists_continuous_polynomial_divided_difference := Finset.univ.sup (fun i => (U i).natDegree) with h_diff_20
  have h_le_4336 : ∀ i, (U i).natDegree ≤ exists_continuous_polynomial_divided_difference := fun i =>
    Finset.le_sup (f := fun i => (U i).natDegree) (Finset.mem_univ i)
  have h_loc_9470 : 0 < exists_continuous_polynomial_divided_difference := by
    rcases Nat.eq_zero_or_pos exists_continuous_polynomial_divided_difference with h0 | h0
    · exfalso
      obtain ⟨-, -, i, j, hij⟩ := plane_curve_infinity_estimate n c f Φ x y hP T hT
      have hc : ∀ k, polynomial_expression_bound_map_of_monomials c 1 x y k = h * algebraMap ℂ L ((U k).coeff 0) := by
        intro k
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (show (U k).natDegree = 0 by have := h_le_4336 k; omega)
        rw [hU k, hc, Polynomial.aeval_C, Polynomial.coeff_C_zero]
      apply hij
      rw [hc i, hc j, mul_div_mul_left _ _ log_height_linear_family, ← map_div₀]
      exact isAlgebraic_algebraMap _
    · exact h0
  have hfin := fun (π : Polynomial ℂ) (hπ : Irreducible π) => exists_place_at_irreducible hL trace_bound_of_entry_bounds ht hπ
  choose! vp h_arg_1173 h_loc_19364 h_arg_2553 h_arg_9562 using hfin
  have hA := fun π : Polynomial ℂ =>
    exists_least_bounded_positive_order (fun i => sum_109 (vp π (Polynomial.aeval t (U i))))
  choose relation_witness_weight h_arg_7979 h_arg_1251 h_arg_10958 h_arg_5527 using hA
  obtain ⟨aI, h_arg_1222, h_arg_9071, h_arg_4266, h_arg_2486⟩ :=
    exists_least_bounded_positive_order (fun i => (exists_continuous_polynomial_divided_difference : ℤ) - (U i).natDegree)
  set Fs := (UniqueFactorizationMonoid.normalizedFactors (∏ i, U i)).toFinset with hFs
  have h_ne_zero_42 : ∏ i, U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h_loc_10578 i
  have h_irred_44 : ∀ π ∈ Fs, Irreducible π := fun π hπ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have h_mem_855 : ∀ π ∈ Fs, π.Monic := by
    intro π hπ
    have := UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ)
    rw [← this]; exact Polynomial.monic_normalize (h_irred_44 π hπ).ne_zero
  set m := ∏ π ∈ Fs, π ^ (7 - relation_witness_weight π) with hm
  set r := 7 - aI with hr
  have exists_weighted_homogeneous_monic_relation : ∀ i, (U i).natDegree = exists_continuous_polynomial_divided_difference ∨
      ((U i).natDegree < exists_continuous_polynomial_divided_difference ∧ (U i).natDegree + 7 ≤ exists_continuous_polynomial_divided_difference + r) := by
    intro i
    rcases (h_le_4336 i).eq_or_lt with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases abv_100 : exists_continuous_polynomial_divided_difference - (U i).natDegree ≤ 6
      · have := h_arg_2486 i (by omega) (by omega)
        omega
      · omega
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (h_irred_44 π hπ).ne_zero
  have height_ratio_le : ∀ i π', Irreducible π' → π' ∣ U i → π' ^ 7 ∣ U i * m := by
    intro i π' hπ' h_loc_17015
    obtain ⟨π, h_mem_300, h_loc_24711⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      h_ne_zero_42 hπ' (h_loc_17015.trans (Finset.dvd_prod_of_mem U (Finset.mem_univ i)))
    have h_mem_690 : π ∈ Fs := Multiset.mem_toFinset.mpr h_mem_300
    have hirr := h_irred_44 π h_mem_690
    refine (pow_dvd_pow_of_dvd h_loc_24711.dvd 7).trans ?_
    have hmul := order_aeval_at_irreducible (h_arg_1173 π hirr).1 trace_bound_of_entry_bounds (h_loc_19364 π hirr) hirr (h_arg_9562 π hirr) (h_loc_10578 i)
    have val_151 : (1 : ℤ) ≤ sum_109 (vp π (Polynomial.aeval t (U i))) := by
      have := (hmul 1).mp (by rw [pow_one]; exact h_loc_24711.symm.dvd.trans h_loc_17015)
      exact_mod_cast this
    by_cases h7 : (7 : ℤ) ≤ sum_109 (vp π (Polynomial.aeval t (U i)))
    · exact Dvd.dvd.mul_right ((hmul 7).mpr (by exact_mod_cast h7)) _
    · have hale := h_arg_5527 π i val_151 (by omega)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, sum_109 (vp π (Polynomial.aeval t (U i))) = k :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h1 : π ^ k ∣ U i := (hmul k).mpr (by omega)
      have h2 : π ^ (7 - relation_witness_weight π) ∣ m := Finset.dvd_prod_of_mem (fun π => π ^ (7 - relation_witness_weight π)) h_mem_690
      calc π ^ 7 ∣ π ^ (k + (7 - relation_witness_weight π)) := pow_dvd_pow _ (by omega)
        _ = π ^ k * π ^ (7 - relation_witness_weight π) := pow_add _ _ _
        _ ∣ U i * m := mul_dvd_mul h1 h2
  have h_le_3817 := h_arg_1447 U m exists_continuous_polynomial_divided_difference r h_loc_1684 h_loc_10578 h_loc_12483 hcop h_loc_9470 ⟨i0, mul_vec_mem_kernel.symm⟩ exists_weighted_homogeneous_monic_relation hm0 height_ratio_le
  have hdm : m.natDegree = ∑ π ∈ Fs, (7 - relation_witness_weight π) * π.natDegree := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun π hπ => (h_mem_855 π hπ).pow _)]
    exact Finset.sum_congr rfl fun π _ => Polynomial.natDegree_pow _ _
  have h_mem_1411 := derivation_generator_ne_zero ht E h_loc_4299
  have exc_101 : t ≠ 0 := fun h0 => trace_bound_of_entry_bounds (h0 ▸ isAlgebraic_zero)
  have hG := curve_at_infinity_derivation_estimate n c f Φ x y hP E h_loc_4299 T hT (E t) h_mem_1411 {w}
    (fun v => if v = w then -2 else 0)
    (by intro v wed_100; rw [Finset.mem_singleton] at wed_100; rw [wed_100]; exact h_le_5601)
    (by intro v wed_100; rw [Finset.mem_singleton] at wed_100; simp [wed_100]) (by
      intro v wed_100 π hπ
      by_cases hvw : v = w
      · rw [if_pos hvw]
        subst hvw
        have hinv : v t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
        have hC' := derivation_le_uniformizer hL v wed_100 π hπ E t⁻¹ hinv.le
        have h_loc_11440 : sum_109 (v t⁻¹) = 1 := by
          have := order_valuation_mul wed_100.1 exc_101 (inv_ne_zero exc_101)
          rw [mul_inv_cancel₀ exc_101, map_one, value_order_one] at this
          omega
        have uniformizer_ne_zero_1 : π ≠ 0 := by
          rintro rfl
          rw [map_zero] at hπ
          simp [sum_109] at hπ
        have h_ne_zero_799 : v π = v t⁻¹ := by
          rw [valuation_eq_scale_of_order wed_100.1 uniformizer_ne_zero_1, valuation_eq_scale_of_order wed_100.1 (inv_ne_zero exc_101), hπ, h_loc_11440]
        have h_loc_5346 : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ exc_101, one_pow]
        have key : E t = -(t ^ 2) * E t⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(E t)) * h_loc_5346
        have hz : (v t)⁻¹ ^ (-2 : ℤ) = v t ^ 2 := by
          rw [inv_zpow', neg_neg]; exact zpow_ofNat _ 2
        rw [key, map_mul, Valuation.map_neg, map_pow, map_mul, map_zpow₀, h_ne_zero_799, map_inv₀ v t, hz]
        exact mul_le_mul_right hC' _
      · simp only [if_neg hvw, zpow_zero, one_mul]
        exact derivation_le_uniformizer hL v wed_100 π hπ E t (by
          by_contra h1; push_neg at h1; exact hvw (hwu v wed_100 h1)))
  rw [Finset.sum_singleton, if_pos rfl] at hG
  obtain ⟨T', hT', h_arg_4589, -⟩ := exists_finite_places_at_infinity n c f Φ x y hP
  have h_loc_17789 : ∀ v ∈ T, 1 ≤ sum_109 (v (Polynomial.aeval x f)) := fun v wed_100 =>
    h_arg_4589 v ((hT' v).mpr ((hT v).mp wed_100))
  have hH := (plane_curve_infinity_estimate n c f Φ x y hP T hT).1
  have nonvanishing_on_closed_ball_of_frequently := fun v : Valuation L Γ => exists_minimal_bounded_positive_order (fun i => sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y i)))
  choose cl h_loc_9540 h_loc_3732 using nonvanishing_on_closed_ball_of_frequently
  have hspec : ∀ π ∈ Fs, relation_witness_weight π ≤ 6 →
      vp π ∈ T ∧ (cl (vp π)).2 ≠ 0 ∧ ((cl (vp π)).2 : ℕ) ≤ relation_witness_weight π := by
    intro π hπ abv_100
    have hirr := h_irred_44 π hπ
    have wed_100 := (h_arg_1173 π hirr).1
    obtain ⟨i, hi⟩ := h_arg_10958 π abv_100
    have h_loc_24371 : ∀ j, sum_109 (vp π (polynomial_expression_bound_map_of_monomials c 1 x y j)) =
        sum_109 (vp π h) + sum_109 (vp π (Polynomial.aeval t (U j))) := by
      intro j; rw [hU j, order_valuation_mul wed_100 log_height_linear_family (aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds (h_loc_10578 j))]
    have hnn : ∀ j, 0 ≤ sum_109 (vp π (Polynomial.aeval t (U j))) := fun j =>
      (place_le_one_iff_order_nonneg wed_100 (aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds (h_loc_10578 j))).mp (valuation_aeval_le_one_of_place wed_100 (h_loc_19364 π hirr) _)
    obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := hcop π hirr
    have hz : sum_109 (vp π (Polynomial.aeval t (U eventually_eq_of_equal_invariants))) = 0 :=
      (valuation_unit_iff_order_zero wed_100 (aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds (h_loc_10578 eventually_eq_of_equal_invariants))).mp
        (valuation_aeval_of_not_dvd wed_100 (h_loc_19364 π hirr) hirr (h_arg_2553 π hirr) hj0)
    have h_loc_11950 := coordinate_exponent_bound wed_100 (polynomial_expression_bound_map_of_monomials c 1 x y) h_ne_zero_134 (sum_109 (vp π h))
      ⟨eventually_eq_of_equal_invariants, by rw [h_loc_24371, hz, add_zero]⟩ (fun j => by rw [h_loc_24371]; linarith [hnn j]) i
    have hrel : valuation_pow_degree_le_of_total_degree_le (vp π) (polynomial_expression_bound_map_of_monomials c 1 x y) i = relation_witness_weight π := by rw [h_loc_11950, h_loc_24371, hi]; ring
    obtain ⟨h_loc_17048, hab⟩ := hH (vp π) (h_arg_1173 π hirr) i (by rw [hrel]; exact_mod_cast h_arg_7979 π)
    have habs : sum_109 (vp π (polynomial_expression_bound_map_of_monomials c 1 x y i)) = relation_witness_weight π := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := h_loc_3732 (vp π) i (by rw [habs]; exact_mod_cast h_arg_7979 π)
      (by rw [habs]; exact_mod_cast abv_100)
    exact ⟨h_loc_17048, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have h_ne_zero_774 : aI ≤ 6 → w ∈ T ∧ (cl w).2 ≠ 0 ∧ ((cl w).2 : ℕ) ≤ aI := by
    intro abv_100
    obtain ⟨i, hi⟩ := h_arg_4266 abv_100
    have h_loc_24371 : ∀ j, sum_109 (w (polynomial_expression_bound_map_of_monomials c 1 x y j)) = sum_109 (w h) - (U j).natDegree := by
      intro j
      rw [hU j, order_valuation_mul h_le_5601.1 log_height_linear_family (aeval_ne_zero_of_transcendental_1 trace_bound_of_entry_bounds (h_loc_10578 j)),
        order_aeval_at_simple_pole h_le_5601.1 hw1 h_arg_854 (h_loc_10578 j)]
      ring
    have h_loc_11950 := coordinate_exponent_bound h_le_5601.1 (polynomial_expression_bound_map_of_monomials c 1 x y) h_ne_zero_134 (sum_109 (w h) - exists_continuous_polynomial_divided_difference)
      ⟨i0, by rw [h_loc_24371, mul_vec_mem_kernel]⟩ (fun j => by rw [h_loc_24371]; have := h_le_4336 j; omega) i
    have hrel : valuation_pow_degree_le_of_total_degree_le w (polynomial_expression_bound_map_of_monomials c 1 x y) i = aI := by rw [h_loc_11950, h_loc_24371]; omega
    obtain ⟨h_loc_17048, hab⟩ := hH w h_le_5601 i (by rw [hrel]; exact_mod_cast h_arg_1222)
    have habs : sum_109 (w (polynomial_expression_bound_map_of_monomials c 1 x y i)) = aI := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := h_loc_3732 w i (by rw [habs]; exact_mod_cast h_arg_1222)
      (by rw [habs]; exact_mod_cast abv_100)
    exact ⟨h_loc_17048, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hinj : ∀ π ∈ Fs, ∀ π' ∈ Fs, vp π = vp π' → π = π' := by
    intro π hπ π' hπ' heq
    by_contra eva_108
    have hirr := h_irred_44 π hπ
    have h_irred_43 := h_irred_44 π' hπ'
    have h_loc_9963 : ¬ π' ∣ π := fun hd => eva_108 (Polynomial.eq_of_monic_of_associated (h_mem_855 π hπ)
      (h_mem_855 π' hπ') (h_irred_43.associated_of_dvd hirr hd).symm)
    have h1 := valuation_aeval_of_not_dvd (h_arg_1173 π' h_irred_43).1 (h_loc_19364 π' h_irred_43) h_irred_43 (h_arg_2553 π' h_irred_43) h_loc_9963
    rw [← heq] at h1
    have h2 := h_arg_2553 π hirr
    rw [h1] at h2
    exact lt_irrefl _ h2
  have h_loc_16518 : ∀ π ∈ Fs, vp π ≠ w := by
    intro π hπ heq
    have := h_loc_19364 π (h_irred_44 π hπ)
    rw [heq] at this
    exact absurd hw1 (not_lt.mpr this)
  have h_le_2722 : ∀ v, (0 : ℤ) ≤ 84 - ((84 / encard_ge_of_short_vector (cl v).2 : ℕ) : ℤ) := fun v => by
    have := Nat.div_le_self 84 (encard_ge_of_short_vector (cl v).2); omega
  set constraint_indicator_product := Fs.filter (fun π => relation_witness_weight π ≤ 6) with dimension_eq
  have h_le_5772 : ∀ π ∈ constraint_indicator_product, π ∈ Fs ∧ relation_witness_weight π ≤ 6 := fun π hπ => Finset.mem_filter.mp hπ
  have hK1 : ∑ π ∈ constraint_indicator_product, (π.natDegree : ℤ) * (10 * (7 - (relation_witness_weight π : ℤ)) + 12) ≤
      ∑ v ∈ constraint_indicator_product.image vp, (84 - ((84 / encard_ge_of_short_vector (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.sum_image (fun π hπ π' hπ' => hinj π (h_le_5772 π hπ).1 π' (h_le_5772 π' hπ').1)]
    apply Finset.sum_le_sum
    intro π hπ
    obtain ⟨h_mem_690, abv_100⟩ := h_le_5772 π hπ
    obtain ⟨-, hc0, hcle⟩ := hspec π h_mem_690 abv_100
    rw [irreducible_complex_nat_degree_eq_one (h_irred_44 π h_mem_690), Nat.cast_one, one_mul]
    have := ramification_weight_bound (cl (vp π)).2 ⟨relation_witness_weight π, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
    simpa using this
  have hsub : constraint_indicator_product.image vp ⊆ T := by
    intro v wed_100
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp wed_100
    exact (hspec π (h_le_5772 π hπ).1 (h_le_5772 π hπ).2).1
  have hK : ∑ π ∈ constraint_indicator_product, (π.natDegree : ℤ) * (10 * (7 - (relation_witness_weight π : ℤ)) + 12) +
      (if aI ≤ 6 then 10 * (7 - (aI : ℤ)) + 12 else 0) ≤
      ∑ v ∈ T, (84 - ((84 / encard_ge_of_short_vector (cl v).2 : ℕ) : ℤ)) := by
    split_ifs with abv_100
    · obtain ⟨h_mem_1890, hc0, hcle⟩ := h_ne_zero_774 abv_100
      have hwn : w ∉ constraint_indicator_product.image vp := by
        intro hm'
        obtain ⟨π, hπ, he⟩ := Finset.mem_image.mp hm'
        exact h_loc_16518 π (h_le_5772 π hπ).1 he
      have hw' := ramification_weight_bound (cl w).2 ⟨aI, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
      calc _ ≤ ∑ v ∈ insert w (constraint_indicator_product.image vp), (84 - ((84 / encard_ge_of_short_vector (cl v).2 : ℕ) : ℤ)) := by
            rw [Finset.sum_insert hwn]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset h_mem_1890 hsub)
            (fun v _ _ => h_le_2722 v)
    · rw [add_zero]
      exact hK1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => h_le_2722 v))
  have h_loc_3780 : m.natDegree = ∑ π ∈ constraint_indicator_product, (7 - relation_witness_weight π) * π.natDegree := by
    rw [hdm, dimension_eq, Finset.sum_filter_of_ne]
    intro π _ eva_108
    by_contra h
    exact eva_108 (by rw [show 7 - relation_witness_weight π = 0 by have := h_arg_1251 π; omega, zero_mul])
  have hcast : ∀ π, ((7 - relation_witness_weight π : ℕ) : ℤ) = 7 - relation_witness_weight π := fun π => by have := h_arg_1251 π; omega
  have coefficient_linear_map_3 : ∑ π ∈ constraint_indicator_product, (π.natDegree : ℤ) * (10 * (7 - (relation_witness_weight π : ℤ)) + 12) =
      10 * (m.natDegree : ℤ) + 12 * ∑ π ∈ constraint_indicator_product, (π.natDegree : ℤ) := by
    rw [h_loc_3780]
    simp only [Nat.cast_sum, Nat.cast_mul, hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hS : (m.natDegree : ℤ) ≤ 6 * ∑ π ∈ constraint_indicator_product, (π.natDegree : ℤ) := by
    rw [h_loc_3780, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro π _
    have h1 := h_arg_7979 π
    rw [Nat.cast_mul, hcast]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e1 : ((∑ v ∈ T, 84 * (sum_109 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (sum_109 (v (Polynomial.aeval x f)) - 1) + 84 * ∑ v ∈ T, (1 : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v wed_100
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith [h_loc_17789 v wed_100])]
    push_cast
    ring
  have e2 : ((∑ v ∈ T, 84 / encard_ge_of_short_vector (cl v).2 : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (1 : ℤ) - ∑ v ∈ T, (84 - ((84 / encard_ge_of_short_vector (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  refine ⟨cl, fun v _ => h_loc_9540 v, ?_⟩
  have h_loc_13710 : ((∑ v ∈ T, 84 / encard_ge_of_short_vector (cl v).2 + 168 * Φ.totalDegree : ℕ) : ℤ) <
      ((∑ v ∈ T, 84 * (sum_109 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, e1, e2]
    rw [coefficient_linear_map_3] at hK
    have h_loc_3160 : (14 : ℤ) ≤ m.natDegree + r := by exact_mod_cast h_le_3817
    split_ifs at hK with abv_100
    · have hr' : (r : ℤ) = 7 - aI := by omega
      omega
    · have hr' : (r : ℤ) = 0 := by omega
      omega
  exact_mod_cast h_loc_13710

end integral_specialization_cases

theorem integral_specialization_cases : intermediate_field_integrality_27 := by
  intro h_arg_1447 h_le_2504 h_mem_1949 n c f Φ L _ _ x y hP
  obtain ⟨T, hT, h_loc_10579, hsum⟩ := integral_specialization_cases.exists_finite_places_at_infinity n c f Φ x y hP
  have h_loc_15553 : integral_specialization_cases.finite_place_curve_condition c f Φ x y T → subgroup_growth_condition c f Φ x y := by
    rintro ⟨cl, nonvanishing_on_closed_ball_of_frequently, hlt⟩
    refine ⟨T, cl, fun v => (hT v).trans (by simp only [integral_specialization_cases.valuation_over_complex, and_assoc]), nonvanishing_on_closed_ball_of_frequently, ?_⟩
    have h_mem_1597 : ∑ v ∈ T, 84 * (sum_109 (v (Polynomial.aeval x f))).toNat = 84 * Φ.totalDegree * f.natDegree := by
      rw [mul_assoc, ← hsum, Finset.mul_sum]
    exact lt_of_lt_of_eq hlt h_mem_1597
  by_cases hg : 2 ≤ prime_matrix_condition_of_siegel_geometry ℂ L
  · left
    apply h_loc_15553
    have h2 := integral_specialization_cases.curve_exceptional_places_bound n c f Φ x y hP T hT hg
    refine ⟨fun _ => (0, 0), fun v _ => Or.inl rfl, ?_⟩
    have hm : encard_ge_of_short_vector 0 = 1 := rfl
    simp only [hm, Nat.div_one]
    have key : ∀ v ∈ T, ((84 * (sum_109 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (sum_109 (v (Polynomial.aeval x f)) - 1) := by
      intro v wed_100
      have h1 := h_loc_10579 v wed_100
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T, 84 + 168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T, 84 * (sum_109 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact_mod_cast hz
  · have hg1 : prime_matrix_condition_of_siegel_geometry ℂ L ≤ 1 := by omega
    by_cases hW : four_integer_conditions ℂ (polynomial_expression_bound_map_of_monomials c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e
    · right
      obtain ⟨hs0, eva_108, h_loc_7251⟩ := hP.field.2.2.2.2
      obtain ⟨-, -, trace_bound_of_entry_bounds⟩ := integral_specialization_cases.plane_curve_infinity_estimate n c f Φ x y hP T hT
      exact h_mem_1949 L (polynomial_expression_bound_map_of_monomials c 1 x y) hP.field.1 hg1 hs0 eva_108 h_loc_7251 trace_bound_of_entry_bounds hW
    · left
      apply h_loc_15553
      rcases h_le_2504 ℂ L hP.field.1 hg1 (integral_specialization_cases.curve_points_nonempty hP.field.1) with ⟨t, ht⟩ | ⟨p, t, z, hp, exists_weighted_homogeneous_monic_relation, hD⟩
      · exact integral_specialization_cases.curve_place_count_bound         n c f Φ x y hP T hT t ht (h_arg_1447 ℂ)
      · exact integral_specialization_cases.curve_exceptional_places_estimate         n c f Φ x y hP T hT p t z hp exists_weighted_homogeneous_monic_relation hD hW

end w_arith.LevelSeven_1.Field
