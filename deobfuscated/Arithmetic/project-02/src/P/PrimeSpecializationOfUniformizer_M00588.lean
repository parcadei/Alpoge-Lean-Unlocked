import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace projective_form_of_reduction

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_of_algebra_map_range_subset {R A : Subalgebra k K} (h : R ≤ A) {y : K} (hy : IsIntegral R y) :
    IsIntegral A y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem group_scheme_of_fiber_conditions {A B : Subalgebra k K} (hAB : A ≤ B) [Algebra.FiniteType k B]
    (hint : ∀ b ∈ B, IsIntegral A b) :
    ∃ N : Submodule A K, N.FG ∧ ∀ y, y ∈ N ↔ y ∈ B := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  set S : Set K := Subtype.val '' (s : Set B) with hS
  have hSB : ∀ y ∈ S, y ∈ B := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  refine ⟨(Algebra.adjoin A S).toSubmodule,
    fg_adjoin_of_finite (s.finite_toSet.image _) (fun y hy => hint y (hSB y hy)), fun y => ?_⟩
  constructor
  · intro hy
    change y ∈ Algebra.adjoin A S at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hSB x hx
    | algebraMap a => exact hAB a.2
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  · intro hy
    have h1 : B = Algebra.adjoin k S := by
      rw [hS, ← Subalgebra.coe_val, Algebra.adjoin_image, hs, Algebra.map_top, Subalgebra.range_val]
    have h2 : Algebra.adjoin k S ≤ (Algebra.adjoin A S).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    rw [h1] at hy
    exact h2 hy

theorem conductor_1 {A B : Subalgebra k K} (W : ValuationSubring K) (hAB : A ≤ B)
    (h_mem_1894 : ∀ b ∈ B, b ∈ W) [Algebra.FiniteType k B] (hint : ∀ b ∈ B, IsIntegral A b)
    (p₁ p₂ : A) (h₁ : W.valuation (p₁ : K) < 1) (h₂ : W.valuation (p₂ : K) < 1)
    (hcov : ∀ b ∈ B, ∃ a ∈ A, ∃ β ∈ B, ∃ γ ∈ B, b = a + p₁ * β + p₂ * γ) :
    ∃ u ∈ A, W.valuation u = 1 ∧ ∀ b ∈ B, u * b ∈ A := by
  obtain ⟨N, h_loc_23636, hN⟩ := group_scheme_of_fiber_conditions hAB hint
  set P : Submodule A K := 1
  set I : Ideal A := Ideal.span {p₁, p₂}
  have hle : N.map P.mkQ ≤ I • N.map P.mkQ := by
    rw [← Submodule.map_smul'']
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, β, hβ, γ, hγ, rfl⟩ := hcov b ((hN b).1 hb)
    refine ⟨p₁ • β + p₂ • γ, Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN β).2 hβ))
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN γ).2 hγ)), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_one.2 ⟨⟨-a, A.neg_mem ha⟩, ?_⟩
    simp only [Algebra.smul_def]
    change -a = _
    simp
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (h_loc_23636.map _) hle
  have polynomial_condition_6 : ∀ c : A, W.valuation (c : K) ≤ 1 := fun c =>
    (W.valuation_le_one_iff _).2 (h_mem_1894 _ (hAB c.2))
  have hI : W.valuation ((r - 1 : A) : K) < 1 := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hr1
    rw [← hcd]
    push_cast
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomial_condition_6 c)) h₁
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomial_condition_6 d)) h₂
  refine ⟨r, r.2, ?_, fun b hb => ?_⟩
  · have : (r : K) = 1 + ((r - 1 : A) : K) := by push_cast; ring
    rw [this, W.valuation.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  · have := hr _ (Submodule.mem_map_of_mem ((hN b).2 hb))
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 this
    rw [Algebra.smul_def] at hy
    change _ = (r : K) * b at hy
    rw [← hy]
    exact y.2

theorem presentation_support_restriction {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : a * c ≤ b * c) : a ≤ b := by
  exact le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem constant_mem_and_eval {P : ValuationSubring K} (hP : ∀ c : k, algebraMap k K c ∈ P) {c : k}
    (hc : c ≠ 0) : P.valuation (algebraMap k K c) = 1 := by
  have h1 := hP c
  have h2 := hP c⁻¹
  have hu : IsUnit (⟨algebraMap k K c, h1⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨_, h2⟩ : P) (Subtype.ext (by
      change algebraMap k K c * algebraMap k K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (P.valuation_eq_one_iff _).1 hu

theorem inv_not_mem_of_valuation_lt_one {P : ValuationSubring K} {f : K} (hf : f ≠ 0) :
    f⁻¹ ∉ P ↔ P.valuation f < 1 := by
  rw [← P.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hf), inv_inv]

theorem ne_zero_of_valuation_eq_one_1 {P : ValuationSubring K} {f : K} (h : P.valuation f = 1) : f ≠ 0 := by
  rintro rfl
  simp at h

variable [PerfectField k]

theorem prime_specialization_of_uniformizer (h_arg_685 : dedekind_local_condition_1) (h_iff_29 : dedekind_global_condition_1) (hPa : ParameterFamilyControl) (hPl : MarkedSubalgebraFamily)
    (h_loc_12620 : sharp_mordell_conjecture k K) (t : K) (W : ValuationSubring K) (ht : valuation_tuple_condition k t)
    (hW : Over k W) (h_le_4259 : t ∈ W) (h_ne_176 : W ≠ ⊤) :
    ∃ x ∈ exists_seq_lift_with_algebraic_extension k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      ∀ b ∈ exists_seq_lift_with_algebraic_extension k t, u * b ∈ Algebra.adjoin k {t, x} := by
  classical
  set B := exists_seq_lift_with_algebraic_extension k t with h_arg_4920
  obtain ⟨⟨h_loc_19655, -, -⟩, nonvanishing_on_closed_ball_of_frequently, -⟩ := h_arg_685 k K h_loc_12620 t ht.1
  have h_mem_1894 : ∀ b ∈ B, b ∈ W := fun b hb => (nonvanishing_on_closed_ball_of_frequently W hW).2 h_le_4259 hb
  have : Algebra.FiniteType k B := h_loc_19655.finiteType
  have : IsDedekindDomain B := h_loc_19655.is_dedekind_domain
  obtain ⟨h_arg_1065, h_arg_12445, h_arg_1027⟩ := h_iff_29 K B.toSubring h_loc_19655.is_dedekind_domain h_loc_19655.fraction
  have h_mem_290 : ∀ f : K, (∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → f ∈ P) → f ∈ B :=
    fun f h => h_arg_1065 B.toSubring le_rfl f h
  have h_subset_80 : (B.toSubring : Set K) ⊆ W := fun b hb => h_mem_1894 b hb
  have : IsDiscreteValuationRing W := (((hPl k K h_loc_12620).2.2.2 W hW).1 h_ne_176).1
  obtain ⟨ϖ, h_loc_5684, h_ne_zero_1094, h_loc_19816, hϖ⟩ : ∃ ϖ ∈ B, ϖ ≠ 0 ∧ W.valuation ϖ < 1 ∧
      ∀ f : K, W.valuation f < 1 → ∃ w : K, W.valuation w ≤ 1 ∧ f = w * ϖ := by
    obtain ⟨h_loc_21154, uniformizer_ne_zero_1⟩ := IsDiscreteValuationRing.exists_irreducible W
    have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer h_loc_21154).1 uniformizer_ne_zero_1
    obtain ⟨s, hs, intermediate_field_valuation_condition_holds_3, h_loc_17690⟩ := (h_arg_1027 W h_subset_80).1 (h_loc_21154 : K) h_loc_21154.2
    have hs0 : s ≠ 0 := ne_zero_of_valuation_eq_one_1 intermediate_field_valuation_condition_holds_3
    have h_loc_19770 : (h_loc_21154 : K) ≠ 0 := fun h => uniformizer_ne_zero_1.ne_zero (Subtype.ext h)
    refine ⟨s * h_loc_21154, h_loc_17690, mul_ne_zero hs0 h_loc_19770, ?_, fun f hf => ?_⟩
    · rw [map_mul, intermediate_field_valuation_condition_holds_3, one_mul]
      exact (W.valuation_lt_one_iff h_loc_21154).1 (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
    · have h_mem_1994 : f ∈ W := (W.valuation_le_one_iff f).1 hf.le
      have hm : (⟨f, h_mem_1994⟩ : W) ∈ IsLocalRing.maximalIdeal W := (W.valuation_lt_one_iff _).2 hf
      rw [hmax] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨a * s⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv₀, intermediate_field_valuation_condition_holds_3, inv_one, mul_one]
        exact (W.valuation_le_one_iff _).2 a.2
      · have : f = a * h_loc_21154 := (congrArg Subtype.val ha).symm
        rw [this]
        field_simp
  have h_loc_1931 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation ϖ := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := hϖ f hf
    rw [map_mul]
    exact mul_le_of_le_one_left' hw
  set φ : B →+* W := (B.val.toRingHom).codRestrict W (fun b => h_mem_1894 b b.2)
  set Q : Ideal B := (IsLocalRing.maximalIdeal W).comap φ
  have h_loc_2567 : ∀ b : B, b ∈ Q ↔ W.valuation (b : K) < 1 := fun b => W.valuation_lt_one_iff (φ b)
  have h_loc_17785 : Q.IsMaximal := by
    refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
    intro h
    have : (⟨ϖ, h_loc_5684⟩ : B) ∈ Q := (h_loc_2567 _).2 h_loc_19816
    rw [h, Ideal.mem_bot] at this
    exact h_ne_zero_1094 (congrArg Subtype.val this)
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  have : Algebra.IsSeparable k (B ⧸ Q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have uniform_intermediate_valuation_condition_1 : ∀ (b : B) (p : k[X]),
      Ideal.Quotient.mk Q (aeval b p) = aeval (Ideal.Quotient.mk Q b) p :=
    fun b p => (aeval_algHom_apply (Ideal.Quotient.mkₐ k Q) b p).symm
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element k (B ⧸ Q)
  obtain ⟨α, h_loc_15816, h_loc_18140⟩ : ∃ α : B ⧸ Q, k⟮α⟯ = ⊤ ∧ α ≠ 0 := by
    by_cases h : α0 = 0
    · refine ⟨1, ?_, one_ne_zero⟩
      rw [IntermediateField.adjoin_one, ← hα0, h, IntermediateField.adjoin_zero]
    · exact ⟨α0, hα0, h⟩
  have hgen : ∀ z : B ⧸ Q, ∃ p : k[X], aeval α p = z := by
    intro z
    have : z ∈ (k⟮α⟯).toSubalgebra := by rw [h_loc_15816]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  set g := minpoly k α with h_arg_11927
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable k α
  have hg0 : g.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral α) h_loc_18140
  have h_loc_4181 : aeval α g = 0 := minpoly.aeval k α
  have h_loc_9423 : t ∈ B := by
    rw [h_arg_4920, exists_seq_lift_with_algebraic_extension, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
      (x := ⟨t, Algebra.subset_adjoin rfl⟩)
  set span_pow_le_derivation_filtration : B := ⟨t, h_loc_9423⟩
  set h_loc_4477 := minpoly k (Ideal.Quotient.mk Q span_pow_le_derivation_filtration)
  set h_loc_23256 : K := aeval t h_loc_4477 with h_arg_6511
  have h_mem_2493 : h_loc_23256 ∈ B := by
    rw [h_arg_6511, show t = (span_pow_le_derivation_filtration : K) from rfl, ← aeval_subalgebra_coe]
    exact (aeval span_pow_le_derivation_filtration h_loc_4477).2
  have h_lt_1313 : W.valuation h_loc_23256 < 1 := by
    have : aeval span_pow_le_derivation_filtration h_loc_4477 ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, uniform_intermediate_valuation_condition_1]
      exact minpoly.aeval k _
    rw [h_loc_2567, aeval_subalgebra_coe] at this
    exact this
  have h_ne_zero_479 : h_loc_23256 ≠ 0 := fun h0 =>
    ht.1 ⟨h_loc_4477, minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), h0⟩

  have h_loc_15165 : ∀ b ∈ B, W.valuation b ≤ 1 := fun b hb => (W.valuation_le_one_iff b).2 (h_mem_1894 b hb)
  have hcoe : ∀ (b : B) (p : k[X]), ((aeval b p : B) : K) = aeval (b : K) p :=
    fun b p => aeval_subalgebra_coe p B b
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨x1, h_arg_8739, hx1⟩ : ∃ x1 : B, Ideal.Quotient.mk Q x1 = α ∧
      ¬ W.valuation (aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    set h_loc_7756 : B := ⟨ϖ, h_loc_5684⟩
    have h_mem_337 : h_loc_7756 ∈ Q := (h_loc_2567 _).2 h_loc_19816
    have e0 := hcon x0 hx0
    have e1 := hcon (x0 + h_loc_7756) (by rw [map_add, hx0, Ideal.Quotient.eq_zero_iff_mem.2 h_mem_337, add_zero])
    obtain ⟨c, hc⟩ := binomExpansion (g.map (algebraMap k B)) x0 h_loc_7756
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hc
    have hc' := congrArg Subtype.val hc
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hcoe] at hc' e1
    have key : aeval (x0 : K) (derivative g) * ϖ =
        aeval ((x0 : K) + ϖ) g - aeval (x0 : K) g - (c : K) * ϖ ^ 2 := by
      rw [hc']
      ring
    have hle : W.valuation (aeval (x0 : K) (derivative g)) * W.valuation ϖ ≤
        W.valuation ϖ * W.valuation ϖ := by
      rw [← map_mul, key, ← pow_two]
      refine W.valuation.map_sub_le (W.valuation.map_sub_le e1 e0) ?_
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_left' (h_loc_15165 _ c.2)
    have has_deriv_at_radial_eval : W.valuation (aeval (x0 : K) (derivative g)) < 1 :=
      lt_of_le_of_lt (presentation_support_restriction (by simpa using h_ne_zero_1094) hle) h_loc_19816
    have : Ideal.Quotient.mk Q (aeval x0 (derivative g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((h_loc_2567 _).2 (by rwa [hcoe]))
    rw [uniform_intermediate_valuation_condition_1, hx0] at this
    exact hsep.aeval_derivative_ne_zero h_loc_4181 this

  have h_loc_16092 : ∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → h_loc_23256 ∈ P := fun P hP => hP h_mem_2493
  set S : Finset (ValuationSubring K) := (h_arg_12445 h_loc_23256⁻¹).toFinset with h_loc_17124
  have h_loc_2313 : ∀ P, P ∈ S ↔ (B.toSubring : Set K) ⊆ P ∧ P.valuation h_loc_23256 < 1 := by
    intro P
    rw [h_loc_17124, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, inv_not_mem_of_valuation_lt_one h_ne_zero_479]
  have h_loc_8291 : W ∈ S := (h_loc_2313 W).2 ⟨h_subset_80, h_lt_1313⟩
  have h_ne_zero_1230 : h_loc_23256 ^ 2 ≠ 0 := pow_ne_zero 2 h_ne_zero_479
  obtain ⟨x, hxS, h_loc_13692⟩ := hPa K B.toSubring h_loc_19655.is_dedekind_domain h_loc_19655.fraction S
    (fun P => if P = W then (x1 : K) else 0) (h_loc_23256 ^ 2)⁻¹ (fun P hP => ((h_loc_2313 P).1 hP).1)
  have hsplit : ∀ P : ValuationSubring K, ∀ a : K,
      x - a = h_loc_23256 ^ 2 * ((h_loc_23256 ^ 2)⁻¹ * (x - a)) := fun P a => by field_simp
  have hxB : x ∈ B := h_mem_290 x fun P hP => by
    by_cases h_loc_14536 : P ∈ S
    · have h_loc_18871 : (if P = W then (x1 : K) else 0) ∈ P := by
        split_ifs
        · exact hP x1.2
        · exact P.zero_mem
      have := add_mem h_loc_18871 (mul_mem (pow_mem (h_loc_16092 P hP) 2) (hxS P h_loc_14536))
      rwa [← hsplit P, add_sub_cancel] at this
    · exact h_loc_13692 P h_loc_14536 hP
  have hxW : W.valuation (x - x1) ≤ W.valuation ϖ ^ 2 := by
    have h1 := hxS W h_loc_8291
    rw [if_pos rfl] at h1
    rw [hsplit W, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h1))
      (pow_le_pow_left' (h_loc_1931 _ h_lt_1313) 2)
  have hxP : ∀ P ∈ S, P ≠ W → P.valuation x < 1 := by
    intro P h_loc_14536 h_loc_19122
    have h1 := hxS P h_loc_14536
    rw [if_neg h_loc_19122, sub_zero] at h1
    have : x = h_loc_23256 ^ 2 * ((h_loc_23256 ^ 2)⁻¹ * x) := by field_simp
    rw [this, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 h1))
      (pow_lt_one' ((h_loc_2313 P).1 h_loc_14536).2 two_ne_zero)
  set h_mem_1595 : B := ⟨x, hxB⟩
  have h_lt_115 : W.valuation ϖ ^ 2 < 1 := pow_lt_one' h_loc_19816 two_ne_zero
  have h_analytic_1 : Ideal.Quotient.mk Q h_mem_1595 = α := by
    rw [← h_arg_8739, Ideal.Quotient.eq, h_loc_2567]
    exact lt_of_le_of_lt hxW h_lt_115

  have h_loc_13642 : ∀ p : k[X], aeval x p ∈ B := fun p => by
    rw [show x = (h_mem_1595 : K) from rfl, ← hcoe]
    exact (aeval h_mem_1595 p).2
  obtain ⟨hx, h_arg_1444⟩ : ∃ y : K, y = aeval x g := ⟨_, rfl⟩
  have h_mem_346 : hx ∈ B := h_arg_1444 ▸ h_loc_13642 g
  have hdiff : W.valuation (hx - aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub h_mem_1595 x1 (g.map (algebraMap k B))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hd
    have hd' := congrArg Subtype.val hd
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe] at hd'
    rw [h_arg_1444, show x = (h_mem_1595 : K) from rfl, hd', map_mul]
    exact le_trans (mul_le_of_le_one_right' (h_loc_15165 _ d.2)) hxW
  have h_lt_512 : W.valuation hx < 1 := by
    have : aeval h_mem_1595 g ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, uniform_intermediate_valuation_condition_1, h_analytic_1, h_loc_4181]
    rw [h_loc_2567, hcoe] at this
    rwa [h_arg_1444]
  have h_le_8276 : ¬ W.valuation hx ≤ W.valuation ϖ ^ 2 := fun h => hx1 (by
    have e : aeval (x1 : K) g = hx - (hx - aeval (x1 : K) g) := by ring
    rw [e]
    exact W.valuation.map_sub_le h hdiff)
  have h_ne_zero_919 : hx ≠ 0 := fun h0 => h_le_8276 (by rw [h0, map_zero]; exact zero_le')
  have h_loc_9538 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation hx := by
    obtain ⟨w, hw, hwe⟩ := hϖ hx h_lt_512
    have hw1 : W.valuation w = 1 := by
      refine le_antisymm hw (not_lt.1 fun hlt => h_le_8276 ?_)
      obtain ⟨w', hw', h_mem_2161⟩ := hϖ w hlt
      rw [hwe, h_mem_2161, map_mul, map_mul, pow_two, mul_assoc]
      exact mul_le_of_le_one_left' hw'
    intro f hf
    rw [hwe, map_mul, hw1, one_mul]
    exact h_loc_1931 f hf
  have h_loc_16510 : ∀ P ∈ S, P ≠ W → P.valuation hx = 1 := by
    intro P h_loc_14536 h_loc_19122
    have hP := ((h_loc_2313 P).1 h_loc_14536).1
    have h_loc_6280 : ∀ c : k, algebraMap k K c ∈ P := fun c => hP (B.algebraMap_mem c)
    have e := congrArg (aeval x) (divX_mul_X_add g)
    simp only [map_add, map_mul, aeval_X, aeval_C] at e
    rw [h_arg_1444, ← e]
    refine (P.valuation.map_add_eq_of_lt_right ?_).trans (constant_mem_and_eval h_loc_6280 hg0)
    rw [constant_mem_and_eval h_loc_6280 hg0, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2 (hP (h_loc_13642 _))))
      (hxP P h_loc_14536 h_loc_19122)

  have h_exists_80 : ∀ q ∈ B, W.valuation q < 1 → ∃ β ∈ B, ∃ γ ∈ B, q = h_loc_23256 * β + hx * γ := by
    intro q h_loc_18040 tangent_size_one_of_height_axioms
    have h_loc_17231 : ∀ P ∈ S, q / hx ∈ P := by
      intro P hP
      rw [← P.valuation_le_one_iff, map_div₀]
      by_cases h_loc_19122 : P = W
      · subst h_loc_19122
        exact (div_le_one₀ (zero_lt_iff.2 (by simpa using h_ne_zero_919))).2 (h_loc_9538 q tangent_size_one_of_height_axioms)
      · rw [h_loc_16510 P hP h_loc_19122, div_one, P.valuation_le_one_iff]
        exact ((h_loc_2313 P).1 hP).1 h_loc_18040
    obtain ⟨γ, h_arg_8590, h_arg_7622⟩ := hPa K B.toSubring h_loc_19655.is_dedekind_domain h_loc_19655.fraction S
      (fun _ => q / hx) h_loc_23256⁻¹ (fun P hP => ((h_loc_2313 P).1 hP).1)
    have h_mem_1969 : γ ∈ B := h_mem_290 γ fun P hP => by
      by_cases h_loc_14536 : P ∈ S
      · have e : γ = q / hx + h_loc_23256 * (h_loc_23256⁻¹ * (γ - q / hx)) := by field_simp; ring
        rw [e]
        exact add_mem (h_loc_17231 P h_loc_14536) (mul_mem (h_loc_16092 P hP) (h_arg_8590 P h_loc_14536))
      · exact h_arg_7622 P h_loc_14536 hP
    refine ⟨(q - hx * γ) / h_loc_23256, h_mem_290 _ fun P hP => ?_, γ, h_mem_1969, by field_simp; ring⟩
    by_cases h_loc_14536 : P ∈ S
    · have e : (q - hx * γ) / h_loc_23256 = -hx * (h_loc_23256⁻¹ * (γ - q / hx)) := by field_simp; ring
      rw [e]
      exact mul_mem (neg_mem (hP h_mem_346)) (h_arg_8590 P h_loc_14536)
    · have hinv : h_loc_23256⁻¹ ∈ P := by
        by_contra hc
        exact h_loc_14536 ((h_loc_2313 P).2 ⟨hP, (inv_not_mem_of_valuation_lt_one h_ne_zero_479).1 hc⟩)
      rw [div_eq_mul_inv]
      exact mul_mem (sub_mem (hP h_loc_18040) (mul_mem (hP h_mem_346) (hP h_mem_1969))) hinv
  have hsx : ({x} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert_of_mem t rfl)
  have hst : ({t} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert t {x})
  have hAB : Algebra.adjoin k {t, x} ≤ B := Algebra.adjoin_le (by
    rintro y (rfl | rfl)
    exacts [h_loc_9423, hxB])
  have hint : ∀ b ∈ B, IsIntegral (Algebra.adjoin k {t, x}) b := by
    intro b hb
    rw [h_arg_4920, exists_seq_lift_with_algebraic_extension, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hb
    exact integral_of_algebra_map_range_subset (Algebra.adjoin_mono hst) hb
  have hA1 : h_loc_23256 ∈ Algebra.adjoin k {t, x} :=
    Algebra.adjoin_mono hst (aeval_mem_adjoin_singleton k t)
  have hA2 : hx ∈ Algebra.adjoin k {t, x} :=
    h_arg_1444 ▸ Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x)
  obtain ⟨u, h_le_5357, hu1, valuation_polynomial_data⟩ := conductor_1 W hAB h_mem_1894 hint ⟨h_loc_23256, hA1⟩ ⟨hx, hA2⟩ h_lt_1313 h_lt_512 (by
    intro b hb
    obtain ⟨p, hp⟩ := hgen (Ideal.Quotient.mk Q ⟨b, hb⟩)
    have hq : W.valuation (b - aeval x p) < 1 := by
      have : (⟨b, hb⟩ - aeval h_mem_1595 p : B) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, uniform_intermediate_valuation_condition_1, h_analytic_1, hp, sub_self]
      have := (h_loc_2567 _).1 this
      rw [Subalgebra.coe_sub, hcoe] at this
      exact this
    obtain ⟨β, hβ, γ, hγ, h_loc_5649⟩ := h_exists_80 _ (B.sub_mem hb (h_loc_13642 p)) hq
    refine ⟨aeval x p, Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x), β, hβ, γ, hγ, ?_⟩
    change b = aeval x p + h_loc_23256 * β + hx * γ
    linear_combination h_loc_5649)
  exact ⟨x, hxB, u, h_le_5357, hu1, valuation_polynomial_data⟩

end projective_form_of_reduction

theorem projective_form_of_reduction : valuation_extension_polynomial_height_condition := by
  intro _ _ h_arg_685 h_iff_29 hPa hPl k K _ _ _ _ h_loc_12620 t W ht hW h_le_4259
  by_cases h_ne_176 : W = ⊤
  · obtain ⟨W', hW', hinv⟩ : ∃ W' : ValuationSubring K, Over k W' ∧ t⁻¹ ∉ W' := by
      by_contra hcon
      push_neg at hcon
      exact ht.1 (IsAlgebraic.inv_iff.1 (((hPl k K h_loc_12620).2.1 t⁻¹).1 hcon))
    have h_mem_254 : t ∈ W' := (W'.mem_or_inv_mem t).resolve_right hinv
    have h_ne_195 : W' ≠ ⊤ := fun h => hinv (h ▸ trivial)
    obtain ⟨x, hx, u, hu, hu1, valuation_polynomial_data⟩ :=
      projective_form_of_reduction.prime_specialization_of_uniformizer h_arg_685 h_iff_29 hPa hPl h_loc_12620 t W' ht hW' h_mem_254 h_ne_195
    refine ⟨x, hx, u, hu, ?_, valuation_polynomial_data⟩
    subst h_ne_176
    have hu0 : u ≠ 0 := projective_form_of_reduction.ne_zero_of_valuation_eq_one_1 hu1
    exact (ValuationSubring.valuation_eq_one_iff ⊤ ⟨u, trivial⟩).1
      (IsUnit.of_mul_eq_one (⟨u⁻¹, trivial⟩ : (⊤ : ValuationSubring K))
        (Subtype.ext (mul_inv_cancel₀ hu0)))
  · exact projective_form_of_reduction.prime_specialization_of_uniformizer h_arg_685 h_iff_29 hPa hPl h_loc_12620 t W ht hW h_le_4259 h_ne_176

end w_arith.SmoothCurve_1
