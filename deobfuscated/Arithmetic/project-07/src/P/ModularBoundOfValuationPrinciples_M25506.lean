module
public import P.EventuallyLeValuationEvalTruncatedBiva_M58566
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
public import P.FinitePlaceOrderMap_M61091
public import P.ExistsAddValuationExtension_M33637
public import P.ReducedMulVecNeZero_M78346
public import P.ModularPolynomialValuationBound_M65981
public import P.DetMapIntCastReal_M07745

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma std_add_char_one_is_primitive (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have ten_101 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [ten_101, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [ten_101, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma exists_cyclotomic_lift {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∃ κ : prime_complex_subring p →+* L, ∀ z, ι (κ z) = z := by
  have hι : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one (std_add_char_one_is_primitive p).pow_eq_one
  have hle : prime_complex_subring p ≤ ι.range := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hle z))

private lemma add_valuation_root_of_unity_eq_zero {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have h_loc_968 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 h_loc_968)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma root_eq_one_of_positive_order {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ}
    (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra eva_108
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 eva_108)
  have hlt_103 : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have h_loc_5629 : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg hlt_103 j
    exact le_add_of_nonneg_left this
  have h_le_3987 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν h_loc_5629
  rw [h_le_3987, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma primitive_root_valuation_comparison {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ : ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z)) {p : ℕ} [Fact p.Prime]
    (hν : ν (p : Ω) = 0) {ω : Ω} (hω : IsPrimitiveRoot ω p) {x₁ x₂ : Ω} {n₁ n₂ : ℕ} {l : ℝ}
    (hx₁ : ν x₁ = ((l * n₁ : ℝ) : WithTop ℝ)) (hx₂ : ν x₂ = ((l * n₂ : ℝ) : WithTop ℝ))
    {c₁ c₂ : ZMod p} (h₁ : σ' x₁ = ω ^ c₁.val * x₁) (h₂ : σ' x₂ = ω ^ c₂.val * x₂) :
    c₁ * n₂ = c₂ * n₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_loc_14280 : x₂ ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hx₂
    exact WithTop.top_ne_coe hx₂
  have h_loc_968 : ω ≠ 0 := hω.ne_zero hp.ne'
  set y := x₁ ^ n₂ * (x₂ ^ n₁)⁻¹ with h_arg_14383
  have hy : ν y = 0 := by
    have h_ne_zero_642 : x₁ ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hx₁
      exact WithTop.top_ne_coe hx₁
    have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ h_ne_zero_642) (inv_ne_zero (pow_ne_zero _ h_loc_14280))
    have hmul : ν y + ν (x₂ ^ n₁) = ν (x₁ ^ n₂) := by
      rw [← AddValuation.map_mul, h_arg_14383, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_loc_14280),
        mul_one]
    rw [AddValuation.map_pow, AddValuation.map_pow, hx₁, hx₂, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hmul
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hy0)
    rw [← hd, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    rw [← hd, WithTop.coe_eq_zero]
    linear_combination hmul
  set η := ω ^ (c₁.val * n₂) * (ω ^ (c₂.val * n₁))⁻¹ with h_arg_1263
  have h_loc_4598 : σ' y - y = (η - 1) * y := by
    rw [h_arg_14383, h_arg_1263, map_mul, map_inv₀, map_pow, map_pow, h₁, h₂]
    field_simp
    ring
  have hpos := hσ y (le_of_eq hy.symm)
  rw [h_loc_4598, AddValuation.map_mul, hy, add_zero] at hpos
  have h_loc_20184 : η ^ p = 1 := by
    rw [h_arg_1263, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ p, mul_comm _ p, pow_mul ω p,
      pow_mul ω p, hω.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
  have h_le_3447 := root_eq_one_of_positive_order ν hν h_loc_20184 hpos
  rw [h_arg_1263, mul_inv_eq_one₀ (pow_ne_zero _ h_loc_968)] at h_le_3447
  have hdvd : p ∣ c₁.val * n₂ + (p - 1) * (c₂.val * n₁) := by
    have hb : c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = p * (c₂.val * n₁) := by
      calc c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = (1 + (p - 1)) * (c₂.val * n₁) := by ring
        _ = p * (c₂.val * n₁) := by rw [Nat.add_sub_cancel' hp]
    rw [← hω.pow_eq_one_iff_dvd, pow_add, h_le_3447, ← pow_add, hb, pow_mul, hω.pow_eq_one, one_pow]
  have h0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one] at h0
  linear_combination h0

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma add_valuation_nat_cast_eq_zero_of_order_six_mul {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : prime_lies_over w v) {p : ℕ} (hp : p ≠ 0) (h_le_5589 : finite_place_order v (6 * p : F) = 0) {Ω : Type}
    [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((finite_place_order w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have abv_100 : v.valuation F (6 * p : F) = 1 := by
    have eva_108 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold finite_place_order at h_le_5589
    rw [← WithZero.exp_log eva_108, neg_eq_zero.1 h_le_5589, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h_ne_zero_575 : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have h_loc_17970 : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h_ne_zero_575
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, abv_100] at this
    exact lt_irrefl _ this
  have h_loc_24944 : finite_place_order v (p : F) = 0 := by
    unfold finite_place_order
    rw [h_loc_17970, WithZero.log_one, neg_zero]
  have h_loc_15033 : finite_place_order w (p : L) = 0 := by
    have := finite_place_order_map hwv (p : F)
    rwa [map_natCast, h_loc_24944, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, h_loc_15033, Int.cast_zero, WithTop.coe_zero] at this

theorem modular_bound_of_valuation_principles
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_subset_63 : polynomial_valuation_principle) (h_loc_3705 : number_field_dedekind_condition)
    (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_loc_5479 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : WeierstrassLevelStructure F L W₁ p ι ζ)
    (P₂ : WeierstrassLevelStructure F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (h₁ : 0 < -finite_place_order v (jInv_1 W₁) ∧ -finite_place_order v (jInv_1 W₁) < p)
    (h₂ : 0 < -finite_place_order v (jInv_1 W₂) ∧ -finite_place_order v (jInv_1 W₂) < p)
    (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hσ : IsInertiaAt_1 w σ)
    (hM₁ : torsion_action_compatible P₁.e σ M₁) (hM₂ : torsion_action_compatible P₂.e σ M₂) (Λ : ℝ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (ν : AddValuation Ω (WithTop ℝ))
      (κ : prime_complex_subring p →+* Ω) (x₁ x₂ : Ω) (g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p))
      (ε₁ ε₂ r₁ r₂ : ZMod p) (D₀ : ℕ),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((finite_place_order w y : ℝ) : WithTop ℝ)) ∧
      (∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) ∧
      ν x₁ = (((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      ν x₂ = (((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      g₁.det = 1 ∧ g₂.det = 1 ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹) ∧ M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹) ∧
      r₁ * ((-finite_place_order v (jInv_1 W₂) : ℤ) : ZMod p) = r₂ * ((-finite_place_order v (jInv_1 W₁) : ℤ) : ZMod p) ∧
      ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          eval_truncated_bivariate κ (fun a b => ∑ i, ∑ i', m (g₂⁻¹ * ψ * g₁) i i' * β i a * β i' b)
            x₁ x₂ D) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨κ, hκ⟩ := exists_cyclotomic_lift (ι := ι) hζ
  obtain ⟨Ω, _, _, _, ν, σ', hν, h_arg_5153, h_le_2748, h_loc_2414⟩ := exists_add_valuation_extension hσ
  obtain ⟨Λ₁, h_cont_51⟩ := modular_polynomial_valuation_bound_1 h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63
    h_loc_3705 h_lt_508 h_le_3344 hΔ₁ hp hζ P₁ hwv h_le_5589 h₁ σ hσ M₁ hM₁ ν hν σ' h_arg_5153 h_le_2748 κ hκ
  obtain ⟨Λ₂, h_le_6791⟩ := modular_polynomial_valuation_bound_1 h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63
    h_loc_3705 h_lt_508 h_le_3344 h_loc_5479 hp hζ P₂ hwv h_le_5589 h₂ σ hσ M₂ hM₂ ν hν σ' h_arg_5153 h_le_2748 κ hκ
  obtain ⟨h_loc_22922, h_loc_674⟩ := weierstrass_of_modular_valuation h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63
    h_loc_3705 h_lt_508 h_le_3344 hΔ₁ h_loc_5479 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv h_le_5589 h₁ h₂ ν hν κ hκ Λ
  set Λ' := max Λ₁ (max Λ₂ h_loc_22922) with h_loc_20888
  obtain ⟨q₁, x₁, g₁, hq₁, h_arg_4587, hx₁, hm₁⟩ := modular_polynomial_valuation_consequence h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778
    h_mem_1851 h_mem_1090 blo_104 h_subset_63 h_loc_3705 h_lt_508 h_le_3344 hΔ₁ hp hζ P₁ hwv h_le_5589 h₁ ν hν κ hκ Λ'
  obtain ⟨q₂, x₂, g₂, hq₂, h_arg_9727, hx₂, hm₂⟩ := modular_polynomial_valuation_consequence h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778
    h_mem_1851 h_mem_1090 blo_104 h_subset_63 h_loc_3705 h_lt_508 h_le_3344 h_loc_5479 hp hζ P₂ hwv h_le_5589 h₂ ν hν κ hκ Λ'
  obtain ⟨ε₁, c₁, hε₁, h_arg_9418, h_arg_4906⟩ := h_cont_51 q₁ x₁ g₁ hq₁ h_arg_4587 (hm₁.mono (le_max_left _ _))
  obtain ⟨ε₂, c₂, hε₂, h_arg_2822, h_arg_7760⟩ := h_le_6791 q₂ x₂ g₂ hq₂ h_arg_9727
    (hm₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨D₀, hD⟩ := h_loc_674 x₁ x₂ g₁ g₂ hx₁ hx₂
    (hm₁.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with h_arg_3403
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with h_arg_8493
  have dif_105 : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    intro g
    have h := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h
    exact h.symm
  have hu₁ : IsUnit G₁.det := by rw [dif_105 g₁]; exact isUnit_one
  have hu₂ : IsUnit G₂.det := by rw [dif_105 g₂]; exact isUnit_one
  have hinv : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p))⁻¹.det = 1 := by
    intro g
    rw [Matrix.det_nonsing_inv, dif_105 g, Ring.inverse_one]
  set ω : Ω := algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩)
    with h_arg_7320
  have h_loc_1216 : IsPrimitiveRoot (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι) (by rw [hκ]; exact std_add_char_one_is_primitive p)
      ι.injective
  have hω : IsPrimitiveRoot ω p := h_loc_1216.map_of_injective (algebraMap L Ω).injective
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have hl : ∀ k : ℕ, (((prime_ideal_index_1 (F := F) w : ℝ) * ((k : ℤ) : ℝ) / p : ℝ) : WithTop ℝ) =
      (((prime_ideal_index_1 (F := F) w / p : ℝ) * k : ℝ) : WithTop ℝ) := by
    intro k
    congr 1
    push_cast
    ring
  have h_loc_17242 := hx₁
  have hx₂' := hx₂
  rw [hn₁, hl] at h_loc_17242
  rw [hn₂, hl] at hx₂'
  have hc := primitive_root_valuation_comparison ν σ' h_loc_2414 (add_valuation_nat_cast_eq_zero_of_order_six_mul hwv hpP.ne_zero h_le_5589 ν hν) hω
    h_loc_17242 hx₂' h_arg_9418 h_arg_2822
  have hκν : ∀ z, (0 : WithTop ℝ) ≤ ν (((algebraMap L Ω).comp κ) z) := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact le_of_eq (add_valuation_root_of_unity_eq_zero ν hp0 hω.pow_eq_one).symm
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : prime_complex_subring p) = 0 := rfl
      rw [h, map_zero, AddValuation.map_zero]
      exact le_top
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : prime_complex_subring p) = 1 := rfl
      rw [h, map_one, AddValuation.map_one]
    | add x y hx hy ihx ihy =>
      have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : prime_complex_subring p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h, map_add]
      exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
    | neg x hx ih =>
      have h : (⟨-x, Subring.neg_mem _ hx⟩ : prime_complex_subring p) = -⟨x, hx⟩ := rfl
      rw [h, map_neg, AddValuation.map_neg]
      exact ih
    | mul x y hx hy ihx ihy =>
      have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : prime_complex_subring p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [h, map_mul, AddValuation.map_mul]
      exact add_nonneg ihx ihy
  refine ⟨Ω, inferInstance, inferInstance, ν, (algebraMap L Ω).comp κ, x₁, x₂, G₁⁻¹, G₂⁻¹, ε₁, ε₂,
    c₁, c₂, D₀, hν, hκν, hx₁, hx₂, hinv g₁, hinv g₂, hε₁, hε₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv G₁ hu₁]
    exact h_arg_4906
  · rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact h_arg_7760
  · rw [hn₁, hn₂]
    push_cast
    linear_combination -hc
  · intro D hD'
    rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact hD D hD'

end Corollaries_1
