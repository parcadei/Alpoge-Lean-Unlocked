module
public import P.TorsionTransformValuation_M46543
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
public import P.FinitePlaceOrderMap_M61091
import P.ModularDiscriminantEqJInv_M29589

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma is_primitive_root_std_add_char_one (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have ten_101 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [ten_101, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [ten_101, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma valuation_root_of_unity_eq_zero {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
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

private lemma root_of_unity_eq_one_of_close {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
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

private lemma q_param_translate (p : ℕ) [NeZero p] (m : ℕ) (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T ^ (m : ℤ) • τ : ℍ) : ℂ) =
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ m * Function.Periodic.qParam p τ := by
  rw [ModularGroup.coe_T_zpow_smul_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Function.Periodic.qParam,
    Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_expansion_translate {p : ℕ} [NeZero p] {f f' : ℍ → ℂ} {β γ : ℕ → ℂ} (m : ℕ)
    (hf : fourier_expansion_condition p p f β) (hf' : fourier_expansion_condition p p f' γ)
    (he : ∀ τ, f' τ = f (ModularGroup.T ^ (m : ℤ) • τ)) :
    fourier_expansion_condition p p f' (fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (m * n)) := by
  refine ⟨hf'.1, fun τ => ?_⟩
  have h := hf.2 (ModularGroup.T ^ (m : ℤ) • τ)
  rw [q_param_translate, ← he] at h
  have hp1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  convert h using 1
  · funext n
    beta_reduce
    rw [mul_pow, pow_mul]
    ring
  · rw [mul_pow, ← pow_mul, mul_comm m p, pow_mul, hp1, one_pow, one_mul]

private lemma special_linear_map_mul {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma galois_map_affine_point {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma galois_torsion_coordinate {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : torsion_action_compatible e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (torsion_point_coordinate e k a) = torsion_point_coordinate e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, galois_map_affine_point]
  fin_cases k <;>
    simp [torsion_point_coordinate, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

private lemma discriminant_level_structure_eq_j (blo_104 : modular_value_eq_discriminant) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : WeierstrassLevelStructure F L W p ι ζ) :
    modular_discriminant P.τ = ι (algebraMap F L (jInv_1 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_loc_21985 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [modular_discriminant_eq_j_inv blo_104 _ h_loc_21985 Λ hΛ P.τ hτ]
  simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_extension_of_good_prime {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) {p : ℕ} (hp : p ≠ 0)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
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


theorem modular_polynomial_valuation_bound_1
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_subset_63 : polynomial_valuation_principle) (h_loc_3705 : number_field_dedekind_condition)
    (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0) (wed_100 : 0 < -finite_place_order v (jInv_1 W) ∧ -finite_place_order v (jInv_1 W) < p)
    (σ : L ≃ₐ[F] L) (hσ : IsInertiaAt_1 w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : torsion_action_compatible P.e σ M) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((finite_place_order w y : ℝ) : WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ' : ∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y))
    (h_le_2748 : ∀ z, ν (σ' z) = ν z) (κ : prime_complex_subring p →+* L) (hκ : ∀ z, ι (κ z) = z) :
    ∃ Λ : ℝ, ∀ (q : F) (x : Ω) (g : SL(2, ℤ)), finite_place_order v q = -finite_place_order v (jInv_1 W) →
      x ^ p = algebraMap L Ω (algebraMap F L q) → torsion_transform_valuation P.e ν κ x g Λ →
      ∃ ε r : ZMod p, (ε = 1 ∨ ε = -1) ∧
        σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) ^
          (-r).val * x ∧
        M = ε • ((g.1.map ((↑) : ℤ → ZMod p))⁻¹ * !![1, r; 0, 1] * g.1.map ((↑) : ℤ → ZMod p)) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨symmetric_shear_conjugation, hg0⟩ : ∃ symmetric_shear_conjugation : prime_complex_subring p,
      symmetric_shear_conjugation = ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ := ⟨_, rfl⟩
  obtain ⟨h_loc_844, h_mem_2302⟩ : ∃ z : L, z = κ symmetric_shear_conjugation := ⟨_, rfl⟩
  have h_loc_4789 : IsPrimitiveRoot h_loc_844 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι)
      (by rw [h_mem_2302, hκ, hg0]; exact is_primitive_root_std_add_char_one p) ι.injective
  have hω : IsPrimitiveRoot (algebraMap L Ω h_loc_844) p :=
    h_loc_4789.map_of_injective (algebraMap L Ω).injective
  have h_loc_968 : algebraMap L Ω h_loc_844 ≠ 0 := hω.ne_zero hpP.ne_zero
  have h_loc_1358 : ν (p : Ω) = 0 := valuation_extension_of_good_prime hwv hpP.ne_zero h_le_5589 ν hν
  have h_loc_11317 : σ h_loc_844 = h_loc_844 := by
    have hle : w.valuation L h_loc_844 ≤ 1 := by
      by_contra h
      push Not at h
      have h2 : w.valuation L h_loc_844 ^ p = 1 := by rw [← map_pow, h_loc_4789.pow_eq_one, map_one]
      exact (one_lt_pow₀ h hpP.ne_zero).ne' h2
    by_contra eva_108
    have has_matrix_derivative_at_ratio : σ h_loc_844 - h_loc_844 ≠ 0 := sub_ne_zero.2 eva_108
    have hpos : 0 < ν (algebraMap L Ω (σ h_loc_844 - h_loc_844)) := by
      have height_cons_one_le_sum : w.valuation L (σ h_loc_844 - h_loc_844) ≠ 0 := (Valuation.ne_zero_iff _).2 has_matrix_derivative_at_ratio
      have hl : WithZero.log (w.valuation L (σ h_loc_844 - h_loc_844)) < 0 := by
        rw [WithZero.log_lt_iff_lt_exp height_cons_one_le_sum, WithZero.exp_zero]
        exact hσ h_loc_844 hle
      have ho : (0 : ℝ) < (finite_place_order w (σ h_loc_844 - h_loc_844) : ℝ) := by
        unfold finite_place_order
        exact_mod_cast (by omega : (0 : ℤ) < -WithZero.log (w.valuation L (σ h_loc_844 - h_loc_844)))
      rw [hν _ has_matrix_derivative_at_ratio]
      exact WithTop.coe_pos.2 ho
    have h_le_1770 : (σ h_loc_844) ^ p = 1 := by rw [← map_pow, h_loc_4789.pow_eq_one, map_one]
    have hη : algebraMap L Ω (σ h_loc_844) * (algebraMap L Ω h_loc_844)⁻¹ = 1 := by
      refine root_of_unity_eq_one_of_close ν h_loc_1358 ?_ ?_
      · rw [mul_pow, ← map_pow, h_le_1770, map_one, inv_pow, hω.pow_eq_one, inv_one, mul_one]
      · have e : algebraMap L Ω (σ h_loc_844) * (algebraMap L Ω h_loc_844)⁻¹ - 1 =
            algebraMap L Ω (σ h_loc_844 - h_loc_844) * (algebraMap L Ω h_loc_844)⁻¹ := by
          rw [map_sub, sub_mul, mul_inv_cancel₀ h_loc_968]
        rw [e, AddValuation.map_mul, AddValuation.map_inv,
          valuation_root_of_unity_eq_zero ν hp0 hω.pow_eq_one, neg_zero, add_zero]
        exact hpos
    rw [mul_inv_eq_one₀ h_loc_968] at hη
    exact eva_108 ((algebraMap L Ω).injective hη)
  have h_le_6449 : ∀ z, σ (κ z) = κ z := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [h_mem_2302, hg0] at h_loc_11317
      exact h_loc_11317
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : prime_complex_subring p) = 0 := rfl
      rw [h, map_zero, map_zero]
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : prime_complex_subring p) = 1 := rfl
      rw [h, map_one, map_one]
    | add y y' hy hy' ih ih' =>
      have h : (⟨y + y', Subring.add_mem _ hy hy'⟩ : prime_complex_subring p) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
      rw [h, map_add, map_add, ih, ih']
    | neg y hy ih =>
      have h : (⟨-y, Subring.neg_mem _ hy⟩ : prime_complex_subring p) = -⟨y, hy⟩ := rfl
      rw [h, map_neg, map_neg, ih]
    | mul y y' hy hy' ih ih' =>
      have h : (⟨y * y', Subring.mul_mem _ hy hy'⟩ : prime_complex_subring p) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
      rw [h, map_mul, map_mul, ih, ih']
  have h_loc_16021 : jInv_1 W ≠ 0 := by
    intro h
    have h1 := wed_100.1
    rw [h] at h1
    simp [finite_place_order] at h1
  have h_ne_216 : jInv_1 W ≠ 1728 := by
    intro h
    have h1 := wed_100.1
    rw [h] at h1
    have hle : v.valuation F (1728 : F) ≤ 1 := by
      exact_mod_cast v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F)
    have eva_108 : v.valuation F (1728 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (by norm_num)
    have hl : WithZero.log (v.valuation F (1728 : F)) ≤ 0 := by
      rwa [WithZero.log_le_iff_le_exp eva_108, WithZero.exp_zero]
    unfold finite_place_order at h1
    omega
  have h_loc_15451 := discriminant_level_structure_eq_j blo_104 hΔ P
  have hj0 : modular_discriminant P.τ ≠ 0 := by
    rw [h_loc_15451]
    intro h
    exact h_loc_16021 ((map_eq_zero _).1 ((map_eq_zero _).1 h))
  have h_loc_13943 : modular_discriminant P.τ ≠ 1728 := by
    rw [h_loc_15451]
    intro h
    apply h_ne_216
    apply (ι.comp (algebraMap F L)).injective
    simp only [RingHom.comp_apply, map_ofNat]
    exact h
  have hL := blo_104 P.τ
  have hD0 : upper_half_plane_value P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, modular_value_1, h, div_zero]
  have h_ne_zero_1047 : upper_half_plane_function P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, modular_value_1, h]
    simp
  have h_ne_zero_1250 : upper_half_plane_function_1 P.τ ≠ 0 := by
    intro h
    apply h_loc_13943
    have e : upper_half_plane_value P.τ = upper_half_plane_function P.τ ^ 3 / 1728 := by
      rw [upper_half_plane_value, h]
      ring
    rw [← hL, modular_value_1, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_ne_zero_1047)]
  have hX : ∀ b b', modular_torsion_coordinate 0 p b P.τ = modular_torsion_coordinate 0 p b' P.τ →
      modular_torsion_value p b P.τ = modular_torsion_value p b' P.τ := by
    intro b b' h
    simp only [modular_torsion_coordinate] at h
    have hc : upper_half_plane_function P.τ * upper_half_plane_function_1 P.τ / upper_half_plane_value P.τ ≠ 0 :=
      div_ne_zero (mul_ne_zero h_ne_zero_1047 h_ne_zero_1250) hD0
    refine mul_left_cancel₀ hc ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact h
  have h_loc_2456 : (valuation_exponent_1 0 p : L) ≠ 0 := Nat.cast_ne_zero.2 (by unfold valuation_exponent_1; positivity)
  obtain ⟨V, hV⟩ : ∃ V : (Fin 2 → ZMod p) → L,
      V = fun b => (valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 b := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun b : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => finite_place_order w (V b.1 - V b.2))).bddAbove
  have h_loc_22652 : ∀ b b', finite_place_order w (V b - V b') ≤ B := fun b b' => hB ⟨(b, b'), rfl⟩
  refine ⟨(B : ℝ) + ((prime_ideal_index_1 (F := F) w * (-finite_place_order v (jInv_1 W)) : ℤ) : ℝ) + 1, ?_⟩
  intro q x g hq hxp hm
  have tan_101 : q ≠ 0 := by
    rintro rfl
    have h1 := wed_100.1
    rw [← hq] at h1
    simp [finite_place_order] at h1
  have h_loc_433 : algebraMap F L q ≠ 0 := (map_ne_zero _).2 tan_101
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hxp
    exact h_loc_433 ((algebraMap L Ω).injective (by rw [← hxp, map_zero]))
  have h_le_316 : ν (x ^ p) = ((finite_place_order w (algebraMap F L q) : ℝ) : WithTop ℝ) := by
    rw [hxp, hν _ h_loc_433]
  have h_loc_12810 : finite_place_order w (algebraMap F L q) = prime_ideal_index_1 (F := F) w * (-finite_place_order v (jInv_1 W)) := by
    rw [finite_place_order_map hwv, hq]
  have h_loc_22241 : (σ' x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hxp, hσ', AlgEquiv.commutes, div_self]
    exact (map_ne_zero _).2 h_loc_433
  obtain ⟨i, hip, hi⟩ := hω.eq_pow_of_pow_eq_one h_loc_22241
  have h_loc_12867 : σ' x = algebraMap L Ω h_loc_844 ^ i * x := by rw [hi, div_mul_cancel₀ _ hx0]
  have h_le_1258 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hip
  have h_loc_3294 : g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
    rw [← special_linear_map_mul, mul_inv_cancel]
    simp
  have h_loc_7205 : (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
    rw [← special_linear_map_mul, inv_mul_cancel]
    simp
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set rational_matrix_algebra_extension_condition := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_ne_zero_631
  obtain ⟨t', ht'⟩ : ∃ t' : Matrix (Fin 2) (Fin 2) (ZMod p), t' = !![1, -(i : ZMod p); 0, 1] :=
    ⟨_, rfl⟩
  set Ti := (ModularGroup.T ^ (i : ℤ)).1.map ((↑) : ℤ → ZMod p) with hTi
  have h_loc_10696 : Ti * t' = 1 := by
    rw [hTi, ModularGroup.coe_T_zpow, ht']
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h_inj_118 : ∀ b, b ≠ 0 → G *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    rw [← one_mulVec b, ← h_loc_7205, ← mulVec_mulVec, h, mulVec_zero]
  have h_lt_686 : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.emi_100
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have h_loc_25190 : ∀ a, a ≠ 0 →
      M *ᵥ a = rational_matrix_algebra_extension_condition *ᵥ (t' *ᵥ (G *ᵥ a)) ∨ M *ᵥ a = -(rational_matrix_algebra_extension_condition *ᵥ (t' *ᵥ (G *ᵥ a))) := by
    intro a ha
    obtain ⟨a', ha'⟩ : ∃ a', a' = rational_matrix_algebra_extension_condition *ᵥ (t' *ᵥ (G *ᵥ a)) := ⟨_, rfl⟩
    rw [← ha']
    have h_le_888 : G *ᵥ a' = t' *ᵥ (G *ᵥ a) := by rw [ha', mulVec_mulVec, h_loc_3294, one_mulVec]
    have h_le_2568 : G *ᵥ a = Ti *ᵥ (G *ᵥ a') := by rw [h_le_888, mulVec_mulVec, h_loc_10696, one_mulVec]
    have h_lt_1251 : a' ≠ 0 := by
      intro h0
      apply h_inj_118 a ha
      rw [h_le_2568, h0, mulVec_zero, mulVec_zero]
    obtain ⟨β, h_le_8613, hβ⟩ := h_le_3977 0 p (G *ᵥ a) (h_inj_118 a ha)
    obtain ⟨γ, -, hγ⟩ := h_le_3977 0 p (G *ᵥ a') (h_inj_118 a' h_lt_1251)
    have h_loc_11455 : ∀ τ, (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p (G *ᵥ a') τ =
        (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p (G *ᵥ a) (ModularGroup.T ^ (i : ℤ) • τ) := by
      intro τ
      have h := h_mem_374 0 p (ModularGroup.T ^ (i : ℤ)) (G *ᵥ a') τ
      rw [← hTi, ← h_le_2568] at h
      rw [h]
    have hβ' := fourier_expansion_translate i hβ hγ h_loc_11455
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℕ → prime_complex_subring p, β₀ = fun j => ⟨β j, h_le_8613 j⟩ := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℕ → prime_complex_subring p, β₁ = fun j => β₀ j * symmetric_shear_conjugation ^ (i * j) :=
      ⟨_, rfl⟩
    have h_loc_4690 : fourier_expansion_condition p p (fun τ => (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p (G *ᵥ a) τ)
        (fun j => (β₀ j : ℂ)) := by
      rw [hβ₀]
      exact hβ
    have h_loc_20028 : fourier_expansion_condition p p (fun τ => (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p (G *ᵥ a') τ)
        (fun j => (β₁ j : ℂ)) := by
      have e : (fun j => (β₁ j : ℂ)) =
          fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (i * n) := by
        funext j
        rw [hβ₁, hβ₀, hg0]
        simp
      rw [e]
      exact hβ'
    obtain ⟨D₀, h_loc_8654⟩ := hm 0 a β₀ ha h_loc_4690
    obtain ⟨D₁, h_le_6526⟩ := hm 0 a' β₁ h_lt_1251 h_loc_20028
    have hE := h_loc_8654 (max D₀ D₁) (le_max_left _ _)
    have hle_121 := h_le_6526 (max D₀ D₁) (le_max_right _ _)
    obtain ⟨S, hS⟩ : ∃ S : Ω,
        S = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₀ j)) * x ^ j := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S' : Ω,
        S' = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₁ j)) * x ^ j := ⟨_, rfl⟩
    rw [← hS] at hE
    rw [← hS'] at hle_121
    have h_loc_10511 : σ' S = S' := by
      rw [hS, hS', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hσ', h_le_6449, h_loc_12867]
      simp only [hβ₁, map_mul, map_pow, ← h_mem_2302]
      ring
    have h_le_4059 : σ' (algebraMap L Ω ((valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 a) * x ^ p -
        S) = algebraMap L Ω (V (M *ᵥ a)) * x ^ p - S' := by
      rw [map_sub, h_loc_10511, map_mul, map_pow, hσ', h_loc_12867, map_mul, map_natCast,
        galois_torsion_coordinate hM, mul_pow, ← pow_mul, mul_comm i p, pow_mul,
        hω.pow_eq_one, one_pow, one_mul, hV]
    have e : σ' (algebraMap L Ω ((valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 a) * x ^ p -
        S) - (algebraMap L Ω ((valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 a') * x ^ p - S') =
        algebraMap L Ω (V (M *ᵥ a) - V a') * x ^ p := by
      rw [h_le_4059, hV]
      simp only [map_sub]
      ring
    have stable_subspace_of_commuting_span := AddValuation.map_sub ν
      (σ' (algebraMap L Ω ((valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 a) * x ^ p - S))
      (algebraMap L Ω ((valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 a') * x ^ p - S')
    rw [h_le_2748, e] at stable_subspace_of_commuting_span
    have hdiff := le_trans (le_min hE hle_121) stable_subspace_of_commuting_span
    have hd : V (M *ᵥ a) - V a' = 0 := by
      by_contra hd
      rw [AddValuation.map_mul, hν _ hd, h_le_316, h_loc_12810, ← WithTop.coe_add, WithTop.coe_le_coe] at hdiff
      have h2 : ((finite_place_order w (V (M *ᵥ a) - V a') : ℤ) : ℝ) ≤ B := by exact_mod_cast h_loc_22652 (M *ᵥ a) a'
      push_cast at hdiff
      linarith
    have hV0 : torsion_point_coordinate P.e 0 (M *ᵥ a) = torsion_point_coordinate P.e 0 a' := by
      simp only [hV, sub_eq_zero] at hd
      exact mul_left_cancel₀ h_loc_2456 hd
    have hw := congrArg ι hV0
    rw [map_torsion_coordinate_1 hΔ P 0 (h_lt_686 a ha), map_torsion_coordinate_1 hΔ P 0 h_lt_1251] at hw
    by_contra eva_108
    push Not at eva_108
    exact (h_loc_8291 p (M *ᵥ a) a' (h_lt_686 a ha) h_lt_1251 eva_108.1 eva_108.2).1 P.τ (hX _ _ hw)
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    Finset.card_le_two.trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := h_loc_3778 p {1, -1} M (rational_matrix_algebra_extension_condition * t' * G) (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    · rcases h_loc_25190 a ha with h | h
      · exact ⟨1, by simp, by rw [h, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩
      · exact ⟨-1, by simp, by rw [h, neg_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩)
  have h_loc_1853 : G⁻¹ = rational_matrix_algebra_extension_condition := Matrix.inv_eq_left_inv h_loc_7205
  have hx' : σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ),
      Subring.subset_closure rfl⟩) ^ (-(-(i : ZMod p))).val * x := by
    rw [neg_neg, h_le_1258, h_loc_12867, h_mem_2302, hg0]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl
  · exact ⟨1, -(i : ZMod p), Or.inl rfl, hx', by rw [hMU, one_mul, one_smul, h_loc_1853, ht']⟩
  · exact ⟨-1, -(i : ZMod p), Or.inr rfl, hx', by
      rw [hMU, neg_one_mul, neg_one_smul, h_loc_1853, ht']⟩

end Corollaries_1
