module
public import P.TorsionTransformValuation_M46543
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
import P.ValuationEvalLowerBound_M91772
import P.ExistsLocalJParameter_M91263
import P.CoeffEvalScaledVariables_M63737
import P.ModularExpansionPolynomialSubstitution_M11479
import P.FinitePlaceOrderMap_M61091
import P.ModularDiscriminantEqJInv_M29589
import P.ModularDiscriminantIntegralExpansion_M02613
import P.PlaneInterpolationBound_M76427

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

@[instance_reducible]
private noncomputable def modular_pair_action (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g i := (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2)
  one_smul i := by
    change (i.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) = i
    simp
  mul_smul g h i := by
    change (i.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) =
      (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec i.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun M => (i.1, M *ᵥ i.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma reduced_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, dif_105, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma map_permutation_orbit_polynomial_2 {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (permutation_orbit_polynomial E y) = permutation_orbit_polynomial E (f ∘ y) := by
  simp [permutation_orbit_polynomial, map_prod, map_sub, map_sum, map_mul]

private lemma add_valuation_root_eq_zero {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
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

private lemma cyclotomic_image_valuation_nonneg {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} [Fact p.Prime] (κ : prime_complex_subring p →+* Ω) (z : prime_complex_subring p) : 0 ≤ ν (κ z) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine le_of_eq (add_valuation_root_eq_zero ν hp0 ?_).symm
    rw [← map_pow]
    have h1 : (⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ : prime_complex_subring p) ^ p
        = 1 := Subtype.ext (by
      change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp)
    rw [h1, map_one]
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

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem modular_polynomial_valuation_consequence
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_subset_63 : polynomial_valuation_principle) (h_loc_3705 : number_field_dedekind_condition)
    (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0) (wed_100 : 0 < -finite_place_order v (jInv_1 W) ∧ -finite_place_order v (jInv_1 W) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((finite_place_order w y : ℝ) : WithTop ℝ))
    (κ : prime_complex_subring p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ (q : F) (x : Ω) (g : SL(2, ℤ)), finite_place_order v q = -finite_place_order v (jInv_1 W) ∧
      x ^ p = algebraMap L Ω (algebraMap F L q) ∧
      ν x = (((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      torsion_transform_valuation P.e ν κ x g Λ := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  let := modular_pair_action p
  let Ξ : Fin 3 × (Fin 2 → ZMod p) → ℍ → ℂ := fun i τ =>
    if i.2 = 0 then 0 else (valuation_exponent_1 i.1 p : ℂ) * modular_torsion_coordinate i.1 p i.2 τ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i, ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧ fourier_expansion_condition p p (Ξ i) β := by
    intro i
    by_cases hb : i.2 = 0
    · have h0 : Ξ i = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_le_3977 i.1 p i.2 hb
      have h1 : Ξ i = fun τ => (valuation_exponent_1 i.1 p : ℂ) * modular_torsion_coordinate i.1 p i.2 τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) i τ, Ξ (g • i) (g • τ) = Ξ i τ := by
    intro g i τ
    change Ξ (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2) (g • τ) = Ξ i τ
    by_cases hb : i.2 = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, reduced_mul_vec_ne_zero g hb, ↓reduceIte]
      rw [h_mem_374 i.1 p g i.2 τ]
  obtain ⟨H, hH⟩ := h_loc_8905 (prime_complex_subring p) (Fin 3 × (Fin 2 → ZMod p)) p p Ξ hp0 parabolic_lie_automorphism_exp_of_nilpotent_ad hinv
  obtain ⟨E, h_le_943, number_field_polynomial_4, h_le_7456⟩ : ∃ E : Finset (Equiv.Perm (Fin 3 × (Fin 2 → ZMod p))),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        permutation_orbit_polynomial E (fun i => Ξ i τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  choose β h_le_3501 h_loc_3863 using parabolic_lie_automorphism_exp_of_nilpotent_ad
  let S : Fin 3 × (Fin 2 → ZMod p) → PowerSeries (prime_complex_subring p) :=
    fun i => PowerSeries.mk fun r => ⟨β i r, h_le_3501 i r⟩
  have hS : ∀ i, has_modular_expansion p p (Ξ i) ((S i).map (prime_complex_subring p).subtype) := by
    intro i τ
    simpa [S, PowerSeries.coeff_map] using (h_loc_3863 i).2 τ
  obtain ⟨c, hc0, hc⟩ := modular_discriminant_integral_expansion
  have complex_function_pairing := modular_expansion_polynomial_substitution hp0 E Ξ S hS H h_le_7456 c hc0 hc
  let period_pair_function : Fin 3 × (Fin 2 → ZMod p) → L := fun i =>
    if i.2 = 0 then 0 else (valuation_exponent_1 i.1 p : L) * torsion_point_coordinate P.e i.1 i.2
  have h_loc_15451 : modular_discriminant P.τ = ι (algebraMap F L (jInv_1 W)) := by
    obtain ⟨Λ₀, h_le_7423, hτ, -⟩ := P.lattice
    have h_loc_21985 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [modular_discriminant_eq_j_inv blo_104 _ h_loc_21985 Λ₀ h_le_7423 P.τ hτ]
    simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_loc_7737 : ι.comp κ = (prime_complex_subring p).subtype := RingHom.ext hκ
  have hyL : permutation_orbit_polynomial E period_pair_function =
      MvPolynomial.map (Polynomial.eval₂RingHom κ (algebraMap F L (jInv_1 W))) H := by
    apply MvPolynomial.map_injective ι ι.injective
    rw [map_permutation_orbit_polynomial_2, MvPolynomial.map_map]
    have e1 : ι.comp (Polynomial.eval₂RingHom κ (algebraMap F L (jInv_1 W))) =
        Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant P.τ) :=
      Polynomial.ringHom_ext (fun a => by simp [← h_loc_7737]) (by simp [h_loc_15451])
    have e2 : ⇑ι ∘ period_pair_function = fun i => Ξ i P.τ := by
      funext i
      by_cases hb : i.2 = 0
      · simp [period_pair_function, Ξ, hb]
      · simp [period_pair_function, Ξ, hb, map_torsion_coordinate_1 hΔ P i.1 hb]
    rw [e1, e2, h_le_7456]
  let h_loc_12010 : prime_complex_subring p →+* Ω := (algebraMap L Ω).comp κ
  let J₀ : Ω := algebraMap L Ω (algebraMap F L (jInv_1 W))
  let y : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i => algebraMap L Ω (period_pair_function i)
  have hy : permutation_orbit_polynomial E y = MvPolynomial.map (Polynomial.eval₂RingHom h_loc_12010 J₀) H := by
    have h := congrArg (MvPolynomial.map (algebraMap L Ω)) hyL
    rw [map_permutation_orbit_polynomial_2, MvPolynomial.map_map] at h
    have spe_100 : (algebraMap L Ω).comp (Polynomial.eval₂RingHom κ (algebraMap F L (jInv_1 W))) =
        Polynomial.eval₂RingHom h_loc_12010 J₀ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl) (by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl)
    rw [show y = (algebraMap L Ω) ∘ period_pair_function from rfl, h, spe_100]
  have hκν : ∀ z, 0 ≤ ν (h_loc_12010 z) := cyclotomic_image_valuation_nonneg ν h_loc_12010
  have he : 0 < prime_ideal_index_1 (F := F) w := by
    unfold prime_ideal_index_1
    exact Ideal.ramificationIdx_pos _ _
  have h_loc_18006 : ∀ z : F, z ≠ 0 → ν (algebraMap L Ω (algebraMap F L z)) =
      (((prime_ideal_index_1 (F := F) w * finite_place_order v z : ℤ) : ℝ) : WithTop ℝ) := by
    intro z hz
    rw [hν _ ((map_ne_zero _).2 hz), finite_place_order_map hwv]
  set Λ₀ : ℝ := max Λ 0 with h_le_7423
  have h_le_189 : 0 ≤ Λ₀ := le_max_right _ _
  have hlo_107 : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 ⟨1, number_field_polynomial_4⟩
  set Λ₁ : ℝ := E.card * Λ₀ with h_cont_51
  have h_le_165 : 0 ≤ Λ₁ := mul_nonneg hlo_107.le h_le_189
  obtain ⟨q, hq, h_arg_2306, h_le_7266⟩ := exists_local_j_parameter v wed_100.1 c hc0 (⌈Λ₁⌉₊ : ℤ)
  have tan_101 : q ≠ 0 := by
    rintro rfl
    have h0 : finite_place_order v (0 : F) = 0 := by simp [finite_place_order]
    have := wed_100.1
    rw [h0] at hq
    omega
  have hlo_102 : ∀ d : F, d ≠ 0 → ((⌈Λ₁⌉₊ : ℕ) : ℤ) ≤ finite_place_order v d →
      ((Λ₁ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω (algebraMap F L d)) := by
    intro d hd h
    rw [h_loc_18006 d hd, WithTop.coe_le_coe]
    push_cast
    have h_loc_11950 : (⌈Λ₁⌉₊ : ℝ) ≤ (finite_place_order v d : ℝ) := by exact_mod_cast h
    have he1 : (1 : ℝ) ≤ (prime_ideal_index_1 (F := F) w : ℝ) := by exact_mod_cast he
    have hnn : 0 ≤ (finite_place_order v d : ℝ) := le_trans (Nat.cast_nonneg _) h_loc_11950
    nlinarith [Nat.le_ceil Λ₁]
  have h_mem_1223 : algebraMap L Ω (algebraMap F L q) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero _).2 tan_101)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (algebraMap F L q)) hp0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hx
    exact h_mem_1223 hx.symm
  set ℓ : ℝ := (prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W) : ℤ) / p with hℓ
  have h_ne_zero_134 : 0 < ℓ := by
    rw [hℓ]
    have h1 : (0 : ℝ) < ((-finite_place_order v (jInv_1 W) : ℤ) : ℝ) := by exact_mod_cast wed_100.1
    have h2 : (0 : ℝ) < (prime_ideal_index_1 (F := F) w : ℝ) := by exact_mod_cast he
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have h_le_316 : ν x = ((ℓ : ℝ) : WithTop ℝ) := by
    have h1 := congrArg ν hx
    rw [AddValuation.map_pow, h_loc_18006 q tan_101, hq] at h1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hx0)
    rw [← ht] at h1 ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at h1
    rw [WithTop.coe_eq_coe, hℓ, eq_div_iff (by exact_mod_cast hp0.ne')]
    push_cast at h1 ⊢
    linarith
  have hxpos : 0 < ν x := by
    rw [h_le_316]
    exact_mod_cast h_ne_zero_134
  have blo_104 : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ₁ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
    refine ⟨h_arg_2306, fun D hD => ?_⟩
    have e1 : x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) =
        algebraMap L Ω (algebraMap F L
          (q * jInv_1 W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i)) := by
      simp only [map_sub, map_mul, map_sum, map_pow, map_intCast, pow_mul, hx, J₀]
    rw [e1]
    by_cases h0 : q * jInv_1 W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0
    · rw [h0, map_zero, map_zero, AddValuation.map_zero]
      exact le_top
    · exact hlo_102 _ h0 ((h_le_7266 D hD).resolve_left h0)
  obtain ⟨D₀, h_loc_8654⟩ := valuation_orbit_polynomial_bound ν h_loc_12010 hκν E H S hp0 c complex_function_pairing hxpos hy h_le_165 blo_104
  set D₁ : ℕ := max D₀ ⌈Λ₀ / ℓ⌉₊ with h_le_6526
  have htail : Λ₀ ≤ ((D₁ + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ₀ / ℓ ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ h_ne_zero_134] at h1
    push_cast
    nlinarith
  have h_loc_5629 : ∀ (a : prime_complex_subring p) (r : ℕ), (((r * ℓ : ℝ)) : WithTop ℝ) ≤ ν (h_loc_12010 a * x ^ r) := by
    intro a r
    rw [AddValuation.map_mul, AddValuation.map_pow, h_le_316, ← WithTop.coe_nsmul, nsmul_eq_mul]
    exact le_add_of_nonneg_left (hκν a)
  let z : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i =>
    ∑ r ∈ Finset.range (D₁ + 1), h_loc_12010 (PowerSeries.coeff r (S i)) * x ^ r
  have hz : ∀ i, 0 ≤ ν (z i) := fun i => AddValuation.map_le_sum ν fun r _ =>
    le_trans (WithTop.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg r) h_ne_zero_134.le)) (h_loc_5629 _ r)
  obtain ⟨e, heE, h_loc_4019⟩ := valuation_eval_lower_bound ν number_field_polynomial_4 (y := fun i => x ^ p * y i)
    (z := z) hz h_le_165 (h_loc_8654 D₁ (le_max_left _ _))
  have h_loc_9163 : Λ₁ / E.card = Λ₀ := by
    rw [h_cont_51]
    field_simp
  obtain ⟨g, hg⟩ := h_le_943 e heE
  refine ⟨q, x, g, hq, hx, h_le_316, ?_⟩
  intro k a β' ha hβ'
  refine ⟨D₁, fun D hD => ?_⟩
  refine le_trans (WithTop.coe_le_coe.2 (le_max_left Λ 0)) ?_
  set b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec a with hb
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := reduced_mul_vec_ne_zero g ha
  have five_dimensional_bracket : e (k, a) = (k, b) := (hg (k, a)).symm
  have h_loc_16179 : ∀ r, PowerSeries.coeff r (S (k, b)) = β' r := by
    have h1 : has_modular_expansion p p (Ξ (k, b)) (PowerSeries.mk fun r => (β' r : ℂ)) := by
      have e1 : Ξ (k, b) = fun τ => (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p b τ :=
        funext fun τ => by simp [Ξ, analytic_polynomial_condition_of_special_linear]
      intro τ
      rw [e1]
      simpa using hβ'.2 τ
    have h2 := has_modular_expansion.plane_interpolation_bound hp0 (hS (k, b)) h1
    intro r
    apply Subtype.ext
    have h3 := congrArg (PowerSeries.coeff r) h2
    simpa [PowerSeries.coeff_map] using h3
  have hm := h_loc_4019 (k, a)
  rw [h_loc_9163, five_dimensional_bracket] at hm
  have h_loc_18258 : y (k, a) = algebraMap L Ω ((valuation_exponent_1 k p : L) * torsion_point_coordinate P.e k a) := by
    simp [y, period_pair_function, ha]
  have hz' : z (k, b) = ∑ r ∈ Finset.range (D₁ + 1), h_loc_12010 (β' r) * x ^ r := by
    simp [z, h_loc_16179]
  have hsplit : algebraMap L Ω ((valuation_exponent_1 k p : L) * torsion_point_coordinate P.e k a) * x ^ p -
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β' i)) * x ^ i =
      (x ^ p * y (k, a) - z (k, b)) - ∑ i ∈ Finset.Ico (D₁ + 1) (D + 1), h_loc_12010 (β' i) * x ^ i := by
    rw [h_loc_18258, hz', ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD)]
    simp only [h_loc_12010, RingHom.comp_apply]
    ring
  rw [hsplit]
  refine le_trans (le_min hm ?_) (AddValuation.map_sub _ _ _)
  refine AddValuation.map_le_sum ν fun i hi => le_trans ?_ (h_loc_5629 _ i)
  have hi' : D₁ + 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have h4 : ((D₁ + 1 : ℕ) : ℝ) * ℓ ≤ (i : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi') h_ne_zero_134.le
  exact WithTop.coe_le_coe.2 (le_trans htail h4)


end Corollaries_1
