module
public import P.MapTorsionCoordinate_M89144
import P.ModularDiscriminantEqJInv_M29589
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

@[instance_reducible]
private noncomputable def residue_vector_action (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma mul_vec_ne_zero_of_left_inverse {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, dif_105, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_map_of_unramified {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : prime_lies_over w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma order_nonneg_iff_valuation_le_one_1 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ finite_place_order v x ↔ v.valuation F x ≤ 1 := by
  unfold finite_place_order
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma valuation_twelve_mul_eq_one {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have abv_100 : v.valuation F (6 * p : F) = 1 := by
    have eva_108 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold finite_place_order at h_le_5589
    rw [← WithZero.exp_log eva_108, neg_eq_zero.1 h_le_5589, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h2 : v.valuation F (2 : F) ≤ 1 := by simpa using hn 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by simpa using hn (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, abv_100] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', abv_100, one_mul]

private lemma eval_option_coordinate {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem nonsingular_curve_valuation_estimate
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (analytic_compatibility_1 : modular_torsion_square_and_cube) (h_loc_8291 : torsion_separation_and_pair_fourier_expansions)
    (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (blo_104 : modular_value_eq_discriminant)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (hj : 0 ≤ finite_place_order v (jInv_1 W)) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    w.valuation L (torsion_point_coordinate P.e k a) ≤ 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hw : ∀ x : F, v.valuation F x ≤ 1 → w.valuation L (algebraMap F L x) ≤ 1 := fun x hx => by
    rw [valuation_map_of_unramified hwv]
    exact pow_le_one' hx _
  set T := (w.valuation L).integer
  have h_loc_4031 : (w.valuation L).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ι := ι.injective
  set R : Subring ℂ := T.map ι
  have h_le_1577 : prime_complex_subring p ≤ R := by
    rw [prime_complex_subring, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective hinj
    have ten_101 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one ten_101
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have h_loc_12554 : IsIntegral T ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (h_loc_4031.mem_of_integral h_loc_12554) i
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_loc_21985 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_loc_15451 : modular_discriminant P.τ = ι (algebraMap F L (jInv_1 W)) := by
    rw [modular_discriminant_eq_j_inv blo_104 _ h_loc_21985 Λ hΛ P.τ hτ]
    simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_lt_840 : modular_discriminant P.τ ∈ R := h_loc_15451 ▸ ⟨_, hw _ ((order_nonneg_iff_valuation_le_one_1 _).1 hj), rfl⟩
  let _ := residue_vector_action p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p b τ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧ fourier_expansion_condition p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_le_3977 k p b hb
      have h1 : Ξ b = fun τ => (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, mul_vec_ne_zero_of_left_inverse g hb, ↓reduceIte]
      rw [h_mem_374 k p g b τ]
  obtain ⟨H, hH⟩ := h_loc_8905 (prime_complex_subring p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos parabolic_lie_automorphism_exp_of_nilpotent_ad hinv
  let ψ : Polynomial (prime_complex_subring p) →+* R :=
    Polynomial.eval₂RingHom (Subring.inclusion h_le_1577) ⟨modular_discriminant P.τ, h_lt_840⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant P.τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let directional_data_of_sequence : Option (Fin 2 → ZMod p) → Polynomial R :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let scaled_degree_difference_correction : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C directional_data_of_sequence (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) R,
      (MvPolynomial.eval₂Hom Polynomial.C directional_data_of_sequence Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C scaled_degree_difference_correction (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [directional_data_of_sequence, scaled_degree_difference_correction]
      | some b => by_cases h : b = a <;> simp [directional_data_of_sequence, scaled_degree_difference_correction, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C scaled_degree_difference_correction) (hH P.τ)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    eval_option_coordinate _ _ _ a scaled_degree_difference_correction rfl fun b => rfl] at hQ
  have h_monic_17 : (Q.map R.subtype).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_monic_31 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_monic_17
  have scaled_root_bound : (Q.map R.subtype).eval (Ξ a P.τ) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  let eT : T ≃+* R := T.equivMapOfInjective ι hinj
  let relation_witness_subsets : Polynomial T := Q.map (eT.symm : R →+* T)
  set y : L := (valuation_exponent_1 k p : L) * torsion_point_coordinate P.e k a with hy
  have h_loc_24412 : ι y = Ξ a P.τ := by
    simp only [y, map_mul, map_natCast, map_torsion_coordinate_1 hΔ P k ha, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨relation_witness_subsets, h_monic_31.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, h_loc_24412, Polynomial.eval₂_map, ← scaled_root_bound, Polynomial.eval_map]
    congr 1
    ext x
    change ι ((eT.symm x : T) : L) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ι hinj, RingEquiv.apply_symm_apply]
  have hy1 : w.valuation L y ≤ 1 := h_loc_4031.mem_of_integral hint
  have h12 : w.valuation L (valuation_exponent_1 k p : L) = 1 := by
    have h : (valuation_exponent_1 k p : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
      simp [valuation_exponent_1, map_ofNat]
    rw [h, valuation_map_of_unramified hwv, map_pow, valuation_twelve_mul_eq_one hp0 h_le_5589, one_pow, one_pow]
  rwa [hy, map_mul, h12, one_mul] at hy1

end Corollaries_1
