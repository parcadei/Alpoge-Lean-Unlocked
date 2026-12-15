module
public import P.UpperHalfPlanePoint_M88599
public import P.NumberFieldCondition_M73365
import P.MapTorsionCoordinate_M89144
import P.FinitePlaceOrderMap_M61091
import P.ModularDiscriminantEqJInv_M29589
import P.ModularDiscriminantRhoEqZero_M94054
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Linear

variable {ι : Type} [Fintype ι]

private noncomputable def permutation_orbit_polynomial_2 {R : Type} [CommRing R] (E : Finset (Equiv.Perm ι))
    (y : ι → R) : MvPolynomial (Option ι) R :=
  ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))

private lemma map_permutation_orbit_polynomial_1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (permutation_orbit_polynomial_2 E y) = permutation_orbit_polynomial_2 E (f ∘ y) := by
  simp [permutation_orbit_polynomial_2, map_prod, map_sub, map_sum, map_mul]

private lemma orbit_polynomial_specialization {K S A : Type} [CommRing K] [CommRing S] [CommRing A]
    (f : K →+* S) (hf : Function.Injective f) (φ : A →+* K) (j : K) {E : Finset (Equiv.Perm ι)}
    (H : MvPolynomial (Option ι) (Polynomial A)) {y : ι → K}
    (h : permutation_orbit_polynomial_2 E (f ∘ y) = MvPolynomial.map (Polynomial.eval₂RingHom (f.comp φ) (f j)) H) :
    permutation_orbit_polynomial_2 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H := by
  apply MvPolynomial.map_injective f hf
  have e : f.comp (Polynomial.eval₂RingHom φ j) = Polynomial.eval₂RingHom (f.comp φ) (f j) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  rw [map_permutation_orbit_polynomial_1, MvPolynomial.map_map, e, h]

private lemma orbit_polynomial_identity_specialization {R K A : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] (hR : Function.Injective (algebraMap R K)) (φ : A →+* R) (j : R)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {y : ι → K}
    (h : permutation_orbit_polynomial_2 E y = MvPolynomial.map ((algebraMap R K).comp (Polynomial.eval₂RingHom φ j)) H)
    (a : ι) : IsIntegral R (y a) := by
  let directional_data_of_sequence : Option ι → Polynomial R := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let preserves_sum_symplectic_forms : Option ι → Polynomial K := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C directional_data_of_sequence (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)
  have key : (Polynomial.mapRingHom (algebraMap R K)).comp (MvPolynomial.eval₂Hom Polynomial.C directional_data_of_sequence) =
      (MvPolynomial.eval₂Hom Polynomial.C preserves_sum_symplectic_forms).comp (MvPolynomial.map (algebraMap R K)) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun o => ?_)
    cases o with
    | none => simp [directional_data_of_sequence, preserves_sum_symplectic_forms]
    | some b => by_cases hb : b = a <;> simp [directional_data_of_sequence, preserves_sum_symplectic_forms, hb]
  have hQ : Q.map (algebraMap R K) = ∏ e ∈ E, (Polynomial.X - Polynomial.C (y (e a))) := by
    have := congrArg (fun f => f (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)) key
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at this
    rw [this, MvPolynomial.map_map, ← h]
    simp [permutation_orbit_polynomial_2, map_prod, preserves_sum_symplectic_forms, ite_mul, Finset.sum_ite_eq']
  have h_monic_17 : (Q.map (algebraMap R K)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  refine ⟨Q, Polynomial.monic_of_injective hR h_monic_17, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hE (by simp)

end Linear

private def valuation_maximal_ideal_1 {K : Type} [Field K] (v : Valuation K ℝ≥0) : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' {x y} hx hy := by
    change v ((x : K) + y) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change v ((c : K) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (show v (c : K) ≤ 1 from c.2)) hx

private lemma valuation_maximal_ideal_is_prime {K : Type} [Field K] (v : Valuation K ℝ≥0) :
    (valuation_maximal_ideal_1 v).IsPrime where
  ne_top' h := by
    have h1 : (1 : v.integer) ∈ valuation_maximal_ideal_1 v := h ▸ Submodule.mem_top
    change v ((1 : v.integer) : K) < 1 at h1
    simp at h1
  mem_or_mem' {x y} hxy := by
    by_contra hn
    rcases not_or.1 hn with ⟨hx, hy⟩
    change ¬ v (x : K) < 1 at hx
    change ¬ v (y : K) < 1 at hy
    change v ((x : K) * y) < 1 at hxy
    have hx1 : v (x : K) ≤ 1 := x.2
    have hy1 : v (y : K) ≤ 1 := y.2
    rw [map_mul, le_antisymm hx1 (not_lt.1 hx), le_antisymm hy1 (not_lt.1 hy), one_mul] at hxy
    exact lt_irrefl _ hxy

private lemma orbit_polynomial_valuation_bound {ι : Type} [Fintype ι] {K A : Type} [Field K]
    [CommRing A] (v : Valuation K ℝ≥0) (φ : A →+* K) (hφ : ∀ c, v (φ c) ≤ 1)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {j₁ j₀ : K} (hj₁ : v j₁ ≤ 1) (degree_budget : v j₀ ≤ 1) (hj : v (j₁ - j₀) < 1) {y₁ y₀ : ι → K}
    (h₁ : permutation_orbit_polynomial_2 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₁) H)
    (h₀ : permutation_orbit_polynomial_2 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₀) H) :
    ∃ e ∈ E, ∀ a, v (y₀ (e a)) ≤ 1 ∧ v (y₁ a - y₀ (e a)) < 1 := by
  let O := v.integer
  let h_loc_14569 : A →+* O := φ.codRestrict O hφ
  have h_mem_1838 : ∀ c, (h_loc_14569 c : K) = φ c := fun c => rfl
  have hψ : ∀ (j : K) (hj : v j ≤ 1),
      O.subtype.comp (Polynomial.eval₂RingHom h_loc_14569 ⟨j, hj⟩) = Polynomial.eval₂RingHom φ j :=
    fun j hj => Polynomial.ringHom_ext (fun c => by simp [h_mem_1838]) (by simp)
  have hint : ∀ (j : K) (hj : v j ≤ 1) (y : ι → K),
      permutation_orbit_polynomial_2 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H → ∀ a, v (y a) ≤ 1 := by
    intro j hj y h a
    have hI := orbit_polynomial_identity_specialization (R := O) Subtype.val_injective h_loc_14569 ⟨j, hj⟩ hE H (y := y)
      (by rw [h, show (algebraMap O K).comp (Polynomial.eval₂RingHom h_loc_14569 ⟨j, hj⟩) =
        Polynomial.eval₂RingHom φ j from hψ j hj]) a
    exact (Valuation.integer.integers v).mem_of_integral hI
  have hi₁ := hint j₁ hj₁ y₁ h₁
  have hi₀ := hint j₀ degree_budget y₀ h₀
  let Y₁ : ι → O := fun a => ⟨y₁ a, hi₁ a⟩
  let Y₀ : ι → O := fun a => ⟨y₀ a, hi₀ a⟩
  have hO : ∀ (j : K) (hj : v j ≤ 1) (Y : ι → O),
      permutation_orbit_polynomial_2 E (O.subtype ∘ Y) = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H →
        permutation_orbit_polynomial_2 E Y = MvPolynomial.map (Polynomial.eval₂RingHom h_loc_14569 ⟨j, hj⟩) H :=
    fun j hj Y h => orbit_polynomial_specialization O.subtype Subtype.val_injective h_loc_14569 ⟨j, hj⟩ H (by
      have e : Polynomial.eval₂RingHom (O.subtype.comp h_loc_14569) (O.subtype ⟨j, hj⟩) =
          Polynomial.eval₂RingHom φ j :=
        Polynomial.ringHom_ext (fun c => by simp [h_mem_1838]) (by simp)
      rw [e]
      exact h)
  have g₁ := hO j₁ hj₁ Y₁ h₁
  have g₀ := hO j₀ degree_budget Y₀ h₀
  have := valuation_maximal_ideal_is_prime v
  let red := Ideal.Quotient.mk (valuation_maximal_ideal_1 v)
  have h_loc_10644 : red.comp (Polynomial.eval₂RingHom h_loc_14569 ⟨j₁, hj₁⟩) =
      red.comp (Polynomial.eval₂RingHom h_loc_14569 ⟨j₀, degree_budget⟩) := by
    refine Polynomial.ringHom_ext (fun c => by simp) ?_
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact Ideal.Quotient.eq.2 hj
  let σ : Option ι → MvPolynomial ι (O ⧸ valuation_maximal_ideal_1 v) :=
    fun o => o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a))) MvPolynomial.X
  let IntegralMatrixHypotheses := MvPolynomial.eval₂Hom (MvPolynomial.C.comp red) σ
  have h_loc_24243 : ∀ Y : ι → O, IntegralMatrixHypotheses (permutation_orbit_polynomial_2 E Y) = ∏ e ∈ E,
      (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a)) -
        ∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y (e a)))) := by
    intro Y
    simp [IntegralMatrixHypotheses, σ, permutation_orbit_polynomial_2, map_prod]
  have hz₁ : IntegralMatrixHypotheses (permutation_orbit_polynomial_2 E Y₁) = 0 := by
    rw [h_loc_24243]
    exact Finset.prod_eq_zero hE (by simp)
  have hz₀ : IntegralMatrixHypotheses (permutation_orbit_polynomial_2 E Y₀) = 0 := by
    rw [← hz₁, g₁, g₀]
    simp only [IntegralMatrixHypotheses, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.comp_assoc, h_loc_10644]
  rw [h_loc_24243, Finset.prod_eq_zero_iff] at hz₀
  obtain ⟨e, he, hz⟩ := hz₀
  refine ⟨e, he, fun a => ⟨hi₀ _, ?_⟩⟩
  have hc := congrArg (MvPolynomial.eval fun b => if b = a then (1 : O ⧸ valuation_maximal_ideal_1 v) else 0) hz
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, sub_eq_zero] at hc
  exact Ideal.Quotient.eq.1 hc

section Helpers

@[instance_reducible]
private noncomputable def residue_vector_action (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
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

private lemma finite_place_valuation_nat_cast_le_one {v : HeightOneSpectrum (𝓞 F)} (n : ℕ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma valuation_twelve_mul_eq_one {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have abv_100 : v.valuation F (6 * p : F) = 1 := by
    have eva_108 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold finite_place_order at h_le_5589
    rw [← WithZero.exp_log eva_108, neg_eq_zero.1 h_le_5589, WithZero.exp_zero]
  have h2 : v.valuation F (2 : F) ≤ 1 := by exact_mod_cast finite_place_valuation_nat_cast_le_one (v := v) 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by
    exact_mod_cast finite_place_valuation_nat_cast_le_one (v := v) (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, abv_100] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', abv_100, one_mul]

private lemma finite_place_order_pos_of_valuation_lt_one {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v.valuation F x < 1) : 0 < finite_place_order v x := by
  have eva_108 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold finite_place_order
  rw [neg_pos, WithZero.log_lt_iff_lt_exp eva_108, WithZero.exp_zero]
  exact h

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem weierstrass_valuation_of_discriminant_ne_zero
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (analytic_compatibility_1 : modular_torsion_square_and_cube) (h_loc_8291 : torsion_separation_and_pair_fourier_expansions)
    (h_loc_8905 : valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (blo_104 : modular_value_eq_discriminant) (h_loc_3705 : number_field_dedekind_condition)
    (h_lt_508 : number_field_condition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : v.valuation F (jInv_1 W - c) < 1)
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v') (h_loc_367 : complex_subfield_parameter_condition K p c) :
    ∃ g : SL(2, ℤ), modular_point_valuation_condition ι w p (ternary_index c) P.τ (upper_half_plane_point c) g K v' := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_loc_22092 : modular_discriminant (upper_half_plane_point c) = c := by
    rcases hc with rfl | rfl
    · have e : upper_half_plane_point 0 = UpperHalfPlane.ρ := UpperHalfPlane.ext (Complex.ext
        (by simp [upper_half_plane_point, UpperHalfPlane.ρ]) (by simp [upper_half_plane_point, UpperHalfPlane.ρ]))
      rw [e, modular_discriminant_rho_eq_zero, Nat.cast_zero]
    · have e : upper_half_plane_point 1728 = UpperHalfPlane.I := by simp [upper_half_plane_point]
      rw [e, modular_discriminant_at_i, Nat.cast_ofNat]
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_loc_21985 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_loc_15451 : modular_discriminant P.τ = ι (algebraMap F L (jInv_1 W)) := by
    rw [modular_discriminant_eq_j_inv blo_104 _ h_loc_21985 Λ hΛ P.τ hτ]
    simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  set k := ternary_index c with hk
  set τ₀ := upper_half_plane_point c with h_loc_6163
  set m : ℕ := valuation_exponent_1 k p with hm
  have hm0 : (m : ℂ) ≠ 0 := by simp [m, valuation_exponent_1, hp0]
  have h_loc_6697 : ∀ x : L, w.valuation L x ≤ 1 → v' ⟨ι x, hK x⟩ ≤ 1 := by
    intro x hx
    by_cases h0 : x = 0
    · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [h0])
      rw [e, map_zero]
      exact zero_le_one
    · rw [ring_hom_ext_of_surjective_mod x h0]
      exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 ((order_nonneg_iff_valuation_le_one_1 x).2 hx))
  have h_loc_22619 : v' (m : K) = 1 := by
    have h_loc_22077 : w.valuation L (m : L) = 1 := by
      have h : (m : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
        simp only [m, valuation_exponent_1, map_pow, map_mul, map_natCast, map_ofNat, Nat.cast_pow,
          Nat.cast_mul, Nat.cast_ofNat]
      rw [h, valuation_map_of_unramified hwv, map_pow, valuation_twelve_mul_eq_one hp0 h_le_5589, one_pow, one_pow]
    have e : (m : K) = ⟨ι (m : L), hK _⟩ := Subtype.ext (by simp)
    have h_loc_24866 : (m : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at h_loc_22077
      exact zero_ne_one h_loc_22077
    rw [e, ring_hom_ext_of_surjective_mod _ h_loc_24866]
    simp [finite_place_order, h_loc_22077]
  let := residue_vector_action p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (m : ℂ) * modular_torsion_coordinate k p b τ with h_loc_23822
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧ fourier_expansion_condition p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_le_3977 k p b hb
      have h1 : Ξ b = fun τ => (m : ℂ) * modular_torsion_coordinate k p b τ := funext fun τ => by simp [Ξ, hb]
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
  obtain ⟨E, h_le_943, number_field_polynomial_4, h_le_7456⟩ : ∃ E : Finset (Equiv.Perm (Fin 2 → ZMod p)),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        permutation_orbit_polynomial_2 E (fun b => Ξ b τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  set R₀ : Subring ℂ := ((w.valuation L).integer).map ι with hR₀
  have h_le_1577 : prime_complex_subring p ≤ R₀ := by
    rw [prime_complex_subring, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
    have ten_101 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one ten_101
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have h_loc_4031 : (w.valuation L).Integers (w.valuation L).integer := Valuation.integer.integers _
    have h_loc_12554 : IsIntegral (w.valuation L).integer ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (h_loc_4031.mem_of_integral h_loc_12554) i
  have hRK : ∀ z ∈ R₀, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨hK x, h_loc_6697 x hx⟩
  let φK : prime_complex_subring p →+* K :=
    (prime_complex_subring p).subtype.codRestrict K fun a => (hRK _ (h_le_1577 a.2)).1
  have h_loc_7227 : ∀ a, v' (φK a) ≤ 1 := fun a => (hRK _ (h_le_1577 a.2)).2
  have h_loc_19375 : K.subtype.comp φK = (prime_complex_subring p).subtype := RingHom.ext fun _ => rfl
  let j₁ : K := ⟨ι (algebraMap F L (jInv_1 W)), hK _⟩
  let j₀ : K := ⟨ι (c : L), hK _⟩
  have h_ne_41 : v.valuation F (jInv_1 W) ≤ 1 := by
    have e : jInv_1 W = (jInv_1 W - c) + c := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hjc.le (finite_place_valuation_nat_cast_le_one c))
  have hj₁ : v' j₁ ≤ 1 := h_loc_6697 _ (by rw [valuation_map_of_unramified hwv]; exact pow_le_one' h_ne_41 _)
  have degree_budget : v' j₀ ≤ 1 := h_loc_6697 _ (by
    have h := finite_place_valuation_nat_cast_le_one (v := v) c
    have e : ((c : ℕ) : L) = algebraMap F L (c : F) := by simp
    rw [e, valuation_map_of_unramified hwv]
    exact pow_le_one' h _)
  have h_loc_2026 : v' (j₁ - j₀) < 1 := by
    have e : j₁ - j₀ = ⟨ι (algebraMap F L (jInv_1 W - c)), hK _⟩ := Subtype.ext (by simp [j₁, j₀])
    rw [e]
    by_cases hz : jInv_1 W - (c : F) = 0
    · have e0 : (⟨ι (algebraMap F L (jInv_1 W - c)), hK _⟩ : K) = 0 := Subtype.ext (by simp [hz])
      rw [e0, map_zero]
      exact zero_lt_one
    · rw [ring_hom_ext_of_surjective_mod _ ((map_ne_zero _).2 hz)]
      refine zpow_lt_one_of_neg₀ one_lt_two (neg_neg_of_pos ?_)
      rw [finite_place_order_map hwv]
      have he : 0 < prime_ideal_index_1 (F := F) w := by
        unfold prime_ideal_index_1
        exact Ideal.ramificationIdx_pos _ _
      exact mul_pos (by exact_mod_cast he) (finite_place_order_pos_of_valuation_lt_one hz hjc)
  have h_mem_2471 : ∀ b, Ξ b P.τ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · have e : Ξ b P.τ = ι ((m : L) * torsion_point_coordinate P.e k b) := by
        simp [Ξ, hb, map_torsion_coordinate_1 hΔ P k hb]
      rw [e]
      exact hK _
  have h_loc_12384 : ∀ b, Ξ b τ₀ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      have h := (h_loc_367 1 k b b).1
      rw [one_smul] at h
      exact K.mul_mem (natCast_mem K m) h
  let y₁ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b P.τ, h_mem_2471 b⟩
  let y₀ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ₀, h_loc_12384 b⟩
  have h₁ : permutation_orbit_polynomial_2 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₁) H :=
    orbit_polynomial_specialization K.subtype Subtype.val_injective φK j₁ H (by
      rw [h_loc_19375, show K.subtype j₁ = modular_discriminant P.τ from h_loc_15451.symm]
      exact h_le_7456 P.τ)
  have h₀ : permutation_orbit_polynomial_2 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₀) H :=
    orbit_polynomial_specialization K.subtype Subtype.val_injective φK j₀ H (by
      rw [h_loc_19375, show K.subtype j₀ = modular_discriminant τ₀ by simp [j₀, h_loc_22092]]
      exact h_le_7456 τ₀)
  obtain ⟨e, heE, he⟩ := orbit_polynomial_valuation_bound v' φK h_loc_7227 number_field_polynomial_4 H hj₁ degree_budget h_loc_2026 h₁ h₀
  obtain ⟨g, hg⟩ := h_le_943 e heE
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have hga : e a ≠ 0 := by
    rw [← hg a]
    exact mul_vec_ne_zero_of_left_inverse g ha
  have h_loc_11455 : modular_torsion_coordinate k p a (g⁻¹ • τ₀) = modular_torsion_coordinate k p (e a) τ₀ := by
    rw [← hg a]
    have h := h_mem_374 k p g⁻¹ (g • a) τ₀
    rwa [show ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • a) = a from inv_smul_smul g a] at h
  have h_mem_2120 : modular_torsion_coordinate k p a P.τ ∈ K := by
    rw [← map_torsion_coordinate_1 hΔ P k ha]
    exact hK _
  have h_mem_1179 : modular_torsion_coordinate k p a (g⁻¹ • τ₀) ∈ K := (h_loc_367 g⁻¹ k a a).1
  have h_loc_3470 : ∀ z : K, v' ((m : K)⁻¹ * z) = v' z := fun z => by
    rw [map_mul, map_inv₀, h_loc_22619, inv_one, one_mul]
  have e₁ : (⟨_, h_mem_2120⟩ : K) = (m : K)⁻¹ * y₁ a :=
    Subtype.ext (by simp [y₁, Ξ, ha, hm0])
  have e₂ : (⟨_, h_mem_1179⟩ : K) = (m : K)⁻¹ * y₀ (e a) :=
    Subtype.ext (by
      change modular_torsion_coordinate k p a (g⁻¹ • τ₀) = _
      rw [h_loc_11455]
      simp [y₀, Ξ, hga, hm0])
  refine ⟨h_mem_2120, h_mem_1179, ?_, ?_⟩
  · rw [e₂, h_loc_3470]
    exact (he a).1
  · rw [e₁, e₂, ← mul_sub, h_loc_3470]
    exact (he a).2

end Corollaries_1
