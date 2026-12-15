module
public import P.TorsionTransformValuation_M46543
public import P.ModularTorsionCoordinate_M25666
import P.ModularDiscriminantEqJInv_M29589
import P.FgAdjoinAndIsTranscendenceBasis_M91905
import P.PlaneInterpolationBound_M76427

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma modular_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h1 := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h1
    exact h1.symm
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, dif_105, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma add_valuation_root_nonneg {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : 0 ≤ ν ω := by
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one] at h
  induction hc : ν ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe c =>
    rw [hc, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_eq_zero] at h
    rw [(mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma add_valuation_cyclotomic_nonneg {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} [Fact p.Prime] (κ : prime_complex_subring p →+* Ω)
    (z : prime_complex_subring p) : 0 ≤ ν (κ z) := by
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine add_valuation_root_nonneg ν (Fact.out : p.Prime).pos ?_
    rw [← map_pow, ← map_one κ]
    refine congrArg κ (Subtype.ext ?_)
    change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  | zero =>
    change 0 ≤ ν (κ 0)
    rw [map_zero, AddValuation.map_zero]
    exact le_top
  | one =>
    change 0 ≤ ν (κ 1)
    rw [map_one, AddValuation.map_one]
  | add x y hx hy ihx ihy =>
    change 0 ≤ ν (κ (⟨x, hx⟩ + ⟨y, hy⟩))
    rw [map_add]
    exact AddValuation.map_le_add ν ihx ihy
  | neg x hx ih =>
    change 0 ≤ ν (κ (-⟨x, hx⟩))
    rwa [map_neg, AddValuation.map_neg]
  | mul x y hx hy ihx ihy =>
    change 0 ≤ ν (κ (⟨x, hx⟩ * ⟨y, hy⟩))
    rw [map_mul, AddValuation.map_mul]
    exact add_nonneg ihx ihy

private lemma eval_nonnegative_order {Ω A : Type} [Field Ω] [CommRing A]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : A →+* Ω) (hκ : ∀ z, 0 ≤ ν (κ z)) {x : Ω} (hx : 0 ≤ ν x)
    (Q : Polynomial A) : 0 ≤ ν (Q.eval₂ κ x) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine AddValuation.map_le_sum ν fun i _ => ?_
  rw [AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (hκ _) (nsmul_nonneg hx i)

private lemma coeff_congr_of_truncation {A : Type} [CommRing A] {S₀ S₁ J : PowerSeries A}
    (h : S₀ * S₀ = J * S₁) {n : ℕ} {a₀ a₁ b : Polynomial A}
    (h₀ : ∀ d < n, a₀.coeff d = PowerSeries.coeff d S₀)
    (h₁ : ∀ d < n, a₁.coeff d = PowerSeries.coeff d S₁)
    (hb : ∀ d < n, b.coeff d = PowerSeries.coeff d J) :
    Polynomial.X ^ n ∣ a₀ * a₀ - b * a₁ := by
  refine Polynomial.X_pow_dvd_iff.2 fun d hd => ?_
  have key : ∀ (u v : Polynomial A) (U V : PowerSeries A),
      (∀ d < n, u.coeff d = PowerSeries.coeff d U) → (∀ d < n, v.coeff d = PowerSeries.coeff d V) →
      (u * v).coeff d = PowerSeries.coeff d (U * V) := by
    intro u v U V hu wed_100
    rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.HasAntidiagonal.mem_antidiagonal.1 hk
    rw [hu _ (by omega), wed_100 _ (by omega)]
  rw [Polynomial.coeff_sub, key _ _ _ _ h₀ h₀, key _ _ _ _ hb h₁, h, sub_self]

private lemma discriminant_expansion_dilate {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : fourier_expansion_condition 1 1 modular_discriminant fun i => (c i : ℂ)) :
    has_modular_expansion p p modular_discriminant (PowerSeries.mk fun r => if p ∣ r then ((c (r / p) : ℤ) : ℂ) else 0) := by
  intro τ
  have hq : Function.Periodic.qParam p (τ : ℂ) ^ p =
      Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hinj : Function.Injective fun i : ℕ => p * i := mul_right_injective₀ hp.ne'
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro r hr
    have hr' : ¬ p ∣ r := fun ⟨i, hi⟩ => hr ⟨i, hi.symm⟩
    simp [hr']
  · have h := hc.2 τ
    rw [pow_one, ← hq] at h
    convert h using 1
    funext i
    simp [Nat.mul_div_cancel_left _ hp, pow_mul]

private lemma torsion_coordinate_fourier_relation (analytic_compatibility_1 : modular_torsion_square_and_cube) {p : ℕ} [Fact p.Prime] {c : ℕ → ℤ}
    (hc : fourier_expansion_condition 1 1 modular_discriminant fun i => (c i : ℂ)) (b : Fin 2 → ZMod p)
    {β₀ β₁ : ℕ → prime_complex_subring p}
    (h₀ : fourier_expansion_condition p p (fun τ => valuation_exponent_1 0 p * modular_torsion_coordinate 0 p b τ) fun i => β₀ i)
    (h₁ : fourier_expansion_condition p p (fun τ => valuation_exponent_1 1 p * modular_torsion_coordinate 1 p b τ) fun i => β₁ i) :
    PowerSeries.mk β₀ * PowerSeries.mk β₀ =
      ((PowerSeries.mk fun r => if p ∣ r then ((c (r / p) : ℤ) : prime_complex_subring p) else 0) -
        1728 * PowerSeries.X ^ p) * PowerSeries.mk β₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have q₀ : has_modular_expansion p p (fun τ => valuation_exponent_1 0 p * modular_torsion_coordinate 0 p b τ)
      (PowerSeries.mk fun i => (β₀ i : ℂ)) := fun τ => by simpa using h₀.2 τ
  have q₁ : has_modular_expansion p p (fun τ => valuation_exponent_1 1 p * modular_torsion_coordinate 1 p b τ)
      (PowerSeries.mk fun i => (β₁ i : ℂ)) := fun τ => by simpa using h₁.2 τ
  have h_loc_23209 : has_modular_expansion p p (fun _ => 1) (PowerSeries.X ^ p) := by
    intro τ
    convert hasSum_single (f := fun n => PowerSeries.coeff n (PowerSeries.X ^ p : PowerSeries ℂ) *
      Function.Periodic.qParam p (τ : ℂ) ^ n) p ?_ using 1
    · simp
    · intro n hn
      simp [PowerSeries.coeff_X_pow, hn]
  have rational_matrix_to_real_1 := ((discriminant_expansion_dilate hp hc).fg_adjoin_and_is_transcendence_basis (h_loc_23209.expansion_const_mul 1728)).mul hp q₁
  have rational_to_complex_linear := q₀.mul hp q₀
  have h_loc_24996 : (fun τ => (valuation_exponent_1 0 p * modular_torsion_coordinate 0 p b τ) *
      (valuation_exponent_1 0 p * modular_torsion_coordinate 0 p b τ)) =
      fun τ => (modular_discriminant τ - 1728 * 1) * (valuation_exponent_1 1 p * modular_torsion_coordinate 1 p b τ) := by
    funext τ
    have hm : (valuation_exponent_1 1 p : ℂ) = (valuation_exponent_1 0 p : ℂ) ^ 2 := by
      simp [valuation_exponent_1]
    rw [hm]
    linear_combination (valuation_exponent_1 0 p : ℂ) ^ 2 * (analytic_compatibility_1 p b τ).1
  rw [h_loc_24996] at rational_to_complex_linear
  have h_loc_20671 := has_modular_expansion.plane_interpolation_bound hp rational_to_complex_linear rational_matrix_to_real_1
  apply PowerSeries.map_injective (prime_complex_subring p).subtype Subtype.val_injective
  have e : ∀ β : ℕ → prime_complex_subring p, (PowerSeries.mk β).map (prime_complex_subring p).subtype =
      PowerSeries.mk fun i => (β i : ℂ) := fun β => by
    ext i
    simp
  rw [map_mul, map_mul, map_sub, map_mul, map_pow, PowerSeries.map_X, map_ofNat, e, e, e, h_loc_20671,
    map_ofNat]
  congr 3
  funext r
  split_ifs <;> simp

private lemma valuation_transfer_approximation {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {y₀ y₁ J t₀ t₁ s : Ω} {Λ : WithTop ℝ} (hΛ : 0 ≤ Λ) (hy : y₀ * y₀ = J * y₁) (ht₀ : 0 ≤ ν t₀)
    (hs : 0 ≤ ν s) (h₀ : Λ ≤ ν (y₀ - t₀)) (h₁ : Λ ≤ ν (y₁ - t₁)) (h : Λ ≤ ν (t₀ * t₀ - s * t₁)) :
    Λ ≤ ν ((J - s) * y₁) := by
  have e : (J - s) * y₁ =
      (y₀ - t₀) * ((y₀ - t₀) + t₀ + t₀) + (t₀ * t₀ - s * t₁) - s * (y₁ - t₁) := by
    linear_combination -hy
  rw [e]
  refine AddValuation.map_le_sub ν (AddValuation.map_le_add ν ?_ h) ?_
  · rw [AddValuation.map_mul]
    exact le_add_of_le_of_nonneg h₀
      (AddValuation.map_le_add ν (AddValuation.map_le_add ν (hΛ.trans h₀) ht₀) ht₀)
  · rw [AddValuation.map_mul]
    exact le_add_of_nonneg_of_le hs h₁

private lemma exists_nonzero_torsion_coordinate (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (p : ℕ)
    [Fact p.Prime] {τ : ℍ} (hτ : modular_discriminant τ ≠ 0) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ modular_torsion_coordinate 1 p a τ ≠ 0 := by
  rw [← blo_104 τ, modular_value_1, div_ne_zero_iff] at hτ
  have hc : upper_half_plane_function τ ≠ 0 := fun h => hτ.1 (by rw [h]; norm_num)
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  have hb : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 1
  have eva_108 := (h_loc_8291 p ![1, 0] ![0, 1] ha hb (fun h => by simpa using congrFun h 0)
    (fun h => by simpa using congrFun h 0)).1 τ
  have key : ∀ a : Fin 2 → ZMod p, modular_torsion_value p a τ ≠ 0 → modular_torsion_coordinate 1 p a τ ≠ 0 := fun a h =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ h)) hτ.2
  by_cases h : modular_torsion_value p ![1, 0] τ = 0
  · exact ⟨_, hb, key _ fun h' => eva_108 (h.trans h'.symm)⟩
  · exact ⟨_, ha, key _ h⟩

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem level_structure_valuation_estimate (h_le_3977 : torsion_coordinate_fourier_expansion) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : WeierstrassLevelStructure F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0) (wed_100 : 0 < -finite_place_order v (jInv_1 W) ∧ -finite_place_order v (jInv_1 W) < p)
    {Ω : Type} [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((finite_place_order w y : ℝ) : WithTop ℝ))
    (κ : prime_complex_subring p →+* L) {c : ℕ → ℤ} (hc : fourier_expansion_condition 1 1 modular_discriminant fun i => (c i : ℂ))
    (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x : Ω) (g : SL(2, ℤ)),
      ν x = (((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W) : ℤ) / p : ℝ) : WithTop ℝ) →
      torsion_transform_valuation P.e ν κ x g Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (jInv_1 W)) * x ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h_loc_15451 : modular_discriminant P.τ = ι (algebraMap F L (jInv_1 W)) := by
    obtain ⟨Λ₀, h_le_7423, hτ, -⟩ := P.lattice
    have h_loc_21985 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [modular_discriminant_eq_j_inv blo_104 _ h_loc_21985 Λ₀ h_le_7423 P.τ hτ]
    simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hj0 : jInv_1 W ≠ 0 := by
    intro h
    have h1 := wed_100.1
    simp [h, finite_place_order] at h1
  obtain ⟨a, ha, polynomial_degree_condition_holds_11⟩ := exists_nonzero_torsion_coordinate h_loc_8291 blo_104 p (τ := P.τ)
    (by rw [h_loc_15451]; exact (map_ne_zero _).2 ((map_ne_zero _).2 hj0))
  set V₀ : L := (valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 a with h_ne_zero_1096
  set V₁ : L := (valuation_exponent_1 1 p : L) * torsion_point_coordinate P.e 1 a with hV₁
  have h_ne_zero_949 : V₁ ≠ 0 := by
    refine mul_ne_zero (by simp [valuation_exponent_1, hp0.ne']) fun h => polynomial_degree_condition_holds_11 ?_
    rw [← map_torsion_coordinate_1 hΔ P 1 ha, h, map_zero]
  have hrel : V₀ * V₀ = (algebraMap F L (jInv_1 W) - 1728) * V₁ := by
    apply ι.injective
    have hm : (valuation_exponent_1 1 p : ℂ) = (valuation_exponent_1 0 p : ℂ) ^ 2 := by
      simp [valuation_exponent_1]
    simp only [h_ne_zero_1096, hV₁, map_mul, map_sub, map_natCast, map_ofNat, map_torsion_coordinate_1 hΔ P _ ha,
      ← h_loc_15451, hm]
    linear_combination (valuation_exponent_1 0 p : ℂ) ^ 2 * (analytic_compatibility_1 p a P.τ).1
  set ℓ : ℝ := (prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W) : ℤ) / p with hℓ
  have h_ne_zero_134 : 0 < ℓ := by
    have h1 : (0 : ℝ) < ((-finite_place_order v (jInv_1 W) : ℤ) : ℝ) := by exact_mod_cast wed_100.1
    have h2 : (0 : ℝ) < (prime_ideal_index_1 (F := F) w : ℝ) := by
      exact_mod_cast Ideal.ramificationIdx_pos _ _
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  set Λ' : ℝ := max 0 (Λ + (finite_place_order w V₁ + p * ℓ)) with h_loc_20888
  refine ⟨Λ', fun x g hx hm => ?_⟩
  have hb := modular_mul_vec_ne_zero g ha
  obtain ⟨β₀, hβ₀, h_loc_16118⟩ := h_le_3977 0 p _ hb
  obtain ⟨β₁, hβ₁, h_loc_9427⟩ := h_le_3977 1 p _ hb
  lift β₀ to ℕ → prime_complex_subring p using hβ₀
  lift β₁ to ℕ → prime_complex_subring p using hβ₁
  have h_loc_20671 := torsion_coordinate_fourier_relation analytic_compatibility_1 hc _ h_loc_16118 h_loc_9427
  obtain ⟨D₀, h_loc_8654⟩ := hm 0 a β₀ ha h_loc_16118
  obtain ⟨D₁, h_le_6526⟩ := hm 1 a β₁ ha h_loc_9427
  refine ⟨max (max D₀ D₁) ⌈Λ' / ℓ⌉₊, fun D hD => ?_⟩
  have h₀ := h_loc_8654 D (by omega)
  have h₁ := h_le_6526 D (by omega)
  have htail : Λ' ≤ ((D + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ' / ℓ ≤ (D : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hD)
    rw [div_le_iff₀ h_ne_zero_134] at h1
    push_cast
    nlinarith
  set κ' : prime_complex_subring p →+* Ω := (algebraMap L Ω).comp κ with hκ'
  have hκν := add_valuation_cyclotomic_nonneg ν κ'
  have hx0 : 0 ≤ ν x := by
    rw [hx]
    exact_mod_cast h_ne_zero_134.le
  have h_loc_22376 : ∀ β : ℕ → prime_complex_subring p,
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i =
        (PowerSeries.trunc (D + 1) (PowerSeries.mk β)).eval₂ κ' x := fun β => by
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    simp [hκ']
  rw [h_loc_22376] at h₀ h₁
  set B : Polynomial (prime_complex_subring p) :=
    ∑ i ∈ Finset.range (D + 1), Polynomial.monomial (p * i) (c i : prime_complex_subring p) -
      1728 * Polynomial.X ^ p with hB
  have h_loc_11024 : B.eval₂ κ' x =
      ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) - 1728 * x ^ p := by
    simp [hB, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  obtain ⟨Q, hQ⟩ := coeff_congr_of_truncation h_loc_20671 (n := D + 1)
    (a₀ := PowerSeries.trunc (D + 1) (PowerSeries.mk β₀))
    (a₁ := PowerSeries.trunc (D + 1) (PowerSeries.mk β₁)) (b := B)
    (fun d hd => by rw [PowerSeries.coeff_trunc, ite_eq_left hd])
    (fun d hd => by rw [PowerSeries.coeff_trunc, ite_eq_left hd]) (fun d hd => by
      rw [hB, Polynomial.coeff_sub, map_sub, Polynomial.finsetSum_coeff, PowerSeries.coeff_mk]
      congr 1
      · simp only [Polynomial.coeff_monomial]
        split_ifs with hpd
        · obtain ⟨i, rfl⟩ := hpd
          have hi : i < D + 1 := lt_of_le_of_lt (Nat.le_mul_of_pos_left i hp0) hd
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi), ite_eq_left rfl,
            Nat.mul_div_cancel_left _ hp0]
          intro k _ hk
          exact ite_eq_right fun h => hk (Nat.eq_of_mul_eq_mul_left hp0 h)
        · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hpd ⟨k, h.symm⟩
      · rw [← Polynomial.coeff_coe, ← map_ofNat Polynomial.C, ← map_ofNat PowerSeries.C,
          Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X])
  have hQx := congrArg (Polynomial.eval₂ κ' x) hQ
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow] at hQx
  have h_loc_3471 := valuation_transfer_approximation ν
    (J := (algebraMap L Ω (algebraMap F L (jInv_1 W)) - 1728) * x ^ p) (s := B.eval₂ κ' x)
    (WithTop.coe_nonneg.2 (le_max_left _ _)) (by
      have h := congrArg (algebraMap L Ω) hrel
      rw [map_mul _ V₀, map_mul _ _ V₁, map_sub, map_ofNat, h_ne_zero_1096, hV₁] at h
      linear_combination (x ^ p) ^ 2 * h)
    (eval_nonnegative_order ν κ' hκν hx0 _) (eval_nonnegative_order ν κ' hκν hx0 _) h₀ h₁ (by
      rw [hQx, AddValuation.map_mul, AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
      exact le_add_of_le_of_nonneg (WithTop.coe_le_coe.2 htail)
        (eval_nonnegative_order ν κ' hκν hx0 _))
  have e : (algebraMap L Ω (algebraMap F L (jInv_1 W)) - 1728) * x ^ p - B.eval₂ κ' x =
      algebraMap L Ω (algebraMap F L (jInv_1 W)) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) := by
    rw [h_loc_11024]
    ring
  rw [e, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, hν _ h_ne_zero_949, hx,
    ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add] at h_loc_3471
  refine (WithTop.add_le_add_iff_right (WithTop.coe_ne_top
    (a := (finite_place_order w V₁ : ℝ) + p * ℓ))).1 (le_trans ?_ h_loc_3471)
  rw [← WithTop.coe_add]
  exact WithTop.coe_le_coe.2 (le_max_right _ _)

end Corollaries_1
