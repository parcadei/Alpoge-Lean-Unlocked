module
public import P.KroneckerReductionHypotheses_M40439
public import P.ExistsFiniteTorsionPairWitness_M75733
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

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

private lemma integral_of_prime_subring {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ prime_complex_subring p) : IsIntegral ℤ y := by
  have hle : prime_complex_subring p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold prime_complex_subring
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have ten_101 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [ten_101]
  exact hle hy

private lemma modular_value_valuation_le_one (hT : KroneckerReductionHypotheses) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) (τ₀ : ℍ) (j₀ : M)
    (degree_budget : ιM j₀ = modular_discriminant τ₀) (hj₁ : w'.valuation M j₀ ≤ 1) {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (y : M) (hy : ιM y = valuation_exponent_1 0 p * modular_torsion_coordinate 0 p a τ₀) : w'.valuation M y ≤ 1 := by
  set T := (w'.valuation M).integer
  have h_loc_4031 : (w'.valuation M).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ιM := ιM.injective
  set R : Subring ℂ := T.map ιM
  set B : Subalgebra R ℂ := integralClosure R ℂ
  have hAB : ∀ z ∈ prime_complex_subring p, z ∈ B := fun z hz =>
    (integral_of_prime_subring hz).tower_top
  have h_lt_840 : modular_discriminant τ₀ ∈ R := degree_budget ▸ ⟨j₀, hj₁, rfl⟩
  have h_le_4432 : modular_discriminant τ₀ ∈ B := isIntegral_algebraMap (R := R) (x := ⟨modular_discriminant τ₀, h_lt_840⟩)
  let _ := residue_vector_action p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p b τ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧ fourier_expansion_condition p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hT.prime_residue_condition_75 0 p b hb
      have h1 : Ξ b = fun τ => (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, mul_vec_ne_zero_of_left_inverse g hb, ↓reduceIte]
      rw [hT.prime_residue_condition_116 0 p g b τ]
  obtain ⟨H, hH⟩ := hT.symmetric (prime_complex_subring p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos parabolic_lie_automorphism_exp_of_nilpotent_ad hinv
  let ψ : Polynomial (prime_complex_subring p) →+* B :=
    Polynomial.eval₂RingHom ((prime_complex_subring p).subtype.codRestrict B fun z => hAB z z.2)
      ⟨modular_discriminant τ₀, h_le_4432⟩
  have hψ : (algebraMap B ℂ).comp ψ =
      Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ₀) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
      rfl
    · simp [ψ]
  let chart_repr_eventually_eq_comp : Option (Fin 2 → ZMod p) → Polynomial B :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let scaled_degree_difference_correction : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial B := MvPolynomial.eval₂Hom Polynomial.C chart_repr_eventually_eq_comp (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) B,
      (MvPolynomial.eval₂Hom Polynomial.C chart_repr_eventually_eq_comp Hc).map (algebraMap B ℂ) =
        MvPolynomial.eval₂Hom Polynomial.C scaled_degree_difference_correction (MvPolynomial.map (algebraMap B ℂ) Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [chart_repr_eventually_eq_comp, scaled_degree_difference_correction]
      | some b => by_cases h : b = a <;> simp [chart_repr_eventually_eq_comp, scaled_degree_difference_correction, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C scaled_degree_difference_correction) (hH τ₀)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    eval_option_coordinate _ _ _ a scaled_degree_difference_correction rfl fun b => rfl] at hQ
  have h_monic_17 : (Q.map (algebraMap B ℂ)).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_monic_31 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_monic_17
  have scaled_root_bound : (Q.map (algebraMap B ℂ)).eval (Ξ a τ₀) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  have h_loc_14058 : IsIntegral B (Ξ a τ₀) := ⟨Q, h_monic_31, by rw [← Polynomial.eval_map]; exact scaled_root_bound⟩
  obtain ⟨P, h_loc_542, hP⟩ : IsIntegral R (Ξ a τ₀) := isIntegral_trans _ h_loc_14058
  let eT : T ≃+* R := T.equivMapOfInjective ιM hinj
  have h_loc_24412 : ιM y = Ξ a τ₀ := by simp only [hy, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨P.map (eT.symm : R →+* T), h_loc_542.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, h_loc_24412, Polynomial.eval₂_map, ← hP]
    congr 1
    ext x
    change ιM ((eT.symm x : T) : M) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ιM hinj, RingEquiv.apply_symm_apply]
  exact h_loc_4031.mem_of_integral hint

private lemma valuation_eq_one_of_dvd_six_mul {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

private lemma eq_one_of_pow_twelve_eq_one {x : ℤᵐ⁰} (h : x ^ 12 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx (by norm_num)).ne
  · exact hx
  · exact absurd h (one_lt_pow' hx (by norm_num)).ne'

theorem kronecker_discriminant_reduction (hT : KroneckerReductionHypotheses) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (w' : HeightOneSpectrum (𝓞 M))
    (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (τ₀ : ℍ) (j₀ : M) (degree_budget : ιM j₀ = modular_discriminant τ₀)
    (h_loc_6581 : w'.valuation M j₀ = 1) (h_loc_18323 : w'.valuation M (j₀ - 1728) = 1)
    (Ξ : (Fin 2 → ZMod p) → M) (h_loc_23822 : ∀ v, v ≠ 0 → ιM (Ξ v) = valuation_exponent_1 0 p * modular_torsion_coordinate 0 p v τ₀)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective ιM := ιM.injective
  have h_loc_13680 : w'.valuation M ((12 * p : ℕ) : M) = 1 := by
    rw [show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul, map_mul,
      valuation_eq_one_of_dvd_six_mul hw' (Dvd.dvd.mul_right (by norm_num) p),
      valuation_eq_one_of_dvd_six_mul hw' dvd_rfl, one_mul]
  have hvp : w'.valuation M (p : M) = 1 := valuation_eq_one_of_dvd_six_mul hw' (dvd_mul_left p 6)
  have hj0 : j₀ ≠ 0 := fun h => by simp [h] at h_loc_6581
  have hj1 : j₀ - 1728 ≠ 0 := fun h => by simp [h] at h_loc_18323
  set c₄ := upper_half_plane_function τ₀ with h_arg_4385
  set c₆ := upper_half_plane_function_1 τ₀ with h_arg_2078
  set Δ := upper_half_plane_value τ₀ with h_arg_2390
  have blo_104 : c₄ ^ 3 / Δ = ιM j₀ := by rw [degree_budget, ← hT.modular_value_1 τ₀]; rfl
  have h_ne_zero_526 : ιM j₀ ≠ 0 := (map_ne_zero ιM).2 hj0
  have hΔ : Δ ≠ 0 := fun h => h_ne_zero_526 (by rw [← blo_104, h, div_zero])
  have hc₄ : c₄ ≠ 0 := fun h => h_ne_zero_526 (by rw [← blo_104, h]; simp)
  have hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2 := by
    rw [h_arg_2390, upper_half_plane_value]; ring
  have hJ' : c₆ ^ 2 / Δ = ιM (j₀ - 1728) := by
    rw [map_sub, ← blo_104, map_ofNat, eq_comm, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination -hrel
  have h_loc_21644 : c₆ ≠ 0 := fun h =>
    (map_ne_zero ιM).2 hj1 (by rw [← hJ', h]; simp)
  set D : M := ((12 * p : ℕ) : M) ^ 12 * j₀ ^ 4 * (j₀ - 1728) ^ 6 with h_arg_7868
  have h_loc_22464 : w'.valuation M D = 1 := by
    simp only [h_arg_7868, map_mul, map_pow, h_loc_13680, h_loc_6581, h_loc_18323, one_pow, one_mul]
  have hD0 : D ≠ 0 := fun h => by simp [h] at h_loc_22464
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → M := fun x => (Ξ x.1 - Ξ x.2) ^ 12 / D
  have h_loc_15507 : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      ιM (U x) = residue_pair_modular_value p x.1 x.2 τ₀ := by
    intro x h₁ h₂
    have h_loc_17104 : ιM D = ((12 * p : ℕ) : ℂ) ^ 12 * (c₄ ^ 3 / Δ) ^ 4 * (c₆ ^ 2 / Δ) ^ 6 := by
      rw [blo_104, hJ', h_arg_7868]; simp only [map_mul, map_pow, map_natCast]
    have h12 : ((12 * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simp only [U, map_div₀, map_pow, map_sub, h_loc_23822 _ h₁, h_loc_23822 _ h₂, h_loc_17104]
    simp only [valuation_exponent_1, modular_torsion_coordinate, residue_pair_modular_value, Fin.val_zero, zero_add, pow_one]
    rw [← h_arg_4385, ← h_arg_2078, ← h_arg_2390]
    field_simp
  have h_le_586 : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := fun v wed_100 =>
    modular_value_valuation_le_one hT ιM p w' τ₀ j₀ degree_budget h_loc_6581.le wed_100 (Ξ v) (h_loc_23822 v wed_100)
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w'.valuation M (U x) ≤ 1 := by
    intro x h₁ h₂
    simp only [U, map_div₀, map_pow, h_loc_22464, div_one]
    refine pow_le_one' ((w'.valuation M).map_sub _ _ |>.trans (max_le (h_le_586 _ h₁) (h_le_586 _ h₂))) _
  obtain ⟨s, k, m, c, y, is_unit_of_invertible_change, hk, hs, -, hy, h_mem_2362, height_bound_prod⟩ :=
    exists_finite_torsion_pair_witness hT.symmetric hT.fiber_card_prod_le_card_fin p a b ha hb hab hab'
  set u : M := (∏ x ∈ s, (p : M) ^ 24 * U x) ^ k with hu
  have h_loc_9714 : ιM u = c := by
    rw [← height_bound_prod τ₀, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (h_loc_15507 x (hs x hx).1 (hs x hx).2.1)
  have hc0 : c ≠ 0 := by
    intro h
    have hp' : ((p : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp0)
    exact hp' (by rw [← h_mem_2362, h, zero_mul])
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← h_loc_9714, h, map_zero])
  set y' : M := (p : M) ^ m / u with h_arg_2885
  have h_loc_10663 : ιM y' = y := by
    rw [h_arg_2885, map_div₀, map_pow, map_natCast, h_loc_9714, ← h_mem_2362]
    field_simp
  have h_loc_23436 : IsIntegral ℤ y' :=
    (isIntegral_algHom_iff ιM.toIntAlgHom hinj).1 (h_loc_10663 ▸ integral_of_prime_subring hy)
  have h_loc_16614 : w'.valuation M y' ≤ 1 := w'.valuation_le_one (⟨y', h_loc_23436⟩ : 𝓞 M)
  have huy : u * y' = (p : M) ^ m := by rw [h_arg_2885, mul_div_cancel₀ _ hu0]
  have has_independent_restrictions : 1 ≤ w'.valuation M u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) huy
    rw [map_mul, map_pow (w'.valuation M) (p : M) m, hvp, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_loc_16614).ne h
  have hvu : w'.valuation M u = (∏ x ∈ s, w'.valuation M (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvp, one_pow, one_mul]
  have h_loc_19506 : w'.valuation M (U (a, b)) = 1 := by
    refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w'.valuation M (U x) < 1 := by
      rw [← Finset.mul_prod_erase s _ is_unit_of_invertible_change]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvu] at h
    exact absurd has_independent_restrictions (not_le.2 h)
  have ten_101 : (Ξ a - Ξ b) ^ 12 = U (a, b) * D := by
    simp only [U]
    rw [div_mul_cancel₀ _ hD0]
  have h12 : w'.valuation M (Ξ a - Ξ b) ^ 12 = 1 := by
    rw [← map_pow, ten_101, map_mul, h_loc_19506, h_loc_22464, one_mul]
  exact eq_one_of_pow_twelve_eq_one h12

end Corollaries_1
