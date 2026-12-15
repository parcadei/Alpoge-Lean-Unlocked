module
public import P.KroneckerReductionHypotheses_M40439
public import P.TorsionEmbeddingProperty_M76378
public import P.IntegralConstantMem_M86454
public import P.KroneckerLocalFactorEstimate_M76744
public import P.ExistsLocalFactorMatrixOfDet_M08320
public import P.ExistsLocalFactorMatrixOfDet_M00961
public import P.ModularDiscriminantEqJInv_M29589
public import P.FixesPointIffRepresentative_M98743
public import P.ModularDiscriminantRhoEqZero_M94054

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private lemma map_point_ne_zero {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

open Classical in
private lemma point_coordinate_map_1 {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (P : (W.baseChange L).toAffine.Point) :
    σ (weierstrass_point_coordinate k p W P) =
      weierstrass_point_coordinate k p W (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) P) := by
  fin_cases k <;>
  simp only [weierstrass_point_coordinate, map_point_ne_zero, map_mul, map_div₀, map_add, map_pow, map_natCast, map_ofNat,
    AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]

private lemma valuation_sub_lt_one_trans_1 {M : Type} [Field M]
    (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma mul_vec_ne_zero_of_det_ne_zero {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)} (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact wed_100 ((smul_eq_zero.1 this).resolve_left hB)

private lemma local_factors_of_smul_eq (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : PrescribedLocalFactors g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
    have twisted_real_part_cosine_bound := congrArg Complex.re h0
    simp at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
    have hc : g 1 0 = 0 := by
      rcases has_fderiv_at_im_of_has_deriv_at with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using twisted_real_part_cosine_bound
    have dif_105 := g.2
    rw [Matrix.det_fin_two] at dif_105
    simp [hc, hd] at dif_105
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma prescribed_local_factors_mul {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : PrescribedLocalFactors X τ σ)
    (hY : PrescribedLocalFactors Y σ ρ) : PrescribedLocalFactors (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma conjugate_matrix_action (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : PrescribedLocalFactors A τ τ) : PrescribedLocalFactors (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  prescribed_local_factors_mul (prescribed_local_factors_mul (local_factors_of_smul_eq g⁻¹ (inv_smul_smul g τ)) h) (local_factors_of_smul_eq g rfl)

private lemma prescribed_local_factors_adjugate {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : PrescribedLocalFactors X τ τ) :
    PrescribedLocalFactors X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma special_j_value {c : ℕ} (hc : c = 0 ∨ c = 1728) : modular_discriminant (upper_half_plane_point c) = c := by
  rcases hc with rfl | rfl
  · have h : upper_half_plane_point 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [upper_half_plane_point, UpperHalfPlane.ρ]
    rw [h, modular_discriminant_rho_eq_zero]
    simp
  · have h : upper_half_plane_point 1728 = UpperHalfPlane.I := by simp [upper_half_plane_point]
    rw [h, modular_discriminant_at_i]
    norm_num

private lemma j_invariant_map {F F' : Type} [Field F] [Field F'] (f : F →+* F') (W : WeierstrassCurve F) :
    jInv_1 (W.map f) = f (jInv_1 W) := by
  simp [jInv_1, map_div₀, map_pow]

private lemma exists_conjugate_stabilizer_representative (c : ℕ) (g U : SL(2, ℤ))
    (hU : U • (g • upper_half_plane_point c) = g • upper_half_plane_point c) :
    ∃ U₀ ∈ special_linear_representatives c, U = g * U₀ * g⁻¹ := by
  refine ⟨g⁻¹ * U * g, (fixes_point_iff_representative c _).1 ?_, by group⟩
  rw [mul_smul, mul_smul, hU, inv_smul_smul]

open Classical in
theorem kronecker_reduction_weierstrass (hT : KroneckerReductionHypotheses) {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, is_period_pair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (hj : (jInv_1 W = 0 ∧ l % 3 = 1) ∨ (jInv_1 W = 1728 ∧ l % 4 = 1))
    (σ : L ≃ₐ[K] L) (hσ : finite_place_automorphism_condition l w σ) (h_arg_9401 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_le_602 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_arg_9401.mulVec v)) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ PrescribedLocalFactors A' τ τ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_arg_9401 := by
  classical
  have h_le_1056 : 7 ≤ p := by omega
  obtain ⟨Λ, hΛ, h_arg_6782, -⟩ := id hτ
  have h_ne_zero_1092 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_loc_15451 : modular_discriminant τ = (ι.comp (algebraMap K L)) (jInv_1 W) := by
    rw [modular_discriminant_eq_j_inv hT.modular_value_1 _ h_ne_zero_1092 Λ hΛ τ h_arg_6782, j_invariant_map]
  obtain ⟨c, hc, hjc, nonvanishing_on_closed_ball_of_frequently⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ jInv_1 W = c ∧
      ((c = 0 ∧ l % 3 = 1) ∨ (c ≠ 0 ∧ l % 4 = 1)) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, Or.inl rfl, by simpa using h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨1728, Or.inr rfl, by rw [h1]; norm_num, Or.inr ⟨by norm_num, h2⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), g • upper_half_plane_point c = τ :=
    (hT.fiber_card_prod_le_card_fin.2 _ _).1 (by rw [special_j_value hc, h_loc_15451, hjc, map_natCast])
  obtain ⟨A₀, hA₀, h_arg_5801⟩ := exists_local_factor_matrix_of_det c l hl nonvanishing_on_closed_ball_of_frequently
  set A : Matrix (Fin 2) (Fin 2) ℤ := g.1 * (A₀ * (g⁻¹).1) with h_arg_14139
  have hA : A.det = l := by
    rw [h_arg_14139, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA₀, one_mul, mul_one]
  have h_loc_20386 : PrescribedLocalFactors A τ τ := by
    rw [← hg]
    exact conjugate_matrix_action g h_arg_5801
  set k := ternary_index c with hk
  set Ξ : (Fin 2 → ZMod p) → L := fun v => weierstrass_point_coordinate k p W (e v) with h_arg_3659
  have h_loc_23822 : ∀ v, v ≠ 0 → ι (Ξ v) = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ := fun v wed_100 =>
    torsion_embedding_property ι p W e he τ hτ hΔ k v wed_100
  have h_loc_20566 : ((l : 𝓞 L)) ∈ w.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 mul_map_div_of_fixed)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have abv_100 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals omega
  have h_loc_6545 : ((6 * p : ℕ) : 𝓞 L) ∉ w.asIdeal := by
    intro abv_100
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
    push_cast at h' abv_100
    have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ h_loc_20566) (Ideal.mul_mem_right _ _ abv_100)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hint : ∀ v, v ≠ 0 → w.valuation L (Ξ v) ≤ 1 := fun v wed_100 =>
    kronecker_local_factor_estimate hT ι p w hl τ A hA h_loc_20386 k v wed_100 _ (h_loc_23822 v wed_100)
  have h_loc_19729 : ∀ v, σ (Ξ v) = Ξ (h_arg_9401.mulVec v) := fun v => by
    simp only [h_arg_3659, point_coordinate_map_1, h_le_602]
  have eva_108 : ∀ v, v ≠ 0 → h_arg_9401.mulVec v ≠ 0 := by
    intro v wed_100 h
    have h1 := h_le_602 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W)
      (f := (σ : L →ₐ[K] L)) (by rw [h1, map_zero])
    exact wed_100 (he.1 (by rw [h2, map_zero]))
  have h_loc_15541 : ∀ v, v ≠ 0 → w.valuation L (Ξ (h_arg_9401.mulVec v) - Ξ v ^ l) < 1 := fun v wed_100 => by
    rw [← h_loc_19729 v]
    exact hσ _ (hint v wed_100)
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → w.valuation L (Ξ a - Ξ b) < 1 →
      ∃ U : SL(2, ℤ), U • τ = τ ∧ b = (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    refine hab.ne (kronecker_reduction_at_good_prime hT ι p h_le_1056 w h_loc_6545 c g Ξ
      (fun v wed_100 => by rw [hg]; exact h_loc_23822 v wed_100) a b ha hb fun U hU => hcon U ?_)
    rwa [hg] at hU
  set μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) := (special_linear_representatives c).image
    fun U₀ => ((g * U₀ * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p)
    with hμ
  have h_le_8475 : μ.card ≤ 6 := Finset.card_image_le.trans (card_special_linear_representatives_le_six c)
  have h_loc_9686 : ∀ U : SL(2, ℤ), U • τ = τ → U.1.map ((↑) : ℤ → ZMod p) ∈ μ := by
    intro U hU
    rw [← hg] at hU
    obtain ⟨U₀, hU₀, rfl⟩ := exists_conjugate_stabilizer_representative c g U hU
    exact Finset.mem_image_of_mem _ hU₀
  obtain ⟨V₁, hV₁⟩ : ∃ V, V ∈ μ := ⟨_, Finset.mem_image_of_mem _ (one_mem_special_linear_representatives c)⟩
  have h_exists_132 : ∀ V ∈ μ, ∃ U : SL(2, ℤ), PrescribedLocalFactors U.1 τ τ ∧
      U.1.map ((↑) : ℤ → ZMod p) = V := by
    intro V hV
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hV
    refine ⟨g * U₀ * g⁻¹, local_factors_of_smul_eq _ ?_, rfl⟩
    rw [← hg, mul_smul, mul_smul, inv_smul_smul, (fixes_point_iff_representative c U₀).2 hU₀]
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have h_lt_652 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact mul_map_div_of_fixed ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have is_unit_of_matrix_base_change : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z := fun _ => rfl
  have h_le_8079 : B.det = l := by
    rw [hB, is_unit_of_matrix_base_change, ← RingHom.map_det, hA]
    simp
  have h_exists_12 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v wed_100 =>
    mul_vec_ne_zero_of_det_ne_zero (h_le_8079 ▸ h_lt_652) wed_100
  have h_loc_4190 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X * Y).map ((↑) : ℤ → ZMod p) = X.map ((↑) : ℤ → ZMod p) * Y.map ((↑) : ℤ → ZMod p) :=
    fun X Y => by rw [is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, map_mul]
  rcases kronecker_reduction_at_prime hT ι p l hl h_mem_945 mul_map_div_of_fixed w h_loc_20566 τ A hA h_loc_20386 k Ξ h_loc_23822 with h1 | h2
  ·
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ∃ U ∈ μ, h_arg_9401.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hc : w.valuation L (Ξ (B.mulVec a) - Ξ (h_arg_9401.mulVec a)) < 1 :=
        valuation_sub_lt_one_trans_1 _ (h1 a ha) (by rw [Valuation.map_sub_swap]; exact h_loc_15541 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ (h_exists_12 a ha) (eva_108 a ha) hc
      exact ⟨_, h_loc_9686 U hU, heq⟩
    obtain ⟨V, hV, h_loc_23753⟩ := hT.linear p μ h_arg_9401 B h_le_1056 h_le_8475 exists_ad_nilpotent_eigenvector_of_row_pairings
    obtain ⟨U, h_arg_4288, rfl⟩ := h_exists_132 V hV
    refine ⟨U.1 * A, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, hA, one_mul],
      prescribed_local_factors_mul h_loc_20386 h_arg_4288, ?_⟩
    rw [h_loc_4190, h_loc_23753]
  ·
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ∃ U ∈ μ, (h_arg_9401 * B).mulVec a =
        U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero h_lt_652 ha
      have hc : w.valuation L (Ξ ((l : ZMod p) • a) - Ξ (h_arg_9401.mulVec (B.mulVec a))) < 1 := by
        rw [Valuation.map_sub_swap]
        exact valuation_sub_lt_one_trans_1 _ (h_loc_15541 _ (h_exists_12 a ha)) (h2 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ hla (eva_108 _ (h_exists_12 a ha)) hc
      refine ⟨_, h_loc_9686 U hU, ?_⟩
      rw [← Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec, Matrix.one_mulVec]
    obtain ⟨V, hV, h_loc_23753⟩ := hT.linear p μ (h_arg_9401 * B) _ h_le_1056 h_le_8475 exists_ad_nilpotent_eigenvector_of_row_pairings
    have h_loc_16477 : h_arg_9401 = V * B.adjugate := by
      have h3 : (l : ZMod p) • h_arg_9401 = (l : ZMod p) • (V * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) h_loc_23753
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, h_le_8079, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ h_lt_652 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, RingHom.map_adjugate]
    have h_loc_3613 : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    obtain ⟨U, h_arg_4288, rfl⟩ := h_exists_132 V hV
    refine ⟨U.1 * A.adjugate, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, h_loc_3613, one_mul],
      prescribed_local_factors_mul (prescribed_local_factors_adjugate h_loc_20386) h_arg_4288, ?_⟩
    rw [h_loc_4190, hadj, h_loc_16477]

end Corollaries_1
