module
public import P.ProdPowMultEqProdComplexEmbeddings_M18835
public import P.FinitePlaceOrderMap_M61091
public import P.NormEmbeddingEqAbsNormNegOrder_M48347
public import P.PrimeCoverEstimate_M63860
public import P.ValuationNormOfNeZero_M43203
public import P.GaloisValuationOfLiesOver_M78478
public import P.FinitePlaceValuationNatCastLeOne_M22909
public import P.FinitePlaceOrderInv_M64571
public import P.WeierstrassReductionOfModularValuation_M73368
public import P.SymplecticValuationWeierstrassBound_M62728
public import P.ModularPolynomialWeierstrassEstimate_M72299
public import P.SelfPeriodMatrixClassification_M66887
public import P.TorsionBasisBoundOfSerreUniformity_M22372
public import P.DedekindNumberFieldCondition_M71108
public import P.ExistsBoundedMatrixFamily_M62466

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_arg_6051

variable {p : ℕ} [Fact p.Prime]

private lemma exists_torsion_action_matrix {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (lie_bracket_eq_zero_of_ne : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), torsion_action_compatible e σ X := by
  have hmem : ∀ v, ∃ u, e u =
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) := fun v => by
    refine AddMonoidHom.mem_range.mp (lie_bracket_eq_zero_of_ne _ ?_)
    have wed_100 : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, ← map_nsmul, wed_100, map_zero, map_zero]
  choose f hf using hmem
  have log_height_add_le_of_finrank_le : ∀ a b, f (a + b) = f a + f b := fun a b => he (by simp only [hf, map_add])
  let g : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' f log_height_add_le_of_finrank_le
  refine ⟨LinearMap.toMatrix' (g.toZModLinearMap p), fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

private lemma torsion_matrix_of_injective {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) {σ : L ≃ₐ[F] L} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hX : torsion_action_compatible e σ X) : IsUnit X := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  apply he
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [hX, hX, huv]

private lemma ne_scalar_of_order_prime {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma one_or_two_ne_zero (hp : 37 ≤ p) {a : ZMod p} (ha : a = 1 ∨ a = 2) : a ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases ha with rfl | rfl
  · exact one_ne_zero
  · exact h2

end h_arg_6051

section WeightedOrderConstraints

private lemma local_weierstrass_bound_mono {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
    {w : HeightOneSpectrum (𝓞 L)} {g g' : ℝ} (h : local_weierstrass_bound p A N ρ j₁ j₂ w g) (hg : g' ≤ g) :
    local_weierstrass_bound p A N ρ j₁ j₂ w g' := by
  unfold local_weierstrass_bound at *
  have : (N : ℝ) * g' ≤ N * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  linarith

private lemma three_le_fourth_root {p : ℕ} (hp : 100 ≤ p) : 3 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  by_contra h
  rw [not_le] at h
  have hlt : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  have hp' : (100 : ℝ) ≤ p := by exact_mod_cast hp
  rw [h4] at hlt
  norm_num at hlt
  linarith

private lemma fourth_root_lower_bound {p : ℕ} (hp : 100 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ prime_height_constant p := by
  unfold prime_height_constant
  have h3 := three_le_fourth_root hp
  have hl := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 4 : ℝ) / 3)
  have hf : 1 ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf' : (1 : ℝ) ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := by exact_mod_cast hf
  linarith

private lemma aux_fourth_root_lower_bound {p : ℕ} (hp : 37 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ weierstrass_prime_factor p := by
  unfold weierstrass_prime_factor
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  linarith

private lemma one_lt_valuation_iff_order_neg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) : 1 < v.valuation F x ↔ finite_place_order v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  · rw [finite_place_order, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma order_nonneg_of_close_to_1728_value {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {j : F} (h : 0 < finite_place_order v (j - 1728)) : 0 ≤ finite_place_order v j := by
  by_contra hneg
  rw [not_le, ← one_lt_valuation_iff_order_neg] at hneg
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    simpa only [map_ofNat] using v.valuation_le_one (K := F) (1728 : 𝓞 F)
  have heq : v.valuation F (j - 1728) = v.valuation F j :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h1728 hneg)
  have hlt : finite_place_order v (j - 1728) < 0 := by
    rw [← one_lt_valuation_iff_order_neg, heq]
    exact hneg
  omega

end WeightedOrderConstraints

theorem valuation_polynomial_reduction (h_arg_10365 : NumberFieldBoundParameters) (h_loc_15176 : elliptic_reduction_condition_3) (h_arg_5294 : dedekind_number_field_condition_1)
    (h_loc_17789 : torsion_basis_product_formula)
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_arg_8061 : torsion_expansion_initial_coefficients) (h_subset_63 : polynomial_valuation_principle)
    (h_loc_3705 : number_field_dedekind_condition) (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    (h_arg_9329 : arithmetic_descent_condition_2) (h_arg_2602 : number_field_bound_condition) : exceptional_prime_j_estimate_reduction := by
  intro h_le_8207 F _ _ W σ p M hΔ h_arg_9384 hpp h_le_1238 hM1 hMp h_loc_5159
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨L, _, _, _, _, _, ι, ζ, CompatibleLieCongruences, e, τ, h_ne_zero_699, -, hζ, hι, hdiag, hbasis, h_loc_3002, hcyc, hlift⟩ :=
    h_arg_10365 F W W σ p hΔ hΔ hp
  obtain ⟨h_mem_1613, -⟩ := hdiag rfl
  subst h_ne_zero_699
  let P : WeierstrassLevelStructure F L (CompatibleLieCongruences 0) p ι ζ :=
    { e := e 0, emi_100 := (hbasis 0).1, condition_at_zero := (hbasis 0).2, τ := τ 0,
      lattice := h_loc_3002 0, cyclotomic := fun g X hX => hcyc g 0 X hX }
  have hG := torsion_basis_bound_of_serre_uniformity h_loc_17789 hΔ (by omega : 3 ≤ p) P.e P.emi_100 P.condition_at_zero h_loc_5159
  obtain ⟨m, a, J, h_le_1337, h_le_4501, h_loc_8965⟩ := exists_bounded_matrix_family h_arg_5294 (by omega) (torsion_representation_subgroup P.e) hG
  have h_loc_3012 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, PrescribedLocalFactors X (τ 0) (τ 0) → ∃ k : ℤ, X = k • 1 := by
    obtain ⟨Λ, hΛ, h_arg_6782, -⟩ := h_loc_3002 0
    rw [hι] at hΛ
    exact self_period_matrix_classification (CompatibleLieCongruences 0) σ h_arg_9384 Λ hΛ (τ 0) h_arg_6782
  set S := exceptional_finite_places M p (jInv_1 (CompatibleLieCongruences 0)) with hS
  have h_loc_6596 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have h_mem_929 : ∀ w v, v ∈ S → prime_lies_over w v →
      ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt_1 w g ∧
        torsion_action_compatible P.e g X ∧ ∀ s : ZMod p, X ≠ s • 1 := by
    rintro w v ⟨h_le_5589, h_loc_23654 | hell⟩ hwv
    · obtain ⟨g, X, hg, hX, h_loc_11950⟩ := modular_valuation_consequence h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905
        h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_arg_8061 h_subset_63 h_loc_3705 h_lt_508 h_le_3344 hΔ hp hζ P hwv h_le_5589 ⟨h_loc_23654.1, by omega⟩
      exact ⟨g, X, hg, hX, ne_scalar_of_order_prime h_loc_11950⟩
    · exact weierstrass_of_modular_polynomial h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 hΔ hp hζ P hwv
        h_le_5589 hell
  let good : Fin m → HeightOneSpectrum (𝓞 L) → Prop := fun k w =>
    ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), IsInertiaAt_1 w g ∧
      torsion_action_compatible P.e g X ∧ (∀ s : ZMod p, X ≠ s • 1) ∧ X * J k = c • (J k * X)
  have hcover : ∀ w v, v ∈ S → prime_lies_over w v → ∃ k, good k w := by
    intro w v wed_100 hwv
    obtain ⟨g, X, hg, hX, hns⟩ := h_mem_929 w v wed_100 hwv
    have hu := torsion_matrix_of_injective P.e P.emi_100 hX
    have hmem : hu.unit ∈ torsion_representation_subgroup P.e :=
      Subgroup.subset_closure ⟨g, by rw [hu.unit_spec]; exact hX⟩
    obtain ⟨k, c, hc⟩ := h_loc_8965 hu.unit hmem (by rw [hu.unit_spec]; exact hns)
    rw [hu.unit_spec] at hc
    exact ⟨k, g, X, c, hg, hX, hns, hc⟩
  set γ : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 18 with h_arg_3359
  have hγ : 0 ≤ γ := by positivity
  have h_loc_22908 : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, prime_lies_over w v
      then γ * prime_ideal_index_1 (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      2 * 10 ^ 30 * (ht (jInv_1 (CompatibleLieCongruences 0)) + ht (jInv_1 (CompatibleLieCongruences 0)) + log p ^ 3) := by
    intro k
    obtain ⟨h_loc_16021, h_arg_14698, ha, hdet'⟩ := h_le_4501 k
    obtain ⟨ψ, h_loc_18013⟩ : ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ = a k • 1 + J k := ⟨_, rfl⟩
    have dif_105 : ψ.det ≠ 0 := h_loc_18013 ▸ hdet'
    have ha0 := one_or_two_ne_zero hp ha
    have h2 := one_or_two_ne_zero (p := p) hp (Or.inr rfl)
    have h_loc_6662 : ψ.trace = a k * 2 := by
      rw [h_loc_18013, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, h_arg_14698]
      simp
    have h_loc_11583 : ∀ s : ZMod p, ψ ≠ s • 1 := by
      intro s hs
      rw [h_loc_18013] at hs
      have hJs : J k = (s - a k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hs]
        abel
      have h_loc_17126 : (s - a k) * 2 = 0 := by
        have := congrArg Matrix.trace hJs
        rw [h_arg_14698, Matrix.trace_smul, Matrix.trace_one] at this
        simpa using this.symm
      rcases mul_eq_zero.1 h_loc_17126 with h | h
      · exact h_loc_16021 (by rw [hJs, h, zero_smul])
      · exact h2 h
    have hcomp : ∀ (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), X * J k = c • (J k * X) →
        matrix_pair_compatible ψ X X := by
      intro X c hc
      refine Or.inr ⟨rfl, c, ?_⟩
      have h_le_5821 : (2 : ZMod p) • ψ - ψ.trace • 1 = (2 : ZMod p) • J k := by
        rw [h_loc_6662, h_loc_18013]
        module
      rw [h_le_5821, Matrix.mul_smul, hc, Matrix.smul_mul, smul_comm]
    obtain ⟨N, A, r, b, β, n, mm, R, hR⟩ := h_le_8207 p ψ.det hp dif_105
    obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n mm R hR ψ rfl
    rw [← h_mem_1613] at hρ
    have hlo_118 : R ψ (τ 0) (τ 0) ≠ 0 :=
      cyclotomic_kernel_reduction hR ψ rfl (by rw [h_loc_6662]; exact mul_ne_zero ha0 h2) h_loc_11583 (τ 0) h_loc_3012
    have h_lt_505 : ρ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hρ
      exact hlo_118 hρ.symm
    have h_loc_4271 : ∀ w, good k w → ∀ v ∈ S, prime_lies_over w v →
        local_weierstrass_bound p A N ρ (algebraMap F L (jInv_1 (CompatibleLieCongruences 0))) (algebraMap F L (jInv_1 (CompatibleLieCongruences 0))) w
          (γ * prime_ideal_index_1 (F := F) w) := by
      intro w hlo_168 v wed_100 hwv
      obtain ⟨g, X, c, hg, hX, hns, hc⟩ := hlo_168
      have h_loc_2985 : ∃ (g' : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
          IsInertiaAt_1 w g' ∧ torsion_action_compatible P.e g' M₁ ∧ torsion_action_compatible P.e g' M₂ ∧
          (∀ s : ZMod p, M₁ ≠ s • 1) ∧ matrix_pair_compatible ψ M₁ M₂ :=
        ⟨g, X, X, hg, hX, hX, hns, hcomp X c hc⟩
      obtain ⟨h_le_5589, h_loc_23654 | hell⟩ := wed_100
      · refine local_weierstrass_bound_mono (modular_polynomial_weierstrass_estimate h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63
          h_loc_3705 h_lt_508 h_le_3344 hΔ hΔ hp hζ P P hR ψ rfl dif_105 ρ hρ h_lt_505 hwv h_le_5589 M hMp h_loc_23654 h_loc_23654 h_loc_2985) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (aux_fourth_root_lower_bound hp) (Nat.cast_nonneg _)
      · have h₁ : 0 ≤ finite_place_order v (jInv_1 (CompatibleLieCongruences 0)) := by
          rcases hell with h | h
          · exact h.1.le
          · exact order_nonneg_of_close_to_1728_value h.1
        have hspec : local_invariant_condition_1 v (jInv_1 (CompatibleLieCongruences 0)) := Or.inr hell
        refine local_weierstrass_bound_mono (symplectic_valuation_weierstrass_bound h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63
          h_loc_3705 h_lt_508 h_le_3344 h_arg_9329 h_arg_2602 hΔ hΔ h_le_1238 hζ P P hR ψ rfl dif_105 ρ hρ h_lt_505 hwv h_le_5589 h₁ h₁
          (Or.inl hspec) h_loc_2985 (Or.inl rfl)) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (fourth_root_lower_bound h_le_1238) (Nat.cast_nonneg _)
    have h_loc_22416 := h_loc_15176 L ρ (algebraMap F L (jInv_1 (CompatibleLieCongruences 0))) (algebraMap F L (jInv_1 (CompatibleLieCongruences 0))) p N A
      (fun w => if good k w ∧ ∃ v ∈ S, prime_lies_over w v
        then γ * prime_ideal_index_1 (F := F) w else 0)
      hpp hR.pos.1 hR.pole h_lt_505
      (fun w => by split_ifs <;> positivity)
      (fun w => by
        split_ifs with hw
        · obtain ⟨hlo_168, v, wed_100, hwv⟩ := hw
          exact h_loc_4271 w hlo_168 v wed_100 hwv
        · unfold local_weierstrass_bound
          rw [mul_zero, add_zero]
          exact hbase w)
      (fun σ' => by
        obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_lt_404⟩ := hconj σ'
        have hsize := hR.size ψ' τ₁ τ₂ hψ'
        rw [hj₁, hj₂] at hsize
        rw [h_lt_404]
        exact hsize)
    rw [height_algebra_map_1] at h_loc_22416
    exact h_loc_22416
  have hcov := prime_cover_estimate (L := L) S (finite_exceptional_primes M p _) m γ
    (2 * 10 ^ 30 * (ht (jInv_1 (CompatibleLieCongruences 0)) + ht (jInv_1 (CompatibleLieCongruences 0)) + log p ^ 3)) hγ good hcover (fun k => by convert h_loc_22908 k)
  rw [← exceptional_height_eq_normalized_sum] at hcov
  have exh_100 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hl : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg exh_100 3
  have hh : 0 ≤ ht (jInv_1 (CompatibleLieCongruences 0)) := by unfold ht; positivity
  have hm : (m : ℝ) ≤ 60 := by exact_mod_cast h_le_1337
  have h_loc_21707 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [h_loc_21707]
  rw [h_arg_3359] at hcov
  generalize weierstrass_height_bound_1 M p (jInv_1 (CompatibleLieCongruences 0)) = Q at hcov ⊢
  generalize ht (jInv_1 (CompatibleLieCongruences 0)) = h at hcov hh ⊢
  generalize log (p : ℝ) ^ 3 = l at hcov hl ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * (h + h + l) := mul_nonneg hK.le (by linarith)
  have h_loc_22619 : (m : ℝ) * (2 * K * (h + h + l)) ≤ 60 * (2 * K * (h + h + l)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have h_le_477 : 0 ≤ K * l := mul_nonneg hK.le hl
  have h_le_4577 : 0 ≤ K * h := mul_nonneg hK.le hh
  nlinarith

end Corollaries_1
