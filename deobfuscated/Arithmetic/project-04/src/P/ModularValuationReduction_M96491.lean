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
public import P.PeriodPairComparison_M87414
public import P.AffinePointEmbeddingComparison_M60571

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

private lemma ne_scalar_of_order_prime {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma intertwined_pow_eq_one_iff {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (k : ℕ) : X₁ ^ k = 1 ↔ X₂ ^ k = 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  have hk : ψ * X₁ ^ k = X₂ ^ k * ψ := (show SemiconjBy ψ X₁ X₂ from h).pow_right k
  constructor
  · intro h1
    apply hu.mul_right_cancel
    rw [← hk, h1, mul_one, one_mul]
  · intro h2
    apply hu.mul_left_cancel
    rw [hk, h2, one_mul, mul_one]

private lemma nonscalar_of_intertwining {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (h₂ : ∀ s : ZMod p, X₂ ≠ s • 1) :
    ∀ s : ZMod p, X₁ ≠ s • 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  rintro s rfl
  apply h₂ s
  apply hu.mul_right_cancel
  rw [← h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

end h_arg_6051

section WeightedOrderConstraints

private lemma local_weierstrass_bound_mono {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
    {w : HeightOneSpectrum (𝓞 L)} {g g' : ℝ} (h : local_weierstrass_bound_1 p A N ρ j₁ j₂ w g) (hg : g' ≤ g) :
    local_weierstrass_bound_1 p A N ρ j₁ j₂ w g' := by
  unfold local_weierstrass_bound_1 at *
  have : (N : ℝ) * g' ≤ N * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  linarith

private lemma three_le_fourth_root {p : ℕ} (hp : 1000 ≤ p) : 3 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  by_contra h
  rw [not_le] at h
  have hlt : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  have hp' : (1000 : ℝ) ≤ p := by exact_mod_cast hp
  rw [h4] at hlt
  norm_num at hlt
  linarith

private lemma fourth_root_lower_bound {p : ℕ} (hp : 1000 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ prime_height_constant p := by
  unfold prime_height_constant
  have h3 := three_le_fourth_root hp
  have hl := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 4 : ℝ) / 3)
  have hf : 1 ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf' : (1 : ℝ) ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := by exact_mod_cast hf
  linarith

private lemma aux_fourth_root_lower_bound {p : ℕ} (hp : 1000 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ weierstrass_prime_factor p := by
  unfold weierstrass_prime_factor
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  linarith

end WeightedOrderConstraints

theorem modular_valuation_reduction (h_arg_10365 : NumberFieldBoundParameters) (h_loc_15176 : elliptic_reduction_condition_3)
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_arg_8061 : torsion_expansion_initial_coefficients) (h_subset_63 : polynomial_valuation_principle)
    (h_loc_3705 : number_field_dedekind_condition) (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    (h_arg_9329 : arithmetic_descent_condition_2) (h_arg_2602 : number_field_bound_condition) : weierstrass_integrality_of_dedekind_prime := by
  intro h_le_8207 F _ _ W₁ W₂ p M hΔ₁ h_loc_5479 h_loc_4797 hpp hp hM1 hMp h_arg_1126
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, h_ne_zero_699, polynomial_condition_6, hζ, hι, -, hbasis, h_loc_3002, hcyc, hlift⟩ :=
    h_arg_10365 F W₁ W₂ σ₀ p hΔ₁ h_loc_5479 hp
  subst h_ne_zero_699 polynomial_condition_6
  let P : ∀ i, WeierstrassLevelStructure F L (W i) p ι ζ := fun i =>
    { e := e i, emi_100 := (hbasis i).1, condition_at_zero := (hbasis i).2, τ := τ i,
      lattice := h_loc_3002 i, cyclotomic := fun σ X hX => hcyc σ i X hX }
  obtain ⟨ψ, h_ne_zero_999, hψ⟩ := affine_point_embedding_comparison (L := L) h_arg_1126 (e 0) (e 1)
    (hbasis 0).1 (hbasis 1).1 (hbasis 0).2 (hbasis 1).2
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := h_le_8207 p ψ.det hp h_ne_zero_999
  obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, h_le_7423, h_loc_6163, -⟩ := h_loc_3002 0
  obtain ⟨Λ₁, h_cont_51, hτ₁, -⟩ := h_loc_3002 1
  rw [hι] at h_le_7423 h_cont_51
  have hlo_118 : R ψ (τ 0) (τ 1) ≠ 0 := modular_kernel_expansion hR ψ rfl (τ 0) (τ 1)
    (period_pair_comparison_1 (W 0) (W 1) σ₀ h_loc_4797 Λ₀ Λ₁ h_le_7423 h_cont_51 (τ 0) (τ 1) h_loc_6163 hτ₁)
  have h_lt_505 : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    exact hlo_118 hρ.symm
  have h_loc_21243 : ∀ i (σ : L ≃ₐ[F] L), ∃ X, torsion_action_compatible (P i).e σ X := fun i σ =>
    exists_torsion_action_matrix (e i) (hbasis i).1 (hbasis i).2 σ
  have h_loc_5120 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have h_loc_4271 : ∀ (w : HeightOneSpectrum (𝓞 L)), ∀ v ∈ exceptional_places_1 M p (jInv_1 (W 0)) (jInv_1 (W 1)),
      prime_lies_over w v → local_weierstrass_bound_1 p A N ρ (algebraMap F L (jInv_1 (W 0)))
        (algebraMap F L (jInv_1 (W 1))) w ((p : ℝ) ^ (1 / 4 : ℝ) / 18 * prime_ideal_index_1 (F := F) w) := by
    intro w v wed_100 hwv
    obtain ⟨h_le_5589, h_lt_625, h_arg_6623, hspec⟩ := wed_100
    rcases lt_or_ge (finite_place_order v (jInv_1 (W 0))) 0 with h₁ | h₁ <;>
      rcases lt_or_ge (finite_place_order v (jInv_1 (W 1))) 0 with h₂ | h₂
    · obtain ⟨σ, X₁, hσ, hX₁, h_loc_11950⟩ := modular_valuation_consequence h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905
        h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_arg_8061 h_subset_63 h_loc_3705 h_lt_508 h_le_3344 hΔ₁ hp hζ (P 0) hwv h_le_5589 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := h_loc_21243 1 σ
      refine local_weierstrass_bound_mono (modular_polynomial_weierstrass_estimate h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63
        h_loc_3705 h_lt_508 h_le_3344 hΔ₁ h_loc_5479 hp hζ (P 0) (P 1) hR ψ rfl h_ne_zero_999 ρ hρ h_lt_505 hwv h_le_5589 M hMp
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨σ, X₁, X₂, hσ, hX₁, hX₂, ne_scalar_of_order_prime h_loc_11950,
          Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (aux_fourth_root_lower_bound hp) (Nat.cast_nonneg _)
    · obtain ⟨σ, X₁, hσ, hX₁, h_loc_11950⟩ := modular_valuation_consequence h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905
        h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_arg_8061 h_subset_63 h_loc_3705 h_lt_508 h_le_3344 hΔ₁ hp hζ (P 0) hwv h_le_5589 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := h_loc_21243 1 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (intertwined_pow_eq_one_iff h_ne_zero_999
        (hψ σ X₁ X₂ hX₁ hX₂))).symm.trans h_loc_11950) (weierstrass_reduction_of_modular_valuation h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778
        h_mem_1851 blo_104 h_loc_5479 hp hζ (P 1) hwv h_le_5589 h₂ σ X₂ hσ hX₂)
    · obtain ⟨σ, X₂, hσ, hX₂, h_loc_11950⟩ := modular_valuation_consequence h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905
        h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_arg_8061 h_subset_63 h_loc_3705 h_lt_508 h_le_3344 h_loc_5479 hp hζ (P 1) hwv h_le_5589 ⟨by omega, by omega⟩
      obtain ⟨X₁, hX₁⟩ := h_loc_21243 0 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (intertwined_pow_eq_one_iff h_ne_zero_999
        (hψ σ X₁ X₂ hX₁ hX₂))).trans h_loc_11950) (weierstrass_reduction_of_modular_valuation h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778
        h_mem_1851 blo_104 hΔ₁ hp hζ (P 0) hwv h_le_5589 h₁ σ X₁ hσ hX₁)
    · have h_loc_2985 : ∃ (σ : L ≃ₐ[F] L) (X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt_1 w σ ∧
          torsion_action_compatible (P 0).e σ X₁ ∧ torsion_action_compatible (P 1).e σ X₂ ∧
          (∀ s : ZMod p, X₁ ≠ s • 1) ∧ matrix_pair_compatible ψ X₁ X₂ := by
        rcases hspec with (hneg | hell) | (hneg | hell)
        · omega
        · obtain ⟨σ, X₁, hσ, hX₁, hns⟩ := weierstrass_of_modular_polynomial h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905
            h_loc_3778 h_mem_1851 blo_104 hΔ₁ hp hζ (P 0) hwv h_le_5589 hell
          obtain ⟨X₂, hX₂⟩ := h_loc_21243 1 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂, hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
        · omega
        · obtain ⟨σ, X₂, hσ, hX₂, hns⟩ := weierstrass_of_modular_polynomial h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905
            h_loc_3778 h_mem_1851 blo_104 h_loc_5479 hp hζ (P 1) hwv h_le_5589 hell
          obtain ⟨X₁, hX₁⟩ := h_loc_21243 0 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂,
            nonscalar_of_intertwining h_ne_zero_999 (hψ σ X₁ X₂ hX₁ hX₂) hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
      refine local_weierstrass_bound_mono (symplectic_valuation_weierstrass_bound h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63
        h_loc_3705 h_lt_508 h_le_3344 h_arg_9329 h_arg_2602 hΔ₁ h_loc_5479 hp hζ (P 0) (P 1) hR ψ rfl h_ne_zero_999 ρ hρ h_lt_505 hwv h_le_5589 h₁ h₂ hspec
        h_loc_2985 (Or.inr fun σ X₁ X₂ hX₁ hX₂ => hψ σ X₁ X₂ hX₁ hX₂)) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (fourth_root_lower_bound hp) (Nat.cast_nonneg _)
  have hγ : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 18 := by positivity
  have h_loc_22416 := h_loc_15176 L ρ (algebraMap F L (jInv_1 (W 0))) (algebraMap F L (jInv_1 (W 1))) p N A
    (fun w => if (True ∧ ∃ v ∈ exceptional_places_1 M p (jInv_1 (W 0)) (jInv_1 (W 1)), prime_lies_over w v)
      then (p : ℝ) ^ (1 / 4 : ℝ) / 18 * prime_ideal_index_1 (F := F) w else 0)
    hpp hR.pos.1 hR.pole h_lt_505
    (fun w => by split_ifs <;> positivity)
    (fun w => by
      split_ifs with hw
      · obtain ⟨-, v, wed_100, hwv⟩ := hw
        exact h_loc_4271 w v wed_100 hwv
      · unfold local_weierstrass_bound_1
        rw [mul_zero, add_zero]
        exact hbase w)
    (fun σ => by
      obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_lt_404⟩ := hconj σ
      rw [h_lt_404, ← hj₁, ← hj₂]
      exact hR.size ψ' τ₁ τ₂ hψ')
  rw [height_algebra_map_1, height_algebra_map_1] at h_loc_22416
  have hcov := prime_cover_estimate (L := L) (exceptional_places_1 M p (jInv_1 (W 0)) (jInv_1 (W 1)))
    (finite_pair_exceptional_primes M p _ _) 1 ((p : ℝ) ^ (1 / 4 : ℝ) / 18)
    (2 * 10 ^ 30 * (ht (jInv_1 (W 0)) + ht (jInv_1 (W 1)) + log p ^ 3)) hγ (fun _ _ => True)
    (fun _ _ _ _ => ⟨0, trivial⟩) (fun _ => by convert h_loc_22416)
  rw [← pair_height_eq_normalized_sum, Nat.cast_one, one_mul] at hcov
  have exh_100 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hX : 0 ≤ ht (jInv_1 (W 0)) + ht (jInv_1 (W 1)) + log p ^ 3 := by
    have h₁ : 0 ≤ ht (jInv_1 (W 0)) := by unfold ht; positivity
    have h₂ : 0 ≤ ht (jInv_1 (W 1)) := by unfold ht; positivity
    have h₃ : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg exh_100 3
    linarith
  have h_loc_21707 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [h_loc_21707]
  generalize j_pair_height_bound M p (jInv_1 (W 0)) (jInv_1 (W 1)) = Q at hcov ⊢
  generalize ht (jInv_1 (W 0)) + ht (jInv_1 (W 1)) + log p ^ 3 = X at hcov hX ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * X := mul_nonneg hK.le hX
  nlinarith

end Corollaries_1
