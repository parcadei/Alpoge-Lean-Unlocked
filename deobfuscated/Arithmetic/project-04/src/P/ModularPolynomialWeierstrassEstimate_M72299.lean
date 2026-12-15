module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
public import P.FinitePlaceOrderMap_M61091
public import P.ModularBoundOfValuationPrinciples_M25506
public import P.SignedMatrixComparison_M91963
public import P.SmallIndexResidueBound_M12858
public import P.ExistsWeightedRangeLowerBound_M18471

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem modular_polynomial_weierstrass_estimate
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
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (h_lt_505 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (M : ℕ) (hM : M ^ 2 ≤ p) (h₁ : 0 < -finite_place_order v (jInv_1 W₁) ∧ -finite_place_order v (jInv_1 W₁) < M)
    (h₂ : 0 < -finite_place_order v (jInv_1 W₂) ∧ -finite_place_order v (jInv_1 W₂) < M)
    (h_loc_2985 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt_1 w σ ∧
      torsion_action_compatible P₁.e σ M₁ ∧ torsion_action_compatible P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      matrix_pair_compatible ψ M₁ M₂) :
    local_weierstrass_bound_1 p A N ρ (algebraMap F L (jInv_1 W₁)) (algebraMap F L (jInv_1 W₂)) w
      (prime_ideal_index_1 (F := F) w * weierstrass_prime_factor p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hc⟩ := h_loc_2985
  have hpP : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have h_lt_113 : 0 < n₁ := by have := h₁.1; rw [hn₁] at this; exact_mod_cast this
  have h_lt_1310 : 0 < n₂ := by have := h₂.1; rw [hn₂] at this; exact_mod_cast this
  have h_lt_465 : n₁ < M := by have := h₁.2; rw [hn₁] at this; exact_mod_cast this
  have h_lt_749 : n₂ < M := by have := h₂.2; rw [hn₂] at this; exact_mod_cast this
  have h_lt_728 : n₁ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left h_lt_465 two_ne_zero) hM
  have h_lt_911 : n₂ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left h_lt_749 two_ne_zero) hM
  have hMp : M ≤ p := le_trans (Nat.le_self_pow two_ne_zero M) hM
  have h_lt_739 : n₁ < p := by nlinarith
  have h_lt_541 : n₂ < p := by nlinarith
  have he : 0 < prime_ideal_index_1 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  set e := prime_ideal_index_1 (F := F) w with h_arg_13085
  obtain ⟨K, hK, hsum⟩ := exists_weighted_range_lower_bound hp h_lt_113 h_lt_1310 h_lt_728 h_lt_911
  set Λ : ℝ := (finite_place_order w (n : L) : ℝ) + N * (e * weierstrass_prime_factor p) with hΛ
  obtain ⟨Ω, _, _, ν, κ, x₁, x₂, g₁, g₂, ε₁, ε₂, r₁, r₂, D₁, hν, hκ, hx₁, hx₂, hg₁, hg₂, hε₁, hε₂,
    h_arg_4906, h_arg_7760, hr, h_le_6526⟩ := modular_bound_of_valuation_principles h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63 h_loc_3705
      h_lt_508 h_le_3344 hΔ₁ h_loc_5479 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv h_le_5589
      ⟨h₁.1, by rw [hn₁]; exact_mod_cast h_lt_739⟩ ⟨h₂.1, by rw [hn₂]; exact_mod_cast h_lt_541⟩
      σ M₁ M₂ hσ hM₁ hM₂ Λ
  set ψ' := g₂⁻¹ * ψ * g₁ with hψ'
  have hdet' : ψ'.det = t := by
    rw [hψ', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hg₁, hg₂, hψ]
    simp
  have hr₁ : r₁ ≠ 0 := by
    rintro rfl
    apply hns ε₁
    rw [h_arg_4906]
    have h1 : !![(1 : ZMod p), 0; 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h1, mul_one, Matrix.mul_nonsing_inv _ (by rw [hg₁]; exact isUnit_one)]
  have h_loc_6305 : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k hk hkp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (not_le.2 hkp)
  have h_linIndep_34 : r₁ * (n₂ : ZMod p) = r₂ * n₁ := by
    rw [hn₁, hn₂] at hr
    simpa using hr
  obtain ⟨hlo_156, h_loc_8965⟩ := signed_matrix_comparison (by omega) hg₁ hg₂ hε₁ hε₂ h_arg_4906 h_arg_7760
    (h_loc_6305 n₁ h_lt_113 h_lt_739) (h_loc_6305 n₂ h_lt_1310 h_lt_541) h_linIndep_34 hr₁ (hψ ▸ ht) hc
  let f : ℕ → ℕ × ZMod p × ℕ := fun k => (k * n₂, ((k * n₂ : ℕ) : ZMod p) / ψ' 0 0 * ψ' 0 1, k * n₁)
  let s : Finset (ℕ × ZMod p × ℕ) := (Finset.Icc 1 K).image f
  have hf : Set.InjOn f (Finset.Icc 1 K : Set ℕ) := by
    intro k _ k' _ h
    exact Nat.eq_of_mul_eq_mul_right h_lt_1310 (congrArg Prod.fst h)
  have h_mem_1582 : ∀ z ∈ s, is_matrix_lift ψ' !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)] := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    exact small_index_residue_bound (hdet' ▸ ht) hlo_156 h_loc_8965 (Finset.mem_Icc.1 hk).1 h_lt_113 h_lt_1310
      (hK k hk).1 (hK k hk).2
  obtain ⟨h_loc_17181, G, -, hcusp⟩ := hR.filtered_independent_frame ψ' s hdet' h_mem_1582
  set l₁ : ℝ := e * n₁ / p with hl₁
  set l₂ : ℝ := e * n₂ / p with hl₂
  have h_lt_1336 : 0 < l₁ := by positivity
  have h_lt_1268 : 0 < l₂ := by positivity
  have h_loc_17242 : ν x₁ = l₁ := by rw [hx₁, hn₁]; simp [hl₁]; rfl
  have hx₂' : ν x₂ = l₂ := by rw [hx₂, hn₂]; simp [hl₂]; rfl
  have hs : ∀ z ∈ s, (z.1 : ℝ) * l₁ = z.2.2 * l₂ := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [f, hl₁, hl₂]
    push_cast
    ring
  obtain ⟨D₂, h_loc_679⟩ := eventually_le_valuation_eval_truncated_bivariate ν κ hκ h_lt_1336 h_lt_1268 h_loc_17242 hx₂' h_loc_17181 G N s hs
  set D := max D₁ D₂
  set g : ℕ → ℕ → prime_complex_subring p := fun a b => MvPowerSeries.coeff
    (Finsupp.single 0 a + Finsupp.single 1 b) (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
      MvPowerSeries.C (h_loc_17181 ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N) with hg
  have h_loc_22376 : eval_truncated_bivariate κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D =
      (n : Ω) * eval_truncated_bivariate κ g x₁ x₂ D := by
    unfold eval_truncated_bivariate
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hcusp (Finsupp.single 0 a + Finsupp.single 1 b)
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true, one_ne_zero,
      zero_ne_one, ite_false, add_zero, zero_add] at h
    dsimp only [g]
    rw [h, map_mul, map_natCast]
    ring
  have four_mul_sq_le_size : (n : L) ≠ 0 := by exact_mod_cast hR.pos.2.ne'
  have h_loc_14869 : ν (algebraMap L Ω (n : L)) = ((finite_place_order w (n : L) : ℝ) : WithTop ℝ) := hν _ four_mul_sq_le_size
  have hT : (((finite_place_order w (n : L) : ℝ) + N * (e * weierstrass_prime_factor p) : ℝ) : WithTop ℝ) ≤
      ν (eval_truncated_bivariate κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D) := by
    rw [h_loc_22376, AddValuation.map_mul, ← map_natCast (algebraMap L Ω), h_loc_14869, WithTop.coe_add]
    refine add_le_add le_rfl (le_trans ?_ (h_loc_679 D (le_max_right _ _)))
    refine WithTop.coe_le_coe.2 ?_
    have hsum' : ∑ z ∈ s, (z.1 : ℝ) * l₁ = e * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p := by
      rw [Finset.sum_image hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, hl₁]
      push_cast
      ring
    rw [hsum']
    have lie_bracket_eq_zero_of_ne : (0 : ℝ) ≤ e := by positivity
    unfold weierstrass_prime_factor
    have := mul_le_mul_of_nonneg_left hsum lie_bracket_eq_zero_of_ne
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hN]
  have hX := AddValuation.map_add ν
    (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
      eval_truncated_bivariate κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
    (eval_truncated_bivariate κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
  rw [sub_add_cancel] at hX
  have h_loc_19166 : ((Λ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A) :=
    le_trans (le_min (h_le_6526 D (le_max_left _ _)) hT) hX
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
    map_mul, AddValuation.map_mul, h_loc_14869, hν ρ h_lt_505, h_loc_17242, hx₂'] at h_loc_19166
  have key : Λ ≤ (finite_place_order w (n : L) : ℝ) + finite_place_order w ρ + A * l₁ + A * l₂ := by
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at h_loc_19166
    exact h_loc_19166
  unfold local_weierstrass_bound_1 local_invariant_bound_1
  rw [finite_place_order_map hwv, finite_place_order_map hwv]
  have hv₁ : finite_place_order v (jInv_1 W₁) = -(n₁ : ℤ) := by omega
  have hv₂ : finite_place_order v (jInv_1 W₂) = -(n₂ : ℤ) := by omega
  rw [hv₁, hv₂]
  have hm₁ : min 0 (((e : ℤ) * -(n₁ : ℤ) : ℤ) : ℝ) = -(e * n₁ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, h_lt_113])]
    ring
  have hm₂ : min 0 (((e : ℤ) * -(n₂ : ℤ) : ℤ) : ℝ) = -(e * n₂ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, h_lt_1310])]
    ring
  rw [hm₁, hm₂]
  rw [hΛ, hl₁, hl₂] at key
  have hA : (A : ℝ) / p * (-(e * n₁ : ℝ) + -(e * n₂)) = -(A * (e * n₁ / p) + A * (e * n₂ / p)) := by
    field_simp
    ring
  rw [hA]
  linarith

end Corollaries_1
