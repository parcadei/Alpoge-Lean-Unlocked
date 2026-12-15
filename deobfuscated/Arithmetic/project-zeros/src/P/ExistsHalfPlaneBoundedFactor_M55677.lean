module

public import P.GaloisSeries_M82919
public import P.TwoLeAbsNormMaximalIdeal_M24581
public import P.MulMemOfAddWeights_M56586
public import P.PrimeNormCharacterIdentity_M98702
public import P.DifferentiableFiniteEulerProduct_M38486
public import P.PrimeBelowUnique_M21374
public import P.GaloisSubgroupFixedField_M56011
public import P.TwoLeAbsNormMaximalIdeal_M88355
public import P.SummableGaloisDirichletTerm_M90468
public import P.PrimeWeightIdentity_M88876

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open NumberField IsDedekindDomain

open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace padic_abelian_variety_condition

theorem frobenius_value_at_discriminant (φ : Gal(M/ℚ) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if ¬ ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
        frobenius_power_value (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) (∑ σ, φ σ * galois_series_1 σ s) := by
  set F : ℕ × ℕ → ℂ := fun pj => ∑ σ, φ σ * dirichlet_term (com_125.galois_prime_weight M) σ s pj with h_loc_13165
  have hF : HasSum F (∑ σ, φ σ * galois_series_1 σ s) :=
    hasSum_sum fun σ _ => (summable_galois_dirichlet_term σ hs).hasSum.mul_left (φ σ)
  set e : HeightOneSpectrum (𝓞 ℚ) × ℕ → ℕ × ℕ :=
    fun vj => (Ideal.absNorm vj.1.asIdeal, vj.2 + 1) with h_arg_11472
  have he : Function.Injective e := by
    rintro ⟨v, j⟩ ⟨w, k⟩ h
    simp only [h_arg_11472, Prod.mk.injEq] at h
    exact Prod.ext (rational_prime_norm_injective h.1) (by simpa using h.2)
  have house_zero_2 : ∀ x ∉ Set.range e, F x = 0 := by
    rintro ⟨p, j⟩ hx
    have hnot : ¬ (p.Prime ∧ 1 ≤ j) := by
      rintro ⟨hp, hj⟩
      obtain ⟨v, wed_100⟩ := exists_rational_prime_ideal hp
      exact hx ⟨(v, j - 1), Prod.ext wed_100 (by simp only [h_arg_11472]; omega)⟩
    simp only [h_loc_13165, dirichlet_term, hnot, if_false, mul_zero, Finset.sum_const_zero]
  have h2 := (he.hasSum_iff house_zero_2).mpr hF
  convert h2 using 1
  funext ⟨v, j⟩
  have hp := abs_norm_prime_rational v
  simp only [Function.comp, h_loc_13165, h_arg_11472, dirichlet_term, hp, true_and, le_add_iff_nonneg_left,
    zero_le, if_true]
  push_cast
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M
  · simp [hd, com_125.galois_prime_weight]
  · rw [if_pos hd, ← prime_norm_character_identity φ v hd (j + 1) (by omega), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

theorem exists_half_plane_bounded_factor (hR : dirichlet_series_condition_1) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
        if ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
          frobenius_power_value (K := ℚ) (subgroup_character_value_1 H ψ) vj.1 (vj.2 + 1) *
            Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
            (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  obtain ⟨c, hc, -⟩ := hR (IntermediateField.fixedField H) M (fixed_field_character H ψ)
  have hrc : is_compatible_ideal_character (fixed_field_character H ψ) c := hc
  set B : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M} with h_arg_4920
  have hB : B.Finite := finite_discriminant_primes M
  set T := (finite_primes_above_1 (K := IntermediateField.fixedField H) hB).toFinset with hT
  have hN : ∀ w ∈ T, 2 ≤ Ideal.absNorm w.asIdeal := fun w _ => two_le_abs_norm_maximal_ideal w
  have ha : ∀ w ∈ T, ‖c.toFun w.asIdeal‖ ≤ 1 := fun w _ => c.norm_le_one _
  set E₀ := finite_dirichlet_series T (fun w => Ideal.absNorm w.asIdeal) (fun w => c.toFun w.asIdeal) with h_loc_16118
  refine ⟨E₀, differentiable_finite_euler_product_1 _ _ _ hN, fun s hs => finite_euler_product_ne_zero_1 _ _ _ hN ha hs,
    finite_euler_product_bounded _ _ _ hN ha, finite_euler_product_bounded_below _ _ _ hN ha, fun s hs => ?_⟩
  have h1 := has_sum_prime_power_expansion T (fun w => Ideal.absNorm w.asIdeal)
    (fun w => c.toFun w.asIdeal) hN ha (s := s) (by linarith)
  rw [fixed_field_character_induction H ψ]
  convert prime_ideal_series_restrict (fun g => (fixed_field_character H ψ g : ℂ)) B (s := s)
    (t := deriv E₀ s / E₀ s) ?_ using 1
  · funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M
    · have h' : vj.1 ∈ B := h
      rw [if_pos h, if_pos h']
    · have h' : vj.1 ∉ B := h
      rw [if_neg h, if_neg h']
  have hinj : Function.Injective
      (fun cone_coordinate_coefficient : T × ℕ => ((cone_coordinate_coefficient.1 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))), cone_coordinate_coefficient.2)) := by
    rintro ⟨⟨w, hw⟩, j⟩ ⟨⟨w', hw'⟩, j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨w, j⟩ hx
    rw [if_neg]
    intro hw
    exact hx ⟨(⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩, j), rfl⟩
  · convert h1 using 1
    funext ⟨⟨w, hw⟩, j⟩
    have hw' : ∃ v ∈ B, Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (IntermediateField.fixedField H)))
        w.asIdeal = v.asIdeal := by
      have hw₁ := hw
      rw [hT, Set.Finite.mem_toFinset] at hw₁
      exact hw₁
    simp only [Function.comp]
    rw [if_pos hw', frobenius_power_eq_character_pow _ c hrc w (j + 1) (by omega)]

end padic_abelian_variety_condition

open padic_abelian_variety_condition in
theorem exists_bounded_euler_factor (hR : dirichlet_series_condition_1) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → ∑ σ, subgroup_character_value_1 H ψ σ * galois_series_1 σ s =
        -deriv (galois_series (subgroup_character_value_1 H ψ)) s - deriv E s / E s := by
  obtain ⟨E, hE, h_loc_1940, h_loc_3752, h_loc_1938, h_mem_2178⟩ := exists_half_plane_bounded_factor hR H ψ
  refine ⟨E, hE, h_loc_1940, h_loc_3752, h_loc_1938, fun s hs => ?_⟩
  have hsum := (frobenius_value_at_discriminant (subgroup_character_value_1 H ψ) hs).add (h_mem_2178 s hs)
  have h_loc_12449 : HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      frobenius_power_value (K := ℚ) (subgroup_character_value_1 H ψ) vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)))
      (∑ σ, subgroup_character_value_1 H ψ σ * galois_series_1 σ s + deriv E s / E s) := by
    convert hsum using 1
    funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M <;> simp [h]
  rw [(has_deriv_at_galois_series (subgroup_character_value_1 H ψ) hs).deriv, h_loc_12449.tsum_eq]
  ring

theorem galois_function_conjugation (σ τ : Gal(M/ℚ)) (s : ℂ) :
    galois_series_1 (τ * σ * τ⁻¹) s = galois_series_1 σ s := by
  unfold galois_series_1
  congr 1
  funext pj
  unfold dirichlet_term
  split_ifs with h
  · congr 3
    refine Finset.sum_bij' (fun c _ => τ⁻¹ * c * τ) (fun c _ => τ * c * τ⁻¹)
      (fun c hc => ?_) (fun c hc => ?_) (fun c _ => by group) (fun c _ => by group)
      (fun c _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have ten_101 : (τ⁻¹ * c * τ) ^ pj.2 = τ⁻¹ * c ^ pj.2 * τ := by
        simpa using conj_pow (a := τ⁻¹) (b := c) (i := pj.2)
      rw [ten_101, hc]
      group
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [conj_pow, hc]
    · rw [← padic_abelian_variety_condition.prime_weight_identity (τ⁻¹ * c * τ) τ]
      congr 1
      group
  · rfl

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
