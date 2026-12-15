import P.AdmissibleHeightIndexOfAdaptedBasis_M21329

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety
open AbcStatement_1 (tower_1)

namespace valuation_growth_reduction

theorem exceptional_mono_1 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem one_add_sum_pos_and_ge (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := L)).le)

theorem is_transcendence_basis_of_independent {K ι : Type} [Field K] [CharZero K] {τ : ι → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, Alg_102 g τ f) :
    IsTranscendenceBasis ℚ τ := by
  refine hτ.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f => ?_⟩
  obtain ⟨g, H, hH, -, hz⟩ := h f
  by_contra hf
  have hi := (hτ.option_iff_transcendental f).2 hf
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hi (by rw [MvPolynomial.aeval_map_algebraMap, hz, map_zero])
  exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    (by rw [h0, map_zero]))

theorem independent_germ_family_bound {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}
    (𝒜 : V.PolynomialReconstructionConditions q s) : V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

theorem formal_series_relation_on_chart {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}
    (𝒜 : V.PolynomialReconstructionConditions q s) {x : V.X} {i : Fin (q + 1)} (hx : x ∈ (𝒜.U i).1) (j : Fin s) :
    formal_series_relation x (𝒜.t i j) :=
  (𝒜.exists_derivation_test_family i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem factorial_pow_dvd_factorial_mul (m : ℕ) : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul_right (factorial_pow_dvd_factorial_mul m k) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem local_height_dvd_factorial_bound {S M : ℕ} (h : S * 2 ^ S ≤ M) :
    ((local_log_height 1 S : ℕ+) : ℕ) ∣ ((counting_profile_condition_factorial M : ℕ+) : ℕ) := by
  rw [local_log_height, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
  exact (factorial_pow_dvd_factorial_mul _ S).trans (Nat.factorial_dvd_factorial h)

theorem place_bound_mono_of_dvd_1 (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
    {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => N'.ne_zero (by rw [hc, h₀, mul_zero])
  have hN : N' = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem add_two_le_two_pow {y : ℕ} (hy : 2 ≤ y) : y + 2 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

theorem genus_bound_le_double_exponential (g : ℕ) :
    g + 1 + submodule_dimension_bound_of_span (g + 1) 5 + 1 ≤ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5) := by
  have hc : submodule_dimension_bound_of_span (g + 1) 5 = 10 ^ 15 * (g + 2) ^ 5 := by simp only [submodule_dimension_bound_of_span]; ring
  have h₁ : (g + 2) ^ 5 ≤ 32 * (g + 1) ^ 5 :=
    calc (g + 2) ^ 5 ≤ (2 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (g + 1) ^ 5 := by ring
  have h₂ : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  set y := 10 ^ 16 * (g + 1) ^ 5 with hy
  have h₃ : g + 1 + submodule_dimension_bound_of_span (g + 1) 5 + 1 ≤ 4 * y := by
    rw [hc, hy]; nlinarith
  have h₄ : 2 ≤ y := by
    rw [hy]; nlinarith
  have h₅ : 4 * y < 2 ^ (y + 2) :=
    calc 4 * y < 4 * 2 ^ y := by have := Nat.lt_two_pow_self (n := y); omega
      _ = 2 ^ (y + 2) := by rw [pow_add]; norm_num [mul_comm]
  exact h₃.trans (h₅.le.trans (Nat.pow_le_pow_right (by norm_num) (add_two_le_two_pow h₄)))

theorem genus_size_le (g : ℕ) :
    size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5) * 2 ^ size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5) ≤ vojta_parameter_bound g := by
  set m := g + 1 + submodule_dimension_bound_of_span (g + 1) 5
  have hm := genus_bound_le_double_exponential g
  have h₁ : size m * 2 ^ size m ≤ 2 ^ (2 * size m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := size m)).le
  have h₂ : 2 * size m ≤ 2 ^ 2 ^ (m + 1) := by
    have h := Nat.one_le_two_pow (n := m)
    calc 2 * size m = 2 ^ (2 ^ m + 1) := by rw [size, pow_succ']
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
  have h₃ : size m * 2 ^ size m ≤ 2 ^ 2 ^ 2 ^ (m + 1) :=
    h₁.trans (Nat.pow_le_pow_right (by norm_num) h₂)
  refine h₃.trans ?_
  change _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) hm))

end valuation_growth_reduction

open valuation_growth_reduction in
theorem number_field_polynomial_principle_2 : valuation_growth_reduction := by
  intro hL hD hP hA hB g k _ _ V q s 𝒜 hsize F _ _ _ P h_loc_16544
  obtain ⟨z, h_loc_3506, h_analytic_18, hloc, h_loc_19293⟩ := hP k V F P
  obtain ⟨hτ, aev_100, has_deriv_at_radial_eval⟩ := hD k V 𝒜.τ 𝒜.independent
  have hreg : ∀ i j, 𝒜.t i j ∈ z.A := fun i j => (h_analytic_18 _).2 (formal_series_relation_on_chart 𝒜 (h_loc_16544 i) j)
  let 𝒢 : Germ F :=
    { K := V.K
      s := V.dim
      T := 𝒜.τ
      basis := is_transcendence_basis_of_independent 𝒜.independent hτ
      D := fun i => aev_100 i
      dual := fun i j => by
        rw [has_deriv_at_radial_eval]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      z := z
      isLocal := hloc
      exists_valuation_extension_adjoin := h_loc_19293
      mem := fun i => hreg 0 (𝒜.base i) }
  have hdim : V.dim ≤ s := independent_germ_family_bound 𝒜
  have hqs : q + s ≤ g := hsize.1
  have hS := genus_size_le g
  have log_height_le_of_size_bound : size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5) ≤ vojta_parameter_bound g :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hS
  by_cases hR : 𝒢.ArithmeticScaleConditions (g + 1) 2 (g + 1) 1
  · right
    intro w i h_loc_2824 j
    have h_loc_17504 : ∀ i j, 𝒢.EquivariantDomainMap 2 (g + 1) (𝒜.t i j) := fun i j => by
      obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hsize.2 i j
      have hg : g ≤ size (g + 1) := (Nat.le_succ g).trans (one_add_sum_pos_and_ge _)
      exact ⟨hreg i j, H, hH,
        ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩
    obtain ⟨i₀, hi₀⟩ := hB F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t hR (by omega)
      (fun i j => ⟨𝒜.ne_zero i j, h_loc_17504 i j⟩) (hA k V q s 𝒜 aev_100 has_deriv_at_radial_eval).1 w
    have hB₁ : 1 ≤ w.bound (local_log_height 1 (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5))) := ((hL F).2.1 w _ 1).1
    refine (h_loc_2824.2 i₀ (h_loc_16544 i₀) _ hB₁ (fun j => ?_) j).trans
      (place_bound_mono_of_dvd_1 hL w (local_height_dvd_factorial_bound hS))
    rw [← h_loc_3506]
    exact hi₀ j
  · left
    have hex : ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧
        exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition 2 (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 1)) H ∧
          MvPolynomial.aeval (z.val ∘ 𝒜.τ) H = 0 := by
      by_contra eva_108
      push Not at eva_108
      exact hR ⟨show V.dim ≤ g + 1 by omega, le_rfl, le_rfl, fun H h₀ hs => eva_108 H h₀ hs⟩
    obtain ⟨H, h₀, ⟨hd, hc⟩, hz⟩ := hex
    have hle : size (g + 1 + submodule_dimension_bound_of_span (g + 1) 1) ≤ vojta_parameter_bound g :=
      (polynomial_size_bounds_mono_2 (by
        have : submodule_dimension_bound_of_span (g + 1) 1 ≤ submodule_dimension_bound_of_span (g + 1) 5 := by
          unfold submodule_dimension_bound_of_span; exact Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)).trans log_height_le_of_size_bound
    refine exceptional_mono_1 hle ⟨H, h₀, ⟨hd, hc⟩, ?_⟩
    rw [← h_loc_3506]
    exact hz

end w_arith.V.number_field_polynomial_2
