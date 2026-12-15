module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
public import P.ArithmeticDescentCondition_M28911
public import P.FinitePlaceOrderMap_M61091
public import P.UpperHalfPlanePoint_M88599
public import P.ValuationMapEqOneOfEqOne_M43539
public import P.FinitePlaceValuationNatCastLeOne_M73689
public import P.MapIntCastMul_M90834
public import P.StabilizerTraceCases_M16964
public import P.ResidueMatrixIdentity_M66689
public import P.FinitePlaceValuationNatCastLeOne_M26679
public import P.ExistsFiniteAlgebraicExceptionalSet_M11253

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma valuation_le_one_of_order_nonneg {K : Type} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {x : K} (h : 0 ≤ finite_place_order v x) : v.valuation K x ≤ 1 := by
  have h' : WithZero.log (v.valuation K x) ≤ 0 := by
    unfold finite_place_order at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

lemma trace_reduced_conjugate (g U : SL(2, ℤ)) :
    ((g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)).trace = (U.1.trace : ZMod p) := by
  have h : (g * U * g⁻¹).1.trace = U.1.trace := by
    have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, Matrix.trace_mul_cycle, hg,
      Matrix.one_mul]
  rw [← h, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

lemma nonscalar_of_reduced_conjugate_nonscalar {g U : SL(2, ℤ)}
    (h : ∀ s : ZMod p, (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1) : ∀ s : ℤ, U.1 ≠ s • 1 := by
  intro s hs
  apply h s
  have e : (g * U * g⁻¹).1 = s • 1 := by
    have hg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, hs, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hg]
  ext i j
  rw [Matrix.map_apply, e]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

lemma weierstrass_local_field_estimate
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (analytic_compatibility_1 : modular_torsion_square_and_cube) (h_loc_8291 : torsion_separation_and_pair_fourier_expansions)
    (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (blo_104 : modular_value_eq_discriminant)
    (h_loc_3705 : number_field_dedekind_condition) (h_lt_508 : number_field_condition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (hj : v.valuation F (jInv_1 W) ≤ 1) {σ : L ≃ₐ[F] L} {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hσ : IsInertiaAt_1 w σ) (hM : torsion_action_compatible P.e σ M) (hns : ∀ s : ZMod p, M ≠ s • 1) :
    ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ v.valuation F (jInv_1 W - c) < 1 := by
  by_contra eva_108
  push Not at eva_108
  have h0 := eva_108 0 (Or.inl rfl)
  have h1728 := eva_108 1728 (Or.inr rfl)
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat] at h0 h1728
  obtain ⟨s, hs⟩ := weierstrass_valuation_estimate h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 h_loc_3705 h_lt_508 hΔ hp hζ
    P hwv h_le_5589 hj (not_lt.2 h0) (not_lt.2 h1728) hσ hM
  exact hns s hs

lemma exists_complex_valuation_extension (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_lt_508 : number_field_condition) (blo_104 : modular_value_eq_discriminant)
    (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), extends_prime_valuation ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → complex_subfield_parameter_condition K p c := by
  obtain ⟨S₀, h_loc_5334, h_arg_7971, h_arg_141⟩ :=
    exists_finite_algebraic_exceptional_set h_mem_374 h_le_3977 h_loc_8291 h_loc_8905 h_lt_508 blo_104 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, h_arg_8571, h_measurable_50⟩ :=
    exists_finite_algebraic_exceptional_set h_mem_374 h_le_3977 h_loc_8291 h_loc_8905 h_lt_508 blo_104 p (c := 1728) (Or.inr rfl)
  have h_lt_1192 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [h_arg_7971 s hs, h_arg_8571 s hs]
  obtain ⟨K, hK, v', hSK, ring_hom_ext_of_surjective_mod⟩ := exists_subfield_extending_valuation ι w (S₀ ∪ S₁) (h_loc_5334.union hS₁) h_lt_1192
  refine ⟨K, hK, v', ring_hom_ext_of_surjective_mod, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (h_arg_141 γ k a b).1), hSK (Set.mem_union_left _ (h_arg_141 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (h_measurable_50 γ k a b).1),
      hSK (Set.mem_union_right _ (h_measurable_50 γ k a b).2)⟩

theorem symplectic_valuation_weierstrass_bound
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_subset_63 : polynomial_valuation_principle) (h_loc_3705 : number_field_dedekind_condition)
    (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    (h_arg_9329 : arithmetic_descent_condition_2) (h_arg_2602 : number_field_bound_condition)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_loc_5479 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (h_le_1238 : 100 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : WeierstrassLevelStructure F L W₁ p ι ζ)
    (P₂ : WeierstrassLevelStructure F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (h_lt_505 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (h₁ : 0 ≤ finite_place_order v (jInv_1 W₁)) (h₂ : 0 ≤ finite_place_order v (jInv_1 W₂))
    (h_loc_12924 : local_invariant_condition_1 v (jInv_1 W₁) ∨ local_invariant_condition_1 v (jInv_1 W₂))
    (h_loc_2985 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt_1 w σ ∧
      torsion_action_compatible P₁.e σ M₁ ∧ torsion_action_compatible P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      matrix_pair_compatible ψ M₁ M₂)
    (hτ : P₁.τ = P₂.τ ∨ ∀ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
      torsion_action_compatible P₁.e σ M₁ → torsion_action_compatible P₂.e σ M₂ → ψ * M₁ = M₂ * ψ) :
    local_weierstrass_bound p A N ρ (algebraMap F L (jInv_1 W₁)) (algebraMap F L (jInv_1 W₂)) w
      (prime_ideal_index_1 (F := F) w * prime_height_constant p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hcomp⟩ := h_loc_2985
  have hv₁ := valuation_le_one_of_order_nonneg h₁
  have hv₂ := valuation_le_one_of_order_nonneg h₂
  have h_ne_zero_999 : ψ.det ≠ 0 := hψ ▸ ht
  have dif_105 : IsUnit ψ.det := isUnit_iff_ne_zero.2 h_ne_zero_999
  have h_integrable_36 : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).2 dif_105
  have h_loc_7731 : ∀ s : ZMod p, M₂ ≠ s • 1 := by
    intro s hs
    rcases hcomp with h | ⟨h, -⟩
    · apply hns s
      refine h_integrable_36.mul_left_cancel ?_
      rw [h, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · exact hns s (h.trans hs)
  have trace_bound_of_entry_bounds : M₁.trace = M₂.trace := by
    rcases hcomp with h | ⟨h, -⟩
    · have e : M₂ = ψ * M₁ * ψ⁻¹ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ dif_105, Matrix.mul_one]
      rw [e, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ dif_105, Matrix.one_mul]
    · rw [h]
  have hp : 37 ≤ p := by omega
  obtain ⟨c₁, hc₁, h_arg_9696⟩ := weierstrass_local_field_estimate h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 h_loc_3705 h_lt_508 hΔ₁ hp hζ
    P₁ hwv h_le_5589 hv₁ hσ hM₁ hns
  obtain ⟨c₂, hc₂, h_arg_5493⟩ := weierstrass_local_field_estimate h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 h_loc_3705 h_lt_508 h_loc_5479 hp hζ
    P₂ hwv h_le_5589 hv₂ hσ hM₂ h_loc_7731
  obtain ⟨K, hK, v', ring_hom_ext_of_surjective_mod, h_loc_367⟩ :=
    exists_complex_valuation_extension h_mem_374 h_le_3977 h_loc_8291 h_loc_8905 h_lt_508 blo_104 ι w p
  obtain ⟨g₁, hm₁⟩ := weierstrass_valuation_of_discriminant_ne_zero h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_mem_1851 blo_104 h_loc_3705 h_lt_508 hΔ₁ hp hζ P₁ hwv h_le_5589
    hc₁ h_arg_9696 K hK v' ring_hom_ext_of_surjective_mod (h_loc_367 c₁ hc₁)
  obtain ⟨g₂', h_arg_7561⟩ := weierstrass_valuation_of_discriminant_ne_zero h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_mem_1851 blo_104 h_loc_3705 h_lt_508 h_loc_5479 hp hζ P₂ hwv h_le_5589
    hc₂ h_arg_5493 K hK v' ring_hom_ext_of_surjective_mod (h_loc_367 c₂ hc₂)
  obtain ⟨U₁, hU₁, h_arg_6875⟩ := weierstrass_of_valuation_conditions h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_3778 blo_104 h_loc_3705 h_lt_508
    hΔ₁ hp hζ P₁ hwv h_le_5589 hv₁ hc₁ K hK v' ring_hom_ext_of_surjective_mod (h_loc_367 c₁ hc₁) hm₁ hσ hM₁
  obtain ⟨h_arg_10217, h_arg_11503, h_arg_5822⟩ := weierstrass_of_valuation_conditions h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_3778 blo_104 h_loc_3705 h_lt_508
    h_loc_5479 hp hζ P₂ hwv h_le_5589 hv₂ hc₂ K hK v' ring_hom_ext_of_surjective_mod (h_loc_367 c₂ hc₂) h_arg_7561 hσ hM₂
  have hc : c₁ = c₂ := by
    have e : ((U₁.1.trace : ℤ) : ZMod p) = ((h_arg_10217.1.trace : ℤ) : ZMod p) := by
      rw [← trace_reduced_conjugate g₁ U₁, ← trace_reduced_conjugate g₂' h_arg_10217, ← h_arg_6875, ← h_arg_5822, trace_bound_of_entry_bounds]
    have t₁ := stabilizer_trace_cases c₁ U₁ hU₁ (nonscalar_of_reduced_conjugate_nonscalar (h_arg_6875 ▸ hns))
    have t₂ := stabilizer_trace_cases c₂ h_arg_10217 h_arg_11503 (nonscalar_of_reduced_conjugate_nonscalar (h_arg_5822 ▸ h_loc_7731))
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · rfl
    · rcases t₁.1 rfl with h | h <;> rw [h, t₂.2 (by norm_num)] at e <;> simp at e
    · rcases t₂.1 rfl with h | h <;> rw [h, t₁.2 (by norm_num)] at e <;> simp at e
    · rfl
  subst hc
  obtain ⟨g₂, hm₂, hg⟩ : ∃ g₂ : SL(2, ℤ),
      modular_point_valuation_condition ι w p (ternary_index c₁) P₂.τ (upper_half_plane_point c₁) g₂ K v' ∧
        (ψ * M₁ = M₂ * ψ ∨ g₁ = g₂) := by
    rcases hτ with h | h
    · exact ⟨g₁, h ▸ hm₁, Or.inr rfl⟩
    · exact ⟨g₂', h_arg_7561, Or.inl (h σ M₁ M₂ hM₁ hM₂)⟩
  obtain ⟨U₂, hU₂, h_arg_1419⟩ := weierstrass_of_valuation_conditions h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_3778 blo_104 h_loc_3705 h_lt_508
    h_loc_5479 hp hζ P₂ hwv h_le_5589 hv₂ hc₁ K hK v' ring_hom_ext_of_surjective_mod (h_loc_367 c₁ hc₁) hm₂ hσ hM₂
  obtain ⟨s, hcard, hs⟩ := residue_matrix_identity h_arg_9329 h_arg_2602 h_le_1238 c₁ hU₁ hU₂ h_ne_zero_999
    (by rw [← h_arg_6875]; exact hns) (by rw [← h_arg_6875, ← h_arg_1419]; exact hcomp)
    (by rw [← h_arg_6875, ← h_arg_1419]; exact hg)
  have h_loc_4271 := modular_relation_of_valuation_principles h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_subset_63 h_loc_3705 h_lt_508 h_le_3344
    hΔ₁ h_loc_5479 hp hζ P₁ P₂ hR ψ hψ ρ hρ h_lt_505 hwv h_le_5589 hc₁ h_arg_9696 h_arg_5493 K hK v' ring_hom_ext_of_surjective_mod (h_loc_367 c₁ hc₁) hm₁ hm₂
    (hR.order ψ _ _ s hψ hs)
  replace h_loc_4271 := (div_le_div_of_nonneg_left (b := 3) (by positivity) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)).trans h_loc_4271
  push_cast at h_loc_4271
  have hb : ∀ j : F, 0 ≤ finite_place_order v j → min 0 (finite_place_order w (algebraMap F L j) : ℝ) = 0 := by
    intro j hj
    rw [finite_place_order_map hwv]
    have : (0 : ℤ) ≤ prime_ideal_index_1 (F := F) w * finite_place_order v j := mul_nonneg (by positivity) hj
    exact min_eq_left (by exact_mod_cast this)
  unfold local_weierstrass_bound local_invariant_bound_1 prime_height_constant
  rw [hb _ h₁, hb _ h₂, ← hcard]
  have e : (N : ℝ) * (prime_ideal_index_1 (F := F) w * ((s.card : ℝ) / 3)) =
      (N * s.card * prime_ideal_index_1 (F := F) w : ℝ) / 3 := by ring
  linarith

end Corollaries_1
