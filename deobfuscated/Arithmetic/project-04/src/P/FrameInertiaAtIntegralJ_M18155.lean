module
public import P.MatrixFactor_M98314
public import P.FinitePlaceValuationNatCastLeOne_M21746
public import P.FrameDetNeZero_M22491
import P.UpperHalfPlaneValueNeZero_M43155
import P.ExistsFiniteTorsionPairWitness_M75733
import P.ValuationConditionOfDedekind_M17096
import P.ValuationPolynomialPropertyHolds_M60395
import P.DedekindFieldConditionHolds_M22354
import P.ModularValuationEstimates_M29293
import P.ModularValuationConditionHolds_M09011

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_arg_3963

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
  {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {minimal_polynomial_matrix_identity : L} {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

private lemma representative_pow_six_eq_sign {c : ℕ} {U : SL(2, ℤ)}
    (hU : U ∈ special_linear_representatives c) : U ^ 6 = 1 ∨ U ^ 6 = -1 := by
  unfold special_linear_representatives at hU
  split_ifs at hU <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hU <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Fact p.Prime] in
private lemma minimal_polynomial_discriminant_identity (h_loc_15451 : ι minimal_polynomial_matrix_identity = modular_discriminant τ) (hξ : ∀ k b, ι (ξ k b) = modular_torsion_coordinate k p b τ)
    (hj : modular_discriminant τ ≠ 0) (hj1 : modular_discriminant τ - 1728 ≠ 0) (a b : Fin 2 → ZMod p) :
    ι ((ξ 0 a - ξ 0 b) ^ 12 / (minimal_polynomial_matrix_identity ^ 4 * (minimal_polynomial_matrix_identity - 1728) ^ 6)) = residue_pair_modular_value p a b τ := by
  have hD := upper_half_plane_value_ne_zero_1 τ
  have blo_104 : modular_discriminant τ = upper_half_plane_function τ ^ 3 / upper_half_plane_value τ := (modular_valuation_and_polynomial_conditions.2.2.2 τ).symm
  have hJ1 : modular_discriminant τ - 1728 = upper_half_plane_function_1 τ ^ 2 / upper_half_plane_value τ := by
    rw [blo_104, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [upper_half_plane_value]
    ring
  have h4 : upper_half_plane_function τ ≠ 0 := by
    intro h
    apply hj
    rw [blo_104, h]
    simp
  have abv_100 : upper_half_plane_function_1 τ ≠ 0 := by
    intro h
    apply hj1
    rw [hJ1, h]
    simp
  rw [map_div₀, map_pow, map_sub, hξ, hξ, map_mul, map_pow, map_pow, map_sub, h_loc_15451, map_ofNat, hJ1,
    blo_104]
  simp only [modular_torsion_coordinate, residue_pair_modular_value]
  field_simp

private lemma torsion_coordinate_galois_compatibility (hζ : IsPrimitiveRoot ζ p) (h_le_5332 : finite_place_order w (6 * p : L) = 0)
    (h_loc_15451 : ι minimal_polynomial_matrix_identity = modular_discriminant τ) (hj0 : w.valuation L minimal_polynomial_matrix_identity = 1) (hj1 : w.valuation L (minimal_polynomial_matrix_identity - 1728) = 1)
    (hξ : ∀ k b, ι (ξ k b) = modular_torsion_coordinate k p b τ) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_loc_19902 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) (a : Fin 2 → ZMod p) : M *ᵥ a = a ∨ M *ᵥ a = -a := by
  rcases eq_or_ne a 0 with rfl | ha
  · left
    simp
  by_contra eva_108
  push Not at eva_108
  set b := M *ᵥ a with hb
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := hM a ha
  have h_loc_17970 := (valuation_small_numerals_and_prime w (Fact.out : p.Prime).ne_zero h_le_5332).2.2
  have h_loc_132 : minimal_polynomial_matrix_identity ≠ 0 := by
    rintro rfl
    simp at hj0
  have h_ne_zero_431 : minimal_polynomial_matrix_identity - 1728 ≠ 0 := by
    intro h
    rw [h] at hj1
    simp at hj1
  have hj : modular_discriminant τ ≠ 0 := by
    rw [← h_loc_15451]
    exact (map_ne_zero ι).2 h_loc_132
  have h_lt_759 : modular_discriminant τ - 1728 ≠ 0 := by
    rw [← h_loc_15451, ← map_ofNat ι 1728, ← map_sub]
    exact (map_ne_zero ι).2 h_ne_zero_431
  have hden : w.valuation L (minimal_polynomial_matrix_identity ^ 4 * (minimal_polynomial_matrix_identity - 1728) ^ 6) = 1 := by
    rw [map_mul, map_pow, map_pow, hj0, hj1]
    simp
  set u : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L :=
    fun x => (ξ 0 x.1 - ξ 0 x.2) ^ 12 / (minimal_polynomial_matrix_identity ^ 4 * (minimal_polynomial_matrix_identity - 1728) ^ 6) with hu
  have com_102 : ∀ x, w.valuation L (u x) = w.valuation L (ξ 0 x.1 - ξ 0 x.2) ^ 12 := by
    intro x
    simp only [hu]
    rw [map_div₀, hden, div_one, map_pow]
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (u x) ≤ 1 := by
    intro x h₁ h₂
    have i₁ := modular_torsion_coordinate_comparison hζ h_le_5332 h_loc_15451 hj0.le hξ 0 h₁
    have i₂ := modular_torsion_coordinate_comparison hζ h_le_5332 h_loc_15451 hj0.le hξ 0 h₂
    rw [com_102]
    exact pow_le_one' ((Valuation.map_sub _ _ _).trans (max_le i₁ i₂)) _
  obtain ⟨s, k, m, c, y, hbs, hk, hs, -, hy, h_mem_2362, height_bound_prod⟩ :=
    exists_finite_torsion_pair_witness (valuation_condition_of_dedekind dedekind_field_condition_holds)
      modular_valuation_condition_holds p b a analytic_polynomial_condition_of_special_linear ha eva_108.1 eva_108.2
  obtain ⟨y', h_loc_16614, rfl⟩ :=
    Subring.mem_map.1 (prime_complex_subring_le_map_integer (ι := ι) (w := w) hζ hy)
  have h_le_2570 : w.valuation L y' ≤ 1 := h_loc_16614
  set U : L := (∏ x ∈ s, (p : L) ^ 24 * u x) ^ k with hU
  have h_loc_5831 : ι U = c := by
    rw [← height_bound_prod τ, hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (minimal_polynomial_discriminant_identity h_loc_15451 hξ hj h_lt_759 x.1 x.2)
  have hUy : U * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, h_loc_5831, h_mem_2362, map_pow, map_natCast])
  have has_independent_restrictions : 1 ≤ w.valuation L U := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) hUy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, h_loc_17970, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_le_2570).ne h
  have hvU : w.valuation L U = (∏ x ∈ s, w.valuation L (u x)) ^ k := by
    rw [hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, h_loc_17970, one_pow, one_mul]
  have hunit : w.valuation L (u (b, a)) = 1 := by
    refine le_antisymm (hint (b, a) analytic_polynomial_condition_of_special_linear ha) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w.valuation L (u x) < 1 := by
      rw [← Finset.mul_prod_erase s _ hbs]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvU] at h
    exact absurd has_independent_restrictions (not_le.2 h)
  have hsep : w.valuation L (ξ 0 b - ξ 0 a) = 1 := by
    rw [com_102] at hunit
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 hunit
  have h_loc_8553 := hσ _ (modular_torsion_coordinate_comparison hζ h_le_5332 h_loc_15451 hj0.le hξ 0 ha)
  rw [h_loc_19902, hsep] at h_loc_8553
  exact lt_irrefl _ h_loc_8553

end h_arg_3963

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem frame_inertia_at_integral_j (f : Frame W p L) (hp : 1000 ≤ p) (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L)
    (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (hw : finite_place_order w (6 * p : L) = 0)
    (h_loc_11716 : 0 ≤ finite_place_order w (a (jInv_1 W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) :
    is_scalar_matrix (f.S s a ^ 6) := by
  have h_le_1056 : 7 ≤ p := by omega
  set M := f.S s a with h_arg_5284
  set minimal_polynomial_matrix_identity := a (jInv_1 W) with h_loc_132
  have h_loc_15451 : f.ι minimal_polynomial_matrix_identity = modular_discriminant (f.τ a) := f.invariant a
  have h_loc_19902 : ∀ k b, (s : L →+* L) (f.ξ a k b) = f.ξ a k (M *ᵥ b) := fun k b => by
    have h := f.rep_apply_of_differential_action s a k b
    rw [hsa] at h
    exact h
  have hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0 := fun b hb h0 => by
    apply hb
    have := congrArg (M.adjugate *ᵥ ·) h0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (frame_det_ne_zero f s a)
  have h_le_2640 : w.valuation L minimal_polynomial_matrix_identity ≤ 1 := by
    unfold finite_place_order at h_loc_11716
    by_cases h0 : w.valuation L minimal_polynomial_matrix_identity = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at h_loc_11716
      exact h_loc_11716
  have h_mem_2305 : ∀ g U : SL(2, ℤ), U ^ 6 = 1 ∨ U ^ 6 = -1 →
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) → is_scalar_matrix (M ^ 6) := by
    intro g U h_loc_25030 hMU
    have is_unit_of_matrix_base_change : ∀ X : SL(2, ℤ), (X.1.map ((↑) : ℤ → ZMod p)) ^ 6 = (X ^ 6).1.map (↑) := fun X => by
      rw [Matrix.SpecialLinearGroup.coe_pow]
      exact (map_pow (Int.castRingHom (ZMod p)).mapMatrix X.1 6).symm
    rw [hMU, is_unit_of_matrix_base_change, conj_pow]
    rcases h_loc_25030 with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · have e : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        exact (map_neg (Int.castRingHom (ZMod p)).mapMatrix 1).trans (by rw [map_one])
      exact ⟨-1, by rw [h, mul_neg, mul_one, neg_mul, mul_inv_cancel, e]; simp⟩
  by_cases h0 : w.valuation L minimal_polynomial_matrix_identity < 1
  · obtain ⟨g, U, hU, hMU⟩ := exceptional_j_valuation_bound h_le_1056 f.root hw h_loc_15451 (f.map_torsion_coordinate_2 a)
      (c := 0) (Or.inl rfl) (by simpa using h0) hs h_loc_19902 hM
    exact h_mem_2305 g U (representative_pow_six_eq_sign hU) hMU
  by_cases h1 : w.valuation L (minimal_polynomial_matrix_identity - 1728) < 1
  · obtain ⟨g, U, hU, hMU⟩ := exceptional_j_valuation_bound h_le_1056 f.root hw h_loc_15451 (f.map_torsion_coordinate_2 a)
      (c := 1728) (Or.inr rfl) (by simpa using h1) hs h_loc_19902 hM
    exact h_mem_2305 g U (representative_pow_six_eq_sign hU) hMU
  have hj0 : w.valuation L minimal_polynomial_matrix_identity = 1 := le_antisymm h_le_2640 (not_lt.1 h0)
  have h1728 : w.valuation L (1728 : L) ≤ 1 := by
    have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
      simpa using w.valuation_le_one (K := L) (n : 𝓞 L)
    exact_mod_cast hn 1728
  have hj1 : w.valuation L (minimal_polynomial_matrix_identity - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le h_le_2640 h1728)) (not_lt.1 h1)
  have projection_intertwines_matrix := torsion_coordinate_galois_compatibility f.root hw h_loc_15451 hj0 hj1 (f.map_torsion_coordinate_2 a) hs h_loc_19902 hM
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := valuation_polynomial_property_holds p {1, -1} M 1 h_le_1056 hμ fun b => by
    rcases projection_intertwines_matrix b with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, by rw [hMU, hU]; simp⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨1, by rw [hMU]; norm_num⟩

end Corollaries_1.SubspaceDegree
