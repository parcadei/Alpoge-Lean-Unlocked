module
public import P.UpperHalfPlanePoint_M88599
public import P.NumberFieldCondition_M73365
public import P.MapTorsionCoordinate_M89144
public import P.FinitePlaceOrderMap_M61091
public import P.FixesPointIffRepresentative_M98743
public import P.ModularTorsionCoordinatesNe_M90333

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma map_int_cast_mul {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma map_sl_mul_map_inv {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← map_int_cast_mul, mul_inv_cancel]
  simp

private lemma map_inv_mul_map_mod_prime {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← map_int_cast_mul, inv_mul_cancel]
  simp

private lemma valuation_le_one_of_is_integral_of_bounded {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, h_monic_31, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, h_monic_31.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma map_point_ne_zero {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma map_torsion_coordinate {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : torsion_action_compatible e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (torsion_point_coordinate e k a) = torsion_point_coordinate e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, map_point_ne_zero]
  fin_cases k <;>
    simp [torsion_point_coordinate, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem weierstrass_of_valuation_conditions
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_3778 : polynomial_evaluation_valuation_condition) (blo_104 : modular_value_eq_discriminant) (h_loc_3705 : number_field_dedekind_condition)
    (h_lt_508 : number_field_condition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (hj : v.valuation F (jInv_1 W) ≤ 1) {c : ℕ} (hc : c = 0 ∨ c = 1728) {g : SL(2, ℤ)}
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v')
    (h_loc_367 : complex_subfield_parameter_condition K p c)
    (hg : modular_point_valuation_condition ι w p (ternary_index c) P.τ (upper_half_plane_point c) g K v') {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : IsInertiaAt_1 w σ) (hM : torsion_action_compatible P.e σ M) :
    ∃ U : SL(2, ℤ), U • upper_half_plane_point c = upper_half_plane_point c ∧
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := ternary_index c with hk
  set τ₀ := upper_half_plane_point c with h_loc_6163
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set rational_matrix_algebra_extension_condition : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_ne_zero_631
  have h_loc_3294 : G * rational_matrix_algebra_extension_condition = 1 := map_sl_mul_map_inv g
  have h_loc_7205 : rational_matrix_algebra_extension_condition * G = 1 := map_inv_mul_map_mod_prime g
  have h_ne_zero_590 : ∀ b, b ≠ 0 → rational_matrix_algebra_extension_condition *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    have := congrArg (G *ᵥ ·) h
    simp only [mulVec_mulVec, h_loc_3294, one_mulVec, mulVec_zero] at this
    exact this
  have h_loc_11455 : ∀ b, modular_torsion_coordinate k p b (g • τ₀) = modular_torsion_coordinate k p (rational_matrix_algebra_extension_condition *ᵥ b) τ₀ := by
    intro b
    have h := h_mem_374 k p g (rational_matrix_algebra_extension_condition *ᵥ b) τ₀
    rwa [mulVec_mulVec, h_loc_3294, one_mulVec] at h
  have h_loc_19902 := map_torsion_coordinate hM k
  have h_lt_686 : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.emi_100
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have hι : ∀ a, a ≠ 0 → ι (torsion_point_coordinate P.e k a) = modular_torsion_coordinate k p a P.τ :=
    fun a ha => map_torsion_coordinate_1 hΔ P k ha
  have hint : ∀ b, b ≠ 0 → w.valuation L (torsion_point_coordinate P.e k b) ≤ 1 := by
    intro b hb
    obtain ⟨h₁, h₂, hle, hlt⟩ := hg b hb
    set x := torsion_point_coordinate P.e k b with hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have e : (⟨ι x, hK x⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + ⟨_, h₂⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hι b hb)
    have h1 : v' ⟨ι x, hK x⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    rw [ring_hom_ext_of_surjective_mod x hx0, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos] at h1
    unfold finite_place_order at h1
    rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx0),
      WithZero.exp_zero] at h1
    exact h1
  have h_loc_8553 : ∀ a, a ≠ 0 → ∀ (h₁ : modular_torsion_coordinate k p (M *ᵥ a) P.τ ∈ K) (h₂ : modular_torsion_coordinate k p a P.τ ∈ K),
      v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro a ha h₁ h₂
    set x := torsion_point_coordinate P.e k (M *ᵥ a) - torsion_point_coordinate P.e k a with hx
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι x, hK x⟩ :=
      Subtype.ext (by
        change _ - _ = ι x
        rw [hx, map_sub, hι a ha, hι _ (h_lt_686 a ha)])
    rw [e]
    by_cases hx0 : x = 0
    · have : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx0])
      rw [this, map_zero]
      exact zero_lt_one
    have hlt : w.valuation L x < 1 := by
      have := hσ _ (hint a ha)
      rwa [h_loc_19902] at this
    rw [ring_hom_ext_of_surjective_mod x hx0, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos]
    have height_cons_one_le_sum : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
    have hl : WithZero.log (w.valuation L x) < 0 := by
      rwa [WithZero.log_lt_iff_lt_exp height_cons_one_le_sum, WithZero.exp_zero]
    unfold finite_place_order
    omega
  have hcyc : ∀ z ∈ prime_complex_subring p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    have hle : prime_complex_subring p ≤ (v'.integer).map K.subtype := by
      rw [prime_complex_subring, Subring.closure_le, Set.singleton_subset_iff]
      have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
      have ten_101 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        simp
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one ten_101
      refine ⟨⟨ι (ζ ^ i), hK _⟩, ?_, by simp [hi]⟩
      have h1 : (⟨ι (ζ ^ i), hK _⟩ : K) ^ p = 1 := by
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have h2 : v' ⟨ι (ζ ^ i), hK _⟩ ^ p = 1 := by rw [← map_pow, h1, map_one]
      have h3 : v' ⟨ι (ζ ^ i), hK _⟩ ≤ 1 := by
        by_contra h
        push Not at h
        exact (one_lt_pow₀ h hp0).ne' h2
      exact (Valuation.mem_integer_iff _ _).2 h3
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (hle hz)
    exact ⟨y.2, hy⟩
  have h_loc_6545 : v' ((6 * p : ℕ) : K) = 1 := by
    have hx0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    have ho : finite_place_order w ((6 * p : ℕ) : L) = 0 := by
      have : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
        push_cast
        ring
      rw [this, finite_place_order_map hwv, h_le_5589, mul_zero]
    rw [e, ring_hom_ext_of_surjective_mod _ hx0, ho, neg_zero, zpow_zero]
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ special_linear_representatives c,
      rational_matrix_algebra_extension_condition *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (rational_matrix_algebra_extension_condition *ᵥ a) := by
    intro a ha
    by_contra eva_108
    push Not at eva_108
    obtain ⟨hne', m, hy⟩ := modular_torsion_coordinates_ne h_loc_3705 (h_ne_zero_590 a ha)
      (h_ne_zero_590 _ (h_lt_686 a ha)) eva_108
    obtain ⟨h₁, h₂, -, h_arg_1871⟩ := hg a ha
    obtain ⟨h₁', h₂', -, h_lt_625⟩ := hg (M *ᵥ a) (h_lt_686 a ha)
    rw [← h_loc_11455, ← h_loc_11455] at hne' hy
    set D : K := ⟨_, h₂'⟩ - ⟨_, h₂⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have h_loc_21799 : v' D < 1 := by
      have e : D = (⟨_, h₂'⟩ - ⟨_, h₁'⟩) + ((⟨_, h₁'⟩ - ⟨_, h₁⟩) + (⟨_, h₁⟩ - ⟨_, h₂⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (h_loc_8553 a ha h₁' h₁) h_arg_1871)
      rw [Valuation.map_sub_swap]
      exact h_lt_625
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have h_exists_169 : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (modular_torsion_coordinate k p (M *ᵥ a) (g • τ₀) - modular_torsion_coordinate k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have h_loc_16465 : v' Y ≤ 1 := by
      have := valuation_le_one_of_is_integral_of_bounded v' hcyc Y.2 (by rw [h_exists_169]; exact hy)
      exact this
    have h_loc_5800 : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have com_102 := congrArg v' h_loc_5800
    rw [map_mul, map_pow, h_loc_6545, one_pow] at com_102
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left h_loc_16465 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne com_102
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * rational_matrix_algebra_extension_condition := by
    intro U
    rw [map_int_cast_mul, map_int_cast_mul]
  set μ := (special_linear_representatives c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (card_special_linear_representatives_le_six c)
  obtain ⟨U', h_arg_1213, hMU⟩ := h_loc_3778 p μ M 1 (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (one_mem_special_linear_representatives c), by simp [ha]⟩
    · obtain ⟨U, hU, h_mem_1629⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← h_mem_1629, mulVec_mulVec, h_loc_3294,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h_arg_1213
  exact ⟨U, (fixes_point_iff_representative c U).2 hU, by rw [hMU, Matrix.mul_one]⟩

end Corollaries_1
