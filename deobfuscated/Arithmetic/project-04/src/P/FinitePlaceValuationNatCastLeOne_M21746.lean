module
public import P.MulVecNeZeroOfLeftInverse_M34104
public import P.ExistsFiniteAlgebraicExceptionalSet_M11253
public import P.ModularTorsionCoordinatesNe_M90333
public import P.FixesPointIffRepresentative_M98743
import P.ModularTorsionValueSmul_M34984
import P.HasSeriesCongr_M37368
import P.MemMapRangeIffCoeffMem_M43686
import P.ValuationConditionOfDedekind_M17096
import P.ValuationPolynomialPropertyHolds_M60395
import P.DedekindFieldConditionHolds_M22354
import P.ModularValuationEstimates_M29293
import P.ModularValuationConditionHolds_M09011
import P.ModularDiscriminantRhoEqZero_M94054
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section WittCoordinateRelations

private theorem valuation_condition_holds_2 : valuation_condition :=
  valuation_condition_of_dedekind dedekind_field_condition_holds

private theorem modular_polynomial_condition_7 : modular_value_eq_discriminant := modular_valuation_and_polynomial_conditions.2.2.2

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

private lemma modular_action_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ b ≠ 0 := by
  intro h
  apply hb
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, map_inv_mul_map_mod_prime, one_mulVec, mulVec_zero] using this

private lemma torsion_coordinate_smul (k : Fin 3) {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 2 → ZMod p) (τ : ℍ) :
    modular_torsion_coordinate k p b (g • τ) = modular_torsion_coordinate k p ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ := by
  have h := modular_valuation_condition_holds_1 k p g ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ
  rwa [mulVec_mulVec, map_sl_mul_map_inv, one_mulVec] at h

end WittCoordinateRelations

section h_arg_10255

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma order_nonneg_iff_valuation_le_one_2 (x : L) : 0 ≤ finite_place_order w x ↔ w.valuation L x ≤ 1 := by
  unfold finite_place_order
  by_cases hx : w.valuation L x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma order_pos_iff_valuation_lt_one {x : L} (hx : x ≠ 0) : 0 < finite_place_order w x ↔ w.valuation L x < 1 := by
  have eva_108 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold finite_place_order
  rw [neg_pos, WithZero.log_lt_iff_lt_exp eva_108, WithZero.exp_zero]

private lemma right_eq_one_of_mul_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma finite_place_valuation_nat_cast_le_one (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (n : 𝓞 L)

theorem valuation_small_numerals_and_prime {p : ℕ} (hp : p ≠ 0) (h_le_5332 : finite_place_order w (6 * p : L) = 0) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have eva_108 : w.valuation L (6 * p : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp))
  have abv_100 : w.valuation L (6 * p : L) = 1 := by
    unfold finite_place_order at h_le_5332
    rw [← WithZero.exp_log eva_108, neg_eq_zero.1 h_le_5332, WithZero.exp_zero]
  have h2 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast finite_place_valuation_nat_cast_le_one w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast finite_place_valuation_nat_cast_le_one w 3
  have h_loc_11285 : w.valuation L (3 * p : L) ≤ 1 := by exact_mod_cast finite_place_valuation_nat_cast_le_one w (3 * p)
  have h2' : w.valuation L (2 : L) = 1 :=
    right_eq_one_of_mul_eq_one h2 h_loc_11285 (by rw [← map_mul, show (2 : L) * (3 * p) = 6 * p by ring, abv_100])
  have h_loc_18156 : w.valuation L (3 * p : L) = 1 :=
    right_eq_one_of_mul_eq_one h_loc_11285 h2 (by rw [← map_mul, show (3 * p : L) * 2 = 6 * p by ring, abv_100])
  rw [map_mul] at h_loc_18156
  exact ⟨h2', right_eq_one_of_mul_eq_one h3 (finite_place_valuation_nat_cast_le_one w p) h_loc_18156,
    right_eq_one_of_mul_eq_one (finite_place_valuation_nat_cast_le_one w p) h3 (by rw [mul_comm]; exact h_loc_18156)⟩

end h_arg_10255

theorem prime_complex_subring_le_map_integer {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ}
    {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    prime_complex_subring p ≤ (w.valuation L).integer.map ι := by
  unfold prime_complex_subring
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hι := hζ.map_of_injective ι.injective
  have ten_101 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one ten_101
  refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
  change w.valuation L (ζ ^ i) ≤ 1
  rw [map_pow]
  refine pow_le_one' (not_lt.1 fun h => ?_) _
  have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
  rw [← map_pow, hζ.pow_eq_one, map_one] at h1
  exact lt_irrefl _ h1

section edge_embedding_compatible

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v' : Valuation K ℝ≥0}

private lemma extended_valuation_le_one_iff (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [ring_hom_ext_of_surjective_mod x hx, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos, order_nonneg_iff_valuation_le_one_2]

private lemma extended_valuation_lt_one_iff (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ < 1 ↔ w.valuation L x < 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [ring_hom_ext_of_surjective_mod x hx, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos, order_pos_iff_valuation_lt_one w hx]

private lemma extended_valuation_eq_one (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v') {x : L} (hx : w.valuation L x = 1) :
    v' ⟨ι x, hK x⟩ = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [ring_hom_ext_of_surjective_mod x hx0]
  simp [finite_place_order, hx]

private lemma valuation_le_one_on_cyclotomic_ring (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v') {p : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∀ z ∈ prime_complex_subring p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (prime_complex_subring_le_map_integer (ι := ι) (w := w) hζ hz)
  exact ⟨hK y, (extended_valuation_le_one_iff ring_hom_ext_of_surjective_mod y).2 hy⟩

private lemma extended_valuation_exponent_eq_one (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v') {p : ℕ} [Fact p.Prime]
    (h_le_5332 : finite_place_order w (6 * p : L) = 0) (k : Fin 3) : v' (valuation_exponent_1 k p : K) = 1 := by
  obtain ⟨h2, h3, hp⟩ := valuation_small_numerals_and_prime w (Fact.out : p.Prime).ne_zero h_le_5332
  have h12 : w.valuation L (12 : L) = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, h2, h3]
    simp
  have hm : w.valuation L (valuation_exponent_1 k p : L) = 1 := by
    simp [valuation_exponent_1, h12, hp]
  have e : (valuation_exponent_1 k p : K) = ⟨ι (valuation_exponent_1 k p : L), hK _⟩ :=
    Subtype.ext (by simp)
  rw [e]
  exact extended_valuation_eq_one ring_hom_ext_of_surjective_mod hm

end edge_embedding_compatible

variable {L : Type} [Field L] [NumberField L]

theorem exists_prime_valuation_extension (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), extends_prime_valuation ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → complex_subfield_parameter_condition K p c := by
  have h_loc_8291 := modular_function_of_valuation valuation_condition_holds_2 modular_valuation_condition_holds
  obtain ⟨S₀, h_loc_5334, h_arg_7971, h_arg_141⟩ := exists_finite_algebraic_exceptional_set modular_valuation_condition_holds_1
    valuation_condition_holds_3 h_loc_8291 valuation_condition_holds_2 number_field_condition_holds_2 modular_polynomial_condition_7 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, h_arg_8571, h_measurable_50⟩ := exists_finite_algebraic_exceptional_set modular_valuation_condition_holds_1
    valuation_condition_holds_3 h_loc_8291 valuation_condition_holds_2 number_field_condition_holds_2 modular_polynomial_condition_7 p (c := 1728)
    (Or.inr rfl)
  have h_lt_1192 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [h_arg_7971 s hs, h_arg_8571 s hs]
  obtain ⟨K, hK, v', hSK, ring_hom_ext_of_surjective_mod⟩ := exists_subfield_extending_valuation ι w (S₀ ∪ S₁) (h_loc_5334.union hS₁) h_lt_1192
  refine ⟨K, hK, v', ring_hom_ext_of_surjective_mod, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (h_arg_141 γ k a b).1), hSK (Set.mem_union_left _ (h_arg_141 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (h_measurable_50 γ k a b).1),
      hSK (Set.mem_union_right _ (h_measurable_50 γ k a b).2)⟩

variable {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {minimal_polynomial_matrix_identity : L}
  {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

theorem modular_torsion_coordinate_comparison (hζ : IsPrimitiveRoot ζ p) (h_le_5332 : finite_place_order w (6 * p : L) = 0)
    (h_loc_15451 : ι minimal_polynomial_matrix_identity = modular_discriminant τ) (h_loc_11716 : w.valuation L minimal_polynomial_matrix_identity ≤ 1) (hξ : ∀ k b, ι (ξ k b) = modular_torsion_coordinate k p b τ)
    (k : Fin 3) {b : Fin 2 → ZMod p} (hb : b ≠ 0) : w.valuation L (ξ k b) ≤ 1 := by
  obtain ⟨K, hK, v', ring_hom_ext_of_surjective_mod, -⟩ := exists_prime_valuation_extension ι w p
  have h₁ : ∀ b, modular_torsion_coordinate k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, modular_torsion_coordinate k p b (g • τ) ∈ K := fun g b => by
    rw [torsion_coordinate_smul]
    exact h₁ _
  have hj : modular_discriminant τ ∈ K := by
    rw [← h_loc_15451]
    exact hK _
  have wed_100 : v' ⟨_, hj⟩ ≤ 1 := by
    have e : (⟨_, hj⟩ : K) = ⟨ι minimal_polynomial_matrix_identity, hK minimal_polynomial_matrix_identity⟩ := Subtype.ext h_loc_15451.symm
    rw [e]
    exact (extended_valuation_le_one_iff ring_hom_ext_of_surjective_mod minimal_polynomial_matrix_identity).2 h_loc_11716
  obtain ⟨g, hg⟩ := modular_coordinate_valuation_bound modular_valuation_condition_holds_1 valuation_condition_holds_3 valuation_condition_holds_2 k K v'
    (valuation_le_one_on_cyclotomic_ring ring_hom_ext_of_surjective_mod hζ) (extended_valuation_exponent_eq_one ring_hom_ext_of_surjective_mod h_le_5332 k) h₁ h₀ hj hj wed_100 wed_100 (by simp)
  have h := (hg _ (modular_action_ne_zero g hb)).1
  have e : (⟨_, h₀ g _⟩ : K) = ⟨ι (ξ k b), hK _⟩ :=
    Subtype.ext (by
      change modular_torsion_coordinate k p _ (g • τ) = ι (ξ k b)
      rw [hξ]
      exact modular_valuation_condition_holds_1 k p g b τ)
  rw [e] at h
  exact (extended_valuation_le_one_iff ring_hom_ext_of_surjective_mod _).1 h

private lemma special_j_value {c : ℕ} (hc : c = 0 ∨ c = 1728) : modular_discriminant (upper_half_plane_point c) = c := by
  rcases hc with rfl | rfl
  · rw [upper_half_plane_point_zero, modular_discriminant_rho_eq_zero, Nat.cast_zero]
  · have e : upper_half_plane_point 1728 = UpperHalfPlane.I := by simp [upper_half_plane_point]
    rw [e, modular_discriminant_at_i, Nat.cast_ofNat]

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

theorem exceptional_j_valuation_bound (hp : 7 ≤ p) (hζ : IsPrimitiveRoot ζ p)
    (h_le_5332 : finite_place_order w (6 * p : L) = 0) (h_loc_15451 : ι minimal_polynomial_matrix_identity = modular_discriminant τ) (hξ : ∀ k b, ι (ξ k b) = modular_torsion_coordinate k p b τ)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (minimal_polynomial_matrix_identity - c) < 1) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_loc_19902 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) :
    ∃ g U : SL(2, ℤ), U ∈ special_linear_representatives c ∧ M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨K, hK, v', ring_hom_ext_of_surjective_mod, h_arg_2782⟩ := exists_prime_valuation_extension ι w p
  have h_loc_367 := h_arg_2782 c hc
  set k := ternary_index c with hk
  set τ₀ := upper_half_plane_point c with h_loc_6163
  have h_loc_22092 : modular_discriminant τ₀ = c := special_j_value hc
  have h₁ : ∀ b, modular_torsion_coordinate k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, modular_torsion_coordinate k p b (g • τ₀) ∈ K := fun g b => (h_loc_367 g k b b).1
  have hj₁ : modular_discriminant τ ∈ K := by
    rw [← h_loc_15451]
    exact hK _
  have degree_budget : modular_discriminant τ₀ ∈ K := by
    rw [h_loc_22092, ← map_natCast ι c]
    exact hK _
  have h_loc_8932 : w.valuation L (c : L) ≤ 1 := finite_place_valuation_nat_cast_le_one w c
  have h_loc_11716 : w.valuation L minimal_polynomial_matrix_identity ≤ 1 := by
    have e : minimal_polynomial_matrix_identity = (minimal_polynomial_matrix_identity - c) + c := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hjc.le h_loc_8932)
  have hv₁ : v' ⟨_, hj₁⟩ ≤ 1 := by
    have e : (⟨_, hj₁⟩ : K) = ⟨ι minimal_polynomial_matrix_identity, hK minimal_polynomial_matrix_identity⟩ := Subtype.ext h_loc_15451.symm
    rw [e]
    exact (extended_valuation_le_one_iff ring_hom_ext_of_surjective_mod _).2 h_loc_11716
  have hv₀ : v' ⟨_, degree_budget⟩ ≤ 1 := by
    have e : (⟨_, degree_budget⟩ : K) = ⟨ι (c : L), hK _⟩ := Subtype.ext (by simp [h_loc_22092])
    rw [e]
    exact (extended_valuation_le_one_iff ring_hom_ext_of_surjective_mod _).2 h_loc_8932
  have hd : v' (⟨_, hj₁⟩ - ⟨_, degree_budget⟩) < 1 := by
    have e : (⟨_, hj₁⟩ - ⟨_, degree_budget⟩ : K) = ⟨ι (minimal_polynomial_matrix_identity - c), hK _⟩ :=
      Subtype.ext (by simp [h_loc_15451, h_loc_22092])
    rw [e]
    exact (extended_valuation_lt_one_iff ring_hom_ext_of_surjective_mod _).2 hjc
  obtain ⟨g, hg⟩ := modular_coordinate_valuation_bound modular_valuation_condition_holds_1 valuation_condition_holds_3 valuation_condition_holds_2 k K v'
    (valuation_le_one_on_cyclotomic_ring ring_hom_ext_of_surjective_mod hζ) (extended_valuation_exponent_eq_one ring_hom_ext_of_surjective_mod h_le_5332 k) h₁ h₀ hj₁ degree_budget hv₁ hv₀ hd
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set rational_matrix_algebra_extension_condition : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_ne_zero_631
  have h_loc_3294 : G * rational_matrix_algebra_extension_condition = 1 := map_sl_mul_map_inv g
  have h_ne_zero_590 : ∀ b, b ≠ 0 → rational_matrix_algebra_extension_condition *ᵥ b ≠ 0 := fun b hb => modular_action_ne_zero g⁻¹ hb
  have h_loc_11455 : ∀ b, modular_torsion_coordinate k p b (g • τ₀) = modular_torsion_coordinate k p (rational_matrix_algebra_extension_condition *ᵥ b) τ₀ :=
    fun b => torsion_coordinate_smul k g b τ₀
  have hint : ∀ b, b ≠ 0 → w.valuation L (ξ k b) ≤ 1 := by
    intro b hb
    obtain ⟨hle, hlt⟩ := hg b hb
    have e : (⟨ι (ξ k b), hK _⟩ : K) = (⟨_, h₁ b⟩ - ⟨_, h₀ g b⟩) + ⟨_, h₀ g b⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hξ k b)
    have h1 : v' ⟨ι (ξ k b), hK _⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    exact (extended_valuation_le_one_iff ring_hom_ext_of_surjective_mod _).1 h1
  have h_loc_8553 : ∀ a, a ≠ 0 → v' (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) < 1 := by
    intro a ha
    have e : (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩ : K) = ⟨ι (ξ k (M *ᵥ a) - ξ k a), hK _⟩ :=
      Subtype.ext (by simp [hξ])
    rw [e, extended_valuation_lt_one_iff ring_hom_ext_of_surjective_mod]
    have := hσ _ (hint a ha)
    rwa [h_loc_19902] at this
  have h_loc_6545 : v' ((6 * p : ℕ) : K) = 1 := by
    obtain ⟨h2, h3, hlo_148⟩ := valuation_small_numerals_and_prime w hp0 h_le_5332
    have hw : w.valuation L ((6 * p : ℕ) : L) = 1 := by
      push_cast
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, h2, h3, hlo_148]
      simp
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    rw [e]
    exact extended_valuation_eq_one ring_hom_ext_of_surjective_mod hw
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ special_linear_representatives c,
      rational_matrix_algebra_extension_condition *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (rational_matrix_algebra_extension_condition *ᵥ a) := by
    intro a ha
    by_contra eva_108
    push Not at eva_108
    obtain ⟨hne', m, hy⟩ := modular_torsion_coordinates_ne dedekind_field_condition_holds
      (h_ne_zero_590 a ha) (h_ne_zero_590 _ (hM a ha)) eva_108
    obtain ⟨-, h_arg_1871⟩ := hg a ha
    obtain ⟨-, h_lt_625⟩ := hg (M *ᵥ a) (hM a ha)
    rw [← h_loc_11455, ← h_loc_11455] at hne' hy
    set D : K := ⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₀ g a⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have h_loc_21799 : v' D < 1 := by
      have e : D = (⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₁ (M *ᵥ a)⟩) +
          ((⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) + (⟨_, h₁ a⟩ - ⟨_, h₀ g a⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (h_loc_8553 a ha) h_arg_1871)
      rw [Valuation.map_sub_swap]
      exact h_lt_625
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have h_exists_169 : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (modular_torsion_coordinate k p (M *ᵥ a) (g • τ₀) - modular_torsion_coordinate k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have h_loc_16465 : v' Y ≤ 1 :=
      valuation_le_one_of_is_integral_of_bounded v' (valuation_le_one_on_cyclotomic_ring ring_hom_ext_of_surjective_mod hζ) Y.2 (by rw [h_exists_169]; exact hy)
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
  obtain ⟨U', h_arg_1213, hMU⟩ := valuation_polynomial_property_holds p μ M 1 hp hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (one_mem_special_linear_representatives c), by simp [ha]⟩
    · obtain ⟨U, hU, h_mem_1629⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← h_mem_1629, mulVec_mulVec, h_loc_3294,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h_arg_1213
  exact ⟨g, U, hU, by rw [hMU, Matrix.mul_one]⟩

end Corollaries_1.SubspaceDegree
