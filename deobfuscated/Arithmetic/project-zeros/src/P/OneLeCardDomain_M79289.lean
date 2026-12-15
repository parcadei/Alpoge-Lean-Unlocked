module
public import P.ExistsCommonCoordinateIndexing_M92860
public import P.UniformizationOfLt_M24775
public import P.FrameVanishingAndIndependence_M56023

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisOrbit_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.IntegralBasisPrimeParameters com_125.Field.IntegralBasisPrimeParameters.ArithmeticGaloisAction_1 ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset}
  {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {p₀ : PadicComplexValuation L} {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)}

namespace GaloisMeasure_7

variable (G) in
theorem auxiliary_product_pos : 0 < G.S * G.u * G.B₀ * G.is_conjugate_at_level :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.base_bound_pos)
    (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem log_parameter_product_nonneg : 0 ≤ Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (auxiliary_product_pos G))

variable (w) in
theorem one_le_card_domain : (1 : ℝ) ≤ Fintype.card w.D :=
  Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (w.is_transcendence_basis_sum_elim 1).index_nonempty)

theorem log_product_le_threshold (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {t : ℝ}
    (ht : t ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    t * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) ≤ sc.T :=
  (mul_le_mul_of_nonneg_right ht (log_parameter_product_nonneg G)).trans hF.size_le

theorem auxiliary_product_pow_le_exp (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.is_conjugate_at_level) ^ m : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) := by exact_mod_cast auxiliary_product_pos G
  rw [Nat.cast_pow, ← Real.exp_log hP, ← Real.exp_nat_mul, Real.exp_le_exp]
  exact log_product_le_threshold hF hm

theorem card_mul_log_le_pow (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {x : ℕ} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.is_conjugate_at_level) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc (Fintype.card w.D : ℝ) * Real.log x
      ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxP))
          (Nat.cast_nonneg _)
    _ ≤ sc.T := log_product_le_threshold hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith [(G.n.cast_nonneg : (0 : ℝ) ≤ G.n)]))

theorem log_one_add_le_sq_3 (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {h : ℝ} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  calc Real.log (1 + h) ≤ Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) := Real.log_le_log (by linarith) hh
    _ = 1 * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) := (one_mul _).symm
    _ ≤ sc.T := log_product_le_threshold hF (by
        nlinarith [one_le_card_domain w, mul_nonneg (G.n.cast_nonneg : (0 : ℝ) ≤ G.n)
          (zero_le_one.trans (one_le_card_domain w))])

variable (G) in
theorem conjugacy_level_le_base : G.is_conjugate_at_level ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ w.extension_set_of_finset ^ 4 * G.prime_weight_2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.one_le_value
  have h3 : (G.is_conjugate_at_level : ℝ) ≤ w.extension_set_of_finset ^ 4 * G.prime_weight_2 * (G.is_conjugate_at_level : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  exact_mod_cast h3.trans G.scaled_prime_power_le

variable (G) in
theorem base_le_orbit_bound_1 (a : ℕ) : G.B₀ ≤ G.MonotoneOrbitBounds a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem base_le_modulus (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem orbit_bound_le (a : ℕ) : G.MonotoneOrbitBounds a ≤ G.S * G.u * G.B₀ * G.is_conjugate_at_level := by
  have hq := G.q₀.2.pos
  have h2 : 2 * G.e * (G.n - a - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
  calc G.MonotoneOrbitBounds a ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n + G.e) * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    _ = G.S * G.u * G.B₀ := by rw [pow_add]
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem modulus_le_parameter_product (m : ℕ) : G.M m ≤ G.S * G.u * G.B₀ * G.is_conjugate_at_level := by
  have hq := G.q₀.2.pos
  calc G.M m ≤ G.S * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    _ ≤ G.S * G.u * G.B₀ :=
        Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hq))
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem level_le_parameter_product : G.is_conjugate_at_level ≤ G.S * G.u * G.B₀ * G.is_conjugate_at_level :=
  le_mul_of_one_le_left (Nat.zero_le _)
    (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.base_bound_pos)

variable (G) in
theorem parameter_le_scale : G.u ≤ G.s := Nat.pow_le_pow_right G.q₀.2.pos (by omega)

variable (G) in
theorem one_add_scale_le_product (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.is_conjugate_at_level := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ hn)
  have hu2 : 2 ≤ G.u :=
    calc 2 ≤ (G.q₀ : ℕ) := G.q₀.2.two_le
      _ = (G.q₀ : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ G.u := Nat.pow_le_pow_right hq G.one_le_exponent
  have hs1 : 1 ≤ G.s := Nat.one_le_pow _ _ hq
  have hm := Nat.mul_le_mul hsS hu2
  calc 1 + G.s ≤ G.S * G.u := by linarith
    _ ≤ G.S * G.u * G.B₀ := le_mul_of_one_le_right (Nat.zero_le _) G.base_bound_pos
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem prime_weight_le_parameter : G.prime_weight_2 ≤ (G.u : ℝ) :=
  (le_mul_of_one_le_left (zero_le_one.trans G.one_le_value) (one_le_pow₀ G.law.one_le)).trans G.le_u

omit [IsGalois ℚ L] in
theorem house_zero_3 : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem parameter_sequence_nonneg (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) : 0 ≤ sc.T :=
  le_trans (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hF.card_le

end GaloisMeasure_7

open GaloisMeasure_7 in
theorem split_coordinate_depth_lower_bound (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (split_coordinate_depth G k γ : ℝ) := by
  refine hF.scaled_product_le_1.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (conjugacy_level_le_base G).trans (base_le_orbit_bound_1 G a)
  · exact (conjugacy_level_le_base G).trans (base_le_modulus G _)

open GaloisMeasure_7 in
theorem split_index_lower_bound (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (split_index G k γ : ℝ) := by
  refine hF.scaled_product_le_1.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (conjugacy_level_le_base G).trans (base_le_orbit_bound_1 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show split_index G k (.inr j) = G.MonotoneOrbitBounds (k + 1 + j) from if_pos h]
      exact (conjugacy_level_le_base G).trans (base_le_orbit_bound_1 G _)
    · rw [show split_index G k (.inr j) = G.is_conjugate_at_level from if_neg h]

open GaloisMeasure_7 in
theorem card_mul_log_split_coordinate_depth_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (Fintype.card w.D : ℝ) * Real.log (split_coordinate_depth G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact card_mul_log_le_pow hF (NeZero.pos _) (orbit_bound_le G a)
  · exact card_mul_log_le_pow hF (NeZero.pos _) (modulus_le_parameter_product G _)

open GaloisMeasure_7 in
theorem card_mul_log_split_index_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : (Fintype.card w.D : ℝ) * Real.log (split_index G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact card_mul_log_le_pow hF (NeZero.pos _) (orbit_bound_le G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show split_index G k (.inr j) = G.MonotoneOrbitBounds (k + 1 + j) from if_pos h]
      exact card_mul_log_le_pow hF (NeZero.pos _) (orbit_bound_le G _)
    · rw [show split_index G k (.inr j) = G.is_conjugate_at_level from if_neg h]
      exact card_mul_log_le_pow hF (NeZero.pos _) (level_le_parameter_product G)

open GaloisMeasure_7 in
theorem card_mul_log_orbit_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) (k : ℕ) :
    (Fintype.card w.D : ℝ) * Real.log (G.MonotoneOrbitBounds k) ≤ sc.T :=
  card_mul_log_le_pow hF (NeZero.pos _) (orbit_bound_le G k)

open GaloisMeasure_7 in
theorem card_split_index_le_exp (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) (k : ℕ) :
    (Fintype.card (split_index_type G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_split_index_le G k)).trans (auxiliary_product_pow_le_exp hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open GaloisMeasure_7 in
theorem card_split_fiber_le_exp (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) (k : ℕ) :
    (Fintype.card (split_fiber_type G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_split_fiber_le G k)).trans (auxiliary_product_pow_le_exp hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open GaloisMeasure_7 in
theorem first_right_depth_scaled_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (split_coordinate_depth G k (.inr j) : ℝ) * sc.T ^ c ≤ G.MonotoneOrbitBounds k := by
  have hN : G.MonotoneOrbitBounds k = G.M (k + 1 + j) * G.u := by
    show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀ =
      (G.q₀ : ℕ) ^ (2 * G.e * (G.n - (k + 1 + j))) * G.B₀ * (G.q₀ : ℕ) ^ G.e
    rw [hj, add_zero, Nat.sub_sub, pow_add]
    ring
  calc (split_coordinate_depth G k (.inr j) : ℝ) * sc.T ^ c ≤ (G.M (k + 1 + j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.prime_power_scale_le (Nat.cast_nonneg _)
    _ = G.MonotoneOrbitBounds k := by rw [hN]; exact (Nat.cast_mul _ _).symm

open GaloisMeasure_7 in
theorem first_right_index_scaled_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (split_index G k (.inr j) : ℝ) * sc.T ^ c ≤ G.MonotoneOrbitBounds k := by
  have hq := G.q₀.2.pos
  have key : split_index G k (.inr j) * G.u ≤ G.MonotoneOrbitBounds k := by
    by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show split_index G k (.inr j) = G.MonotoneOrbitBounds (k + 1 + j) from if_pos h]
      rw [hj, add_zero] at h ⊢
      have hm : G.n - k - 1 = (G.n - (k + 1) - 1) + 1 := by omega
      show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k + 1) - 1)) * G.B₀ * (G.q₀ : ℕ) ^ G.e ≤
        (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
      rw [mul_right_comm, ← pow_add, hm, mul_add_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    · rw [show split_index G k (.inr j) = G.is_conjugate_at_level from if_neg h]
      have h0 : G.n - k - 1 = 0 := by omega
      calc G.is_conjugate_at_level * G.u ≤ G.B₀ * G.u := Nat.mul_le_mul (conjugacy_level_le_base G) le_rfl
        _ = G.MonotoneOrbitBounds k := by
          show G.B₀ * (G.q₀ : ℕ) ^ G.e = (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
          rw [h0, mul_zero, add_zero, mul_comm]
  calc (split_index G k (.inr j) : ℝ) * sc.T ^ c ≤ (split_index G k (.inr j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.prime_power_scale_le (Nat.cast_nonneg _)
    _ ≤ G.MonotoneOrbitBounds k := by exact_mod_cast key

theorem card_div_scale_le_quarter (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.residue_condition
  have hx : 0 ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
  rw [mul_div_assoc] at h
  have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  nlinarith [mul_nonneg hn hx]

theorem inv_auxiliary_parameter_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  calc 1 / (G.u : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u :=
        div_le_div_of_nonneg_right (GaloisMeasure_7.one_le_card_domain w) (Nat.cast_nonneg _)
    _ ≤ sc.τ / 4 := card_div_scale_le_quarter hF

open GaloisMeasure_7 in
theorem log_house_scalar_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + NumberField.house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  have hh : NumberField.house (((G.s : ℕ) : 𝓞 L) : L) = (G.s : ℝ) := by
    have h := NumberField.house_intCast (K := L) (G.s : ℤ)
    rw [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at h
    have e : (((G.s : ℕ) : 𝓞 L) : L) = ((G.s : ℕ) : L) := by first | norm_cast | simp | rfl
    rw [e, h]
  rw [hh]
  exact log_one_add_le_sq_3 hF (Nat.cast_nonneg _) (by exact_mod_cast one_add_scale_le_product G (by omega))

open GaloisMeasure_7 in
theorem log_house_adjusted_factor_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  have hc1 : ((|c₀| : ℤ) : ℝ) ≤ 1 := by rcases hc with rfl | rfl <;> simp
  have hH : NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) ≤ G.prime_weight_2 := by
    split_ifs
    · exact G.norm_embedding_le_mul_height_of_ne_zero k
    · have e1 : (((G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) = ((G.π k : 𝓞 L) : L) * ((c₀ : ℤ) : L) := by push_cast; rfl
      rw [e1]
      calc _ ≤ NumberField.house ((G.π k : 𝓞 L) : L) * NumberField.house ((c₀ : ℤ) : L) :=
            NumberField.house_mul_le _ _
        _ ≤ G.prime_weight_2 * 1 := by
          rw [NumberField.house_intCast]
          exact mul_le_mul (G.norm_embedding_le_mul_height_of_ne_zero k) hc1 (by positivity) (zero_le_one.trans G.one_le_value)
        _ = G.prime_weight_2 := mul_one _
  have h0 := NumberField.house_nonneg (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)
  refine log_one_add_le_sq_3 hF h0 ?_
  have hs : (1 : ℝ) + G.s ≤ ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (one_add_scale_le_product G (by omega))
  have hus : (G.u : ℝ) ≤ G.s := Nat.cast_le.mpr (parameter_le_scale G)
  linarith [prime_weight_le_parameter G]

theorem log_one_add_house_zero_le (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) :
    Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  rw [show (((0 : 𝓞 L)) : L) = 0 from map_zero _, GaloisMeasure_7.house_zero_3, add_zero, Real.log_one]
  exact GaloisMeasure_7.parameter_sequence_nonneg hF

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisOrbit_1
