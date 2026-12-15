module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
public import P.ReducedMulVecNeZero_M78346
public import P.ExistsAddValuationExtension_M33637
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private theorem valuation_perturbed_linear_term {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x u E R : Ω} {t Λ : ℝ} (ht : 0 < t) (hx : ν x = t) (hu : ν u = 0)
    (hR : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R) (hE : ((Λ : ℝ) : WithTop ℝ) ≤ ν E) (hΛ : t < Λ) :
    ν (u * x + (E + R)) = t := by
  have h_loc_24253 : ν (u * x) = t := by rw [ν.map_mul, hu, hx, zero_add]
  have h1 : ((t : ℝ) : WithTop ℝ) < Λ := WithTop.coe_lt_coe.2 hΛ
  have h2 : ((t : ℝ) : WithTop ℝ) < ((2 * t : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.2 (by linarith)
  rw [ν.map_add_eq_of_lt_left, h_loc_24253]
  rw [h_loc_24253]
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le h1 hE) (lt_of_lt_of_le h2 hR)) (ν.map_add E R)

private theorem additive_valuation_nat_nonneg {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℕ) :
    0 ≤ ν (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by simp)) (ν.map_add _ _)

private theorem add_valuation_int_cast_nonneg {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℤ) :
    0 ≤ ν (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using additive_valuation_nat_nonneg ν m
  · simpa [ν.map_neg] using additive_valuation_nat_nonneg ν m

private theorem directional_derivative_constraint {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) {a b : K}
    (ha : 0 ≤ ν a) (hb : 0 ≤ ν b) (h : ν (a * b) = 0) : ν a = 0 := by
  rw [ν.map_mul] at h
  exact le_antisymm (calc ν a ≤ ν a + ν b := le_add_of_nonneg_right hb
    _ = 0 := h) ha

private theorem exists_integral_cyclotomic_lift {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (ν : AddValuation L (WithTop ℝ)) :
    ∃ κ : prime_complex_subring p →+* L, (∀ z, ι (κ z) = z) ∧ ∀ z, 0 ≤ ν (κ z) := by
  have hpp : p.Prime := Fact.out
  have h_loc_18873 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one h_loc_18873
  have hle : prime_complex_subring p ≤ ι.range := by
    refine (Subring.closure_le).2 ?_
    rintro _ rfl
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have h_loc_15868 : ∀ y : ι.range, ι (e.symm y) = y := fun y => by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => h_loc_15868 _, fun z => ?_⟩
  have key : ∀ c (hc : c ∈ prime_complex_subring p), ∀ y : L, ι y = c → 0 ≤ ν y := by
    intro c hc
    induction hc using Subring.closure_induction with
    | mem c hc =>
      intro y hy
      rw [Set.mem_singleton_iff] at hc
      have hyp : y ^ p = 1 := ι.injective (by rw [map_pow, hy, hc, h_loc_18873, map_one])
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hpp.ne_zero] at hyp
        exact zero_ne_one hyp
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((ν.ne_top_iff).2 hy0)
      have h := ν.map_pow y p
      rw [hyp, ν.map_one, ← hr, ← WithTop.coe_nsmul] at h
      have hr0 : p • r = 0 := by exact_mod_cast h.symm
      rw [nsmul_eq_mul, mul_eq_zero] at hr0
      rcases hr0 with h0 | h0
      · exact absurd (by exact_mod_cast h0) hpp.ne_zero
      · rw [← hr, h0]
        rfl
    | zero =>
      intro y hy
      rw [ι.injective (by rw [hy, map_zero] : ι y = ι 0), ν.map_zero]
      exact le_top
    | one =>
      intro y hy
      rw [ι.injective (by rw [hy, map_one] : ι y = ι 1), ν.map_one]
    | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_add, hy₁, hy₂] : ι y = ι (y₁ + y₂))]
      exact le_trans (le_min (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)) (ν.map_add _ _)
    | neg c hc ih =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc
      rw [ι.injective (by rw [hy, map_neg, hy₁] : ι y = ι (-y₁)), ν.map_neg]
      exact ih y₁ hy₁
    | mul c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_mul, hy₁, hy₂] : ι y = ι (y₁ * y₂)), ν.map_mul]
      exact add_nonneg (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)
  exact key z z.2 _ (h_loc_15868 _)

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem finite_place_order_map {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (x : F) :
    finite_place_order w (algebraMap F L x) = prime_ideal_index_1 (F := F) w * finite_place_order v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold finite_place_order prime_ideal_index_1
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

theorem modular_polynomial_reduction
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_arg_8061 : torsion_expansion_initial_coefficients) (h_subset_63 : polynomial_valuation_principle)
    (h_loc_3705 : number_field_dedekind_condition) (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    [FiniteDimensional F L] [IsGalois F L] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0) (wed_100 : 0 < -finite_place_order v (jInv_1 W) ∧ -finite_place_order v (jInv_1 W) < p) :
    ∃ a b : Fin 2 → ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
      (p : ℤ) * finite_place_order w (torsion_point_coordinate P.e 0 a - torsion_point_coordinate P.e 0 b) =
        (p - 1) * finite_place_order w (algebraMap F L (jInv_1 W)) := by
  have hpp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hpp.one_lt⟩
  have hN : 0 < prime_ideal_index_1 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h1 : IsInertiaAt_1 w (1 : L ≃ₐ[F] L) := fun x _ => by
    simp only [AlgEquiv.one_apply, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨Ω, _, _, _, ν, -, hν, -⟩ := exists_add_valuation_extension h1
  set ν' : AddValuation L (WithTop ℝ) := ν.comap (algebraMap L Ω) with hν'
  have h_loc_15245 : ∀ y, ν' y = ν (algebraMap L Ω y) := fun y => rfl
  have h_le_5332 : finite_place_order w (6 * p : L) = 0 := by
    have h := finite_place_order_map hwv (6 * p : F)
    rw [map_mul, map_ofNat, map_natCast, h_le_5589, mul_zero] at h
    exact h
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h_loc_6545 : ν' (6 * p : L) = 0 := by
    rw [h_loc_15245, hν _ (mul_ne_zero (by norm_num) hpL), h_le_5332]
    simp
  have h2 : ν' (2 : L) = 0 := by
    refine directional_derivative_constraint ν' (by exact_mod_cast additive_valuation_nat_nonneg ν' 2)
      (by exact_mod_cast additive_valuation_nat_nonneg ν' (3 * p)) ?_
    rw [← h_loc_6545]
    congr 1
    push_cast
    ring
  have h_loc_17970 : ν' (p : L) = 0 := by
    refine directional_derivative_constraint ν' (additive_valuation_nat_nonneg ν' p) (by exact_mod_cast additive_valuation_nat_nonneg ν' 6) ?_
    rw [← h_loc_6545]
    congr 1
    ring
  have h_loc_2846 : ν' (12 * p : L) = 0 := by
    rw [show (12 * p : L) = 2 * (6 * p) by ring, ν'.map_mul, h2, h_loc_6545, zero_add]
  obtain ⟨κ, hκ, hκν⟩ := exists_integral_cyclotomic_lift (ι := ι) hζ ν'
  set h_loc_17181 : ℂ := ZMod.stdAddChar (1 : ZMod p) with h_loc_18873
  have h_mem_165 : h_loc_17181 ∈ prime_complex_subring p := Subring.subset_closure (Set.mem_singleton _)
  set z₁ : prime_complex_subring p := ⟨h_loc_17181, h_mem_165⟩ with hz₁
  set η : L := κ z₁ with hη
  have h_loc_24072 : ι η = h_loc_17181 := hκ z₁
  have h_loc_5206 : h_loc_17181 ^ p = 1 := by
    rw [h_loc_18873, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h_ne_26 : h_loc_17181 ≠ 1 := by
    rw [h_loc_18873, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
    exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)
  have h_loc_20184 : η ^ p = 1 := ι.injective (by rw [map_pow, h_loc_24072, h_loc_5206, map_one])
  have h_le_3447 : 1 - η ≠ 0 := fun h => h_ne_26 (by rw [← h_loc_24072, ← sub_eq_zero.1 h, map_one])
  have hsum : ∑ k ∈ Finset.range p, η ^ k = 0 := by
    have h := mul_neg_geom_sum η p
    rw [h_loc_20184, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left h_le_3447
  have h_mem_1763 : (1 - η) * ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range k, η ^ j = p := by
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have h_le_658 : 0 ≤ ν' η := hκν z₁
  have h_loc_2242 : ν' (1 - η) = 0 := by
    refine directional_derivative_constraint ν' (le_trans (le_min (by simp) h_le_658) (ν'.map_sub _ _))
      ?_ (by rw [h_mem_1763, h_loc_17970])
    refine ν'.map_le_sum fun k _ => ν'.map_le_sum fun j _ => ?_
    rw [ν'.map_pow]
    exact nsmul_nonneg h_le_658 j
  obtain ⟨c, hc0, hcd, hL⟩ := h_arg_8061 p (by omega)
  have h_le_7643 : ν' (c : L) = 0 := by
    obtain ⟨d₀, hd₀⟩ := hcd
    refine directional_derivative_constraint ν' (add_valuation_int_cast_nonneg ν' c) (add_valuation_int_cast_nonneg ν' d₀) ?_
    rw [← Int.cast_mul, ← hd₀]
    push_cast
    exact h_loc_2846
  set t : ℝ := (prime_ideal_index_1 (F := F) w : ℝ) * ((-finite_place_order v (jInv_1 W) : ℤ) : ℝ) / p with ht
  have h_lt_269 : 0 < t := div_pos (mul_pos (by exact_mod_cast hN) (Int.cast_pos.2 wed_100.1))
    (by exact_mod_cast hpp.pos)
  obtain ⟨-, x, g, -, -, h_le_316, hM⟩ := modular_polynomial_valuation_consequence h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104
    h_subset_63 h_loc_3705 h_lt_508 h_le_3344 hΔ hp hζ P hwv h_le_5589 wed_100.1 ν hν κ hκ (t + 1)
  have is_unit_of_matrix_base_change : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix M := fun M => rfl
  have h_le_4874 : (g.1.map ((↑) : ℤ → ZMod p)) * ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) = 1 := by
    rw [is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, map_one]
  have hlo_120 : ∀ a₀ : Fin 2 → ZMod p, (g.1.map ((↑) : ℤ → ZMod p)).mulVec
      (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a₀) = a₀ := fun a₀ => by
    rw [Matrix.mulVec_mulVec, h_le_4874, Matrix.one_mulVec]
  have eva_108 : ∀ s : ZMod p, (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![s, -1]) ≠ 0 := by
    intro s h
    have h' := hlo_120 ![s, -1]
    rw [h, Matrix.mulVec_zero] at h'
    exact (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0)) (by simpa using (congrFun h' 1).symm)
  have hne' : ∀ s : ZMod p, (![s, -1] : Fin 2 → ZMod p) ≠ 0 := fun s h => by
    simpa using congrFun h 1
  set a := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![0, -1] with ha
  set b := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![1, -1] with hb
  obtain ⟨β, hβ, h_loc_3863⟩ := h_le_3977 0 p ![0, -1] (hne' 0)
  obtain ⟨β', hβ', h_arg_9004⟩ := h_le_3977 0 p ![1, -1] (hne' 1)
  obtain ⟨h_lt_325, coefficient_norm_4⟩ := hL 0 1 β β' h_loc_3863 h_arg_9004
  set B : ℕ → prime_complex_subring p := fun i => ⟨β i, hβ i⟩ with hB
  set B' : ℕ → prime_complex_subring p := fun i => ⟨β' i, hβ' i⟩ with hB'
  obtain ⟨D₁, h_le_6526⟩ := hM 0 a B (eva_108 0) (by rw [hlo_120]; exact h_loc_3863)
  obtain ⟨D₂, h_loc_679⟩ := hM 0 b B' (eva_108 1) (by rw [hlo_120]; exact h_arg_9004)
  set m := max D₁ D₂ with hm
  have h_loc_9427 := h_le_6526 (m + 1) (by omega)
  have h_loc_11752 := h_loc_679 (m + 1) (by omega)
  have hB0 : B 0 - B' 0 = 0 := by
    rw [sub_eq_zero]
    exact Subtype.ext h_lt_325
  have hB1 : B 1 - B' 1 = (c : prime_complex_subring p) * (1 - z₁) := by
    apply Subtype.ext
    simp only [B, B', z₁, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubringClass.coe_intCast]
    rw [coefficient_norm_4, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    rfl
  set f : ℕ → Ω := fun i => algebraMap L Ω (κ (B i - B' i)) * x ^ i with hf
  set u : Ω := algebraMap L Ω (κ (B 1 - B' 1)) with hu
  set R : Ω := ∑ i ∈ Finset.range m, f (i + 1 + 1) with hR
  have hsplit : ∑ i ∈ Finset.range (m + 1 + 1), f i = u * x + R := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f, hB0, map_zero, zero_mul, add_zero, zero_add, pow_one]
    ring
  set d : L := torsion_point_coordinate P.e 0 a - torsion_point_coordinate P.e 0 b with hd
  have h_lt_729 : (valuation_exponent_1 0 p : L) = 12 * p := by simp [valuation_exponent_1]
  have local_valuation_transfer_of_variable_family : algebraMap L Ω ((valuation_exponent_1 0 p : L) * d) * x ^ p =
      u * x + ((algebraMap L Ω ((valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 a) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B i)) * x ^ i) -
        (algebraMap L Ω ((valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 b) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B' i)) * x ^ i) + R) := by
    rw [← add_assoc, add_comm (u * x), add_assoc, ← hsplit]
    simp only [f, map_sub, sub_mul, Finset.sum_sub_distrib, hd, mul_sub]
    ring
  have h_le_389 : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R := by
    refine ν.map_le_sum fun i _ => ?_
    simp only [f]
    rw [ν.map_mul, ν.map_pow, h_le_316, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc ((2 * t : ℝ) : WithTop ℝ) ≤ (((i + 1 + 1 : ℕ) : ℝ) * t : ℝ) := by
          refine WithTop.coe_le_coe.2 ?_
          push_cast
          nlinarith
      _ ≤ _ := le_add_of_nonneg_left (hκν _)
  have h_loc_16208 := ν.map_le_sub h_loc_9427 h_loc_11752
  have h_loc_11478 : ν u = 0 := by
    rw [hu, ← h_loc_15245, hB1, map_mul, map_intCast, map_sub, map_one, ν'.map_mul, h_le_7643, zero_add]
    exact h_loc_2242
  have com_102 := valuation_perturbed_linear_term ν h_lt_269 h_le_316 h_loc_11478 h_le_389 h_loc_16208 (by linarith : t < t + 1)
  rw [← local_valuation_transfer_of_variable_family, ν.map_mul, ν.map_pow, h_le_316, ← h_loc_15245, ν'.map_mul, h_lt_729, h_loc_2846, zero_add] at com_102
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rintro h0
    rw [h0, ν'.map_zero, WithTop.top_add] at com_102
    exact WithTop.top_ne_coe com_102
  rw [h_loc_15245, hν d has_matrix_derivative_at_ratio, ← WithTop.coe_nsmul, ← WithTop.coe_add] at com_102
  have h_loc_17422 : (finite_place_order w d : ℝ) + p * t = t := by
    have := WithTop.coe_inj.1 com_102
    rwa [nsmul_eq_mul] at this
  refine ⟨a, b, eva_108 0, eva_108 1, ?_⟩
  rw [finite_place_order_map hwv]
  have h_loc_18163 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h3 : t * p = (prime_ideal_index_1 (F := F) w : ℝ) * ((-finite_place_order v (jInv_1 W) : ℤ) : ℝ) := by
    rw [ht]
    field_simp
  have key : (p : ℝ) * (finite_place_order w d : ℝ) =
      ((p : ℝ) - 1) * ((prime_ideal_index_1 (F := F) w : ℝ) * (finite_place_order v (jInv_1 W) : ℝ)) := by
    push_cast at h3
    linear_combination (p : ℝ) * h_loc_17422 - ((p : ℝ) - 1) * h3
  exact_mod_cast key

end Corollaries_1
