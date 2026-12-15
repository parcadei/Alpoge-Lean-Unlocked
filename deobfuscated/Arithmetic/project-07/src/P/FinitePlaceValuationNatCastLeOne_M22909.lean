module
public import P.GaloisValuationOfLiesOver_M78478
public import P.FinitePlaceOrderMap_M61091
public import P.WeierstrassBoundOfModularConditions_M27291

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_arg_10255

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma finite_place_order_mul_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order u (x * y) = finite_place_order u x + finite_place_order u y := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma finite_place_order_pow (x : K) (n : ℕ) : finite_place_order u (x ^ n) = n * finite_place_order u x := by
  simp [finite_place_order, WithZero.log_pow]

private lemma finite_place_order_eq_zero_of_unit {x : K} (h : u.valuation K x = 1) : finite_place_order u x = 0 := by
  simp [finite_place_order, h]

private lemma valuation_eq_one_of_order_zero_1 {x : K} (hx : x ≠ 0) (h : finite_place_order u x = 0) :
    u.valuation K x = 1 := by
  have wed_100 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [finite_place_order] using h
  rw [← WithZero.exp_log wed_100, hl, WithZero.exp_zero]

private lemma valuation_lt_one_of_order_pos_1 {x : K} (h : 0 < finite_place_order u x) : u.valuation K x < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [finite_place_order] at h
  have wed_100 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) < 0 := by simp only [finite_place_order] at h; omega
  rwa [WithZero.log_lt_iff_lt_exp wed_100, WithZero.exp_zero] at hl

private lemma finite_place_valuation_nat_cast_le_one (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

private lemma right_eq_one_of_mul_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_prime_and_1728_eq_one {p : ℕ} [Fact p.Prime] (h : finite_place_order u (6 * p : K) = 0) :
    u.valuation K p = 1 ∧ u.valuation K 1728 = 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_loc_6545 : u.valuation K (6 * p) = 1 :=
    valuation_eq_one_of_order_zero_1 u (mul_ne_zero (by norm_num) hp0) h
  have h_le_4817 : u.valuation K 6 ≤ 1 := by exact_mod_cast finite_place_valuation_nat_cast_le_one u 6
  have h_le_4976 : u.valuation K 2 ≤ 1 := by exact_mod_cast finite_place_valuation_nat_cast_le_one u 2
  have h_le_6874 : u.valuation K 3 ≤ 1 := by exact_mod_cast finite_place_valuation_nat_cast_le_one u 3
  rw [map_mul] at h_loc_6545
  have abv_100 : u.valuation K 6 = 1 := right_eq_one_of_mul_eq_one h_le_4817 (finite_place_valuation_nat_cast_le_one u p) h_loc_6545
  have h2 : u.valuation K 2 = 1 := by
    refine right_eq_one_of_mul_eq_one h_le_4976 h_le_6874 ?_
    rw [← map_mul]
    norm_num [abv_100]
  refine ⟨right_eq_one_of_mul_eq_one (finite_place_valuation_nat_cast_le_one u p) h_le_4817 (by rw [mul_comm]; exact h_loc_6545), ?_⟩
  have : (1728 : K) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, abv_100, h2]
  simp

private lemma multiple_mem_subgroup {j : K} (h1728 : u.valuation K 1728 = 1) (hj : 0 < finite_place_order u j) :
    u.valuation K (j - 1728) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [h1728]; exact valuation_lt_one_of_order_pos_1 u hj),
    h1728]

private lemma valuation_eq_one_of_close_to_1728_value {j : K} (h1728 : u.valuation K 1728 = 1)
    (hj : 0 < finite_place_order u (j - 1728)) : u.valuation K j = 1 := by
  have : j = (j - 1728) + 1728 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h1728]; exact valuation_lt_one_of_order_pos_1 u hj),
    h1728]

private lemma valuation_eq_one_of_pow_eq_one {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    u.valuation K x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at hx
  have wed_100 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hl : n • WithZero.log (u.valuation K x) = 0 := by
    rw [← WithZero.log_pow, ← map_pow, hx, map_one, WithZero.log_one]
  have hlo_200 : WithZero.log (u.valuation K x) = 0 := by
    simpa [hn] using hl
  rw [← WithZero.exp_log wed_100, hlo_200, WithZero.exp_zero]

private lemma valuation_root_of_unity_sub_one {p : ℕ} (hp : p ≠ 0) {μ : K} (hμ : μ ^ p = 1) (hμ1 : μ ≠ 1)
    (hpu : u.valuation K p = 1) : u.valuation K (μ - 1) = 1 := by
  have hg : ∑ i ∈ Finset.range p, μ ^ i = 0 := by
    have := geom_sum_mul μ p
    rw [hμ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hμ1)
  have hsum : (p : K) = ∑ i ∈ Finset.range p, (1 - μ ^ i) := by
    rw [Finset.sum_sub_distrib, hg]
    simp
  have h_le_3549 : ∀ i, u.valuation K (∑ j ∈ Finset.range i, μ ^ j) ≤ 1 := fun i =>
    Valuation.map_sum_le _ fun j _ => by rw [map_pow, valuation_eq_one_of_pow_eq_one u hp hμ, one_pow]
  have h_loc_5629 : ∀ i ∈ Finset.range p, u.valuation K (1 - μ ^ i) ≤ u.valuation K (μ - 1) := by
    intro i _
    have : 1 - μ ^ i = -((∑ j ∈ Finset.range i, μ ^ j) * (μ - 1)) := by
      rw [geom_sum_mul]; ring
    rw [this, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (h_le_3549 i)
  have has_independent_restrictions : 1 ≤ u.valuation K (μ - 1) := by
    rw [← hpu, hsum]
    exact Valuation.map_sum_le _ h_loc_5629
  refine le_antisymm ?_ has_independent_restrictions
  calc u.valuation K (μ - 1) ≤ max (u.valuation K μ) (u.valuation K 1) := Valuation.map_sub _ _ _
    _ = 1 := by rw [valuation_eq_one_of_pow_eq_one u hp hμ, map_one, max_self]

end h_arg_10255


section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma map_point_ne_zero {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma exists_torsion_action_matrix {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : WeierstrassLevelStructure F L W p ι ζ) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), torsion_action_compatible P.e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ a, ∃ b, P.e b = φ (P.e a) := fun a => by
    refine P.condition_at_zero _ ?_
    rw [← map_nsmul, ← map_nsmul]
    have : p • a = 0 := by
      ext i
      simp
    rw [this, map_zero, map_zero]
  choose g hg using hmem
  let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := P.emi_100 (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => P.emi_100 (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨LinearMap.toMatrix' (G.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg a).symm

end Torsion

private lemma weierstrass_invariant_ratio_pow_twelve_1 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = jInv_1 W ^ 4 * (jInv_1 W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : jInv_1 W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [jInv_1, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, jInv_1]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem weierstrass_of_modular_polynomial
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (analytic_compatibility_1 : modular_torsion_square_and_cube) (h_loc_8291 : torsion_separation_and_pair_fourier_expansions)
    (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (blo_104 : modular_value_eq_discriminant)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (wed_100 : (0 < finite_place_order v (jInv_1 W) ∧ ¬ (3 : ℤ) ∣ finite_place_order v (jInv_1 W)) ∨
      (0 < finite_place_order v (jInv_1 W - 1728) ∧ ¬ (2 : ℤ) ∣ finite_place_order v (jInv_1 W - 1728))) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt_1 w σ ∧
      torsion_action_compatible P.e σ M ∧ ∀ s : ZMod p, M ≠ s • 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_loc_2701 := (valuation_prime_and_1728_eq_one v h_le_5589).2
  have h_le_5332 : finite_place_order w (6 * p : L) = 0 := by
    have := finite_place_order_map hwv (6 * p : F)
    rw [h_le_5589, mul_zero, map_mul, map_natCast, map_ofNat] at this
    exact this
  obtain ⟨hlo_148, h_arg_4921⟩ := valuation_prime_and_1728_eq_one w h_le_5332
  have hj0 : 0 ≤ finite_place_order v (jInv_1 W) := by
    rcases wed_100 with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · rw [finite_place_order_eq_zero_of_unit v (valuation_eq_one_of_close_to_1728_value v h_loc_2701 h)]
  obtain ⟨a, -, ha⟩ := weierstrass_bound_of_modular_conditions h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 hΔ hp
    hζ P hwv h_le_5589 hj0
  obtain ⟨X, hX⟩ : ∃ X : (Fin 2 → ZMod p) → L,
      X = fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 := ⟨_, rfl⟩
  obtain ⟨minimal_polynomial_matrix_identity, h_loc_132⟩ : ∃ minimal_polynomial_matrix_identity : L, minimal_polynomial_matrix_identity = algebraMap F L (jInv_1 W) := ⟨_, rfl⟩
  have he0 : 0 < prime_ideal_index_1 (F := F) w := Ideal.ramificationIdx_pos _ _
  have hY : w.valuation L (X a ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by rw [hX]; exact ha
  have h_mem_1528 : X a ^ 12 / algebraMap F L W.Δ ^ 2 ≠ 0 := fun h => by
    rw [h, map_zero] at hY
    exact zero_ne_one hY
  set ξ := algebraMap F L (W.c₄ * W.c₆ / W.Δ) * X a with hξ
  have ten_101 : ξ ^ 12 = minimal_polynomial_matrix_identity ^ 4 * (minimal_polynomial_matrix_identity - 1728) ^ 6 * (X a ^ 12 / algebraMap F L W.Δ ^ 2) := by
    rw [hξ, mul_pow, ← map_pow, weierstrass_invariant_ratio_pow_twelve_1 W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, h_loc_132]
    ring
  have h12 : minimal_polynomial_matrix_identity ≠ 0 → minimal_polynomial_matrix_identity - 1728 ≠ 0 →
      12 * finite_place_order w ξ = 4 * finite_place_order w minimal_polynomial_matrix_identity + 6 * finite_place_order w (minimal_polynomial_matrix_identity - 1728) := fun h0 h1 => by
    have := finite_place_order_pow w ξ 12
    rw [ten_101, finite_place_order_mul_2 w (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) h_mem_1528,
      finite_place_order_mul_2 w (pow_ne_zero _ h0) (pow_ne_zero _ h1), finite_place_order_pow, finite_place_order_pow,
      finite_place_order_eq_zero_of_unit w hY] at this
    push_cast at this
    linarith
  have h_loc_9963 : ¬ (prime_ideal_index_1 (F := F) w : ℤ) ∣ finite_place_order w ξ := by
    rintro ⟨k, hk⟩
    have he : (prime_ideal_index_1 (F := F) w : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    rcases wed_100 with ⟨hpos, h3⟩ | ⟨hpos, h2⟩
    · have h_loc_11716 : finite_place_order w minimal_polynomial_matrix_identity = prime_ideal_index_1 (F := F) w * finite_place_order v (jInv_1 W) := by
        rw [h_loc_132]; exact finite_place_order_map hwv _
      have h_lt_753 : 0 < finite_place_order w minimal_polynomial_matrix_identity := by rw [h_loc_11716]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := multiple_mem_subgroup w h_arg_4921 h_lt_753
      have h0 : minimal_polynomial_matrix_identity ≠ 0 := by
        rintro rfl
        simp [finite_place_order] at h_lt_753
      have h1 : minimal_polynomial_matrix_identity - 1728 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have := h12 h0 h1
      rw [finite_place_order_eq_zero_of_unit w hj1, h_loc_11716, hk] at this
      refine h3 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
    · have h_loc_11716 : finite_place_order w (minimal_polynomial_matrix_identity - 1728) =
          prime_ideal_index_1 (F := F) w * finite_place_order v (jInv_1 W - 1728) := by
        rw [← finite_place_order_map hwv, map_sub, map_ofNat, h_loc_132]
      have h_lt_753 : 0 < finite_place_order w (minimal_polynomial_matrix_identity - 1728) := by
        rw [h_loc_11716]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := valuation_eq_one_of_close_to_1728_value w h_arg_4921 h_lt_753
      have h0 : minimal_polynomial_matrix_identity ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have h1 : minimal_polynomial_matrix_identity - 1728 ≠ 0 := by
        intro h
        rw [h] at h_lt_753
        simp [finite_place_order] at h_lt_753
      have := h12 h0 h1
      rw [finite_place_order_eq_zero_of_unit w hj1, h_loc_11716, hk] at this
      refine h2 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
  obtain ⟨σ, hσ, homogeneous_component_mem_move⟩ := galois_valuation_of_lies_over hwv ξ h_loc_9963
  obtain ⟨M, hM⟩ := exists_torsion_action_matrix P σ
  refine ⟨σ, M, hσ, hM, fun s hs => ?_⟩
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have h_loc_16783 : w.valuation L ζ = 1 := valuation_eq_one_of_pow_eq_one w hp0 hζ1
  have h_loc_1946 : σ ζ = ζ := by
    by_contra eva_108
    have prime_measure_eq_1 : ζ ≠ 0 := hζ.ne_zero hp0
    have hμ : (σ ζ * ζ⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hζ1, map_one, inv_one, mul_one]
    have hμ1 : σ ζ * ζ⁻¹ ≠ 1 := fun h => eva_108 (by rwa [mul_inv_eq_one₀ prime_measure_eq_1] at h)
    have hdiff : σ ζ - ζ = ζ * (σ ζ * ζ⁻¹ - 1) := by
      field_simp
    have hlt := hσ ζ h_loc_16783.le
    rw [hdiff, map_mul, h_loc_16783, one_mul, valuation_root_of_unity_sub_one w hp0 hμ hμ1 hlo_148] at hlt
    exact lt_irrefl _ hlt
  have dif_105 : M.det = 1 := by
    have hc := P.cyclotomic σ M hM
    rw [h_loc_1946] at hc
    have com_102 : M.det.val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt (by rw [pow_one]; exact hc.symm)
    rw [← ZMod.natCast_zmod_val M.det, com_102, Nat.cast_one]
  rw [hs, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, sq] at dif_105
  have h_lt_686 : M.mulVec a = a ∨ M.mulVec a = -a := by
    rcases mul_self_eq_one_iff.1 dif_105 with rfl | rfl
    · left
      simp [hs]
    · right
      funext i
      fin_cases i <;> simp [hs]
  apply homogeneous_component_mem_move
  have h_loc_23703 : σ (X a) = X (M.mulVec a) := by
    rw [hX]
    simp only
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← map_point_ne_zero σ, hM a]
  rw [hξ, map_mul, AlgEquiv.commutes, h_loc_23703]
  rcases h_lt_686 with h | h
  · rw [h]
  · rw [h, hX]
    simp


end Corollaries_1
