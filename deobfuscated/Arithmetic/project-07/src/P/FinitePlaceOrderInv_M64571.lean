module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666
public import P.GaloisValuationOfLiesOver_M78478
public import P.FinitePlaceOrderAlgebraMap_M90015

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Order

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem finite_place_order_mul_of_ne_zero {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order w (x * y) = finite_place_order w x + finite_place_order w y := by
  unfold finite_place_order
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem finite_place_order_zpow (x : L) (k : ℤ) : finite_place_order w (x ^ k) = k * finite_place_order w x := by
  unfold finite_place_order
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem finite_place_order_inv_1 (x : L) : finite_place_order w x⁻¹ = -finite_place_order w x := by
  simpa using finite_place_order_zpow w x (-1)

private theorem order_nonneg_iff_valuation_le_one_2 {x : L} (hx : x ≠ 0) : 0 ≤ finite_place_order w x ↔ w.valuation L x ≤ 1 := by
  unfold finite_place_order
  rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx),
    WithZero.exp_zero]

private theorem finite_place_order_prod (s : Finset L) (hs : ∀ x ∈ s, x ≠ 0) :
    finite_place_order w (∏ x ∈ s, x) = ∑ x ∈ s, finite_place_order w x := by
  induction s using Finset.induction_on with
  | empty => simp [finite_place_order]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      finite_place_order_mul_of_ne_zero w (hs a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun x hx => hs x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]

end Order
section Inertia

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]

private theorem IsInertiaAt_1.valuation_differential_le_log_deriv {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt_1 w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_le _ hx (hσ x hx).le

private theorem IsInertiaAt_1.valuation_lt_one_of_regular {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt_1 w σ) {x : L} (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hx (hσ x hx.le)

private theorem IsInertiaAt_1.mul {w : HeightOneSpectrum (𝓞 L)} {σ τ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt_1 w σ) (hτ : IsInertiaAt_1 w τ) : IsInertiaAt_1 w (σ * τ) := by
  intro x hx
  have h : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
    rw [AlgEquiv.mul_apply, map_sub]
    ring
  rw [h]
  exact Valuation.map_add_lt _ (hσ.valuation_lt_one_of_regular (hτ x hx)) (hσ x hx)

private theorem one_is_inertia (w : HeightOneSpectrum (𝓞 L)) : IsInertiaAt_1 w (1 : L ≃ₐ[F] L) :=
  fun x _ => by simp

private def prime_stabilizer [FiniteDimensional F L] (w : HeightOneSpectrum (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | IsInertiaAt_1 w σ}
  one_mem' := one_is_inertia w
  mul_mem' hσ hτ := IsInertiaAt_1.mul hσ hτ
  inv_mem' := by
    intro σ hσ
    have ten_101 : ∀ n : ℕ, IsInertiaAt_1 w (σ ^ n) := by
      intro n
      induction n with
      | zero => exact one_is_inertia w
      | succ n ih => rw [pow_succ]; exact ih.mul hσ
    have h : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
        pow_orderOf_eq_one]
    show IsInertiaAt_1 w σ⁻¹
    rw [← h]
    exact ten_101 _

private theorem order_automorphism_mul {w : HeightOneSpectrum (𝓞 L)} {τ : L ≃ₐ[F] L}
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (τ x) ≤ 1) {ϖ : L}
    (hϖ : finite_place_order w ϖ = 1) {x : L} (hx : x ≠ 0) : finite_place_order w (τ x) = finite_place_order w x * finite_place_order w (τ ϖ) := by
  have h_ne_zero_1094 : ϖ ≠ 0 := by
    rintro rfl
    simp [finite_place_order] at hϖ
  have matrix_comparison_of_local_data : ϖ ^ finite_place_order w x ≠ 0 := zpow_ne_zero _ h_ne_zero_1094
  set u := x * (ϖ ^ finite_place_order w x)⁻¹ with h_arg_6372
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero matrix_comparison_of_local_data)
  have h_ne_zero_1202 : τ u ≠ 0 := by simpa using hu0
  have hu : finite_place_order w u = 0 := by
    rw [finite_place_order_mul_of_ne_zero w hx (inv_ne_zero matrix_comparison_of_local_data), finite_place_order_inv_1, finite_place_order_zpow, hϖ]
    ring
  have h_loc_5363 : finite_place_order w (τ u) = 0 := by
    have h1 : 0 ≤ finite_place_order w (τ u) :=
      (order_nonneg_iff_valuation_le_one_2 w h_ne_zero_1202).2 (hτ u ((order_nonneg_iff_valuation_le_one_2 w hu0).1 hu.ge))
    have hu' : finite_place_order w u⁻¹ = 0 := by rw [finite_place_order_inv_1, hu, neg_zero]
    have h2 : 0 ≤ finite_place_order w (τ u⁻¹) :=
      (order_nonneg_iff_valuation_le_one_2 w (by simpa using hu0)).2
        (hτ _ ((order_nonneg_iff_valuation_le_one_2 w (inv_ne_zero hu0)).1 hu'.ge))
    rw [map_inv₀, finite_place_order_inv_1] at h2
    omega
  have hx' : x = u * ϖ ^ finite_place_order w x := by
    rw [h_arg_6372, mul_assoc, inv_mul_cancel₀ matrix_comparison_of_local_data, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, map_zpow₀, finite_place_order_mul_of_ne_zero w h_ne_zero_1202 (zpow_ne_zero _ (by simpa using h_ne_zero_1094)), h_loc_5363,
    finite_place_order_zpow]
  ring

private theorem order_stabilizer_apply [FiniteDimensional F L] {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ prime_stabilizer w) (x : L) : finite_place_order w (σ x) = finite_place_order w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, h_loc_11459⟩ := w.valuation_exists_uniformizer L
  have hϖ : finite_place_order w ϖ = 1 := by simp [finite_place_order, h_loc_11459]
  have h_ne_zero_1094 : ϖ ≠ 0 := by
    rintro rfl
    simp [finite_place_order] at hϖ
  have hσ' : IsInertiaAt_1 w σ⁻¹ := (prime_stabilizer w).inv_mem hσ
  have hc : finite_place_order w (σ ϖ) * finite_place_order w (σ⁻¹ ϖ) = 1 := by
    have h := order_automorphism_mul (τ := σ⁻¹) (fun y hy => hσ'.valuation_differential_le_log_deriv hy) hϖ
      (x := σ ϖ) (by simpa using h_ne_zero_1094)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, hϖ] at h
    exact h.symm
  have hc0 : 0 ≤ finite_place_order w (σ ϖ) :=
    (order_nonneg_iff_valuation_le_one_2 w (by simpa using h_ne_zero_1094)).2
      ((show IsInertiaAt_1 w σ from hσ).valuation_differential_le_log_deriv ((order_nonneg_iff_valuation_le_one_2 w h_ne_zero_1094).1 (by omega)))
  have hc1 : finite_place_order w (σ ϖ) = 1 := Int.eq_one_of_mul_eq_one_right hc0 hc
  rw [order_automorphism_mul (fun y hy => (show IsInertiaAt_1 w σ from hσ).valuation_differential_le_log_deriv hy) hϖ hx, hc1,
    mul_one]

end Inertia
section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L] {W : WeierstrassCurve F} {p : ℕ}

private theorem torsion_action_compatible.torsion_action_unique
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    {σ : L ≃ₐ[F] L} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : torsion_action_compatible e σ M)
    (h' : torsion_action_compatible e σ M') : M = M' := by
  have wed_100 : ∀ v, M.mulVec v = M'.mulVec v := fun v => he ((h v).symm.trans (h' v))
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (wed_100 (Pi.single j 1)) i

private theorem torsion_action_one (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    torsion_action_compatible e (1 : L ≃ₐ[F] L) 1 := by
  intro v
  rw [Matrix.one_mulVec]
  generalize e v = P
  cases P <;> rfl

private theorem torsion_action_compatible.mul {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point}
    {σ τ : L ≃ₐ[F] L} {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : torsion_action_compatible e σ M)
    (hτ : torsion_action_compatible e τ N) : torsion_action_compatible e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) :=
    AlgHom.ext fun _ => rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private theorem exists_torsion_action_matrix [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (lie_bracket_eq_zero_of_ne : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), torsion_action_compatible e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ v, φ (e v) ∈ e.range := by
    intro v
    refine lie_bracket_eq_zero_of_ne _ ?_
    have wed_100 : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, ← map_nsmul, wed_100, map_zero, map_zero]
  choose g hg using hmem
  have log_height_add_le_of_finrank_le : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    apply he
    rw [hg, map_add, map_add, map_add, hg, hg]
  let f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := he (by rw [hg, map_zero, map_zero])
      map_add' := log_height_add_le_of_finrank_le }
  refine ⟨LinearMap.toMatrix' (f.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg v).symm

private noncomputable def torsion_galois_representation_1 [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (lie_bracket_eq_zero_of_ne : ∀ T, p • T = 0 → T ∈ e.range) : (L ≃ₐ[F] L) →* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => (exists_torsion_action_matrix he lie_bracket_eq_zero_of_ne σ).choose
      map_one' := (exists_torsion_action_matrix he lie_bracket_eq_zero_of_ne 1).choose_spec.torsion_action_unique he
        (torsion_action_one e)
      map_mul' := fun σ τ => (exists_torsion_action_matrix he lie_bracket_eq_zero_of_ne (σ * τ)).choose_spec.torsion_action_unique he
        ((exists_torsion_action_matrix he lie_bracket_eq_zero_of_ne σ).choose_spec.mul
          (exists_torsion_action_matrix he lie_bracket_eq_zero_of_ne τ).choose_spec) }

private theorem torsion_representation_compatible [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (lie_bracket_eq_zero_of_ne : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    torsion_action_compatible e σ (torsion_galois_representation_1 he lie_bracket_eq_zero_of_ne σ : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  (exists_torsion_action_matrix he lie_bracket_eq_zero_of_ne σ).choose_spec

end Torsion
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem modular_valuation_consequence
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_arg_8061 : torsion_expansion_initial_coefficients) (h_subset_63 : polynomial_valuation_principle)
    (h_loc_3705 : number_field_dedekind_condition) (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (wed_100 : 0 < -finite_place_order v (jInv_1 W) ∧ -finite_place_order v (jInv_1 W) < p) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt_1 w σ ∧
      torsion_action_compatible P.e σ M ∧ orderOf M = p := by
  obtain ⟨y, hy0, h_loc_1101, m, hm, h_loc_22616⟩ := modular_valuation_reduction_1 h_mem_374 h_le_3977 h_loc_13771 analytic_compatibility_1 h_loc_8291
    h_loc_8905 h_loc_3778 h_mem_1851 h_mem_1090 blo_104 h_arg_8061 h_subset_63 h_loc_3705 h_lt_508 h_le_3344 hΔ hp hζ P hwv h_le_5589 wed_100
  by_contra eva_108
  set I := prime_stabilizer (F := F) w with hI
  set ρ := (torsion_galois_representation_1 P.emi_100 P.condition_at_zero).comp I.subtype with hρ
  have hcard : ¬ p ∣ Nat.card ρ.range := by
    intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨σ, hσ⟩ := g.2
    have h_loc_11950 : orderOf ((ρ σ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = p := by
      rw [orderOf_units, hσ, Subgroup.orderOf_coe, hg]
    exact eva_108 ⟨σ, _, σ.2, torsion_representation_compatible P.emi_100 P.condition_at_zero (σ : L ≃ₐ[F] L),
      h_loc_11950⟩
  have exists_det_difference_representation : ρ.ker ≤ MulAction.stabilizer I y := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff]
    have h1 : (torsion_galois_representation_1 P.emi_100 P.condition_at_zero (σ : L ≃ₐ[F] L) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
      rw [MonoidHom.mem_ker] at hσ
      exact congrArg Units.val hσ
    have h2 := torsion_representation_compatible P.emi_100 P.condition_at_zero (σ : L ≃ₐ[F] L)
    rw [h1] at h2
    exact h_loc_1101 _ h2
  have hk : ¬ p ∣ (MulAction.orbit I y).ncard := by
    rw [← MulAction.index_stabilizer]
    exact fun h => hcard ((Subgroup.index_ker ρ) ▸ h.trans (Subgroup.index_dvd_of_le exists_det_difference_representation))
  have hfin : (MulAction.orbit I y).Finite := Set.finite_range fun g : I => g • y
  set s := hfin.toFinset with h_arg_4937
  have hmem : ∀ x, x ∈ s ↔ ∃ g : I, (g : L ≃ₐ[F] L) y = x := by
    intro x
    rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    rfl
  have hs : ∀ x ∈ s, x ≠ 0 ∧ finite_place_order w x = finite_place_order w y := by
    intro x hx
    obtain ⟨g, rfl⟩ := (hmem x).1 hx
    exact ⟨by simpa using hy0, order_stabilizer_apply g.2 y⟩
  have h_loc_13507 : finite_place_order w (∏ x ∈ s, x) = s.card * finite_place_order w y := by
    rw [finite_place_order_prod w s fun x hx => (hs x hx).1, Finset.sum_congr rfl fun x hx => (hs x hx).2,
      Finset.sum_const, nsmul_eq_mul]
  have hfix : ∀ σ ∈ I, σ (∏ x ∈ s, x) = ∏ x ∈ s, x := by
    intro σ hσ
    rw [map_prod]
    refine Finset.prod_nbij' (fun x => σ x) (fun x => σ.symm x) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩ * g, rfl⟩
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩⁻¹ * g, rfl⟩
    · intro x _
      simp
    · intro x _
      simp
  have hN : 0 < prime_ideal_index_1 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h_loc_9963 : ¬ (prime_ideal_index_1 (F := F) w : ℤ) ∣ finite_place_order w (∏ x ∈ s, x) := by
    rw [h_loc_13507]
    rintro ⟨t, ht⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have h1 : (prime_ideal_index_1 (F := F) w : ℤ) * (s.card * m) =
        prime_ideal_index_1 (F := F) w * (p * t) := by
      linear_combination (-(s.card : ℤ)) * h_loc_22616 + (p : ℤ) * ht
    have h2 := mul_left_cancel₀ (by exact_mod_cast hN.ne') h1
    rcases hpz.dvd_or_dvd ⟨t, h2⟩ with h3 | h3
    · rw [← Set.ncard_eq_toFinset_card _ hfin] at h3
      exact hk (Int.natCast_dvd_natCast.mp h3)
    · exact hm h3
  obtain ⟨σ, hσ, h_loc_10208⟩ := galois_valuation_of_lies_over hwv _ h_loc_9963
  exact h_loc_10208 (hfix σ hσ)

end Corollaries_1
