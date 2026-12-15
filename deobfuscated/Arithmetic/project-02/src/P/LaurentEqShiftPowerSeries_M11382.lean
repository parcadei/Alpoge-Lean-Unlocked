import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

variable {R : Type} [CommRing R]

private def laurent_scaling_condition (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) : Prop :=
  ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
    (∀ m < n, (f y).coeff m = 0) ∧ (f y).coeff n = (μ ^ n : Rˣ) * y.coeff n

private theorem laurent_eq_shift_power_series {n : ℤ} {y : R⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    y = single n 1 * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => y.coeff (n + k)) := by
  ext m
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · exact hy m (by omega)
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (by omega)]
    congr 1
    omega

private def coefficient_correction (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) (k : ℤ) : ℕ → R⸨X⸩
  | 0 => 0
  | i + 1 => coefficient_correction μ f z k i + single (k + i)
      ((((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (coefficient_correction μ f z k i)).coeff (k + i))

private theorem approximation_coeff_below_order (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    (hm : m < k) (i : ℕ) : (coefficient_correction μ f z k i).coeff m = 0 := by
  induction i with
  | zero => simp [coefficient_correction]
  | succ i ih =>
    rw [coefficient_correction, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem coeff_stable_of_lt (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    {i j : ℕ} (hij : i ≤ j) (hm : m < k + i) :
    (coefficient_correction μ f z k j).coeff m = (coefficient_correction μ f z k i).coeff m := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [coefficient_correction, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem residual_coeff_vanishes {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : laurent_scaling_condition μ f)
    {z : R⸨X⸩} {k : ℤ} (hz : ∀ m < k, z.coeff m = 0) (i : ℕ) :
    ∀ m < k + i, (z - f (coefficient_correction μ f z k i)).coeff m = 0 := by
  induction i with
  | zero =>
    intro m hm
    simpa [coefficient_correction] using hz m (by simpa using hm)
  | succ i ih =>
    intro m hm
    set c : R := (((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (coefficient_correction μ f z k i)).coeff (k + i)
    have hs := hf (k + i) (single (k + i) c) fun m hm => by
      exact HahnSeries.coeff_single_of_ne (by omega)
    have hsplit : z - f (coefficient_correction μ f z k (i + 1)) =
        (z - f (coefficient_correction μ f z k i)) - f (single (k + i) c) := by
      rw [coefficient_correction, map_add]
      abel
    rw [hsplit, HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le (show m ≤ k + i by push_cast at hm; omega) with h | h
    · rw [ih m h, hs.1 m h, sub_zero]
    · subst h
      rw [hs.2, HahnSeries.coeff_single_same, ← mul_assoc, Units.mul_inv, one_mul, sub_self]

private theorem bijective_of_unit_leading_term {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : laurent_scaling_condition μ f) :
    Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).2 fun y hy => ?_, fun z => ?_⟩
  · by_contra eva_108
    have h := (hf y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hy, HahnSeries.coeff_zero] at h
    exact eva_108 (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  · set k := z.order
    have hz : ∀ m < k, z.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    set y : R⸨X⸩ := single k 1 * HahnSeries.ofPowerSeries ℤ R
      (PowerSeries.mk fun i => (coefficient_correction μ f z k (i + 1)).coeff (k + i))
    have hy : ∀ (i : ℕ), ∀ m < k + i, (y - coefficient_correction μ f z k i).coeff m = 0 := by
      intro i m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
      split_ifs with h
      · rw [approximation_coeff_below_order μ f z (by omega), sub_zero]
      · rw [PowerSeries.coeff_mk]
        have ht' : ((m - k).natAbs : ℤ) = m - k := Int.natAbs_of_nonneg (by omega)
        have ht : k + ((m - k).natAbs : ℤ) = m := by omega
        rw [ht]
        rcases le_total ((m - k).natAbs + 1) i with h' | h'
        · rw [coeff_stable_of_lt μ f z h' (by rw [Nat.cast_add, ht']; omega), sub_self]
        · rw [coeff_stable_of_lt μ f z h' hm, sub_self]
    refine ⟨y, ?_⟩
    ext m
    have hmi : m < k + (((m - k).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
    have e1 := residual_coeff_vanishes f hf hz _ m hmi
    have e2 := (hf _ _ (hy _)).1 m hmi
    rw [map_sub, HahnSeries.coeff_sub] at e2
    rw [HahnSeries.coeff_sub] at e1
    linear_combination e2 - e1

private theorem agree_on_laurent_monomials {Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩}
    (h : Φ (single 1 1) = Ψ (single 1 1)) (n : ℤ) (c : R) : Φ (single n c) = Ψ (single n c) := by
  have e : single (-1 : ℤ) (1 : R) * single 1 1 = 1 := by simp [HahnSeries.single_mul_single]
  have a : Φ (single (-1) 1) * Φ (single 1 1) = 1 := by rw [← map_mul, e, map_one Φ]
  have b : Ψ (single (-1) 1) * Ψ (single 1 1) = 1 := by rw [← map_mul, e, map_one Ψ]
  have hinv : Φ (single (-1) 1) = Ψ (single (-1) 1) :=
    calc Φ (single (-1) 1) = Φ (single (-1) 1) * (Ψ (single (-1) 1) * Ψ (single 1 1)) := by
          rw [b, mul_one]
      _ = (Φ (single (-1) 1) * Φ (single 1 1)) * Ψ (single (-1) 1) := by
          rw [h, mul_comm (Ψ (single (-1) 1)), mul_assoc]
      _ = Ψ (single (-1) 1) := by rw [a, one_mul]
  have bounded_field_representation_one : ∀ n : ℤ, Φ (single n 1) = Ψ (single n 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hk : single ((k : ℤ) + 1) (1 : R) = single (k : ℤ) 1 * single 1 1 := by
        simp [HahnSeries.single_mul_single]
      rw [hk, map_mul, map_mul, ih, h]
    | pred k ih =>
      have hk : single (-(k : ℤ) - 1) (1 : R) = single (-(k : ℤ)) 1 * single (-1) 1 := by
        rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]
      rw [hk, map_mul, map_mul, ih, hinv]
  have hc : single n c = algebraMap R R⸨X⸩ c * single n 1 := by
    rw [algebra_map_eq_single_zero_3, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hc, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, bounded_field_representation_one]

private theorem laurent_hom_ext {μ : Rˣ} (Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hΦ : laurent_scaling_condition μ Φ) (hΨ : laurent_scaling_condition μ Ψ) (h : Φ (single 1 1) = Ψ (single 1 1)) :
    Φ = Ψ := by
  refine AlgHom.ext fun y => ?_
  ext m
  set p : R⸨X⸩ := ∑ j ∈ Finset.Ico y.order (m + 1), single j (y.coeff j) with h_loc_5588
  have hp : Φ p = Ψ p := by
    simp only [h_loc_5588, map_sum]
    exact Finset.sum_congr rfl fun j _ => agree_on_laurent_monomials h j _
  have hr : ∀ i < m + 1, (y - p).coeff i = 0 := by
    intro i hi
    rw [HahnSeries.coeff_sub, h_loc_5588, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases hki : y.order ≤ i
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.2 ⟨hki, hi⟩)
        (fun j _ hj => by simp [Ne.symm hj])]
      simp
    · rw [Finset.sum_eq_zero (fun j hj => by
        have := (Finset.mem_Ico.1 hj).1
        simp [show i ≠ j by omega]), sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hsplit : y = p + (y - p) := by abel
  rw [hsplit, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, hp,
    (hΦ _ _ hr).1 m (by omega), (hΨ _ _ hr).1 m (by omega)]

private def laurent_unit : (R⸨X⸩)ˣ :=
  ⟨single 1 1, single (-1) 1, by simp [HahnSeries.single_mul_single],
    by simp [HahnSeries.single_mul_single]⟩

private theorem parameter_unit_zpow (n : ℤ) : ((laurent_unit ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) = single n 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [laurent_unit, HahnSeries.single_mul_single]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    simp [laurent_unit, HahnSeries.single_mul_single, sub_eq_add_neg]

private theorem coeff_single_mul_power_series (n m : ℤ) (w : PowerSeries R) :
    (single n 1 * HahnSeries.ofPowerSeries ℤ R w).coeff m =
      if m < n then 0 else PowerSeries.coeff (m - n).natAbs w := by
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  simp only [sub_neg]

private theorem exists_laurent_substitution (μ : Rˣ) (u : R⸨X⸩) (h1 : u.coeff 1 = μ)
    (h0 : ∀ n < 1, u.coeff n = 0) :
    ∃ Φ : R⸨X⸩ →ₐ[R] R⸨X⸩, laurent_scaling_condition μ Φ ∧ Φ (single 1 1) = u := by
  set v : PowerSeries R := PowerSeries.mk fun k => u.coeff (1 + k) with wed_100
  have hu : u = single 1 1 * HahnSeries.ofPowerSeries ℤ R v := laurent_eq_shift_power_series h0
  have height_cons_one_le_sum : PowerSeries.constantCoeff v = μ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, wed_100, PowerSeries.coeff_mk]
    simpa using h1
  have hvu : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.2 (height_cons_one_le_sum ▸ μ.isUnit)
  set a : PowerSeries R := PowerSeries.X * v with h_loc_17518
  have ha0 : PowerSeries.constantCoeff a = 0 := by simp [h_loc_17518]
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  let g : PowerSeries R →+* R⸨X⸩ := (HahnSeries.ofPowerSeries ℤ R).comp
    (PowerSeries.substAlgHom (R := R) (S := R) ha : PowerSeries R →ₐ[R] PowerSeries R).toRingHom
  have hg : ∀ f, g f = HahnSeries.ofPowerSeries ℤ R (PowerSeries.subst a f) := fun f => by
    simp [g, PowerSeries.coe_substAlgHom]
  have h_le_6348 : g PowerSeries.X = u := by
    rw [hg, PowerSeries.subst_X ha, h_loc_17518, map_mul, HahnSeries.ofPowerSeries_X, ← hu]
  have hunit : IsUnit u := by
    rw [hu]
    exact laurent_unit.isUnit.mul (hvu.map _)
  have hgu : ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries R), IsUnit (g y) := by
    rintro ⟨_, k, rfl⟩
    simpa [map_pow, h_le_6348] using hunit.pow k
  let h_loc_2802 : R⸨X⸩ →+* R⸨X⸩ := IsLocalization.lift (M := Submonoid.powers PowerSeries.X) hgu
  have h_loc_22864 : ∀ f, h_loc_2802 (HahnSeries.ofPowerSeries ℤ R f) = g f := fun f =>
    IsLocalization.lift_eq (M := Submonoid.powers PowerSeries.X) (S := R⸨X⸩) hgu f
  let Φ : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
    { h_loc_2802 with
      commutes' := fun r => by
        have hC : algebraMap R R⸨X⸩ r = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C r) := by
          rw [algebra_map_eq_single_zero_3, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
        change h_loc_2802 (algebraMap R R⸨X⸩ r) = algebraMap R R⸨X⸩ r
        rw [hC, h_loc_22864, hg, PowerSeries.subst_C]
        rfl }
  have hΦ : ∀ f, Φ (HahnSeries.ofPowerSeries ℤ R f) = g f := h_loc_22864
  have h_loc_20352 : Φ (single 1 1) = u := by rw [← HahnSeries.ofPowerSeries_X, hΦ, h_le_6348]
  set V : (PowerSeries R)ˣ := hvu.unit
  have h_loc_222 : Units.map (Φ : R⸨X⸩ →* R⸨X⸩) laurent_unit =
      laurent_unit * Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* R⸨X⸩) V := by
    ext
    simp [laurent_unit, V, h_loc_20352, ← hu]
  have h_loc_22581 : ∀ n : ℤ, Φ (single n 1) =
      single n 1 * HahnSeries.ofPowerSeries ℤ R ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) := by
    intro n
    have := congrArg Units.val (congrArg (· ^ n) h_loc_222)
    simp only [← map_zpow, mul_zpow, Units.val_mul, Units.coe_map, parameter_unit_zpow] at this
    simpa using this
  have hV : ∀ n : ℤ, PowerSeries.constantCoeff ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) =
      ((μ ^ n : Rˣ) : R) := by
    intro n
    have is_unit_of_matrix_base_change : Units.map ((PowerSeries.constantCoeff (R := R) : PowerSeries R →+* R) : PowerSeries R →* R) V = μ := by
      ext
      simp [V, height_cons_one_le_sum]
    have := congrArg Units.val (congrArg (· ^ n) is_unit_of_matrix_base_change)
    simpa [← map_zpow] using this
  refine ⟨Φ, fun n y hy => ?_, h_loc_20352⟩
  set f : PowerSeries R := PowerSeries.mk fun k => y.coeff (n + k)
  have hy' : y = single n 1 * HahnSeries.ofPowerSeries ℤ R f := laurent_eq_shift_power_series hy
  have h_loc_10489 : Φ y = single n 1 * HahnSeries.ofPowerSeries ℤ R
      (((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.subst a f) := by
    rw [hy', map_mul, h_loc_22581, hΦ, hg, map_mul, mul_assoc]
  have hc : PowerSeries.constantCoeff (PowerSeries.subst a f) = y.coeff n := by
    have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha0 f
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [show PowerSeries.constantCoeff (PowerSeries.subst a f) =
      MvPowerSeries.constantCoeff (PowerSeries.subst a f) from rfl, this,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [h_loc_10489, coeff_single_mul_power_series]
    simp [hm]
  · rw [h_loc_10489, coeff_single_mul_power_series]
    simp only [lt_self_iff_false, ↓reduceIte, sub_self, Int.natAbs_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hV, hc]

theorem integer_ring_condition_5 : unique_laurent_map_of_uniformizer := by
  intro R _ μ u h1 h0
  obtain ⟨Φ, hΦ, hX⟩ := exists_laurent_substitution μ u h1 h0
  have hb := bijective_of_unit_leading_term Φ.toRingHom.toAddMonoidHom hΦ
  refine ⟨AlgEquiv.ofBijective Φ hb, ⟨hΦ, hX⟩, ?_⟩
  rintro Ψ ⟨hΨ, h_loc_14330⟩
  have := laurent_hom_ext (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) Φ hΨ hΦ (by simpa [hX] using h_loc_14330)
  refine AlgEquiv.ext fun y => ?_
  simpa using congrArg (fun F : R⸨X⸩ →ₐ[R] R⸨X⸩ => F y) this

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
