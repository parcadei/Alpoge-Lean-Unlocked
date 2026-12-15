import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open HahnSeries (single)

variable {R : Type} [CommRing R]

private lemma coeff_mul_eq_zero_of_lt {x y : R⸨X⸩} {p q : ℤ} (hx : ∀ m < p, x.coeff m = 0)
    (hy : ∀ m < q, y.coeff m = 0) : ∀ m < p + q, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : weighted_polynomial_degree.1 < p
  · rw [hx _ h, zero_mul]
  · rw [hy weighted_polynomial_degree.2 (by omega), mul_zero]

private lemma coordinate_bounds_multiset_add {I : Ideal R} {x y : R⸨X⸩} (hx : BoundedFiltration (I : Set R) x)
    (hy : BoundedFiltration (I : Set R) y) : BoundedFiltration (I : Set R) (x + y) := fun n => by
  rw [HahnSeries.coeff_add]; exact I.add_mem (hx n) (hy n)

private lemma bounded_filtration_neg {I : Ideal R} {x : R⸨X⸩} (hx : BoundedFiltration (I : Set R) x) :
    BoundedFiltration (I : Set R) (-x) := fun n => by
  rw [HahnSeries.coeff_neg]; exact I.neg_mem (hx n)

private lemma bounded_filtration_mul {I : Ideal R} (x : R⸨X⸩) {y : R⸨X⸩} (hy : BoundedFiltration (I : Set R) y) :
    BoundedFiltration (I : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact I.sum_mem fun weighted_polynomial_degree _ => I.mul_mem_left _ (hy weighted_polynomial_degree.2)

private lemma bounded_filtration_mul_right {I : Ideal R} {x : R⸨X⸩} (y : R⸨X⸩) (hx : BoundedFiltration (I : Set R) x) :
    BoundedFiltration (I : Set R) (x * y) := by
  rw [mul_comm]; exact bounded_filtration_mul y hx

private lemma bounded_filtration_mul_ideal_sq {I : Ideal R} {x y : R⸨X⸩} (hx : BoundedFiltration (I : Set R) x)
    (hy : BoundedFiltration (I : Set R) y) : BoundedFiltration ((I ^ 2 : Ideal R) : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun weighted_polynomial_degree _ => by rw [pow_two]; exact Ideal.mul_mem_mul (hx weighted_polynomial_degree.1) (hy weighted_polynomial_degree.2)

private lemma coeff_mem_of_single {S : Type} [CommRing S] (F : R⸨X⸩ →+ S⸨X⸩)
    (A : AddSubgroup S)
    (hF : ∀ (N : ℤ) (y : R⸨X⸩), (∀ m < N, y.coeff m = 0) → ∀ m < N, (F y).coeff m = 0)
    (hs : ∀ k c n, (F (single k c)).coeff n ∈ A) (y : R⸨X⸩) (n : ℤ) : (F y).coeff n ∈ A := by
  obtain ⟨P, hP⟩ : ∃ P : R⸨X⸩, P = ∑ k ∈ Finset.Ico y.order (n + 1), single k (y.coeff k) :=
    ⟨_, rfl⟩
  have hz : ∀ m < n + 1, (y - P).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, hP, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases h : m ∈ Finset.Ico y.order (n + 1)
    · rw [Finset.sum_eq_single_of_mem m h (fun b _ hb => by simp [Ne.symm hb])]
      simp
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show m ≠ b from fun e => h (e ▸ hb)]),
        sub_zero]
      rw [Finset.mem_Ico] at h
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have h1 : F y = F P + F (y - P) := by rw [← map_add, add_sub_cancel]
  rw [h1, HahnSeries.coeff_add, hF _ _ hz n (lt_add_one n), add_zero, hP, map_sum,
    HahnSeries.coeff_sum]
  exact A.sum_mem fun k _ => hs k _ n

private lemma single_integer_induction (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (height_linear_forms_le : ∀ (k : ℤ) c, P (single k c) → P (single (k + 1) c))
    (h_loc_3218 : ∀ (k : ℤ) c, P (single k c) → P (single (k - 1) c)) (k : ℤ) (c : R) :
    P (single k c) := by
  induction k using Int.induction_on with
  | zero => exact h0 c
  | succ k ih => exact height_linear_forms_le _ _ ih
  | pred k ih => exact h_loc_3218 _ _ ih

private lemma single_zero_eq_algebra_map (c : R) : (single 0 c : R⸨X⸩) = algebraMap R R⸨X⸩ c := by
  simp [HahnSeries.algebraMap_apply']

private lemma single_one_mul_single_neg_one :
    (single 1 1 : R⸨X⸩) * single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single, mul_one]; rfl

private lemma laurent_derivative_single (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c : R⸨X⸩) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp [zsmul_eq_mul]
  · simp [h, show n + 1 ≠ k by omega]

private lemma bounded_filtration_zero (I : Ideal R) : BoundedFiltration (I : Set R) (0 : R⸨X⸩) := fun n => by
  rw [HahnSeries.coeff_zero]; exact I.zero_mem

private lemma right_inverse_unique {w a b : R⸨X⸩} (ha : w * a = 1) (hb : w * b = 1) : a = b := by
  linear_combination b * ha - a * hb

private lemma single_add_eq_mul (k : ℤ) (c : R) :
    (single (k + 1) c : R⸨X⸩) = single k c * single 1 1 := by
  rw [HahnSeries.single_mul_single, mul_one]

private lemma single_sub_one_eq_mul (k : ℤ) (c : R) :
    (single (k - 1) c : R⸨X⸩) = single k c * single (-1) 1 := by
  rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]

private lemma single_induction_of_unit_powers (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hX : P (single 1 1)) (h_loc_15161 : P (single (-1) 1))
    (k : ℤ) (c : R) : P (single k c) :=
  single_integer_induction P h0 (fun k c h => by rw [single_add_eq_mul]; exact hmul _ _ h hX)
    (fun k c h => by rw [single_sub_one_eq_mul]; exact hmul _ _ h h_loc_15161) k c

private lemma has_unit_multiplier_refl : has_unit_multiplier (1 : Rˣ) (AlgEquiv.refl : R⸨X⸩ ≃ₐ[R] R⸨X⸩) :=
  fun n y hy => ⟨hy, by rw [one_zpow, Units.val_one, one_mul]; rfl⟩

private lemma unit_multiplier_symm {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ) :
    has_unit_multiplier μ⁻¹ Φ.symm := by
  intro n y hy
  have hyz : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
  have hei_109 : ∀ m < n, (Φ.symm y).coeff m = 0 := by
    intro m hm
    by_contra h_le_1494
    have h_loc_8439 : Φ.symm y ≠ 0 := fun h => h_le_1494 (by rw [h, HahnSeries.coeff_zero])
    have h_loc_11950 : (Φ.symm y).order < n :=
      lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero h_le_1494) hm
    have h := (hΦ (Φ.symm y).order (Φ.symm y) fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hyz, hy _ h_loc_11950] at h
    exact h_loc_8439 (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  refine ⟨hei_109, ?_⟩
  have h2 := (hΦ n (Φ.symm y) hei_109).2
  rw [hyz] at h2
  rw [h2, ← mul_assoc, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, one_mul]

private lemma has_unit_multiplier_trans {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ)
    (hΨ : has_unit_multiplier ν Ψ) : has_unit_multiplier (μ * ν) (Φ.trans Ψ) := by
  intro n y hy
  obtain ⟨h1, h2⟩ := hΦ n y hy
  obtain ⟨h3, h4⟩ := hΨ n (Φ y) h1
  refine ⟨h3, ?_⟩
  rw [AlgEquiv.trans_apply, h4, h2, mul_zpow, Units.val_mul]
  ring

private def small_range_specialization (μ : Rˣ) : R⸨X⸩ →+ R⸨X⸩ where
  toFun y := ⟨fun n => ((μ ^ n : Rˣ) : R) * y.coeff n,
    y.isPWO_support.mono fun n hn h => hn (by simp only [h, mul_zero])⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

private lemma coeff_small_range_specialization (μ : Rˣ) (y : R⸨X⸩) (n : ℤ) :
    (small_range_specialization μ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n := rfl

private lemma specialization_single (μ : Rˣ) (k : ℤ) (c : R) :
    small_range_specialization μ (single k c) = single k (((μ ^ k : Rˣ) : R) * c) := by
  ext n
  rw [coeff_small_range_specialization, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

private lemma coeff_multiplier_sub_zero {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ) :
    ∀ m < (1 : ℤ), (Φ (single 1 1) - single 1 1).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_sub, (hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne
    (by omega)).1 m hm, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

private lemma exists_laurent_scaling_equiv (hex : unique_laurent_map_of_uniformizer) (μ : Rˣ) : ∃ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩,
    has_unit_multiplier μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n := by
  obtain ⟨Φ, ⟨hΦ, hX⟩, -⟩ := hex R μ (single 1 (μ : R)) (HahnSeries.coeff_single_same _ _)
    (fun n hn => HahnSeries.coeff_single_of_ne (by omega))
  refine ⟨Φ, hΦ, fun y n => ?_⟩
  have h_loc_15161 : Φ (single (-1) 1) = single (-1) ((μ⁻¹ : Rˣ) : R) := by
    refine right_inverse_unique (w := single 1 (μ : R)) ?_ ?_
    · rw [← hX, ← map_mul, single_one_mul_single_neg_one, map_one]
    · rw [HahnSeries.single_mul_single, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have hs : ∀ (k : ℤ) (c : R), Φ (single k c) = small_range_specialization μ (single k c) := by
    refine single_integer_induction (fun y => Φ y = small_range_specialization μ y) (fun c => ?_) (fun k c h => ?_)
      (fun k c h => ?_)
    · rw [specialization_single, single_zero_eq_algebra_map, Φ.commutes, zpow_zero, Units.val_one,
        one_mul, single_zero_eq_algebra_map]
    · simp only [specialization_single] at h ⊢
      rw [single_add_eq_mul, map_mul, h, hX, HahnSeries.single_mul_single, zpow_add_one,
        Units.val_mul]
      congr 1; ring
    · simp only [specialization_single] at h ⊢
      rw [single_sub_one_eq_mul, map_mul, h, h_loc_15161, HahnSeries.single_mul_single, ← sub_eq_add_neg,
        zpow_sub_one, Units.val_mul]
      congr 1; ring
  have key := coeff_mem_of_single ((Φ : R⸨X⸩ →+* R⸨X⸩).toAddMonoidHom - small_range_specialization μ) ⊥
    (fun N z hz m hm => by
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, coeff_small_range_specialization, (hΦ N z hz).1 m hm, hz m hm,
        mul_zero, sub_zero])
    (fun k c n => by
      rw [AddSubgroup.mem_bot]
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, coeff_small_range_specialization]
      rw [hs, coeff_small_range_specialization, sub_self]) y n
  rw [AddSubgroup.mem_bot] at key
  simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    RingHom.coe_coe, HahnSeries.coeff_sub, coeff_small_range_specialization] at key
  exact sub_eq_zero.1 key

private lemma laurent_map_add {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x + y).map ρ = x.map ρ + y.map ρ := by
  ext; simp

private lemma laurent_map_mul {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

private lemma laurent_map_one {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (1 : R⸨X⸩).map ρ = 1 := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
  split_ifs <;> simp

private lemma map_single_laurent {R' : Type} [CommRing R'] (ρ : R →+* R') (k : ℤ) (c : R) :
    (single k c : R⸨X⸩).map ρ = single k (ρ c) := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma exists_laurent_equiv_map (hex : unique_laurent_map_of_uniformizer) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ)
    (R' : Type) [CommRing R'] (ρ : R →+* R') : ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩,
      has_unit_multiplier (Units.map (ρ : R →* R') μ) Φ' ∧ ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  have hu := hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨Φ', ⟨h_analytic_55, hX'⟩, -⟩ := hex R' (Units.map (ρ : R →* R') μ) ((Φ (single 1 1)).map ρ)
    (by rw [HahnSeries.map_coeff, hu.2, HahnSeries.coeff_single_same, mul_one, zpow_one]; rfl)
    (fun n hn => by rw [HahnSeries.map_coeff, hu.1 n hn, map_zero])
  refine ⟨Φ', h_analytic_55, fun y => ?_⟩
  have hX : Φ' ((single 1 1 : R⸨X⸩).map ρ) = (Φ (single 1 1)).map ρ := by
    rw [map_single_laurent, map_one, hX']
  have h_loc_15161 : Φ' ((single (-1) 1 : R⸨X⸩).map ρ) = (Φ (single (-1) 1)).map ρ := by
    refine right_inverse_unique (w := (Φ (single 1 1)).map ρ) ?_ ?_
    · rw [← hX, ← map_mul, ← laurent_map_mul, single_one_mul_single_neg_one, laurent_map_one,
        map_one]
    · rw [← laurent_map_mul, ← map_mul, single_one_mul_single_neg_one, map_one, laurent_map_one]
  have hs : ∀ (k : ℤ) (c : R), Φ' ((single k c : R⸨X⸩).map ρ) = (Φ (single k c)).map ρ := by
    refine single_induction_of_unit_powers (fun y => Φ' (y.map ρ) = (Φ y).map ρ) (fun c => ?_)
      (fun a b ha hb => ?_) hX h_loc_15161
    · rw [map_single_laurent, single_zero_eq_algebra_map, single_zero_eq_algebra_map, Φ'.commutes, Φ.commutes,
        ← single_zero_eq_algebra_map, ← single_zero_eq_algebra_map, map_single_laurent]
    · rw [laurent_map_mul, map_mul, ha, hb, map_mul, laurent_map_mul]
  let F : R⸨X⸩ →+ R'⸨X⸩ := AddMonoidHom.mk' (fun y => Φ' (y.map ρ) - (Φ y).map ρ) fun a b => by
    simp only [laurent_map_add, map_add]; abel
  have key := coeff_mem_of_single F ⊥
    (fun N z hz m hm => by
      have h1 : ∀ m < N, (z.map ρ).coeff m = 0 := fun m hm => by
        rw [HahnSeries.map_coeff, hz m hm, map_zero]
      simp only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, HahnSeries.map_coeff,
        (h_analytic_55 N _ h1).1 m hm, (hΦ N z hz).1 m hm, map_zero, sub_zero])
    (fun k c n => by simp only [F, AddMonoidHom.mk'_apply, hs, sub_self, HahnSeries.coeff_zero,
      AddSubgroup.zero_mem])
  ext n
  have := key y n
  rw [AddSubgroup.mem_bot] at this
  simpa only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, sub_eq_zero] using this

private lemma derivative_coeff_zero_of_weight_lt {N : ℤ} {y : R⸨X⸩} (hy : ∀ m < N, y.coeff m = 0) :
    ∀ m < N - 1, (LaurentSeries.derivative R y).coeff m = 0 := by
  intro m hm
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by omega), smul_zero]

private lemma bounded_filtration_linearization {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ) (I : Ideal R)
    (he : BoundedFiltration (I : Set R) (Φ (single 1 1) - single 1 1)) (y : R⸨X⸩) :
    BoundedFiltration (I : Set R) (Φ y - y) ∧ BoundedFiltration ((I ^ 2 : Ideal R) : Set R)
      (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y) := by
  set X : R⸨X⸩ := single 1 1 with h_loc_21112
  set invariant_form_matrix : R⸨X⸩ := single (-1) 1 with h_arg_3857
  set u := Φ X with h_arg_9824
  set v := Φ invariant_form_matrix with h_arg_12360
  have h_loc_13173 : X * invariant_form_matrix = 1 := single_one_mul_single_neg_one
  have huv : u * v = 1 := by rw [h_arg_9824, h_arg_12360, ← map_mul, h_loc_13173, map_one]
  have h_loc_5340 : BoundedFiltration (I : Set R) (v - invariant_form_matrix) := by
    rw [show v - invariant_form_matrix = -(invariant_form_matrix * v) * (u - X) by linear_combination invariant_form_matrix * huv - v * h_loc_13173]
    exact bounded_filtration_mul _ he
  have h_loc_473 : BoundedFiltration (I : Set R) (invariant_form_matrix - v) := by rw [← neg_sub]; exact bounded_filtration_neg h_loc_5340
  have hs : ∀ (k : ℤ) (c : R), BoundedFiltration (I : Set R) (Φ (single k c) - single k c) ∧
      BoundedFiltration ((I ^ 2 : Ideal R) : Set R) (Φ (single k c) - single k c -
        (u - X) * LaurentSeries.derivative R (single k c)) := by
    refine single_integer_induction (fun y => BoundedFiltration (I : Set R) (Φ y - y) ∧
      BoundedFiltration ((I ^ 2 : Ideal R) : Set R) (Φ y - y - (u - X) * LaurentSeries.derivative R y))
      (fun c => ?_) (fun k c h => ?_) (fun k c h => ?_)
    · rw [laurent_derivative_single, Int.cast_zero, zero_mul, HahnSeries.single_eq_zero, mul_zero,
        single_zero_eq_algebra_map, Φ.commutes, sub_self, sub_zero]
      exact ⟨bounded_filtration_zero _, bounded_filtration_zero _⟩
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k + 1) c) =
          LaurentSeries.derivative R (single k c) * X + single k c := by
        rw [laurent_derivative_single, laurent_derivative_single, h_loc_21112, HahnSeries.single_mul_single,
          add_sub_cancel_right, sub_add_cancel, mul_one, ← HahnSeries.single_add]
        congr 1; push_cast; ring
      have hm : Φ (single (k + 1) c) = Φ (single k c) * u := by rw [single_add_eq_mul, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k + 1) c) - single (k + 1) c = (Φ (single k c) - single k c) * u +
          single k c * (u - X) by rw [hm, single_add_eq_mul]; ring]
        exact coordinate_bounds_multiset_add (bounded_filtration_mul_right u h1) (bounded_filtration_mul _ he)
      · rw [show Φ (single (k + 1) c) - single (k + 1) c -
            (u - X) * LaurentSeries.derivative R (single (k + 1) c) =
          (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * X +
            (Φ (single k c) - single k c) * (u - X) by rw [hm, hd, single_add_eq_mul]; ring]
        exact coordinate_bounds_multiset_add (bounded_filtration_mul_right X h2) (bounded_filtration_mul_ideal_sq h1 he)
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k - 1) c) =
          LaurentSeries.derivative R (single k c) * invariant_form_matrix - single k c * invariant_form_matrix * invariant_form_matrix := by
        rw [laurent_derivative_single, laurent_derivative_single, h_arg_3857, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          show k - 1 + -1 = k - 1 - 1 by ring, show k + -1 + -1 = k - 1 - 1 by ring,
          ← HahnSeries.single_sub]
        congr 1; push_cast; ring
      have hm : Φ (single (k - 1) c) = Φ (single k c) * v := by rw [single_sub_one_eq_mul, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k - 1) c) - single (k - 1) c = (Φ (single k c) - single k c) * v +
          single k c * (v - invariant_form_matrix) by rw [hm, single_sub_one_eq_mul]; ring]
        exact coordinate_bounds_multiset_add (bounded_filtration_mul_right v h1) (bounded_filtration_mul _ h_loc_5340)
      · rw [show Φ (single (k - 1) c) - single (k - 1) c -
            (u - X) * LaurentSeries.derivative R (single (k - 1) c) =
          single k c * (invariant_form_matrix * ((u - X) * (invariant_form_matrix - v))) +
            (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * v +
            LaurentSeries.derivative R (single k c) * ((u - X) * (v - invariant_form_matrix)) by
          rw [hm, hd, single_sub_one_eq_mul]
          linear_combination (single k c * invariant_form_matrix) * huv - (single k c * v) * h_loc_13173]
        exact coordinate_bounds_multiset_add (coordinate_bounds_multiset_add (bounded_filtration_mul _ (bounded_filtration_mul _ (bounded_filtration_mul_ideal_sq he h_loc_473)))
          (bounded_filtration_mul_right v h2)) (bounded_filtration_mul _ (bounded_filtration_mul_ideal_sq he h_loc_5340))
  have heN := coeff_multiplier_sub_zero hΦ
  let F₁ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk' (fun y => Φ y - y) fun a b => by
    simp only [map_add]; abel
  let F₂ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk'
    (fun y => Φ y - y - (u - X) * LaurentSeries.derivative R y) fun a b => by
      simp only [map_add]; ring
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeff_mem_of_single F₁ I.toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).1 n)) y n)
    simp only [F₁, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      sub_zero]
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeff_mem_of_single F₂ (I ^ 2).toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).2 n)) y n)
    have h3 : ((u - X) * LaurentSeries.derivative R z).coeff m = 0 :=
      coeff_mul_eq_zero_of_lt heN (derivative_coeff_zero_of_weight_lt hz) m (by omega)
    simp only [F₂, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      h3, sub_zero]

theorem measure_submodule_identity : auxiliary_condition_1 := by
  intro hex R _
  exact ⟨has_unit_multiplier_refl, fun μ => ⟨exists_laurent_scaling_equiv hex μ, fun Φ hΦ => ⟨unit_multiplier_symm hΦ,
    fun _ _ hΨ => has_unit_multiplier_trans hΦ hΨ, fun R' _ ρ => exists_laurent_equiv_map hex hΦ R' ρ,
    fun I he y => bounded_filtration_linearization hΦ I he y⟩⟩⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
