module
public import P.LaurentMultipleXTaylorRealization_M73945

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve
open scoped Classical

section Maps

variable {K L : Type} [Field K] [Field L]

private noncomputable def map_laurent_series_1 (f : K →+* L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private theorem coeff_map_laurent_series_1 (f : K →+* L) (x : LaurentSeries K) (n : ℤ) :
    (map_laurent_series_1 f x).coeff n = f (x.coeff n) := rfl

private theorem laurent_series_map_injective (f : K →+* L) : Function.Injective (map_laurent_series_1 f) := by
  intro x y h
  ext n
  have h' := congrArg (fun z : LaurentSeries L ↦ z.coeff n) h
  simp only [coeff_map_laurent_series_1] at h'
  exact f.injective h'

private theorem map_hahn_of_power_series (f : K →+* L) (x : K⟦X⟧) :
    map_laurent_series_1 f (HahnSeries.ofPowerSeries ℤ K x) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f x) := by
  ext n
  rw [coeff_map_laurent_series_1]
  rcases lt_or_ge n 0 with hn | hn
  · simp [PowerSeries.coeff_coe, hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]

private theorem map_laurent_parameter (f : K →+* L) :
    map_laurent_series_1 f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  ext n
  rw [coeff_map_laurent_series_1, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem map_laurent_aeval (f : K →+* L) (s : LaurentSeries K) (P : Polynomial K) :
    map_laurent_series_1 f (Polynomial.aeval s P) = Polynomial.aeval (map_laurent_series_1 f s) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply',
    map_hahn_of_power_series]
  congr 1
  simp

private theorem map_weierstrass_curve_of_j_parameter {A B : Type} [CommRing A] [CommRing B] (F : A →+* B) (j₀ : ℤ)
    (t : A) : (weierstrass_curve_of_j_parameter j₀ t).map F = weierstrass_curve_of_j_parameter j₀ (F t) := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> ext <;>
    simp only [neg_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_mul, neg_inj] <;>
    rw [map_ofNat]

private theorem map_laurent_curve (f : K →+* L) (j₀ : ℤ) :
    (laurent_curve K j₀).map (map_laurent_series_1 f) = laurent_curve L j₀ := by
  change (weierstrass_curve_of_j_parameter j₀ _).map _ = weierstrass_curve_of_j_parameter j₀ _
  rw [map_weierstrass_curve_of_j_parameter, map_laurent_parameter]

private theorem laurent_derivative_map (f : K →+* L) (ψ : K⟦X⟧) :
    derivative (PowerSeries.map f ψ) = PowerSeries.map f (derivative ψ) := by
  ext n
  simp [coeff_derivative, PowerSeries.coeff_map]

end Maps

section Points

variable {A B : Type} [Field A] [Field B]

private noncomputable def map_affine_weierstrass_point (F : A →+* B) (W : WeierstrassCurve A) :
    W.toAffine.Point →+ (W.map F).toAffine.Point :=
  letI : Algebra A B := F.toAlgebra
  Affine.Point.map (W' := W) (S := A) (Algebra.ofId A B)

private theorem map_affine_point_some (F : A →+* B) (W : WeierstrassCurve A) {x y : A}
    (h : W.toAffine.Nonsingular x y) (h' : (W.map F).toAffine.Nonsingular (F x) (F y)) :
    map_affine_weierstrass_point F W (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := rfl

private theorem injective_map_affine_point (F : A →+* B) (W : WeierstrassCurve A) :
    Function.Injective (map_affine_weierstrass_point F W) := by
  let _ : Algebra A B := F.toAlgebra
  exact Affine.Point.map_injective (W' := W) (S := A) (Algebra.ofId A B)

private theorem map_affine_point_x_rep (F : A →+* B) (W : WeierstrassCurve A) (P : W.toAffine.Point)
    (i : Fin 2) : (map_affine_weierstrass_point F W P).xRep i = F (P.xRep i) := by
  rcases P with _ | ⟨x, y, h⟩
  · change (map_affine_weierstrass_point F W 0).xRep i = F ((0 : W.toAffine.Point).xRep i)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases i <;> simp
  · rw [map_affine_point_some F W h ((Affine.map_nonsingular _ F.injective x y).mpr h),
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    fin_cases i <;> simp

private noncomputable def map_affine_points_of_map_eq (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst hW
  exact map_affine_weierstrass_point F W

private theorem transport_affine_point_some (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') {x y : A} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (F x) (F y)) :
    map_affine_points_of_map_eq F hW (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := by
  subst hW
  rfl

private theorem weierstrass_map_injective (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : Function.Injective (map_affine_points_of_map_eq F hW) := by
  subst hW
  exact injective_map_affine_point F W

private theorem x_rep_point_map (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (P : W.toAffine.Point) (i : Fin 2) :
    (map_affine_points_of_map_eq F hW P).xRep i = F (P.xRep i) := by
  subst hW
  exact map_affine_point_x_rep F W P i

private theorem map_j_inv (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') : F (jInv_1 W) = jInv_1 W' := by
  subst hW
  simp only [jInv_1, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

private theorem map_weierstrass_point_value (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (p : ℕ) (P : W.toAffine.Point) :
    F (weierstrass_point_value W p P) = weierstrass_point_value W' p (map_affine_points_of_map_eq F hW P) := by
  subst hW
  have hk : ∀ k : ℕ, k • map_affine_points_of_map_eq F rfl P = map_affine_points_of_map_eq F rfl (k • P) :=
    fun k ↦ (map_nsmul _ k P).symm
  simp only [weierstrass_point_value, torsion_point_invariant, twoCubic_1, hk, x_rep_point_map, WeierstrassCurve.map_c₄,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_Δ, map_div₀, map_mul, map_pow, map_sum, map_prod, map_add, map_ofNat]

end Points

section Transfer

variable {K L : Type} [Field K] [Field L]

private theorem parameter_condition_map_iff (f : K →+* L) (p : ℕ) (j₀ a b l : ℤ) (θ : K) :
    weierstrass_parameter_condition p j₀ a b l (f θ) ↔ weierstrass_parameter_condition p j₀ a b l θ := by
  have h₁ : f θ ^ 2 + 1 = f (θ ^ 2 + 1) := by simp
  have h₂ : f θ ^ 2 + f θ + 1 = f (θ ^ 2 + θ + 1) := by simp
  simp only [weierstrass_parameter_condition, h₁, h₂, map_eq_zero_iff f f.injective]

private theorem coordinate_map (f : K →+* L) (j₀ : ℤ) (θ x : K) :
    weierstrass_coordinate_1 j₀ (f θ) (f x) = f (weierstrass_coordinate_1 j₀ θ x) := by
  unfold weierstrass_coordinate_1
  split_ifs <;> simp

private def formal_series_relation_1 {R : Type} [CommRing R] (φ x y : R⟦X⟧) : Prop :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
    derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem series_relation_map_iff (f : K →+* L) (φ x y : K⟦X⟧) :
    formal_series_relation_1 (PowerSeries.map f φ) (PowerSeries.map f x) (PowerSeries.map f y) ↔
      formal_series_relation_1 φ x y := by
  refine Iff.trans ?_ (PowerSeries.map_injective f f.injective).eq_iff
  simp only [formal_series_relation_1, map_mul, map_sub, map_add, map_pow, map_ofNat, laurent_derivative_map]

private theorem matrix_orbit_map_iff (f : K →+* L) (j u : K) (φ : K⟦X⟧) :
    matrix_orbit_condition (f j) (f u) (PowerSeries.map f φ) ↔ matrix_orbit_condition j u φ := by
  have hx : PowerSeries.map f (C j + X) = C (f j) + X := by simp
  have hy : PowerSeries.map f (C j + φ) = C (f j) + PowerSeries.map f φ := by simp
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply] at h₀
      exact (map_eq_zero_iff f f.injective).mp h₀
    · rw [PowerSeries.coeff_map] at h₁
      exact f.injective h₁
    · rintro x y rfl rfl
      exact (series_relation_map_iff f φ _ _).mp (h₂ _ _ hx hy)
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply, h₀, map_zero]
    · rw [PowerSeries.coeff_map, h₁]
    · rintro x y rfl rfl
      have h := (series_relation_map_iff f φ (C j + X) (C j + φ)).mpr (h₂ _ _ rfl rfl)
      rwa [hx, hy] at h

private noncomputable abbrev laurent_point_map (f : K →+* L) (j₀ : ℤ) :
    (laurent_curve K j₀).toAffine.Point →+ (laurent_curve L j₀).toAffine.Point :=
  map_affine_points_of_map_eq (map_laurent_series_1 f) (map_laurent_curve f j₀)

private theorem map_truncated_point_value (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (laurent_curve K j₀).toAffine.Point) (φ : K⟦X⟧) (μ : ℕ) :
    map_laurent_series_1 f (weierstrass_point_value (laurent_curve K j₀) p T - j₀ -
        Polynomial.aeval (jInv_1 (laurent_curve K j₀) - j₀) (trunc μ φ)) =
      weierstrass_point_value (laurent_curve L j₀) p (laurent_point_map f j₀ T) - j₀ -
        Polynomial.aeval (jInv_1 (laurent_curve L j₀) - j₀) (trunc μ (PowerSeries.map f φ)) := by
  rw [map_sub, map_sub, map_intCast, map_weierstrass_point_value, map_laurent_aeval, map_sub, map_intCast,
    map_j_inv (map_laurent_series_1 f) (map_laurent_curve f j₀), trunc_map]

private theorem map_j_difference_pow_mul_series (f : K →+* L) (j₀ : ℤ) (g : K⟦X⟧) (μ : ℕ) :
    map_laurent_series_1 f ((jInv_1 (laurent_curve K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g) =
      (jInv_1 (laurent_curve L j₀) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f g) := by
  rw [map_mul, map_pow, map_sub, map_intCast, map_j_inv (map_laurent_series_1 f) (map_laurent_curve f j₀),
    map_hahn_of_power_series]

private theorem map_torsion_series_condition (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (laurent_curve K j₀).toAffine.Point) (φ : K⟦X⟧) (h : laurent_point_series_condition p j₀ T φ) :
    laurent_point_series_condition p j₀ (laurent_point_map f j₀ T) (PowerSeries.map f φ) := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, h.1, map_zero]
  · obtain ⟨g, hg⟩ := h.2 μ
    exact ⟨PowerSeries.map f g, by rw [← map_truncated_point_value, ← map_j_difference_pow_mul_series, hg]⟩

private theorem x_rep_nsmul_map (f : K →+* L) (j₀ : ℤ)
    (T : (laurent_curve K j₀).toAffine.Point) (k : ℕ) :
    (k • laurent_point_map f j₀ T).xRep 0 = map_laurent_series_1 f ((k • T).xRep 0) := by
  rw [← map_nsmul, x_rep_point_map]

end Transfer


section Descent

variable {K L : Type} [Field K] [Field L]

private theorem constant_coeff_map_1 (f : K →+* L) (z : K⟦X⟧) :
    constantCoeff (PowerSeries.map f z) = f (constantCoeff z) := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]

private theorem exists_laurent_lift_of_coeff_mem (K₀ : Subfield K) (x : LaurentSeries K)
    (hx : ∀ n, x.coeff n ∈ K₀) : ∃ z : LaurentSeries K₀, map_laurent_series_1 K₀.subtype z = x :=
  ⟨{ coeff := fun n ↦ ⟨x.coeff n, hx n⟩
     isPWO_support' := x.isPWO_support.mono fun _ hn h ↦ hn (Subtype.ext h) }, by ext; rfl⟩

private theorem exists_power_series_of_coeff_mem (K₀ : Subfield K) (x : K⟦X⟧) (hx : ∀ n, coeff n x ∈ K₀) :
    ∃ z : K₀⟦X⟧, PowerSeries.map K₀.subtype z = x :=
  ⟨PowerSeries.mk fun n ↦ ⟨coeff n x, hx n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

end Descent

theorem weierstrass_polynomial_analyticity : analytic_weierstrass_condition := by
  intro h_loc_6245 hC K _ _ p j₀ a b l θ T x₁ h_arg_11591 φ hp five_le_prime_1 h_exists_154 hT hx₁ h_arg_3722 hc h_loc_19016
  rcases T with _ | ⟨x, y, hxy⟩
  · exact absurd (hT.symm.trans addOrderOf_zero) hp.ne_one
  choose g hg using h_loc_19016.2
  obtain ⟨K₀, hθ, hx, hy, h_arg_14728, h_arg_11842, h_measurable_34, hgm, hK₀⟩ : ∃ K₀ : Subfield K, θ ∈ K₀ ∧
      (∀ n, x.coeff n ∈ K₀) ∧ (∀ n, y.coeff n ∈ K₀) ∧ (∀ n, coeff n x₁ ∈ K₀) ∧
      (∀ n, coeff n h_arg_11591 ∈ K₀) ∧ (∀ n, coeff n φ ∈ K₀) ∧ (∀ μ n, coeff n (g μ) ∈ K₀) ∧
      Countable K₀ := by
    let S : Set K := insert θ (Set.range x.coeff ∪ Set.range y.coeff ∪ Set.range (coeff · x₁) ∪
      Set.range (coeff · h_arg_11591) ∪ Set.range (coeff · φ) ∪
      Set.range fun q : ℕ × ℕ ↦ coeff q.2 (g q.1))
    have hS : S.Countable :=
      ((((((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).insert θ
    refine ⟨Subfield.closure S, Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]),
      fun μ n ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨(μ, n), rfl⟩)), ?_⟩
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hS) le_rfl)
  have : CharZero K₀ := K₀.subtype.charZero
  obtain ⟨e⟩ := h_loc_6245 K₀
  obtain ⟨measure_parameter, rfl⟩ : ∃ measure_parameter : K₀, K₀.subtype measure_parameter = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨x₀, rfl⟩ := exists_laurent_lift_of_coeff_mem K₀ x hx
  obtain ⟨y₀, rfl⟩ := exists_laurent_lift_of_coeff_mem K₀ y hy
  obtain ⟨h_arg_9650, rfl⟩ := exists_power_series_of_coeff_mem K₀ x₁ h_arg_14728
  obtain ⟨h_arg_4917, rfl⟩ := exists_power_series_of_coeff_mem K₀ h_arg_11591 h_arg_11842
  obtain ⟨φ₀, rfl⟩ := exists_power_series_of_coeff_mem K₀ φ h_measurable_34
  choose g₀ hg₀ using fun μ ↦ exists_power_series_of_coeff_mem K₀ (g μ) (hgm μ)
  have h₀ : (laurent_curve K₀ j₀).toAffine.Nonsingular x₀ y₀ := by
    refine (Affine.map_nonsingular _ (laurent_series_map_injective K₀.subtype) x₀ y₀).mp ?_
    have hxy' := hxy
    rw [← map_laurent_curve K₀.subtype j₀] at hxy'
    exact hxy'
  set T₀ : (laurent_curve K₀ j₀).toAffine.Point := Affine.Point.some x₀ y₀ h₀
  have h_loc_10516 : laurent_point_map K₀.subtype j₀ T₀ = Affine.Point.some _ _ hxy :=
    transport_affine_point_some _ _ h₀ hxy
  rw [← h_loc_10516] at hT hx₁ h_arg_3722 hg
  have hT₀ : addOrderOf T₀ = p :=
    (addOrderOf_injective _ (weierstrass_map_injective _ _) T₀).symm.trans hT
  have h_loc_18565 : T₀.xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ h_arg_9650 := laurent_series_map_injective K₀.subtype
    (by rw [map_hahn_of_power_series, ← hx₁, x_rep_point_map])
  have h_loc_7100 : (l • T₀).xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ h_arg_4917 :=
    laurent_series_map_injective K₀.subtype (by rw [map_hahn_of_power_series, ← h_arg_3722, x_rep_nsmul_map])
  have hc₀ : constantCoeff h_arg_4917 = weierstrass_coordinate_1 j₀ measure_parameter (constantCoeff h_arg_9650) := by
    apply K₀.subtype.injective
    rw [← coordinate_map, ← constant_coeff_map_1, ← constant_coeff_map_1]
    exact hc
  have h_loc_24445 : weierstrass_parameter_condition p j₀ a b l measure_parameter := (parameter_condition_map_iff K₀.subtype p j₀ a b l measure_parameter).mp h_exists_154
  have h_loc_18974 : laurent_point_series_condition p j₀ T₀ φ₀ := by
    refine ⟨K₀.subtype.injective ?_, fun μ ↦ ⟨g₀ μ, laurent_series_map_injective K₀.subtype ?_⟩⟩
    · rw [map_zero, ← constant_coeff_map_1]
      exact h_loc_19016.1
    · rw [map_truncated_point_value, map_j_difference_pow_mul_series, hg₀]
      exact hg μ
  have h_loc_16116 := hC p j₀ a b l (e measure_parameter) (laurent_point_map e j₀ T₀) (PowerSeries.map e h_arg_9650)
    (PowerSeries.map e h_arg_4917) (PowerSeries.map e φ₀) hp five_le_prime_1
    ((parameter_condition_map_iff e p j₀ a b l measure_parameter).mpr h_loc_24445)
    ((addOrderOf_injective _ (weierstrass_map_injective _ _) T₀).trans hT₀)
    (by rw [x_rep_point_map, h_loc_18565, map_hahn_of_power_series])
    (by rw [x_rep_nsmul_map, h_loc_7100, map_hahn_of_power_series])
    (by rw [constant_coeff_map_1, constant_coeff_map_1, hc₀, coordinate_map])
    (map_torsion_series_condition e p j₀ T₀ φ₀ h_loc_18974)
  rw [PowerSeries.coeff_map, ← map_intCast e j₀] at h_loc_16116
  rw [PowerSeries.coeff_map, ← map_intCast K₀.subtype j₀]
  exact (matrix_orbit_map_iff K₀.subtype _ _ _).mpr ((matrix_orbit_map_iff e _ _ _).mp h_loc_16116)

end Corollaries_1
