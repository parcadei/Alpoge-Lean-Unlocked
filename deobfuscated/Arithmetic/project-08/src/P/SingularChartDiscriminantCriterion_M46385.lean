module
public import P.QuotientCurveInvariantsAtSpecialJ_M37975

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private noncomputable def point_y {R : Type} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → R
  | .zero => 0
  | .some _ y _ => y

private lemma point_eq_some_of_ne_zero {F : Type} [Field F] {W : WeierstrassCurve.Affine F} (P : W.Point)
    (hP : P ≠ 0) : ∃ h : W.Nonsingular (P.xRep 0) (point_y P), P = .some _ _ h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨h, rfl⟩

private lemma affine_point_congr {F : Type} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  rfl

section Transfer

variable {A K L : Type} [CommRing A] [Field K] [Field L] (τ : A →+* K) (σ : A →+* L)
  (W : WeierstrassCurve A)

private lemma equation_transfer (hτ : Function.Injective τ) {x y : A}
    (h : (W.map τ).toAffine.Equation (τ x) (τ y)) : (W.map σ).toAffine.Equation (σ x) (σ y) :=
  ((map_equation (W := W.toAffine) (hf := hτ) x y).mp h).map σ

private lemma singular_chart_discriminant_criterion (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    (h₁ : (W.map τ).toAffine.Equation (τ x₁) (τ y₁))
    (h₂ : (W.map τ).toAffine.Equation (τ x₂) (τ y₂))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂))) :
    ∃ ℓ : A, (W.map τ).toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) = τ ℓ ∧
      (W.map σ).toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ ℓ ∧
      ¬(σ x₁ = σ x₂ ∧ σ y₁ = (W.map σ).toAffine.negY (σ x₂) (σ y₂)) := by
  classical
  by_cases hx : τ x₁ = τ x₂
  · have hy : τ y₁ ≠ (W.map τ).toAffine.negY (τ x₂) (τ y₂) := fun hy => hxy ⟨hx, hy⟩
    have h_loc_7969 : τ y₁ = τ y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    obtain rfl : x₁ = x₂ := hτ hx
    obtain rfl : y₁ = y₂ := hτ h_loc_7969
    have eva_108 : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [map_sub, ← map_negY]
      exact sub_ne_zero.mpr hy
    obtain ⟨u, hu⟩ := hu₂ eva_108
    have hσ : σ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    refine ⟨(3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * ↑u⁻¹, ?_, ?_, ?_⟩
    · rw [slope_of_Y_ne rfl hy, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat τ]
    · have h_loc_4598 : σ y₁ ≠ (W.map σ).toAffine.negY (σ x₁) (σ y₁) := by
        rw [map_negY]
        exact fun h => hσ (by rw [map_sub, h, sub_self])
      rw [slope_of_Y_ne rfl h_loc_4598, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat σ]
    · rintro ⟨-, h⟩
      exact hσ (by rw [map_sub, h, map_negY, sub_self])
  · have eva_108 : τ (x₁ - x₂) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hx
    obtain ⟨u, hu⟩ := hu₁ eva_108
    have hσ : σ (x₁ - x₂) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    have h_loc_12867 : σ x₁ ≠ σ x₂ := fun h => hσ (by rw [map_sub, h, sub_self])
    refine ⟨(y₁ - y₂) * ↑u⁻¹, ?_, ?_, fun h => h_loc_12867 h.1⟩
    · rw [slope_of_X_ne hx, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]
    · rw [slope_of_X_ne h_loc_12867, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]

private lemma point_add_transfer (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ x₃ y₃ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    {h₃ : (W.map τ).toAffine.Nonsingular (τ x₃) (τ y₃)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (h₃' : (W.map σ).toAffine.Nonsingular (σ x₃) (σ y₃))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = Point.some _ _ h₃' := by
  classical
  have hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂)) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy] at hsum
    exact Point.some_ne_zero h₃ hsum.symm
  obtain ⟨ℓ, h_arg_9962, h_le_5426, hxy'⟩ := singular_chart_discriminant_criterion τ σ W hτ h₁.1 h₂.1 hu₁ hu₂ hxy
  rw [Point.add_some hxy] at hsum
  rw [Point.add_some hxy']
  obtain ⟨hx₃, h_ne_zero_942⟩ := Point.some.inj hsum
  rw [h_arg_9962, map_addX] at hx₃
  rw [h_arg_9962, map_addY] at h_ne_zero_942
  have ex : x₃ = W.toAffine.addX x₁ x₂ ℓ := (hτ hx₃).symm
  have specialize_coefficients : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ := (hτ h_ne_zero_942).symm
  exact affine_point_congr (by rw [h_le_5426, map_addX, ex]) (by rw [h_le_5426, map_addY, specialize_coefficients])

private lemma point_neg_transfer (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = 0 := by
  classical
  have hxy : τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂) := by
    by_contra hxy
    rw [Point.add_some hxy] at hsum
    exact Point.some_ne_zero _ hsum
  obtain ⟨hx, hy⟩ := hxy
  rw [map_negY] at hy
  obtain rfl : x₁ = x₂ := hτ hx
  obtain rfl : y₁ = W.toAffine.negY x₁ y₂ := hτ hy
  exact Point.add_of_Y_eq rfl (by rw [map_negY])

private lemma torsion_order_under_embedding (hτ : Function.Injective τ) (p : ℕ) (hp : p.Prime)
    (IntegralPolynomials : WeierstrassCurve K) (hW : W.map τ = IntegralPolynomials) (weighted_norm_bound_descent : WeierstrassCurve L) (h_mem_374 : W.map σ = weighted_norm_bound_descent)
    (T : IntegralPolynomials.toAffine.Point) (h_loc_11950 : addOrderOf T = p) (x y : ℕ → A)
    (hxy : ∀ k, 0 < k → k < p → ∃ h, k • T = Point.some (W' := IntegralPolynomials.toAffine) (τ (x k)) (τ (y k)) h)
    (hΔ : IsUnit W.Δ)
    (hu₁ : ∀ k, 0 < k → k < p → τ (x k - x 1) ≠ 0 → IsUnit (x k - x 1))
    (hu₂ : ∀ k, 0 < k → k < p → τ (y k - W.toAffine.negY (x k) (y k)) ≠ 0 →
      IsUnit (y k - W.toAffine.negY (x k) (y k))) :
    ∃ T' : weighted_norm_bound_descent.toAffine.Point, addOrderOf T' = p ∧
      ∀ k, 0 < k → k < p → (k • T').xRep 0 = σ (x k) := by
  subst hW h_mem_374
  have h_le_6540 : (W.map σ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hΔ.map σ).ne_zero
  have hns : ∀ k, 0 < k → k < p → (W.map σ).toAffine.Nonsingular (σ (x k)) (σ (y k)) := by
    intro k hk hkp
    obtain ⟨h, -⟩ := hxy k hk hkp
    exact (equation_iff_nonsingular_of_Δ_ne_zero h_le_6540).mp (equation_transfer τ σ W hτ h.1)
  have hp1 : 1 < p := hp.one_lt
  have hmul : ∀ k (hk : 0 < k) (hkp : k < p), k • Point.some _ _ (hns 1 one_pos hp1) =
      Point.some _ _ (hns k hk hkp) := by
    intro k hk hkp
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [succ_nsmul, ih hn (by omega)]
        obtain ⟨h₁, e₁⟩ := hxy n hn (by omega)
        obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
        obtain ⟨h₃, e₃⟩ := hxy (n + 1) hk hkp
        have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
          rw [← e₁, ← e₂, ← e₃, one_nsmul, succ_nsmul]
        exact point_add_transfer τ σ W hτ _ _ _ (hu₁ n hn (by omega)) (hu₂ n hn (by omega)) hsum
  refine ⟨Point.some _ _ (hns 1 one_pos hp1), ?_, fun k hk hkp => by rw [hmul k hk hkp]; rfl⟩
  have := Fact.mk hp
  refine addOrderOf_eq_prime ?_ (Point.some_ne_zero _)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 0 < q := by omega
  rw [succ_nsmul, hmul q hq (by omega)]
  obtain ⟨h₁, e₁⟩ := hxy q hq (by omega)
  obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
  have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
    rw [← e₁, ← e₂, one_nsmul, ← succ_nsmul, ← h_loc_11950, addOrderOf_nsmul_eq_zero]
  exact point_neg_transfer τ σ W hτ _ _ hsum

end Transfer

private noncomputable def transformed_weierstrass_curve {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : ℕ → R)
    (h : R) (p : ℕ) : WeierstrassCurve R where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h
  a₆ := W.a₆ - W.b₂ * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h -
    7 * (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) * h

private lemma map_torsion_abscissa_sum {R F : Type} [CommRing R] [Field F] (σ : R →+* F)
    (W : WeierstrassCurve R) (WF : WeierstrassCurve F) (hW : W.map σ = WF) (x : ℕ → R) (h : R)
    (hh : h * 2 = 1) (p : ℕ) (T : WF.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = σ (x k)) :
    quotient_weierstrass_curve WF p T = (transformed_weierstrass_curve W x h p).map σ := by
  subst hW
  have h_le_7544 : σ h = 2⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [map_ofNat σ] using congrArg σ hh)
  have ht : affine_point_value_1 (W.map σ) p T =
      σ (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) := by
    rw [affine_point_value_1, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_ofNat σ]
  have hw : torsion_point_parameter (W.map σ) p T = σ (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) := by
    rw [torsion_point_parameter, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_b₆, map_ofNat σ]
  ext <;> simp only [quotient_weierstrass_curve, transformed_weierstrass_curve, ht, hw, h_le_7544, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_b₂, map_sub, map_mul, map_ofNat σ] <;> ring

private lemma map_weierstrass_curve_of_j_parameter {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ) :
    (weierstrass_curve_of_j_parameter j₀ (0 : R)).map f = weierstrass_curve_of_j_parameter j₀ (0 : S) := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg,
    map_mul, map_ofNat]

private lemma parameter_discriminant_ne_zero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrass_curve_of_j_parameter j₀ (0 : K)).Δ ≠ 0 := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> simp only [Δ, b₂, b₄, b₆, b₈] <;> norm_num

private lemma exists_padic_polynomial_transform {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (T : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point) (h_loc_11950 : addOrderOf T = p)
    (θ e : K) (he : e ≠ 0) :
    ∃ (A : Subalgebra ℚ K) (ρ : A →+* ℂ) (T' : (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)).toAffine.Point)
      (xA : ℕ → A) (h_loc_22480 eA : A), addOrderOf T' = p ∧ (h_loc_22480 : K) = θ ∧ (eA : K) = e ∧ ρ eA ≠ 0 ∧
      ∀ k, 0 < k → k < p → ((xA k : A) : K) = (k • T).xRep 0 ∧ (k • T').xRep 0 = ρ (xA k) := by
  have hΔ : (weierstrass_curve_of_j_parameter j₀ (0 : K)).Δ ≠ 0 := parameter_discriminant_ne_zero j₀
  set X : ℕ → K := fun k => (k • T).xRep 0 with hX
  set Y : ℕ → K := fun k => point_y (k • T) with hY
  set S₀ : Set K := {θ, e, e⁻¹, (weierstrass_curve_of_j_parameter j₀ (0 : K)).Δ⁻¹} with h_loc_5334
  set S : Set K := S₀ ∪ X '' Set.Iio p ∪ Y '' Set.Iio p ∪ (fun k => (X k - X 1)⁻¹) '' Set.Iio p ∪
    (fun k => (Y k - (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹) '' Set.Iio p with hS
  have h_finite_95 : S.Finite :=
    ((((Set.toFinite S₀).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)
  set A := Algebra.adjoin ℚ S with hA
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite h_finite_95
  have m₀ : ∀ c ∈ S₀, c ∈ A := fun c hc => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hc))))
  have mem_span_variables_of_constant_coeff_zero : ∀ k < p, X k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))))
  have measure_normalization_constant : ∀ k < p, Y k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩)))
  have h_lt_627 : ∀ k < p, (X k - X 1)⁻¹ ∈ A := fun k hk => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))
  have h_lt_174 : ∀ k < p, (Y k - (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ ∈ A := fun k hk =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨k, hk, rfl⟩)
  let τ : A →+* K := A.val.toRingHom
  have hτ : Function.Injective τ := Subtype.val_injective
  let eval_optional_coordinate : WeierstrassCurve A := weierstrass_curve_of_j_parameter j₀ (0 : A)
  have h_le_6360 : eval_optional_coordinate.map τ = weierstrass_curve_of_j_parameter j₀ (0 : K) := map_weierstrass_curve_of_j_parameter τ j₀
  have h_loc_14745 : eval_optional_coordinate.toAffine.map τ = (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine := h_le_6360
  let xA : ℕ → A := fun k => if h : k < p then ⟨X k, mem_span_variables_of_constant_coeff_zero k h⟩ else 0
  let shi_101 : ℕ → A := fun k => if h : k < p then ⟨Y k, measure_normalization_constant k h⟩ else 0
  have hxA : ∀ k < p, τ (xA k) = X k := fun k hk => by simp [xA, hk, τ]
  have hyA : ∀ k < p, τ (shi_101 k) = Y k := fun k hk => by simp [shi_101, hk, τ]
  have hxy : ∀ k, 0 < k → k < p →
      ∃ h, k • T = Point.some (W' := (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine) (τ (xA k)) (τ (shi_101 k)) h := by
    intro k hk hkp
    have eva_108 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [h_loc_11950]; exact hkp)
    obtain ⟨h, e⟩ := point_eq_some_of_ne_zero _ eva_108
    rw [hxA k hkp, hyA k hkp]
    exact ⟨h, e⟩
  have hp1 : 1 < p := hp.one_lt
  have hu₁ : ∀ k, 0 < k → k < p → τ (xA k - xA 1) ≠ 0 → IsUnit (xA k - xA 1) := by
    intro k _ hkp eva_108
    rw [map_sub, hxA k hkp, hxA 1 hp1] at eva_108
    refine IsUnit.of_mul_eq_one ⟨_, h_lt_627 k hkp⟩ (Subtype.ext ?_)
    change τ (xA k - xA 1) * (X k - X 1)⁻¹ = 1
    rw [map_sub, hxA k hkp, hxA 1 hp1]
    exact mul_inv_cancel₀ eva_108
  have hu₂ : ∀ k, 0 < k → k < p → τ (shi_101 k - eval_optional_coordinate.toAffine.negY (xA k) (shi_101 k)) ≠ 0 →
      IsUnit (shi_101 k - eval_optional_coordinate.toAffine.negY (xA k) (shi_101 k)) := by
    intro k _ hkp eva_108
    rw [map_sub, ← map_negY, h_loc_14745, hxA k hkp, hyA k hkp] at eva_108
    refine IsUnit.of_mul_eq_one ⟨_, h_lt_174 k hkp⟩ (Subtype.ext ?_)
    change τ (shi_101 k - eval_optional_coordinate.toAffine.negY (xA k) (shi_101 k)) *
      (Y k - (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ = 1
    rw [map_sub, ← map_negY, h_loc_14745, hxA k hkp, hyA k hkp]
    exact mul_inv_cancel₀ eva_108
  have h_le_6715 : IsUnit eval_optional_coordinate.Δ := by
    refine IsUnit.of_mul_eq_one ⟨(weierstrass_curve_of_j_parameter j₀ (0 : K)).Δ⁻¹, m₀ _ (by simp [h_loc_5334])⟩ (Subtype.ext ?_)
    change τ eval_optional_coordinate.Δ * (weierstrass_curve_of_j_parameter j₀ (0 : K)).Δ⁻¹ = 1
    rw [← map_Δ, h_le_6360]
    exact mul_inv_cancel₀ hΔ
  let eA : A := ⟨e, m₀ _ (by simp [h_loc_5334])⟩
  have h_mem_1801 : IsUnit eA := by
    refine IsUnit.of_mul_eq_one ⟨e⁻¹, m₀ _ (by simp [h_loc_5334])⟩ (Subtype.ext ?_)
    change e * e⁻¹ = 1
    exact mul_inv_cancel₀ he
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℚ (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M) (Ideal.Quotient.mkₐ_surjective ℚ M)
  have : Module.Finite ℚ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ M)
  have : NumberField (A ⧸ M) := NumberField.of_module_finite ℚ (A ⧸ M)
  let ρ : A →+* ℂ := (Classical.arbitrary ((A ⧸ M) →+* ℂ)).comp (Ideal.Quotient.mk M)
  obtain ⟨T', hT', h_le_8661⟩ := torsion_order_under_embedding τ ρ eval_optional_coordinate hτ p hp _ h_le_6360
    (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) (map_weierstrass_curve_of_j_parameter ρ j₀) T h_loc_11950 xA shi_101 hxy h_le_6715 hu₁ hu₂
  exact ⟨A, ρ, T', xA, ⟨θ, m₀ _ (by simp [h_loc_5334])⟩, eA, hT', rfl, rfl, (h_mem_1801.map ρ).ne_zero,
    fun k hk hkp => ⟨hxA k hkp, h_le_8661 k hk hkp⟩⟩

private lemma not_dvd_of_dvd_mul_add_one {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem complex_torsion_scaling_criterion
    (hC : ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T₀ : (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)).toAffine.Point),
      p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T₀ = p →
      (l • T₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (T₀.xRep 0) →
      ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
          (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)) :
    quotient_curve_invariants_at_special_j := by
  intro K _ _ p j₀ a b l θ T₀ hp five_le_prime_1 h_exists_154 h_loc_11950 h_loc_21134
  have hl : ¬ p ∣ l := by
    rcases h_exists_154 with ⟨⟨-, -, -, hdvd⟩ | ⟨-, -, -, hdvd⟩, -⟩
    · exact not_dvd_of_dvd_mul_add_one hp l (by rw [← sq]; exact hdvd)
    · exact not_dvd_of_dvd_mul_add_one hp (l + 1) (by convert hdvd using 1; ring)
  set r := l % p with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hl (Nat.dvd_of_mod_eq_zero h)
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hlr : ∀ {G : Type} [AddCommGroup G] (P : G), addOrderOf P = p → l • P = r • P := by
    intro G _ P hP
    rw [hr, ← hP, mod_addOrderOf_nsmul]
  have key : ∀ (E : ∀ (F : Type) [CommRing F], F → F → F → F),
      (∀ (F G : Type) [CommRing F] [CommRing G] (f : F →+* G) (u v w : F),
        f (E F u v w) = E G (f u) (f v) (f w)) →
      (∀ (h_mem_467 : ℂ) (T' : (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)).toAffine.Point), weierstrass_parameter_condition p j₀ a b l h_mem_467 →
        addOrderOf T' = p → (l • T').xRep 0 = weierstrass_coordinate_1 j₀ h_mem_467 (T'.xRep 0) →
        E ℂ h_mem_467 (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) p T').c₄
          (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) p T').c₆ = 0) →
      E K θ (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀).c₄
        (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀).c₆ = 0 := by
    intro E hE hz
    by_contra eva_108
    obtain ⟨A, ρ, T', xA, h_loc_22480, eA, hT', h_loc_5377, h_mem_1801, h_loc_4956, hx⟩ :=
      exists_padic_polynomial_transform j₀ p hp T₀ h_loc_11950 θ _ eva_108
    let τ : A →+* K := A.val.toRingHom
    have hh : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    set V := transformed_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : A)) xA (algebraMap ℚ A 2⁻¹) p with hV
    have hVK : quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀ = V.map τ :=
      map_torsion_abscissa_sum τ _ _ (map_weierstrass_curve_of_j_parameter τ j₀) xA _ hh p T₀ fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).1.symm
    have h_subset_27 : quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) p T' = V.map ρ :=
      map_torsion_abscissa_sum ρ _ _ (map_weierstrass_curve_of_j_parameter ρ j₀) xA _ hh p T' fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).2
    have heq : eA = E A h_loc_22480 V.c₄ V.c₆ := by
      apply Subtype.val_injective
      change (eA : K) = τ (E A h_loc_22480 V.c₄ V.c₆)
      rw [h_mem_1801, hE A K τ, ← map_c₄, ← map_c₆, ← hVK, show τ h_loc_22480 = θ from h_loc_5377]
    apply h_loc_4956
    rw [heq, hE A ℂ ρ, ← map_c₄, ← map_c₆, ← h_subset_27]
    have hx1 := hx 1 one_pos hp.one_lt
    have hxr := hx r hr0 hrp
    have h_loc_8845 : ((xA r : A) : K) = weierstrass_coordinate_1 j₀ θ ((xA 1 : A) : K) := by
      rw [hxr.1, hx1.1, one_nsmul, ← h_loc_21134, hlr T₀ h_loc_11950]
    apply hz
    · rcases h_exists_154 with ⟨⟨hj, hθ, h1, h2⟩ | ⟨hj, hθ, h1, h2⟩, h3⟩
      · have h_loc_15701 : h_loc_22480 ^ 2 + 1 = 0 := Subtype.val_injective (by
          change (h_loc_22480 : K) ^ 2 + 1 = 0
          rw [h_loc_5377, hθ])
        refine ⟨Or.inl ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ h_loc_15701
      · have h_loc_15701 : h_loc_22480 ^ 2 + h_loc_22480 + 1 = 0 := Subtype.val_injective (by
          change (h_loc_22480 : K) ^ 2 + (h_loc_22480 : K) + 1 = 0
          rw [h_loc_5377, hθ])
        refine ⟨Or.inr ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ h_loc_15701
    · exact hT'
    · have h_loc_21736 : T'.xRep 0 = ρ (xA 1) := by simpa using hx1.2
      simp only [hlr T' hT', hxr.2, h_loc_21736]
      unfold weierstrass_coordinate_1 at h_loc_8845 ⊢
      split_ifs at h_loc_8845 ⊢ with hj
      · have : xA r = -xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = -((xA 1 :    A) : K)
          exact h_loc_8845)
        rw [this, map_neg]
      · have : xA r = h_loc_22480 * xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = (h_loc_22480 : K) * ((xA 1 : A) : K)
          rw [h_loc_5377]
          exact h_loc_8845)
        rw [this, map_mul]
  rcases h_exists_154 with ⟨⟨rfl, hθ, -, -⟩ | ⟨rfl, hθ, -, -⟩, -⟩
  · have eval_zero_combination_eq_sq := key (fun F _ _ _ w => w) (fun _ _ _ _ _ _ _ _ => rfl) fun h_mem_467 T' h_arg_9390 hT' h_loc_8845 => by
      obtain ⟨θ', h⟩ := hC p 1728 a b l h_mem_467 T' hp five_le_prime_1 h_arg_9390 hT' h_loc_8845
      rcases h with ⟨-, -, -, abv_100⟩ | ⟨h0, -⟩
      · exact abv_100
      · norm_num at h0
    have finite_prime_condition_of_max_valuation_diff := key (fun F _ u v _ => (v - ((a : F) + (b : F) * u) ^ 4 * 1296) *
        (v - ((a : F) - (b : F) * u) ^ 4 * 1296))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat]) fun h_mem_467 T' h_arg_9390 hT' h_loc_8845 => by
        obtain ⟨θ', h⟩ := hC p 1728 a b l h_mem_467 T' hp five_le_prime_1 h_arg_9390 hT' h_loc_8845
        have h_cont_15 : h_mem_467 ^ 2 + 1 = 0 := by
          rcases h_arg_9390 with ⟨⟨-, h, -⟩ | ⟨h0, -⟩, -⟩
          · exact h
          · norm_num at h0
        rcases h with ⟨-, h_loc_10794, h4, -⟩ | ⟨h0, -⟩
        · have hm : (θ' - h_mem_467) * (θ' + h_mem_467) = 0 := by linear_combination h_loc_10794 - h_cont_15
          rcases mul_eq_zero.mp hm with h | h
          · rw [h4, show θ' = h_mem_467 by linear_combination    h]
            ring
          · rw [h4, show θ' = -h_mem_467 by linear_combination   h]
            ring
        · norm_num at h0
    rcases mul_eq_zero.mp finite_prime_condition_of_max_valuation_diff with h | h
    · exact ⟨θ, Or.inl ⟨rfl, hθ, by linear_combination h, eval_zero_combination_eq_sq⟩⟩
    · exact ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, by linear_combination h, eval_zero_combination_eq_sq⟩⟩
  · have finite_prime_condition_of_max_valuation_diff := key (fun F _ _ v _ => v) (fun _ _ _ _ _ _ _ _ => rfl) fun h_mem_467 T' h_arg_9390 hT' h_loc_8845 => by
      obtain ⟨θ', h⟩ := hC p 0 a b l h_mem_467 T' hp five_le_prime_1 h_arg_9390 hT' h_loc_8845
      rcases h with ⟨h0, -⟩ | ⟨-, -, h4, -⟩
      · norm_num at h0
      · exact h4
    have eval_zero_combination_eq_sq := key (fun F _ u _ w => (w - ((a : F) + (b : F) * u) ^ 6 * 46656) *
        (w - ((a : F) + (b : F) * (-1 - u)) ^ 6 * 46656))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat, map_neg, map_one]) fun h_mem_467 T' h_arg_9390 hT' h_loc_8845 => by
        obtain ⟨θ', h⟩ := hC p 0 a b l h_mem_467 T' hp five_le_prime_1 h_arg_9390 hT' h_loc_8845
        have h_cont_15 : h_mem_467 ^ 2 + h_mem_467 + 1 = 0 := by
          rcases h_arg_9390 with ⟨⟨h0, -⟩ | ⟨-, h, -⟩, -⟩
          · norm_num at h0
          · exact h
        rcases h with ⟨h0, -⟩ | ⟨-, h_loc_10794, -, abv_100⟩
        · norm_num at h0
        · have hm : (θ' - h_mem_467) * (θ' + h_mem_467 + 1) = 0 := by linear_combination h_loc_10794 - h_cont_15
          rcases mul_eq_zero.mp hm with h | h
          · rw [abv_100, show θ' = h_mem_467 by linear_combination h]
            ring
          · rw [abv_100, show θ' = -1 - h_mem_467 by linear_combination h]
            ring
    rcases mul_eq_zero.mp eval_zero_combination_eq_sq with h | h
    · exact ⟨θ, Or.inr ⟨rfl, hθ, finite_prime_condition_of_max_valuation_diff, by linear_combination h⟩⟩
    · exact ⟨-1 - θ, Or.inr ⟨rfl, by linear_combination hθ, finite_prime_condition_of_max_valuation_diff, by linear_combination h⟩⟩

end Corollaries_1
