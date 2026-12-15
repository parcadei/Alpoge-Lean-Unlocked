import P.CommonFormallyEtaleHypersurfaceChart_M56347

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2

variable {γ Φ B : Type} {s : ℕ}

namespace nested_polynomial_ratio_representation

def recursive_witt_coordinate_polynomial : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (Sum.map id Sum.inl)).toRingHom

def boolean_variable (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  MvPolynomial.X (.inr (.inr j))

def exists_common_polynomial_denominator (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  recursive_witt_coordinate_polynomial dl ^ a * (boolean_variable false * boolean_variable true) ^ (b + 1)

def auxiliary_variable_polynomial_transform (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  .C (recursive_witt_coordinate_polynomial dl ^ (a - k) * boolean_variable (!j) ^ (b + 1) * boolean_variable j ^ ((b : ℤ) + 1 + z).toNat) * P

def parameter_polynomial_2 (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (g : Φ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  (𝓜.el g).map recursive_witt_coordinate_polynomial

def framed_auxiliary_term (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (a b : ℕ) (κ : FramedExponentData Φ B s) :
    Tow_100 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => auxiliary_variable_polynomial_transform 𝓜.dl a b 1 κ.side 0 (parameter_polynomial_2 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => auxiliary_variable_polynomial_transform 𝓜.dl a b 2 κ.side 0 (parameter_polynomial_2 𝓜 g * parameter_polynomial_2 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => auxiliary_variable_polynomial_transform 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => auxiliary_variable_polynomial_transform 𝓜.dl a b 1 κ.side (-κ.e i) (parameter_polynomial_2 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) =>
    auxiliary_variable_polynomial_transform 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (parameter_polynomial_2 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def framed_auxiliary_polynomial (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (l D a b : ℕ) (κ : FramedExponentData Φ B s) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  auxiliary_variable_polynomial_transform 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (parameter_polynomial_2 𝓜 (𝓜.normalized_coordinate_ratio κ.frame) ^ l * parameter_polynomial_2 𝓜 κ.top ^ D)

def polynomial_family_degree {φ : Type} [Fintype φ] (κ : φ → FramedExponentData Φ B s) : ℕ :=
  ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def exists_ring_model_of_galois_rat_func (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → FramedExponentData Φ B s)
    (l D : ℕ) : ParametricPolynomialData γ (Fin s ⊕ Bool) (Tow_100 Φ s) φ where
  D := exists_common_polynomial_denominator 𝓜.dl (l + D + 2) (polynomial_family_degree κ)
  W := 𝓜.W.map recursive_witt_coordinate_polynomial
  z f := framed_auxiliary_term 𝓜 (l + D + 2) (polynomial_family_degree κ) (κ f)
  β f := framed_auxiliary_polynomial 𝓜 l D (l + D + 2) (polynomial_family_degree κ) (κ f)
  monic := 𝓜.monic.1.map _

private theorem exponent_sum_le_family_degree {φ : Type} [Fintype φ] (κ : φ → FramedExponentData Φ B s) (f : φ) :
    ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ polynomial_family_degree κ :=
  Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem abs_exponent_le_family_degree {φ : Type} [Fintype φ] (κ : φ → FramedExponentData Φ B s) (f : φ)
    (i : Fin s) : ((κ f).e i).natAbs ≤ polynomial_family_degree κ :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_right _ _)).trans (exponent_sum_le_family_degree κ f)

theorem order_le_family_degree {φ : Type} [Fintype φ] (κ : φ → FramedExponentData Φ B s) (f : φ) :
    (κ f).N ≤ polynomial_family_degree κ :=
  (Nat.le_add_left _ _).trans (exponent_sum_le_family_degree κ f)

section Eval

variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

private theorem eval_sum_vars_lift (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    eval_sum_vars c x (recursive_witt_coordinate_polynomial q) = eval_sum_vars c (x ∘ Sum.inl) q := by
  simp [eval_sum_vars, recursive_witt_coordinate_polynomial, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

private theorem eval_sum_vars_bool (j : Bool) : eval_sum_vars c x (boolean_variable j) = x (.inr j) := by
  simp [eval_sum_vars, boolean_variable]

theorem eval_nested_product_pow (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    eval_sum_vars c x (exists_common_polynomial_denominator dl a b) =
      eval_sum_vars c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [exists_common_polynomial_denominator, eval_sum_vars_lift, eval_sum_vars_bool]

private theorem eval_parameter_mul (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    eval_parameter_polynomial c x Θ (P * P') = eval_parameter_polynomial c x Θ P * eval_parameter_polynomial c x Θ P' :=
  Polynomial.eval₂_mul _ _

private theorem eval_parameter_polynomial_pow (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ))
    (n : ℕ) :
    eval_parameter_polynomial c x Θ (P ^ n) = eval_parameter_polynomial c x Θ P ^ n :=
  Polynomial.eval₂_pow _ _ _

theorem eval_nested_map_coordinates (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_parameter_polynomial c x Θ (P.map recursive_witt_coordinate_polynomial) = eval_parameter_polynomial c (x ∘ Sum.inl) Θ P := by
  rw [eval_parameter_polynomial, Polynomial.eval₂_map]
  exact congrArg (Polynomial.eval₂ · Θ P) (RingHom.ext (eval_sum_vars_lift c x))

variable {c x Θ}

private theorem parameter_polynomial_estimate (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j)
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ} (j : Bool) {z : ℤ}
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : eval_parameter_polynomial c x Θ P = eval_sum_vars c (x ∘ Sum.inl) dl ^ k * w) :
    eval_parameter_polynomial c x Θ (auxiliary_variable_polynomial_transform dl a b k j z P) =
      eval_sum_vars c x (exists_common_polynomial_denominator dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
    push_cast; ring_nf
  rw [auxiliary_variable_polynomial_transform, eval_parameter_mul, hP, eval_parameter_polynomial, Polynomial.eval₂_C, eval_nested_product_pow]
  simp only [map_mul, map_pow, eval_sum_vars_lift, eval_sum_vars_bool, hx,
    Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) {v : Φ → S}
  (wed_100 : ∀ f, eval_sum_vars c (x ∘ Sum.inl) 𝓜.dl * v f =
    eval_parameter_polynomial c (x ∘ Sum.inl) Θ (𝓜.el f))
include wed_100

private theorem eval_parameter_generator (g : Φ) :
    eval_parameter_polynomial c x Θ (parameter_polynomial_2 𝓜 g) = eval_sum_vars c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [parameter_polynomial_2, eval_nested_map_coordinates, wed_100]

theorem tower_eval_clear_denominators (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ}
    (κ : FramedExponentData Φ B s) (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : Tow_100 Φ s) :
    eval_parameter_polynomial c x Θ (framed_auxiliary_term 𝓜 a b κ i) =
      eval_sum_vars c x (exists_common_polynomial_denominator 𝓜.dl a b) * κ.tower_1 𝓜 v u i := by
  have hl := eval_parameter_generator 𝓜 wed_100
  rcases i with (_ | g) | (_ | i) | i
  · exact (parameter_polynomial_estimate u hx _ _ _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [hl, pow_one])).trans (by simp [FramedExponentData.tower_1])
  · exact (parameter_polynomial_estimate u hx _ _ _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [eval_parameter_mul, hl, hl]; ring)).trans
      (by simp [FramedExponentData.tower_1])
  · exact (parameter_polynomial_estimate u hx _ _ _ 1 (by omega) (by omega)
      (by simp [eval_parameter_polynomial])).trans (by simp [FramedExponentData.tower_1])
  · exact parameter_polynomial_estimate u hx _ _ _ (v (𝓜.fr κ.frame i)) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])
  · exact parameter_polynomial_estimate u hx _ _ _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])

theorem weighted_eval_clear_denominators (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ}
    (κ : FramedExponentData Φ B s) (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    eval_parameter_polynomial c x Θ (framed_auxiliary_polynomial 𝓜 l D a b κ) =
      eval_sum_vars c x (exists_common_polynomial_denominator 𝓜.dl a b) * κ.local_exponent_sum_sub_correction 𝓜 l D v u := by
  refine (parameter_polynomial_estimate u hx _ _ _ (v (𝓜.normalized_coordinate_ratio κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    ?_).trans (by simp [FramedExponentData.local_exponent_sum_sub_correction, zpow_neg, inv_pow])
  rw [eval_parameter_mul, eval_parameter_polynomial_pow, eval_parameter_polynomial_pow,
    eval_parameter_generator 𝓜 wed_100, eval_parameter_generator 𝓜 wed_100]
  ring

end Eval

end nested_polynomial_ratio_representation

open nested_polynomial_ratio_representation in
theorem open_flag_restriction_and_prime_condition (γ Φ B : Type) (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (φ : Type)
    [Finite φ] (κ : φ → FramedExponentData Φ B s) (l D : ℕ) :
    ∃ 𝒜 : ParametricPolynomialData γ (Fin s ⊕ Bool) (Tow_100 Φ s) φ,
      (∀ I, presentation_ideal_condition_1 𝓜 I → 𝒜.OpenFlagRestriction I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ) Q R,
        (κ f).CommonFormallyEtaleHypersurfaceChart 𝓜 l D p n c Q R → 𝒜.uniform_atlas_condition p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        eval_sum_vars c t 𝓜.dl ≠ 0 → eval_parameter_polynomial c t ϑ 𝓜.W = 0 →
        (∀ f, eval_sum_vars c t 𝓜.dl * v f = eval_parameter_polynomial c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        eval_sum_vars c x 𝒜.D ≠ 0 ∧ eval_parameter_polynomial c x ϑ 𝒜.W = 0 ∧
          (∀ f i, eval_parameter_polynomial c x ϑ (𝒜.z f i) / eval_sum_vars c x 𝒜.D =
            (κ f).tower_1 𝓜 v u i) ∧
          ∀ f, eval_parameter_polynomial c x ϑ (𝒜.β f) / eval_sum_vars c x 𝒜.D =
            (κ f).local_exponent_sum_sub_correction 𝓜 l D v u := by
  have := Fintype.ofFinite φ
  refine ⟨exists_ring_model_of_galois_rat_func 𝓜 κ l D, fun I hI S _ c x Θ hc hD hW => ?_, ?_, ?_⟩
  · have hd : eval_sum_vars c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD <| by
      change eval_sum_vars c x (exists_common_polynomial_denominator _ _ _) = 0
      rw [eval_nested_product_pow, h, zero_pow (by omega), zero_mul]
    have hW' : eval_parameter_polynomial c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rwa [← eval_nested_map_coordinates]
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (eval_sum_vars c (x ∘ Sum.inl) 𝓜.dl)⁻¹ *
        eval_parameter_polynomial c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change eval_parameter_polynomial c x Θ (Polynomial.derivative (𝓜.W.map recursive_witt_coordinate_polynomial)) ≠ 0
    rw [Polynomial.derivative_map, eval_nested_map_coordinates]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW int_109 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    have h_loc_14607 : IsUnit (eval_sum_vars c' x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_loc_23688 : IsUnit (eval_sum_vars c' x (exists_common_polynomial_denominator _ _ _)) := h_loc_14607
    rw [eval_nested_product_pow, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h_loc_23688
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_loc_23688
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    let u j := (hxu j).unit
    let v f := ↑U⁻¹ * eval_parameter_polynomial c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have wed_100 : ∀ f, eval_sum_vars c' (x ∘ Sum.inl) 𝓜.dl * v f =
        eval_parameter_polynomial c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    have hZ' : Z = (κ f).tower_1 𝓜 v u := funext fun i => h_loc_14607.mul_left_cancel <| (int_109 i).trans <|
      tower_eval_clear_denominators 𝓜 wed_100 u hx (κ f) (by omega) (abs_exponent_le_family_degree κ f) i
    have hβ' : β = (κ f).local_exponent_sum_sub_correction 𝓜 l D v u := h_loc_14607.mul_left_cancel <| hβ.trans <|
      weighted_eval_clear_denominators 𝓜 wed_100 u hx (κ f) (by omega) (order_le_family_degree κ f)
    rw [hZ', hβ']
    exact hF S (x ∘ Sum.inl) Θ v u (hU ▸ U.isUnit) (by rwa [← eval_nested_map_coordinates]) wed_100
  · intro F _ c t ϑ v u hdl hW wed_100 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have hv' : ∀ f, eval_sum_vars c (x ∘ Sum.inl) 𝓜.dl * v f =
        eval_parameter_polynomial c (x ∘ Sum.inl) ϑ (𝓜.el f) := wed_100
    have hD : eval_sum_vars c x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D ≠ 0 := by
      change eval_sum_vars c x (exists_common_polynomial_denominator _ _ _) ≠ 0
      rw [eval_nested_product_pow, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) <|
        pow_ne_zero _ (mul_ne_zero (u _).ne_zero (u _).ne_zero)
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change eval_parameter_polynomial c x ϑ (𝓜.W.map recursive_witt_coordinate_polynomial) = 0
      rw [eval_nested_map_coordinates]
      exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact tower_eval_clear_denominators 𝓜 hv' u hx (κ f) (by omega) (abs_exponent_le_family_degree κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact weighted_eval_clear_denominators 𝓜 hv' u hx (κ f) (by omega) (order_le_family_degree κ f)

end ExplicitBounds_1.height_bound_with_error

end
