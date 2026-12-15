module
public import P.WeightedNormMulLe_M44174

@[expose] public section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 w_arith.V Polynomial

namespace InvariantPolynomialFamilies

section Algebra
variable {S : Type} [CommRing S]

theorem cancel_common_power_factor {d w b t β finite_closure_of_mul_sub_mul : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * finite_closure_of_mul_sub_mul) : d * β = finite_closure_of_mul_sub_mul :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem cancel_power_with_inverse {d w b t u Z c P : S} {K j : ℕ} (h_loc_17870 : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_loc_17870
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)

theorem cancel_scaled_power_factor {d w b' finite_closure_of_mul_sub_mul t u Z c P : S} {K j : ℕ} (h_loc_17870 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * finite_closure_of_mul_sub_mul) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * finite_closure_of_mul_sub_mul) * t * Z = d * w ^ (K - j) * b' * t * c * P) : finite_closure_of_mul_sub_mul * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_loc_17870
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination finite_closure_of_mul_sub_mul * h - (d * b' * finite_closure_of_mul_sub_mul * t * c * P * w ^ (K - j)) * hq + (d * b' * finite_closure_of_mul_sub_mul * t * c * P * u ^ j) * hK)

theorem cancel_common_factor_with_inverse {d w b t u Z g : S} {K e : ℕ} (h_le_1624 : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h_le_1624
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem inverse_power_product_eq_one {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem mul_pred_pow_mul_pow {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem rewrite_inverse_power {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem power_basis_sum_mul_pow (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def exists_adjoin_lift (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def adjoin_polynomial_variable (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (exists_adjoin_lift γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem eval_nested_comp_adjoin_lift {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (eval_nested_mv_polynomial c x).comp (exists_adjoin_lift γ σ ν) = eval_nested_mv_polynomial c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [eval_nested_mv_polynomial, exists_adjoin_lift])
    (fun i => by rcases i with g | l <;> simp [eval_nested_mv_polynomial, exists_adjoin_lift])

theorem nested_eval_distinguished_variable {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    eval_nested_mv_polynomial c x (adjoin_polynomial_variable a) = (a.map (eval_nested_mv_polynomial c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [adjoin_polynomial_variable, hom_eval₂, eval_nested_comp_adjoin_lift, eval_map]
  congr 1
  simp [eval_nested_mv_polynomial]

theorem eval_nested_const {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_polynomial_mv_polynomial c x 0 (C a) = eval_nested_mv_polynomial c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def subset_coefficient_value : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := adjoin_polynomial_variable (derivative 𝒜.W)

def exists_polynomial_gl_curve_of_nilpotent : ℕ := 𝒜.W.natDegree + M + 1

def auxiliary_coeff_polynomial (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * adjoin_polynomial_variable (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    adjoin_polynomial_variable 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def auxiliary_univariate_polynomial_1 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (auxiliary_coeff_polynomial 𝒜 j * subset_coefficient_value 𝒜 ^ (j : ℕ)) * X) τ

def grouped_variable_integer_polynomial : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((auxiliary_univariate_polynomial_1 𝒜 τ).natDegree + 1),
    (auxiliary_univariate_polynomial_1 𝒜 τ).coeff k * (subset_coefficient_value 𝒜 ^ 𝒜.W.natDegree) ^ ((auxiliary_univariate_polynomial_1 𝒜 τ).natDegree - k)

theorem auxiliary_polynomial_degree_identity {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * eval_nested_mv_polynomial c x (subset_coefficient_value 𝒜) = 1) :
    eval_nested_mv_polynomial c x (grouped_variable_integer_polynomial 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (auxiliary_univariate_polynomial_1 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => eval_nested_mv_polynomial c x (auxiliary_coeff_polynomial 𝒜 j * subset_coefficient_value 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * eval_nested_mv_polynomial c x (subset_coefficient_value 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := map_aeval_int (eval₂RingHom (eval_nested_mv_polynomial c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (auxiliary_coeff_polynomial 𝒜 j * subset_coefficient_value 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc eval_nested_mv_polynomial c x (grouped_variable_integer_polynomial 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (auxiliary_univariate_polynomial_1 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((auxiliary_univariate_polynomial_1 𝒜 τ).natDegree + 1),
          eval_nested_mv_polynomial c x ((auxiliary_univariate_polynomial_1 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [grouped_variable_integer_polynomial, map_sum]
        simp only [map_mul, map_pow]
        exact power_basis_sum_mul_pow _ _ _ _ hs
    _ = (auxiliary_univariate_polynomial_1 𝒜 τ).eval₂ (eval_nested_mv_polynomial c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [auxiliary_univariate_polynomial_1, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def universal_auxiliary_polynomial : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, adjoin_polynomial_variable (𝒜.β f)

def exists_common_polynomial_denominator : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  exists_adjoin_lift γ σ ν 𝒜.D * subset_coefficient_value 𝒜 ^ exists_polynomial_gl_curve_of_nilpotent 𝒜 M * universal_auxiliary_polynomial 𝒜 * grouped_variable_integer_polynomial 𝒜 τ

def exists_exponential_counting_parameters (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => exists_adjoin_lift γ σ ν 𝒜.D * subset_coefficient_value 𝒜 ^ (exists_polynomial_gl_curve_of_nilpotent 𝒜 M - (𝒜.W.natDegree - j)) * universal_auxiliary_polynomial 𝒜 * grouped_variable_integer_polynomial 𝒜 τ *
      auxiliary_coeff_polynomial 𝒜 j
  | .inr (.inl (some i, j)) => subset_coefficient_value 𝒜 ^ (exists_polynomial_gl_curve_of_nilpotent 𝒜 M - j) * universal_auxiliary_polynomial 𝒜 * grouped_variable_integer_polynomial 𝒜 τ *
      adjoin_polynomial_variable (hasseDeriv j (𝒜.z f i)) * (-adjoin_polynomial_variable 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => exists_adjoin_lift γ σ ν 𝒜.D * subset_coefficient_value 𝒜 ^ (exists_polynomial_gl_curve_of_nilpotent 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, adjoin_polynomial_variable (𝒜.β g)) * grouped_variable_integer_polynomial 𝒜 τ *
      adjoin_polynomial_variable (hasseDeriv j (𝒜.β f)) * (-adjoin_polynomial_variable 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => exists_adjoin_lift γ σ ν 𝒜.D * subset_coefficient_value 𝒜 ^ exists_polynomial_gl_curve_of_nilpotent 𝒜 M * universal_auxiliary_polynomial 𝒜 *
      (subset_coefficient_value 𝒜 ^ 𝒜.W.natDegree) ^ (auxiliary_univariate_polynomial_1 𝒜 τ).natDegree

def exists_valuation_adapted_coordinates : SeparatingFormFamily γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := exists_common_polynomial_denominator 𝒜 M τ
  W := X
  z f w := C (exists_exponential_counting_parameters 𝒜 M τ f w)
  β f := C (subset_coefficient_value 𝒜 ^ exists_polynomial_gl_curve_of_nilpotent 𝒜 M * universal_auxiliary_polynomial 𝒜 * grouped_variable_integer_polynomial 𝒜 τ * adjoin_polynomial_variable (𝒜.β f))
  monic := monic_X

theorem trivial_reduction_of_adapted_coordinates : TrivialPolynomialReduction 𝒜 M τ (exists_valuation_adapted_coordinates 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (eval_nested_mv_polynomial c x (exists_common_polynomial_denominator 𝒜 M τ)) := hD
    simp only [exists_common_polynomial_denominator, map_mul, map_pow] at hD'
    have h_loc_15890 := isUnit_of_mul_isUnit_left hD'
    have h_loc_24226 := isUnit_of_mul_isUnit_left h_loc_15890
    have hb := isUnit_of_mul_isUnit_right h_loc_15890
    have hd := isUnit_of_mul_isUnit_left h_loc_24226
    have hw := (isUnit_pow_iff (by unfold exists_polynomial_gl_curve_of_nilpotent; omega : exists_polynomial_gl_curve_of_nilpotent 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right h_loc_24226)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have exi_115 : ∀ a, (a.map (eval_nested_mv_polynomial c (x ∘ Sum.map id some))).eval (x (.inr none)) = eval_nested_mv_polynomial c x (adjoin_polynomial_variable a) :=
      fun a => (nested_eval_distinguished_variable c x a).symm
    have hχ : ∀ q, eval_nested_mv_polynomial c (x ∘ Sum.map id some) q = eval_nested_mv_polynomial c x (exists_adjoin_lift γ σ ν q) :=
      fun q => (RingHom.congr_fun (eval_nested_comp_adjoin_lift c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, exi_115]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (eval_nested_mv_polynomial c x (adjoin_polynomial_variable (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => adjoin_polynomial_variable (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [exi_115]; exact hbf, fun β hβ => ?_, fun Z int_109 => ?_⟩
    · have h : eval_nested_mv_polynomial c x (exists_common_polynomial_denominator 𝒜 M τ) * β =
          eval_polynomial_mv_polynomial c x 0 (C (subset_coefficient_value 𝒜 ^ exists_polynomial_gl_curve_of_nilpotent 𝒜 M * universal_auxiliary_polynomial 𝒜 * grouped_variable_integer_polynomial 𝒜 τ * adjoin_polynomial_variable (𝒜.β f))) := hβ
      rw [eval_nested_const] at h
      simp only [exists_common_polynomial_denominator, map_mul, map_pow] at h
      rw [hχ, exi_115]
      exact cancel_common_power_factor hD' h
    have h : ∀ w, eval_nested_mv_polynomial c x (exists_common_polynomial_denominator 𝒜 M τ) * Z w = eval_nested_mv_polynomial c x (exists_exponential_counting_parameters 𝒜 M τ f w) := fun w => by
      have h' : eval_nested_mv_polynomial c x (exists_common_polynomial_denominator 𝒜 M τ) * Z w = eval_polynomial_mv_polynomial c x 0 (C (exists_exponential_counting_parameters 𝒜 M τ f w)) := int_109 w
      rwa [eval_nested_const] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = eval_nested_mv_polynomial c x (auxiliary_coeff_polynomial 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [exists_exponential_counting_parameters, exists_common_polynomial_denominator, map_mul, map_pow] at hj
      exact cancel_common_factor_with_inverse (by unfold exists_polynomial_gl_curve_of_nilpotent; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have h_le_4657 := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, exi_115, auxiliary_coeff_polynomial, map_mul, map_pow, map_neg, map_one]
      exact mul_pred_pow_mul_pow (by omega)
    · have h_loc_12511 := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [exists_exponential_counting_parameters, exists_common_polynomial_denominator, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, exi_115, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact cancel_power_with_inverse (by unfold exists_polynomial_gl_curve_of_nilpotent; omega) hD' hu hj
    · have h_loc_12511 := j.isLt
      have hsplit : eval_nested_mv_polynomial c x (universal_auxiliary_polynomial 𝒜) =
          eval_nested_mv_polynomial c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, adjoin_polynomial_variable (𝒜.β g)) *
            eval_nested_mv_polynomial c x (adjoin_polynomial_variable (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [universal_auxiliary_polynomial, ← Finset.prod_erase_mul Finset.univ (fun g => adjoin_polynomial_variable (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [exists_exponential_counting_parameters, exists_common_polynomial_denominator, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have analytic_norm_bound_eq := hD'
      rw [hsplit] at analytic_norm_bound_eq
      simp only [hasseDeriv_map, exi_115]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact cancel_scaled_power_factor (by unfold exists_polynomial_gl_curve_of_nilpotent; omega) analytic_norm_bound_eq hu hj
    · have hj := h (.inr (.inr ()))
      simp only [exists_exponential_counting_parameters, exists_common_polynomial_denominator, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          eval_nested_mv_polynomial c x (grouped_variable_integer_polynomial 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (auxiliary_univariate_polynomial_1 𝒜 τ).natDegree := by
        rw [auxiliary_polynomial_degree_identity 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have h_le_4657 := j.isLt
        rw [hY j, map_mul, map_pow]
        exact rewrite_inverse_power hu (by omega)
      rw [hτ]
      exact inverse_power_product_eq_one hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show eval_nested_mv_polynomial c x (exists_common_polynomial_denominator 𝒜 M τ) ≠ 0
    have hw : eval_nested_mv_polynomial c x (subset_coefficient_value 𝒜) ≠ 0 := by
      rw [subset_coefficient_value, nested_eval_distinguished_variable, ← derivative_map]
      exact hW'
    have h_loc_3366 : eval_nested_mv_polynomial c x (adjoin_polynomial_variable 𝒜.W) = 0 := by
      rw [nested_eval_distinguished_variable]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * eval_nested_mv_polynomial c x (subset_coefficient_value 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have exists_normalized_moment_derivative : adjoin_polynomial_variable (derivative 𝒜.W) = subset_coefficient_value 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, eval_nested_mv_polynomial c x (auxiliary_coeff_polynomial 𝒜 j * subset_coefficient_value 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have h_le_4657 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * eval_nested_mv_polynomial c x (subset_coefficient_value 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [auxiliary_coeff_polynomial, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, exists_normalized_moment_derivative, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(eval_nested_mv_polynomial c x (subset_coefficient_value 𝒜) * eval_nested_mv_polynomial c x (subset_coefficient_value 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [auxiliary_coeff_polynomial, map_mul, map_pow, h_loc_3366, zero_pow h1, mul_zero, zero_mul]
    have ht : eval_nested_mv_polynomial c x (grouped_variable_integer_polynomial 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := auxiliary_polynomial_degree_identity 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => eval_nested_mv_polynomial c x (auxiliary_coeff_polynomial 𝒜 j * subset_coefficient_value 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : eval_nested_mv_polynomial c x (universal_auxiliary_polynomial 𝒜) ≠ 0 := by
      rw [universal_auxiliary_polynomial, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [nested_eval_distinguished_variable]; exact hβ f
    have hd : eval_nested_mv_polynomial c x (exists_adjoin_lift γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, eval_nested_comp_adjoin_lift]
      exact hD0
    simp only [exists_common_polynomial_denominator, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end InvariantPolynomialFamilies

theorem polynomial_identity_condition_holds : polynomial_identity_condition := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨InvariantPolynomialFamilies.exists_valuation_adapted_coordinates 𝒜 M τ, InvariantPolynomialFamilies.trivial_reduction_of_adapted_coordinates 𝒜 M τ⟩

end w_arith.V.SeparatingFormFamily
