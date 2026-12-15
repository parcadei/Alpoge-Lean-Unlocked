import P.FieldTuple_M62871

noncomputable section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Ari_102 Polynomial

section Algebra

variable {S : Type} [CommRing S]

private theorem cancel_common_factor {d w b t β b' : S} {K : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (h : d * w ^ K * b * t * β = w ^ K * b * t * b') :
    d * β = b' :=
  hD.mul_left_cancel (by linear_combination d * h)

private theorem cancel_scaled_power {d w b t u Z c P : S} {K j : ℕ} (h_loc_17870 : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_loc_17870
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
      (d * b * t * c * P * u ^ j) * hK)

private theorem cancel_common_scaled_power {d w b' b t u Z c P : S} {K j : ℕ} (h_loc_17870 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * b) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * b) * t * Z = d * w ^ (K - j) * b' * t * c * P) :
    b * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_loc_17870
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination b * h - (d * b' * b * t * c * P * w ^ (K - j)) * hq +
      (d * b' * b * t * c * P * u ^ j) * hK)

private theorem cancel_power_difference {d w b t u Z g : S} {K e : ℕ} (h_le_1624 : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h_le_1624
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

private theorem inverse_power_identity {d w b t u Z : S} {K N m : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

private theorem factor_predecessor_power {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem mul_pow_eq_mul_inv_pow {g w u : S} {e j N : ℕ} (hu : u * w = 1)
    (hN : e + j = N) : g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

private theorem reverse_sum_mul_pow (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m =
      ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s (Finset.mem_range_succ_iff.mp hk)
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

end Algebra

variable {γ σ ν : Type}

def extend_variables (γ σ ν : Type) :
    MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

def flatten_polynomial (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (extend_variables γ σ ν) (MvPolynomial.X (.inr (.inr none)))

private theorem eval_sum_vars_comp_option_rename {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) :
    (eval_sum_vars c x).comp (extend_variables γ σ ν) = eval_sum_vars c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [eval_sum_vars, extend_variables])
    (fun i => by rcases i with g | l <;> simp [eval_sum_vars, extend_variables])

private theorem eval_option_polynomial {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    eval_sum_vars c x (flatten_polynomial a) =
      (a.map (eval_sum_vars c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [flatten_polynomial, hom_eval₂, eval_sum_vars_comp_option_rename, eval_map]
  simp [eval_sum_vars]

private theorem eval_sum_vars_option_rename {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (q : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ) :
    eval_sum_vars c x (extend_variables γ σ ν q) = eval_sum_vars c (x ∘ Sum.map id some) q :=
  RingHom.congr_fun (eval_sum_vars_comp_option_rename c x) q

variable {ζ φ : Type} (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def auxiliary_relation : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := flatten_polynomial (derivative 𝒜.W)

def polynomial_degree_cutoff_3 : ℕ := 𝒜.W.natDegree + M + 1

def extended_coefficient_1 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * flatten_polynomial (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    flatten_polynomial 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def universal_parameter_polynomial_1 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (extended_coefficient_1 𝒜 j * auxiliary_relation 𝒜 ^ (j : ℕ)) * X) τ

def extended_polynomial : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((universal_parameter_polynomial_1 𝒜 τ).natDegree + 1),
    (universal_parameter_polynomial_1 𝒜 τ).coeff k *
      (auxiliary_relation 𝒜 ^ 𝒜.W.natDegree) ^ ((universal_parameter_polynomial_1 𝒜 τ).natDegree - k)

private theorem parameter_leading_coeff_formula {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) {u : S} (hu : u * eval_sum_vars c x (auxiliary_relation 𝒜) = 1) :
    eval_sum_vars c x (extended_polynomial 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (universal_parameter_polynomial_1 𝒜 τ).natDegree =
      MvPolynomial.aeval
          (fun j => eval_sum_vars c x (extended_coefficient_1 𝒜 j * auxiliary_relation 𝒜 ^ (j : ℕ)) *
        u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * eval_sum_vars c x (auxiliary_relation 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [extended_polynomial, map_sum, Finset.sum_mul]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_mul, reverse_sum_mul_pow _ _ _ _ hs, ← eval₂_eq_sum_range,
    universal_parameter_polynomial_1, ← coe_eval₂RingHom, MvPolynomial.map_aeval]
  congr 1
  ext <;> simp [eval₂_pow]

variable [Fintype φ] [DecidableEq φ]

def extended_variable_polynomial_2 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, flatten_polynomial (𝒜.β f)

def auxiliary_mv_polynomial : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  extend_variables γ σ ν 𝒜.D * auxiliary_relation 𝒜 ^ polynomial_degree_cutoff_3 𝒜 M * extended_variable_polynomial_2 𝒜 * extended_polynomial 𝒜 τ

def grid_substitution (f : φ) :
    polynomial_grid 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => extend_variables γ σ ν 𝒜.D * auxiliary_relation 𝒜 ^ (polynomial_degree_cutoff_3 𝒜 M - (𝒜.W.natDegree - j)) *
      extended_variable_polynomial_2 𝒜 * extended_polynomial 𝒜 τ * extended_coefficient_1 𝒜 j
  | .inr (.inl (some i, j)) => auxiliary_relation 𝒜 ^ (polynomial_degree_cutoff_3 𝒜 M - j) * extended_variable_polynomial_2 𝒜 *
      extended_polynomial 𝒜 τ * flatten_polynomial (hasseDeriv j (𝒜.z f i)) * (-flatten_polynomial 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => extend_variables γ σ ν 𝒜.D * auxiliary_relation 𝒜 ^ (polynomial_degree_cutoff_3 𝒜 M - j) *
      (∏ g ∈ Finset.univ.erase f, flatten_polynomial (𝒜.β g)) * extended_polynomial 𝒜 τ *
      flatten_polynomial (hasseDeriv j (𝒜.β f)) * (-flatten_polynomial 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => extend_variables γ σ ν 𝒜.D * auxiliary_relation 𝒜 ^ polynomial_degree_cutoff_3 𝒜 M *
      extended_variable_polynomial_2 𝒜 * (auxiliary_relation 𝒜 ^ 𝒜.W.natDegree) ^ (universal_parameter_polynomial_1 𝒜 τ).natDegree

def grid_parametric_polynomial_data : ParametricPolynomialData γ (σ ⊕ Option ν) (polynomial_grid 𝒜.W.natDegree M ζ) φ where
  D := auxiliary_mv_polynomial 𝒜 M τ
  W := X
  z f w := C (grid_substitution 𝒜 M τ f w)
  β f := C (auxiliary_relation 𝒜 ^ polynomial_degree_cutoff_3 𝒜 M * extended_variable_polynomial_2 𝒜 * extended_polynomial 𝒜 τ *
    flatten_polynomial (𝒜.β f))
  monic := monic_X

theorem trivial_specialization : TrivialPolynomialSpecialization 𝒜 M τ (grid_parametric_polynomial_data 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (eval_sum_vars c x (auxiliary_mv_polynomial 𝒜 M τ)) := hD
    simp only [auxiliary_mv_polynomial, map_mul, map_pow] at hD'
    have h_loc_15890 := isUnit_of_mul_isUnit_left hD'
    have h_loc_24226 := isUnit_of_mul_isUnit_left h_loc_15890
    have hb := isUnit_of_mul_isUnit_right h_loc_15890
    have hw := (isUnit_pow_iff (by unfold polynomial_degree_cutoff_3; omega : polynomial_degree_cutoff_3 𝒜 M ≠ 0)).mp
      (isUnit_of_mul_isUnit_right h_loc_24226)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have exi_115 (a) : (a.map (eval_sum_vars c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        eval_sum_vars c x (flatten_polynomial a) := (eval_option_polynomial c x a).symm
    have hχ (q) :
        eval_sum_vars c (x ∘ Sum.map id some) q = eval_sum_vars c x (extend_variables γ σ ν q) :=
      (eval_sum_vars_option_rename c x q).symm
    refine ⟨u, by rw [derivative_map, exi_115]; exact hu, by
      rw [hχ]; exact isUnit_of_mul_isUnit_left h_loc_24226, fun f => ?_⟩
    have hsplit : eval_sum_vars c x (extended_variable_polynomial_2 𝒜) =
        eval_sum_vars c x (∏ g ∈ Finset.univ.erase f, flatten_polynomial (𝒜.β g)) *
          eval_sum_vars c x (flatten_polynomial (𝒜.β f)) := by
      rw [extended_variable_polynomial_2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ f), map_mul]
    have hbf : IsUnit (eval_sum_vars c x (flatten_polynomial (𝒜.β f))) :=
      isUnit_of_mul_isUnit_right (hsplit ▸ hb)
    refine ⟨by rw [exi_115]; exact hbf, fun β hβ => ?_, fun Z int_109 => ?_⟩
    · have h : eval_sum_vars c x (auxiliary_mv_polynomial 𝒜 M τ) * β = eval_sum_vars c x
          (auxiliary_relation 𝒜 ^ polynomial_degree_cutoff_3 𝒜 M * extended_variable_polynomial_2 𝒜 * extended_polynomial 𝒜 τ *
            flatten_polynomial (𝒜.β f)) := hβ.trans (eval₂_C _ _)
      simp only [auxiliary_mv_polynomial, map_mul, map_pow] at h
      rw [hχ, exi_115]
      exact cancel_common_factor hD' h
    have h (w) : eval_sum_vars c x (auxiliary_mv_polynomial 𝒜 M τ) * Z w =
        eval_sum_vars c x (grid_substitution 𝒜 M τ f w) := (int_109 w).trans (eval₂_C _ _)
    have hY (j : Fin 𝒜.W.natDegree) :
        Z (.inl j) = eval_sum_vars c x (extended_coefficient_1 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      have hj := h (.inl j)
      simp only [grid_substitution, auxiliary_mv_polynomial, map_mul, map_pow] at hj
      exact cancel_power_difference (by unfold polynomial_degree_cutoff_3; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · rw [hY j]
      simp only [hasseDeriv_map, exi_115, extended_coefficient_1, map_mul, map_pow, map_neg, map_one]
      exact factor_predecessor_power (by omega)
    · have hj := h (.inr (.inl (some i, j)))
      simp only [grid_substitution, auxiliary_mv_polynomial, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, exi_115, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact cancel_scaled_power (by unfold polynomial_degree_cutoff_3; omega) hD' hu hj
    · have hj := h (.inr (.inl (none, j)))
      simp only [grid_substitution, auxiliary_mv_polynomial, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj hD'
      simp only [hasseDeriv_map, exi_115]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact cancel_common_scaled_power (by unfold polynomial_degree_cutoff_3; omega) hD' hu hj
    · have hj := h (.inr (.inr ()))
      simp only [grid_substitution, auxiliary_mv_polynomial, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          eval_sum_vars c x (extended_polynomial 𝒜 τ) *
            (u ^ 𝒜.W.natDegree) ^ (universal_parameter_polynomial_1 𝒜 τ).natDegree := by
        rw [parameter_leading_coeff_formula 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        rw [hY j, map_mul, map_pow]
        exact mul_pow_eq_mul_inv_pow hu (by omega)
      rw [hτ]
      exact inverse_power_identity hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    change eval_sum_vars c x (auxiliary_mv_polynomial 𝒜 M τ) ≠ 0
    have hw : eval_sum_vars c x (auxiliary_relation 𝒜) ≠ 0 := by
      rwa [auxiliary_relation, eval_option_polynomial, ← derivative_map]
    have h_loc_3366 : eval_sum_vars c x (flatten_polynomial 𝒜.W) = 0 := by rwa [eval_option_polynomial]
    set u := (eval_sum_vars c x (auxiliary_relation 𝒜))⁻¹
    have hu : u * eval_sum_vars c x (auxiliary_relation 𝒜) = 1 := inv_mul_cancel₀ hw
    have hY (j : Fin 𝒜.W.natDegree) :
        eval_sum_vars c x (extended_coefficient_1 𝒜 j * auxiliary_relation 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
          if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      have h_le_4657 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by rw [← pow_succ, hj]
        have hq : (u * eval_sum_vars c x (auxiliary_relation          𝒜)) ^ ((j : ℕ) + 1) = 1 := by
          rw [hu, one_pow]
        have hd : flatten_polynomial (derivative 𝒜.W) = auxiliary_relation 𝒜 := rfl
        simp only [extended_coefficient_1, h1, Nat.sub_self,        pow_zero, pow_one, hasseDeriv_one, hd, map_mul,
          map_pow, map_neg, map_one, mul_one]
        linear_combination
          (-(eval_sum_vars c x (auxiliary_relation 𝒜) * eval_sum_vars       c x (auxiliary_relation 𝒜) ^ (j : ℕ))) *
              hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [extended_coefficient_1, map_mul, map_pow, h_loc_3366,   zero_pow h1, mul_zero, zero_mul]
    have ht : eval_sum_vars c x (extended_polynomial 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := parameter_leading_coeff_formula 𝒜 τ c x hu
      simp only [h0, zero_mul, hY] at h2
      exact hτ h2.symm
    have hb : eval_sum_vars c x (extended_variable_polynomial_2 𝒜) ≠ 0 := by
      rw [extended_variable_polynomial_2, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [eval_option_polynomial]; exact hβ f
    have hd : eval_sum_vars c x (extend_variables γ σ ν 𝒜.D) ≠ 0 := by
      rwa [eval_sum_vars_option_rename]
    simp only [auxiliary_mv_polynomial, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

theorem exists_trivial_polynomial_specialization {γ σ ν ζ φ : Type} [Finite φ] (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) : ∃ ℬ, TrivialPolynomialSpecialization 𝒜 M τ ℬ := by
  classical
  have := Fintype.ofFinite φ
  exact ⟨grid_parametric_polynomial_data 𝒜 M τ, trivial_specialization 𝒜 M τ⟩

end ExplicitBounds_1.PolynomialAlgebra_2
