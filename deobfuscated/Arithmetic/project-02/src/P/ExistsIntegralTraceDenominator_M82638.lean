module
public import P.GeneratingPointData_M79251
public import P.LogarithmicDerivativeExpansion_M49180

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_extension_of_intermediate
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K]

theorem rational_scalar_tower [CharZero k] : IsScalarTower ℚ k K :=
  IsScalarTower.of_algebraMap_eq fun q => by simp

theorem exists_integral_trace_denominator {n g : ℕ} (e : Fin n → Fin g → k) (he : LinearIndependent k e) :
    ∃ lam : Fin n → Fin g → k, ∀ j m, ∑ a, lam j a * e m a = if j = m then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact funext (Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc))
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun j a => G (Pi.single a 1) j, fun j m => ?_⟩
  have hem : e m = ∑ a, e m a • (Pi.single a 1 : Fin g → k) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : G (e m) = Pi.single m 1 := by
    have : f (Pi.single m 1) = e m := by simp [f, Fintype.linearCombination_apply_single]
    rw [← this, ← LinearMap.comp_apply, hG, LinearMap.id_apply]
  have h2 := congrFun h1 j
  rw [hem, map_sum] at h2
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

def thr_101 (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  bif β l then 1 + ξ l / ξ b else ξ l / ξ b

def homogeneous_coordinate_coeff {n : ℕ} (ω : HomogeneousCoefficientSystem ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) : K :=
  ∑ a, algebraMap k K (lam j a) * aeval (fun i => ξ i / ξ b) (ω.c a b l) *
    if l ∈ ω.Λ b then 1 else thr_101 ξ b β l

def derivation_minor_term (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K) : Fin (r + 2) → K :=
  Fin.cons u₀ (thr_101 ξ b β)

def augmented_coordinate_array {n : ℕ} (ω : HomogeneousCoefficientSystem ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) : Fin (n + 1) → Fin (r + 2) → K :=
  Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (homogeneous_coordinate_coeff ω lam ξ b β j)

variable {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem derivation_sum_of_empty_support {n : ℕ} (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false)
    (D : Derivation k K K) (j : Fin n) :
    ∑ a, algebraMap k K (lam j a) * ω.value_1 a o ξ D =
      ∑ l, homogeneous_coordinate_coeff ω lam ξ b β j l * (D (thr_101 ξ b β l) / thr_101 ξ b β l) := by
  have key : ∀ l, (if l ∈ ω.Λ b then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
      (if l ∈ ω.Λ b then 1 else thr_101 ξ b β l) * (D (thr_101 ξ b β l) / thr_101 ξ b β l) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · simp [hl, thr_101, hβ l hl]
    · rw [if_neg hl, if_neg hl]
      have hD : D (thr_101 ξ b β l) = D (ξ l / ξ b) := by
        unfold thr_101
        cases β l <;> simp
      by_cases h0 : thr_101 ξ b β l = 0
      · rw [← hD, h0]
        simp
      · rw [mul_comm, div_mul_cancel₀ _ h0, hD]
  simp_rw [HomogeneousCoefficientSystem.value_eq_affine_derivative_sum hρ Φ.reindex_auxiliary_polynomial hb, key, Finset.mul_sum, homogeneous_coordinate_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem log_deriv_minor_eq {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K)
    (D : K → K) :
    ∑ l, augmented_coordinate_array ω lam ξ b β 0 l * (D (derivation_minor_term ξ b β u₀ l) / derivation_minor_term ξ b β u₀ l) = D u₀ / u₀ := by
  simp [Fin.sum_univ_succ, augmented_coordinate_array, derivation_minor_term]

theorem weighted_derivation_minor_sum {n : ℕ} (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K)
    (D : Derivation k K K) (j : Fin n) :
    ∑ l, augmented_coordinate_array ω lam ξ b β j.succ l * (D (derivation_minor_term ξ b β u₀ l) / derivation_minor_term ξ b β u₀ l) =
      ∑ a, algebraMap k K (lam j a) * ω.value_1 a o ξ D := by
  rw [derivation_sum_of_empty_support hρ Φ lam hb β hβ D j, Fin.sum_univ_succ]
  simp [augmented_coordinate_array, derivation_minor_term]

theorem homogeneous_generating_point_relation (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (homogeneous_pred : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) (j t : Fin Φ.n) :
    ∑ l, augmented_coordinate_array ω lam ξ b β j.succ l * (Φ.D t (derivation_minor_term ξ b β u₀ l) / derivation_minor_term ξ b β u₀ l) =
      if j = t then 1 else 0 := by
  rw [weighted_derivation_minor_sum hρ Φ lam hb β hβ u₀ (Φ.D t) j]
  simp_rw [Φ.value_eq_sum_over_extensions t, ← map_mul, ← map_sum, homogeneous_pred j t]
  split_ifs <;> simp

theorem generating_point_dual_coordinates [CharZero k] (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (homogeneous_pred : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) :
    (1 : K) = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmented_coordinate_array ω lam ξ b β m.succ (τ m)) *
      (Matrix.of fun m t => Φ.D t (derivation_minor_term ξ b β u₀ (τ m)) / derivation_minor_term ξ b β u₀ (τ m)).det := by
  classical
  haveI := rational_scalar_tower (k := k) (K := K)
  let aev_100 : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have has_deriv_at_radial_eval : ∀ t x, aev_100 t x = Φ.D t x := fun _ _ => rfl
  have h := valuation_approximation_property_1.logarithmic_derivative_expansion aev_100
    (fun s D => ∑ l, augmented_coordinate_array ω lam ξ b β s l * (D (derivation_minor_term ξ b β u₀ l) / derivation_minor_term ξ b β u₀ l)) 1
    (augmented_coordinate_array ω lam ξ b β) (derivation_minor_term ξ b β u₀) (fun _ _ => by rw [one_mul]) Fin.succ
  simp only [one_pow, one_mul, has_deriv_at_radial_eval] at h
  rw [← h]
  have h_loc_21243 : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, augmented_coordinate_array ω lam ξ b β m.succ l *
      (Φ.D t (derivation_minor_term ξ b β u₀ l) / derivation_minor_term ξ b β u₀ l)) = 1 := by
    ext m t
    rw [Matrix.of_apply, homogeneous_generating_point_relation hρ Φ lam homogeneous_pred hb β hβ u₀ m t, Matrix.one_apply]
  rw [h_loc_21243, Matrix.det_one]

theorem dual_coordinate_selection [CharZero k] (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (homogeneous_pred : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u : K) (i : Fin Φ.n) :
    Φ.D i u / u = ∑ τ : Fin Φ.n → Fin (r + 2),
      (∏ m, augmented_coordinate_array ω lam ξ b β (if m = i then 0 else m.succ) (τ m)) *
      (Matrix.of fun m t => Φ.D t (derivation_minor_term ξ b β u (τ m)) / derivation_minor_term ξ b β u (τ m)).det := by
  classical
  haveI := rational_scalar_tower (k := k) (K := K)
  let aev_100 : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have has_deriv_at_radial_eval : ∀ t x, aev_100 t x = Φ.D t x := fun _ _ => rfl
  have h := valuation_approximation_property_1.logarithmic_derivative_expansion aev_100
    (fun s D => ∑ l, augmented_coordinate_array ω lam ξ b β s l * (D (derivation_minor_term ξ b β u l) / derivation_minor_term ξ b β u l)) 1
    (augmented_coordinate_array ω lam ξ b β) (derivation_minor_term ξ b β u) (fun _ _ => by rw [one_mul])
    (fun m => if m = i then 0 else m.succ)
  simp only [one_pow, one_mul, has_deriv_at_radial_eval] at h
  rw [← h]
  have h_loc_21243 : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, augmented_coordinate_array ω lam ξ b β (if m = i then 0 else m.succ) l *
      (Φ.D t (derivation_minor_term ξ b β u l) / derivation_minor_term ξ b β u l)) =
      (1 : Matrix (Fin Φ.n) (Fin Φ.n) K).updateRow i (fun t => Φ.D t u / u) := by
    ext m t
    by_cases hm : m = i
    · subst hm
      rw [Matrix.of_apply, if_pos rfl, log_deriv_minor_eq, Matrix.updateRow_self]
    · rw [Matrix.of_apply, if_neg hm, homogeneous_generating_point_relation hρ Φ lam homogeneous_pred hb β hβ u m t,
        Matrix.updateRow_ne hm, Matrix.one_apply]
  rw [h_loc_21243, ← Matrix.transpose_one, Matrix.updateRow_transpose, Matrix.det_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_one]
  rfl

end Corollaries_1.LogCotangent_1.number_field_extension_of_intermediate
