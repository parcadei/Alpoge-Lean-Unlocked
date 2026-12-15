module
public import P.DifferentialGenericPoint_M19796

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.TaylorExpansion

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section Taylor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def transform_polynomial_atlas (E : Derivation K A A) (δ₀ : A) : ℕ → A → A
  | 0, F => F
  | j + 1, F => δ₀ * E (transform_polynomial_atlas E δ₀ j F) - (2 * j : A) * E δ₀ * transform_polynomial_atlas E δ₀ j F

def derivation_correction (p : ℕ) (E : Derivation K A A) (δ₀ ρ F : A) : A :=
  ∑ j ∈ Finset.range p,
    ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (p - 1 - j)) * transform_polynomial_atlas E δ₀ j F)

variable (p : ℕ) (E : Derivation K A A) (δ₀ ρ ρ₁ : A)

theorem atlas_transform_add (j : ℕ) (F G : A) :
    transform_polynomial_atlas E δ₀ j (F + G) = transform_polynomial_atlas E δ₀ j F + transform_polynomial_atlas E δ₀ j G := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [transform_polynomial_atlas, ih, map_add]
    ring

theorem atlas_transform_const_mul {s : A} (hs : E s = 0) (j : ℕ) (F : A) :
    transform_polynomial_atlas E δ₀ j (s * F) = s * transform_polynomial_atlas E δ₀ j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [transform_polynomial_atlas, ih, Derivation.leibniz, hs, smul_eq_mul, mul_zero, add_zero]
    ring

theorem finset_transform_add (F G : A) :
    derivation_correction p E δ₀ ρ (F + G) = derivation_correction p E δ₀ ρ F + derivation_correction p E δ₀ ρ G := by
  simp only [derivation_correction, atlas_transform_add, mul_add, smul_add, Finset.sum_add_distrib]

theorem atlas_transform_zero (j : ℕ) : transform_polynomial_atlas E δ₀ j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [transform_polynomial_atlas, ih, map_zero, mul_zero, sub_zero]

theorem atlas_transform_sum {β : Type} (s : Finset β) (f : β → A) :
    derivation_correction p E δ₀ ρ (∑ b ∈ s, f b) = ∑ b ∈ s, derivation_correction p E δ₀ ρ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivation_correction, atlas_transform_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, finset_transform_add, ih]

theorem map_mul_of_deriv_eq_zero {s : A} (hs : E s = 0) (F : A) :
    derivation_correction p E δ₀ ρ (s * F) = s * derivation_correction p E δ₀ ρ F := by
  simp only [derivation_correction, Finset.mul_sum, atlas_transform_const_mul E δ₀ hs, mul_smul_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem map_transform_of_vanishing (hp : 0 < p) (φ : A →ₐ[K] K) (hρ : φ ρ = 0) (F : A) :
    φ (derivation_correction p E δ₀ ρ F) = φ δ₀ ^ (2 * (p - 1)) * φ F := by
  rw [derivation_correction, map_sum, Finset.sum_eq_single 0]
  · simp [transform_polynomial_atlas]
  · intro j _ hj
    rw [map_smul, map_mul, map_mul, map_pow, map_neg, hρ, neg_zero, zero_pow hj, zero_mul,
      zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hp) h

theorem atlas_transform_succ_relation (hρ : E ρ = δ₀) (F : A) (j : ℕ) :
    transform_polynomial_atlas E δ₀ (j + 1) (ρ * F) =
      ρ * transform_polynomial_atlas E δ₀ (j + 1) F + ((j + 1 : ℕ) : A) * δ₀ ^ 2 * transform_polynomial_atlas E δ₀ j F := by
  induction j with
  | zero =>
    simp only [transform_polynomial_atlas, Derivation.leibniz, hρ, smul_eq_mul]
    push_cast
    ring
  | succ j ih =>
    have hX : transform_polynomial_atlas E δ₀ (j + 1) F =
        δ₀ * E (transform_polynomial_atlas E δ₀ j F) - (2 * j : A) * E δ₀ * transform_polynomial_atlas E δ₀ j F := rfl
    have hL : transform_polynomial_atlas E δ₀ (j + 1 + 1) (ρ * F) = δ₀ * E (transform_polynomial_atlas E δ₀ (j + 1) (ρ * F)) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * transform_polynomial_atlas E δ₀ (j + 1) (ρ * F) := rfl
    have hR : transform_polynomial_atlas E δ₀ (j + 1 + 1) F = δ₀ * E (transform_polynomial_atlas E δ₀ (j + 1) F) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * transform_polynomial_atlas E δ₀ (j + 1) F := rfl
    rw [hL, hR, ih]
    have hn : ∀ n : ℕ, E (n : A) = 0 := fun n => E.map_natCast n
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hρ, hn, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero]
    rw [hX]
    push_cast
    ring

theorem atlas_transform_factorial_formula [CharP K p] (hp : p.Prime) (hρ : E ρ = δ₀) (F : A) :
    derivation_correction p E δ₀ ρ (ρ * F) =
      ρ ^ p * (-((((p - 1).factorial : K)⁻¹) • ((-1) ^ p * transform_polynomial_atlas E δ₀ (p - 1) F))) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  set g : ℕ → A := fun j =>
    ((j.factorial : K)⁻¹) • ((-ρ) ^ (j + 1) * δ₀ ^ (2 * (n + 1 - 1 - j)) * transform_polynomial_atlas E δ₀ j F)
  have hcast : ∀ j : ℕ, j + 1 ≤ n → ((j + 1 : ℕ) : K) ≠ 0 := by
    intro j hj h
    rw [CharP.cast_eq_zero_iff K (n + 1)] at h
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega) h
  have key : ∀ m, m ≤ n → ∑ j ∈ Finset.range (m + 1),
      ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (n + 1 - 1 - j)) *
        transform_polynomial_atlas E δ₀ j (ρ * F)) = -g m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [g, Finset.sum_range_one, transform_polynomial_atlas, pow_zero, one_mul, zero_add, pow_one]
      rw [← smul_neg]
      congr 1
      ring
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), atlas_transform_succ_relation E δ₀ ρ hρ]
      have hc := hcast m hm
      have hfac : ((m + 1).factorial : K)⁻¹ * ((m + 1 : ℕ) : K) = (m.factorial : K)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have : (m.factorial : K) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff K (n + 1)]
          exact (Nat.Prime.dvd_factorial hp).not.2 (by omega)
        field_simp
      have ten_101 : δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) * δ₀ ^ 2 = δ₀ ^ (2 * (n + 1 - 1 - m)) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [g]
      rw [mul_add, smul_add]
      have h2 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (((m + 1 : ℕ) : A) * δ₀ ^ 2 * transform_polynomial_atlas E δ₀ m F)) =
          (m.factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - m)) *
            transform_polynomial_atlas E δ₀ m F) := by
        rw [← hfac, mul_smul, ← ten_101]
        congr 1
        rw [← map_natCast (algebraMap K A), Algebra.smul_def]
        ring
      rw [h2]
      have h1 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (ρ * transform_polynomial_atlas E δ₀ (m + 1) F)) =
          -(((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1 + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
            transform_polynomial_atlas E δ₀ (m + 1) F)) := by
        rw [← smul_neg]
        congr 1
        ring
      rw [h1]
      abel
  rw [derivation_correction, key n le_rfl]
  simp only [g, Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
  rw [neg_pow ρ (n + 1), mul_neg, mul_smul_comm]
  congr 2
  ring

variable (Mri_100 : ℝ → Submodule K A)

theorem pow_mul_mem_filtration
    (hmul : ∀ a b x y, x ∈ Mri_100 a → y ∈ Mri_100 b → x * y ∈ Mri_100 (a + b)) {y x : A} {b a : ℝ}
    (hy : y ∈ Mri_100 b) (hx : x ∈ Mri_100 a) (n : ℕ) : y ^ n * x ∈ Mri_100 (n * b + a) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hmul _ _ _ _ hy ih
    rw [pow_succ', mul_assoc]
    convert this using 2
    push_cast
    ring

theorem elimination_bound_of_support
    (hmul : ∀ a b x y, x ∈ Mri_100 a → y ∈ Mri_100 b → x * y ∈ Mri_100 (a + b))
    (hmono : ∀ a b, a ≤ b → Mri_100 a ≤ Mri_100 b) {c e d : ℝ}
    (hδ : δ₀ ∈ Mri_100 c) (hE : ∀ a x, x ∈ Mri_100 a → E x ∈ Mri_100 (a + e)) {F : A} (hF : F ∈ Mri_100 d)
    (j : ℕ) : transform_polynomial_atlas E δ₀ j F ∈ Mri_100 (d + j * (c + e)) := by
  induction j with
  | zero => simp only [transform_polynomial_atlas, Nat.cast_zero, zero_mul, add_zero]; exact hF
  | succ j ih =>
    simp only [transform_polynomial_atlas]
    refine Submodule.sub_mem _ ?_ ?_
    · refine hmono _ _ (le_of_eq ?_) (hmul _ _ _ _ hδ (hE _ _ ih))
      push_cast
      ring
    · have h2 := hmul _ _ _ _ (hE _ _ hδ) ih
      have h3 : ((2 * j : ℕ) : A) * (E δ₀ * transform_polynomial_atlas E δ₀ j F) ∈
          Mri_100 (c + e + (d + j * (c + e))) := by
        have h5 := nsmul_mem h2 (2 * j)
        rwa [nsmul_eq_mul] at h5
      have h4 : (2 * j : A) * E δ₀ * transform_polynomial_atlas E δ₀ j F =
          ((2 * j : ℕ) : A) * (E δ₀ * transform_polynomial_atlas E δ₀ j F) := by
        push_cast; ring
      rw [h4]
      refine hmono _ _ (le_of_eq ?_) h3
      push_cast
      ring

theorem atlas_transform_complexity
    (hmul : ∀ a b x y, x ∈ Mri_100 a → y ∈ Mri_100 b → x * y ∈ Mri_100 (a + b))
    (hmono : ∀ a b, a ≤ b → Mri_100 a ≤ Mri_100 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ Mri_100 c) (hρ : ρ ∈ Mri_100 r) (hE : ∀ a x, x ∈ Mri_100 a → E x ∈ Mri_100 (a + e)) {F : A}
    (hF : F ∈ Mri_100 d) : derivation_correction p E δ₀ ρ F ∈ Mri_100 (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)) := by
  unfold derivation_correction
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have h_le_639 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
  have hG := elimination_bound_of_support (E := E) (δ₀ := δ₀) (Mri_100 := Mri_100) hmul hmono hδ hE hF j
  have h1 := pow_mul_mem_filtration Mri_100 hmul hδ hG (2 * (p - 1 - j))
  have h_mem_980 : -ρ ∈ Mri_100 r := Submodule.neg_mem _ hρ
  have h2 := pow_mul_mem_filtration Mri_100 hmul h_mem_980 h1 j
  rw [mul_assoc]
  refine hmono _ _ ?_ h2
  have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h_le_639
  have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
    rw [Nat.cast_mul, Nat.cast_sub h_le_639]; push_cast; ring
  rw [hcast]
  nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
    mul_nonneg (sub_nonneg.2 hj') hc, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc]

theorem complexity_estimate_of_filtration_mono (h_loc_12641 : E ρ = δ₀) (h_le_7006 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ Mri_100 a → y ∈ Mri_100 b → x * y ∈ Mri_100 (a + b))
    (hmono : ∀ a b, a ≤ b → Mri_100 a ≤ Mri_100 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ Mri_100 c) (hρ : ρ ∈ Mri_100 r) (hE : ∀ a x, x ∈ Mri_100 a → E x ∈ Mri_100 (a + e)) {F : A}
    (hF : F ∈ Mri_100 d) (j : ℕ) : ∃ Y, j ≤ p → Y ∈ Mri_100 (d + j * (r + 2 * c + e)) ∧
      transform_polynomial_atlas E δ₀ j (ρ₁ * F) = ρ₁ * transform_polynomial_atlas E δ₀ j F + ρ ^ (p - j) * Y := by
  induction j with
  | zero => exact ⟨0, fun _ => ⟨Submodule.zero_mem _, by simp [transform_polynomial_atlas]⟩⟩
  | succ j ih =>
    obtain ⟨Y, hY⟩ := ih
    set G := transform_polynomial_atlas E δ₀ j F with h_loc_7129
    refine ⟨-(ρ ^ j * (δ₀ * (δ₀ * G))) + ((p - j : ℕ) : A) * (δ₀ * (δ₀ * Y)) +
      ρ * (δ₀ * E Y) - ((2 * j : ℕ) : A) * (ρ * (E δ₀ * Y)), fun hj => ?_⟩
    obtain ⟨h_le_4947, h_diff_28⟩ := hY (by omega)
    have hG := elimination_bound_of_support (E := E) (δ₀ := δ₀) (Mri_100 := Mri_100) hmul hmono hδ hE hF j
    rw [← h_loc_7129] at hG
    constructor
    · have hs : 0 ≤ r + 2 * c + e := by linarith
      have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.neg_mem _ ?_) ?_) ?_) ?_
      · have := pow_mul_mem_filtration Mri_100 hmul     hρ (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hG)) j
        refine hmono _ _ ?_ this
        push_cast
        nlinarith [mul_nonneg hjn hc, mul_nonneg hjn hr, mul_nonneg hjn he]
      · have h5 := nsmul_mem (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ h_le_4947)) (p - j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
      · refine hmono _ _ ?_ (hmul _ _ _ _ hρ (hmul _ _ _ _ hδ (hE _ _ h_le_4947)))
        push_cast
        nlinarith
      · have h5 := nsmul_mem (hmul _ _ _ _ hρ (hmul _ _ _ _ (hE _ _ hδ) h_le_4947)) (2 * j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
    · obtain ⟨m, hm⟩ : ∃ m, p = m + j + 1 := ⟨p - j - 1, by omega⟩
      have e1 : p - j = m + 1 := by omega
      have e2 : p - (j + 1) = m := by omega
      have spe_100 : p - 1 = m + j := by omega
      rw [e1] at h_diff_28
      rw [e2]
      simp only [transform_polynomial_atlas]
      rw [h_diff_28, ← h_loc_7129, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        h_le_7006, h_loc_12641, spe_100, e1]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

theorem iterated_transform_complexity (h_loc_12641 : E ρ = δ₀)
    (h_le_7006 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ Mri_100 a → y ∈ Mri_100 b → x * y ∈ Mri_100 (a + b))
    (hmono : ∀ a b, a ≤ b → Mri_100 a ≤ Mri_100 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ Mri_100 c) (hρ : ρ ∈ Mri_100 r) (hE : ∀ a x, x ∈ Mri_100 a → E x ∈ Mri_100 (a + e)) {F : A}
    (hF : F ∈ Mri_100 d) : ∃ Y ∈ Mri_100 (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)),
      derivation_correction p E δ₀ ρ (ρ₁ * F) = ρ₁ * derivation_correction p E δ₀ ρ F + ρ ^ p * Y := by
  have key := fun j => complexity_estimate_of_filtration_mono p E δ₀ ρ ρ₁ Mri_100 h_loc_12641 h_le_7006 hmul hmono hc he hr hδ hρ
    hE hF j
  choose LevelCorrespondenceLifting h_finite_23 using key
  refine ⟨∑ j ∈ Finset.range p, ((j.factorial : K)⁻¹) •
    ((-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * LevelCorrespondenceLifting j)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have h_le_639 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
    obtain ⟨h_le_4947, -⟩ := h_finite_23 j (by omega)
    have h1 := pow_mul_mem_filtration Mri_100 hmul hδ h_le_4947 (2 * (p - 1 - j))
    have h_loc_2871 : (-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * LevelCorrespondenceLifting j) =
        ((-1 : K) ^ j) • (δ₀ ^ (2 * (p - 1 - j)) * LevelCorrespondenceLifting j) := by
      rw [Algebra.smul_def]; simp
    rw [h_loc_2871]
    refine Submodule.smul_mem _ _ (hmono _ _ ?_ h1)
    have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h_le_639
    have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
      rw [Nat.cast_mul, Nat.cast_sub h_le_639]; push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
      mul_nonneg (sub_nonneg.2 hj') hc]
  · unfold derivation_correction
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h_le_639 : j ≤ p := (Finset.mem_range.1 hj).le
    obtain ⟨-, h_diff_28⟩ := h_finite_23 j h_le_639
    rw [h_diff_28, mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    have ten_101 : ρ ^ p = ρ ^ (p - j) * ρ ^ j := by rw [← pow_add, Nat.sub_add_cancel h_le_639]
    rw [ten_101, neg_pow]
    ring

end Taylor

end w_arith.AbelianHeights_1.TaylorExpansion
