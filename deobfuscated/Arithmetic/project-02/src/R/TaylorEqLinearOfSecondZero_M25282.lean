import Mathlib
import R.IterateIdealSucc_M70167
import R.DerivationSumEqTaylorSum_M32899

namespace SchemeGeometry_7

section Stability

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

theorem iterate_derivation_mem_2 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (D : Derivation k S S) (J : Ideal S) {g : S} (hg : g ∈ J) (j : ℕ) :
    (⇑D)^[j] g ∈ iterate_ideal_operation k j J := by
  induction j with
  | zero => exact hg
  | succ j ih =>
      rw [Function.iterate_succ_apply', iterate_ideal_succ]
      exact derivation_mem_differential_ideal_1 k (iterate_ideal_operation k j J) D ih

private theorem mul_derivation_pow_eq {k : Type*} [CommRing k] {S : Type*}
    [CommRing S] [Algebra k S] (Δ : Derivation k S S) (b : S) (n : ℕ) :
    ∃ c : S, b * Δ (b ^ n) = b ^ n * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + Δ b, ?_⟩
      have polynomial_estimate_of_embedding_weights : b ^ (m + 1) = b * b ^ m := by ring
      have hl : Δ (b * b ^ m) = b * Δ (b ^ m) + b ^ m * Δ b := by
        simp
      rw [polynomial_estimate_of_embedding_weights, hl]
      linear_combination b * hc

theorem pow_mul_iterate_derivation_mem (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (M J : Ideal S) (Δ : Derivation k S S) (b : S)
    (h_loc_9014 : M * relative_ideal_transform_1 k J ≤ J) (hb : b ∈ M) :
    ∀ (j : ℕ) (g : S), g ∈ J → b ^ j * (⇑Δ)^[j] g ∈ J := by
  intro j
  induction j with
  | zero =>
      intro g hg
      simpa using hg
  | succ j ih =>
      intro g hg
      have h_mem_563 : b ^ j * (⇑Δ)^[j] g ∈ J := ih g hg
      have hlo_102 : b * Δ (b ^ j * (⇑Δ)^[j] g) ∈ J :=
        h_loc_9014 (Ideal.mul_mem_mul hb (derivation_mem_differential_ideal_1 k J Δ h_mem_563))
      obtain ⟨c, hc⟩ := mul_derivation_pow_eq Δ b j
      have h_loc_1693 : Δ (b ^ j * (⇑Δ)^[j] g)
          = b ^ j * Δ ((⇑Δ)^[j] g) + (⇑Δ)^[j] g * Δ (b ^ j) := by
        simp
      have h_loc_11490 : (⇑Δ)^[j + 1] g = Δ ((⇑Δ)^[j] g) := Function.iterate_succ_apply' (⇑Δ) j g
      have h_loc_5482 : b ^ (j + 1) * (⇑Δ)^[j + 1] g
          = b * Δ (b ^ j * (⇑Δ)^[j] g) - c * (b ^ j * (⇑Δ)^[j] g) := by
        rw [h_loc_11490, h_loc_1693]
        linear_combination (-((⇑Δ)^[j] g)) * hc
      rw [h_loc_5482]
      exact Submodule.sub_mem J hlo_102 (Ideal.mul_mem_left J c h_mem_563)

end Stability

section Evaluation

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra ℚ S]

theorem truncated_sum_length_one (σ : R →+* S) (D : Derivation A R R) (β : S) (f : R) :
    local_taylor_congruence.truncated_derivation_sum σ D β 1 f = σ f := by
  simp [local_taylor_congruence.derivation_sum_eq_taylor_sum]

theorem taylor_eq_linear_of_second_zero (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (hN : 2 ≤ N) (f : R) (hf : D (D f) = 0) :
    local_taylor_congruence.truncated_derivation_sum σ D β N f = σ f + σ (D f) * β := by
  have h2 : (⇑D)^[2] f = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply]
    simp [hf]
  have h_mem_816 : ∀ j : ℕ, 2 ≤ j → (⇑D)^[j] f = 0 := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, Function.iterate_add_apply, h2]
    exact Function.iterate_fixed (by simp) m
  have hsub : Finset.range 2 ⊆ Finset.range N := fun j hj =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hN)
  have hsum : ∑ j ∈ Finset.range 2,
        algebraMap ℚ S ((j.factorial : ℚ)⁻¹) * σ ((⇑D)^[j] f) * β ^ j
      = ∑ j ∈ Finset.range N,
        algebraMap ℚ S ((j.factorial : ℚ)⁻¹) * σ ((⇑D)^[j] f) * β ^ j := by
    refine Finset.sum_subset hsub ?_
    intro j _ hj
    have hj2 : 2 ≤ j := by
      rcases Nat.lt_or_ge j 2 with h | h
      · exact absurd (Finset.mem_range.mpr h) hj
      · exact h
    rw [h_mem_816 j hj2]
    simp
  rw [local_taylor_congruence.derivation_sum_eq_taylor_sum, ← hsum]
  simp [Finset.sum_range_succ]

theorem truncated_derivation_ideal_mem {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] [Algebra A R]
    [Algebra ℚ B] (φ : R →+* B) (D : Derivation A R R) (b : R) (J : Ideal R)
    (hstab : ∀ (j : ℕ) (g : R), g ∈ J → b ^ j * (⇑D)^[j] g ∈ J)
    (N : ℕ) (g : R) (hg : g ∈ J) :
    local_taylor_congruence.truncated_derivation_sum φ D (φ b) N g ∈ Ideal.map φ J := by
  rw [local_taylor_congruence.derivation_sum_eq_taylor_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  have h : φ (b ^ j * (⇑D)^[j] g) ∈ Ideal.map φ J :=
    Ideal.mem_map_of_mem φ (hstab j g hg)
  rw [map_mul, map_pow] at h
  have h2 := Ideal.mul_mem_left (Ideal.map φ J) (algebraMap ℚ B ((j.factorial : ℚ)⁻¹)) h
  have h3 : algebraMap ℚ B ((j.factorial : ℚ)⁻¹) * φ ((⇑D)^[j] g) * φ b ^ j
      = algebraMap ℚ B ((j.factorial : ℚ)⁻¹) * (φ b ^ j * φ ((⇑D)^[j] g)) := by
    ring
  rw [h3]
  exact h2

end Evaluation

section Comparison

open IsLocalRing

def derivation_translation_condition (P : Type*) [CommRing P] {A R B : Type*} [CommRing A] [CommRing R]
    [CommRing B] [Algebra P R] [Algebra A R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ x : P,
    local_taylor_congruence.truncated_derivation_sum φ D β N (algebraMap P R x) - φ' (algebraMap P R x) ∈ maximalIdeal B ^ N

theorem local_taylor_congruence_3 {k : Type*} [CommRing k] {ι : Type*}
    {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
    [Algebra (MvPolynomial ι k) R] [Algebra A R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hβ : β ∈ maximalIdeal B)
    (hconst : ∀ c : k,
      φ (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)) =
        φ' (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)))
    (h_arg_6404 : ∀ c : k, D (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)) = 0)
    (h_loc_8305 : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      local_taylor_congruence.truncated_derivation_sum φ D β N (algebraMap (MvPolynomial ι k) R (MvPolynomial.X i)) -
          φ' (algebraMap (MvPolynomial ι k) R (MvPolynomial.X i)) ∈ maximalIdeal B ^ N) :
    derivation_translation_condition (MvPolynomial ι k) φ φ' D β := by
  intro N hN x
  have h_le_5552 : β ^ N ∈ maximalIdeal B ^ N := Ideal.pow_mem_pow hβ N
  have key :
      (local_taylor_congruence.taylor_quotient_hom φ D β N (maximalIdeal B ^ N) hN h_le_5552).comp
          (algebraMap (MvPolynomial ι k) R) =
        ((Ideal.Quotient.mk (maximalIdeal B ^ N)).comp φ').comp
          (algebraMap (MvPolynomial ι k) R) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : local_taylor_congruence.truncated_derivation_sum φ D β N
            (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c))
          = φ' (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)) := by
        rw [local_taylor_congruence.truncated_sum_of_derivation_zero φ D β N hN
          (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)) (h_arg_6404 c)]
        exact hconst c
      simp only [RingHom.coe_comp, Function.comp_apply, local_taylor_congruence.quotient_truncated_sum, h1]
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, local_taylor_congruence.quotient_truncated_sum]
      exact Ideal.Quotient.eq.2 (h_loc_8305 i N hN)
  have h := RingHom.congr_fun key x
  simp only [RingHom.coe_comp, Function.comp_apply, local_taylor_congruence.quotient_truncated_sum] at h
  exact Ideal.Quotient.eq.1 h

theorem sub_mem_maximal_symm {R B : Type*} [CommRing R] [CommRing B] [IsLocalRing B]
    (φ φ' : R →+* B) (h : ∀ f : R, φ f - φ' f ∈ maximalIdeal B) :
    ∀ f : R, φ' f - φ f ∈ maximalIdeal B := by
  intro f
  simpa [neg_sub] using Submodule.neg_mem (maximalIdeal B) (h f)

private theorem derivation_eq_zero {P R : Type*} [CommRing P]
    [CommRing R] [Algebra P R] [Algebra.FormallyUnramified P R] {M : Type*} [AddCommGroup M]
    [Module P M] [Module R M] [IsScalarTower P R M] (d : Derivation P R M) (x : R) : d x = 0 := by
  have h0 : KaehlerDifferential.D P R x = 0 := Subsingleton.elim _ _
  have h1 : (Derivation.liftKaehlerDifferential d) (KaehlerDifferential.D P R x) = d x :=
    Derivation.liftKaehlerDifferential_comp_D d x
  rw [h0, map_zero] at h1
  exact h1.symm

private theorem additive_map_power_congruence (P : Type*) {R B : Type*} [CommRing P] [CommRing R]
    [CommRing B] [Algebra P R] [Algebra.FormallyUnramified P R]
    (φ' : R →+* B) (m : Ideal B) (T : R → B) (k : ℕ) (hk : 1 ≤ k)
    (log_height_add_le_of_finrank_le : ∀ x y : R, T (x + y) = T x + T y)
    (bounded_field_representation_one : T 1 = 1)
    (hmul : ∀ x y : R, T (x * y) - T x * T y ∈ m ^ (k + 1))
    (hP : ∀ x : P, T (algebraMap P R x) - φ' (algebraMap P R x) ∈ m ^ (k + 1))
    (hind : ∀ x : R, T x - φ' x ∈ m ^ k) (x : R) :
    T x - φ' x ∈ m ^ (k + 1) := by
  let _ : Algebra R B := φ'.toAlgebra
  let _ : Algebra P B := (φ'.comp (algebraMap P R)).toAlgebra
  have : IsScalarTower P R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower P R (B ⧸ m ^ (k + 1)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_1693 : ∀ a b : R,
      T (a * b) - φ' (a * b) - (φ' a * (T b - φ' b) + φ' b * (T a - φ' a)) ∈ m ^ (k + 1) := by
    intro a b
    have h1 : T (a * b) - T a * T b ∈ m ^ (k + 1) := hmul a b
    have h2 : (T a - φ' a) * (T b - φ' b) ∈ m ^ (k + 1) := by
      have h3 : (T a - φ' a) * (T b - φ' b) ∈ m ^ k * m ^ k :=
        Ideal.mul_mem_mul (hind a) (hind b)
      have h4 : m ^ k * m ^ k ≤ m ^ (k + 1) := by
        rw [← pow_add]
        exact Ideal.pow_le_pow_right (by omega)
      exact h4 h3
    have heq : T (a * b) - φ' (a * b) - (φ' a * (T b - φ' b) + φ' b * (T a - φ' a))
        = T (a * b) - T a * T b + (T a - φ' a) * (T b - φ' b) := by
      rw [map_mul]
      ring
    rw [heq]
    exact Ideal.add_mem _ h1 h2
  let d : Derivation P R (B ⧸ m ^ (k + 1)) :=
    { toFun := fun y => Ideal.Quotient.mk (m ^ (k + 1)) (T y - φ' y)
      map_add' := by
        intro a b
        show Ideal.Quotient.mk (m ^ (k + 1)) (T (a + b) - φ' (a + b))
            = Ideal.Quotient.mk (m ^ (k + 1)) (T a - φ' a)
              + Ideal.Quotient.mk (m ^ (k + 1)) (T b - φ' b)
        have h_loc_9650 : T (a + b) - φ' (a + b) = T a - φ' a + (T b - φ' b) := by
          rw [log_height_add_le_of_finrank_le, map_add]
          ring
        rw [h_loc_9650, map_add]
      map_smul' := by
        intro p a
        show Ideal.Quotient.mk (m ^ (k + 1)) (T (p • a) - φ' (p • a))
            = p • Ideal.Quotient.mk (m ^ (k + 1)) (T a - φ' a)
        simp only [Algebra.smul_def]
        have halg : (algebraMap P (B ⧸ m ^ (k + 1))) p
            = Ideal.Quotient.mk (m ^ (k + 1)) (φ' (algebraMap P R p)) := rfl
        rw [halg, ← map_mul]
        refine Ideal.Quotient.eq.mpr ?_
        have h1 := h_loc_1693 (algebraMap P R p) a
        have h2 : φ' a * (T (algebraMap P R p) - φ' (algebraMap P R p)) ∈ m ^ (k + 1) :=
          Ideal.mul_mem_left _ _ (hP p)
        have h3 := Ideal.add_mem _ h1 h2
        have heq : T (algebraMap P R p * a) - φ' (algebraMap P R p * a)
              - (φ' (algebraMap P R p) * (T a - φ' a)
                + φ' a * (T (algebraMap P R p) - φ' (algebraMap P R p)))
              + φ' a * (T (algebraMap P R p) - φ' (algebraMap P R p))
            = T (algebraMap P R p * a) - φ' (algebraMap P R p * a)
              - φ' (algebraMap P R p) * (T a - φ' a) := by
          ring
        rw [heq] at h3
        exact h3
      map_one_eq_zero' := by
        show Ideal.Quotient.mk (m ^ (k + 1)) (T 1 - φ' 1) = 0
        rw [bounded_field_representation_one, map_one, sub_self, map_zero]
      leibniz' := by
        intro a b
        show Ideal.Quotient.mk (m ^ (k + 1)) (T (a * b) - φ' (a * b))
            = a • Ideal.Quotient.mk (m ^ (k + 1)) (T b - φ' b)
              + b • Ideal.Quotient.mk (m ^ (k + 1)) (T a - φ' a)
        simp only [Algebra.smul_def]
        have halg : ∀ y : R, (algebraMap R (B ⧸ m ^ (k + 1))) y
            = Ideal.Quotient.mk (m ^ (k + 1)) (φ' y) := fun _ => rfl
        rw [halg a, halg b, ← map_mul, ← map_mul, ← map_add]
        exact Ideal.Quotient.eq.mpr (h_loc_1693 a b) }
  have hdx : Ideal.Quotient.mk (m ^ (k + 1)) (T x - φ' x) = 0 :=
    derivation_eq_zero d x
  exact Ideal.Quotient.eq_zero_iff_mem.mp hdx

theorem local_taylor_congruence_2 (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : derivation_translation_condition P φ φ' D β)
    (N : ℕ) (hN : 1 ≤ N) (f : R) :
    local_taylor_congruence.truncated_derivation_sum φ D β N f - φ' f ∈ maximalIdeal B ^ N := by
  have h_le_5552 : β ^ N ∈ maximalIdeal B ^ N := Ideal.pow_mem_pow hβ N
  have h_loc_23942 : ∀ x y : R,
      local_taylor_congruence.truncated_derivation_sum φ D β N (x * y)
        - local_taylor_congruence.truncated_derivation_sum φ D β N x * local_taylor_congruence.truncated_derivation_sum φ D β N y
        ∈ maximalIdeal B ^ N :=
    fun x y => local_taylor_congruence.taylor_mul_mod φ D β N (maximalIdeal B ^ N) h_le_5552 x y
  have hPN : ∀ x : P,
      local_taylor_congruence.truncated_derivation_sum φ D β N (algebraMap P R x) - φ' (algebraMap P R x)
        ∈ maximalIdeal B ^ N := fun x => hrep N hN x
  have hbase : ∀ x : R, local_taylor_congruence.truncated_derivation_sum φ D β N x - φ' x ∈ maximalIdeal B ^ 1 := by
    intro x
    rw [pow_one]
    have h1 : local_taylor_congruence.truncated_derivation_sum φ D β N x - φ x ∈ Ideal.span ({β} : Set B) :=
      local_taylor_congruence.taylor_sub_mem_span φ D β N hN x
    have h2 : Ideal.span ({β} : Set B) ≤ maximalIdeal B := by
      rw [Ideal.span_le]
      simpa using hβ
    have h4 : local_taylor_congruence.truncated_derivation_sum φ D β N x - φ' x
        = local_taylor_congruence.truncated_derivation_sum φ D β N x - φ x + (φ x - φ' x) := by ring
    rw [h4]
    exact Ideal.add_mem _ (h2 h1) (hcong x)
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∀ x : R, local_taylor_congruence.truncated_derivation_sum φ D β N x - φ' x ∈ maximalIdeal B ^ k := by
    intro k
    induction k with
    | zero => intro h; exact absurd h (by omega)
    | succ k ih =>
      intro _ h_loc_21313
      rcases Nat.eq_zero_or_pos k with matrix_comparison_of_local_data | val_151
      · subst matrix_comparison_of_local_data
        exact hbase
      · have h_loc_5511 : 1 ≤ k := val_151
        have hkle : maximalIdeal B ^ N ≤ maximalIdeal B ^ (k + 1) :=
          Ideal.pow_le_pow_right h_loc_21313
        exact fun x =>
          additive_map_power_congruence P φ' (maximalIdeal B) (local_taylor_congruence.truncated_derivation_sum φ D β N) k h_loc_5511
            (fun a b => local_taylor_congruence.taylor_add φ D β N a b)
            (local_taylor_congruence.truncated_derivation_sum_one φ D β N hN)
            (fun a b => hkle (h_loc_23942 a b))
            (fun p => hkle (hPN p))
            (ih h_loc_5511 (by omega)) x
  exact key N hN le_rfl f

theorem taylor_comparison_congruence (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : derivation_translation_condition P φ φ' D β)
    (N : ℕ) (hN : 1 ≤ N) (f : R) :
    φ f - φ' f ∈ Ideal.span ({β} : Set B) ⊔ maximalIdeal B ^ N := by
  have h1 : local_taylor_congruence.truncated_derivation_sum φ D β N f - φ f ∈ Ideal.span ({β} : Set B) :=
    local_taylor_congruence.taylor_sub_mem_span φ D β N hN f
  have h2 : local_taylor_congruence.truncated_derivation_sum φ D β N f - φ' f ∈ maximalIdeal B ^ N :=
    local_taylor_congruence_2 P φ φ' D β hcong hβ hrep N hN f
  have h_loc_5482 : φ f - φ' f
      = (local_taylor_congruence.truncated_derivation_sum φ D β N f - φ' f) - (local_taylor_congruence.truncated_derivation_sum φ D β N f - φ f) := by
    ring
  rw [h_loc_5482]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right h2) (Submodule.mem_sup_left h1)

theorem taylor_derivation_congruence (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : derivation_translation_condition P φ φ' D β)
    (f : R) :
    φ f - φ' f ∈ ⨅ N : ℕ, (Ideal.span ({β} : Set B) ⊔ maximalIdeal B ^ N) := by
  refine Submodule.mem_iInf _ |>.2 ?_
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : (Ideal.span ({β} : Set B) ⊔ maximalIdeal B ^ 0) = ⊤ := by
      rw [pow_zero, Ideal.one_eq_top, sup_top_eq]
    rw [h0]
    exact Submodule.mem_top
  · exact taylor_comparison_congruence P φ φ' D β hcong hβ hrep N hN f

private theorem mem_of_mem_sup_maximal_pow {B : Type*} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (J : Ideal B) (blo_104 : J ≤ IsLocalRing.maximalIdeal B) (x : B)
    (hx : ∀ N : ℕ, x ∈ J ⊔ IsLocalRing.maximalIdeal B ^ N) : x ∈ J := by
  have h_loc_5390 : IsLocalRing.maximalIdeal B ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal B).ne_top
  have h_loc_4412 : J ≠ ⊤ := by
    intro h
    apply h_loc_5390
    rw [eq_top_iff]
    rw [h] at blo_104
    exact blo_104
  have : Nontrivial (B ⧸ J) := by
    refine ⟨0, 1, fun h => h_loc_4412 ?_⟩
    rw [Ideal.eq_top_iff_one]
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [map_one]
    exact h.symm
  have : IsLocalRing (B ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have h_loc_5459 : Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B) ≠ ⊤ := by
    intro h
    have h1 : (1 : B ⧸ J) ∈ Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B) := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨y, hy, hy1⟩ :=
      (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective).1 h1
    have h2 : (1 : B) - y ∈ J := by
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      rw [map_sub, hy1, map_one, sub_self]
    have h3 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
      have h4 := Submodule.add_mem (IsLocalRing.maximalIdeal B) (blo_104 h2) hy
      simp at h4
    exact h_loc_5390 ((Ideal.eq_top_iff_one _).2 h3)
  have hbot : (⨅ i : ℕ,
      (Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B)) ^ i) = ⊥ := by
    apply Ideal.iInf_pow_eq_bot_of_isLocalRing
    exact h_loc_5459
  have hmem : ∀ N : ℕ, Ideal.Quotient.mk J x ∈
      (Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B)) ^ N := by
    intro N
    obtain ⟨j, hj, y, hy, hxy⟩ := Submodule.mem_sup.1 (hx N)
    have hxe : Ideal.Quotient.mk J x = Ideal.Quotient.mk J y := by
      rw [← hxy, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add]
    rw [hxe]
    exact (Ideal.map_pow (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B) N).le
      (Ideal.mem_map_of_mem _ hy)
  have hfin : Ideal.Quotient.mk J x ∈
      (⨅ i : ℕ, (Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B)) ^ i) :=
    (Submodule.mem_iInf _).2 hmem
  rw [hbot, Ideal.mem_bot] at hfin
  exact Ideal.Quotient.eq_zero_iff_mem.1 hfin

theorem noetherian_taylor_approximation (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : derivation_translation_condition P φ φ' D β)
    (f : R) :
    φ f - φ' f ∈ Ideal.span ({β} : Set B) := by
  have h := taylor_derivation_congruence P φ φ' D β hcong hβ hrep f
  have szp_100 : ∀ N : ℕ, φ f - φ' f ∈ Ideal.span ({β} : Set B) ⊔ maximalIdeal B ^ N :=
    (Submodule.mem_iInf _).1 h
  exact mem_of_mem_sup_maximal_pow (Ideal.span ({β} : Set B))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 hβ)) (φ f - φ' f) szp_100

theorem noetherian_taylor_congruence (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : derivation_translation_condition P φ φ' D β)
    (I : Ideal B) (hI : β ∈ I) (f : R) :
    φ f - φ' f ∈ I := by
  have hmem : φ f - φ' f ∈ Ideal.span ({β} : Set B) :=
    noetherian_taylor_approximation P φ φ' D β hcong hβ hrep f
  have hle : Ideal.span ({β} : Set B) ≤ I :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hI)
  exact hle hmem

theorem local_taylor_uniqueness (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B) (b : R) (J : Ideal R)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : derivation_translation_condition P φ φ' D β)
    (hb : φ b = β)
    (hstab : ∀ (j : ℕ) (g : R), g ∈ J → b ^ j * (⇑D)^[j] g ∈ J) :
    Ideal.map φ' J ≤ Ideal.map φ J := by
  refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
  refine Ideal.mem_comap.mpr ?_
  by_cases htop : Ideal.map φ J = ⊤
  · rw [htop]
    exact Submodule.mem_top
  · refine mem_of_mem_sup_maximal_pow (Ideal.map φ J)
      (IsLocalRing.le_maximalIdeal htop) (φ' g) ?_
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [pow_zero, Ideal.one_eq_top, sup_top_eq]
      exact Submodule.mem_top
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have h1 : local_taylor_congruence.truncated_derivation_sum φ D β n g ∈ Ideal.map φ J := by
        have hmem := truncated_derivation_ideal_mem φ D b J hstab n g hg
        rwa [hb] at hmem
      have h2 : local_taylor_congruence.truncated_derivation_sum φ D β n g - φ' g ∈ maximalIdeal B ^ n :=
        local_taylor_congruence_2 P φ φ' D β hcong hβ hrep n hn1 g
      have h_loc_5482 : φ' g = local_taylor_congruence.truncated_derivation_sum φ D β n g - (local_taylor_congruence.truncated_derivation_sum φ D β n g - φ' g) := by
        ring
      rw [h_loc_5482]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

end Comparison

end SchemeGeometry_7
