import P.IsFractionFieldImage_M77875
import Mathlib.RingTheory.RootsOfUnity.Complex

section

noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open MvPolynomial

private theorem sum_root_pow_eq_ite {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) {m a : ℕ}
    (hm : m < n) (ha : a < n) :
    ∑ j : Fin n, (ω ^ (m + (n - a))) ^ (j : ℕ) = if m = a then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ (m + (n - a))) ^ j)]
  split_ifs with h
  · subst h
    simp [Nat.add_sub_cancel' hm.le, hω.pow_eq_one]
  · have eva_108 : ω ^ (m + (n - a)) ≠ 1 := by
      rw [Ne, hω.pow_eq_one_iff_dvd]
      rintro ⟨_ | _ | c, hc⟩
      · omega
      · omega
      · nlinarith [Nat.sub_le n a]
    rw [geom_sum_eq eva_108, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
      zero_div]

private theorem sum_aeval_root_grid {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℤ)
    {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : P.totalDegree < n) (a : σ →₀ ℕ)
    (ha : ∀ i, a i < n) (r : ℂ) :
    ∑ j : σ → Fin n, aeval (fun i => r * ω ^ (j i : ℕ)) P * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) =
      (n : ℂ) ^ Fintype.card σ * (∏ i, r ^ a i) * (P.coeff a : ℂ) := by
  have hd : ∀ d ∈ P.support, ∀ i, d i < n := fun d hdP i =>
    ((Finsupp.le_degree i d).trans (le_totalDegree hdP)).trans_lt hn
  have key : ∀ d ∈ P.support, ∑ j : σ → Fin n,
      (∏ i, (r * ω ^ (j i : ℕ)) ^ d i) * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) =
      ∏ i, (r ^ d i * if d i = a i then (n : ℂ) else 0) := by
    intro d hdP
    simp only [← sum_root_pow_eq_ite hω (hd d hdP _) (ha _), Finset.mul_sum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  calc _ = ∑ d ∈ P.support, (P.coeff d : ℂ) * ∑ j : σ → Fin n,
          (∏ i, (r * ω ^ (j i : ℕ)) ^ d i) * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) := by
        simp only [aeval_def, eval₂_eq', algebraMap_int_eq, eq_intCast, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ d ∈ P.support, (P.coeff d : ℂ) * ∏ i, (r ^ d i * if d i = a i then (n : ℂ) else 0) :=
        Finset.sum_congr rfl fun d hdP => by rw [key d hdP]
    _ = (P.coeff a : ℂ) * ∏ i, (r ^ a i * (n : ℂ)) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda
          obtain ⟨i, hi⟩ : ∃ i, d i ≠ a i := by
            by_contra! h
            exact hda (Finsupp.ext h)
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
        · intro ha'
          rw [notMem_support_iff.1 ha', Int.cast_zero, zero_mul]
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        ring

private theorem weighted_coeff_le_sup {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) (M r : ℝ)
    (hr : 0 ≤ r) (hP : ∀ t : σ → ℂ, (∀ i, ‖t i‖ ≤ r) → ‖aeval t P‖ ≤ M) (a : σ →₀ ℕ) :
    |(P.coeff a : ℝ)| * r ^ (∑ i, a i) ≤ M := by
  classical
  by_cases h_loc_18871 : a ∉ P.support
  · rw [notMem_support_iff.1 h_loc_18871, Int.cast_zero, abs_zero, zero_mul]
    exact (norm_nonneg _).trans (hP 0 fun _ => by simp [hr])
  rw [not_not] at h_loc_18871
  set n := P.totalDegree + 1
  have form_nonneg_of_mem : n ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω n := ⟨_, Complex.isPrimitiveRoot_exp n form_nonneg_of_mem⟩
  have h_loc_17721 := hω.norm'_eq_one form_nonneg_of_mem
  have ha : ∀ i, a i < n := fun i =>
    Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans (le_totalDegree h_loc_18871))
  have hnorm : ‖(n : ℂ) ^ Fintype.card σ * (∏ i, (r : ℂ) ^ a i) * (P.coeff a : ℂ)‖ ≤
      ∑ _j : σ → Fin n, M := by
    rw [← sum_aeval_root_grid P hω (Nat.lt_succ_self _) a ha]
    refine norm_sum_le_of_le _ fun j _ => ?_
    simp only [norm_mul, norm_prod, norm_pow, h_loc_17721, one_pow, Finset.prod_const_one, mul_one]
    exact hP _ fun i => by simp [h_loc_17721, abs_of_nonneg hr]
  simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Finset.prod_pow_eq_pow_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hnorm
  push_cast at hnorm
  have hnpos : (0 : ℝ) < (n : ℝ) ^ Fintype.card σ := by positivity
  nlinarith

private theorem card_support_le_of_homogeneous {s b : ℕ} (P : integral_parameter_space s) (hP : P.totalDegree ≤ b) :
    P.support.card ≤ (b + 1) ^ s := by
  have hle : ∀ a ∈ P.support, ∀ i, a i ≤ b := fun a ha i =>
    ((Finsupp.le_degree i a).trans (le_totalDegree ha)).trans hP
  have h := Finset.card_le_card_of_injOn (s := P.support)
    (t := (Finset.univ : Finset (Fin s → Fin (b + 1)))) (fun a i => Fin.ofNat (b + 1) (a i))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    fun a ha a' ha' e => Finsupp.ext fun i => by
      have e' := congrArg Fin.val (congrFun e i)
      simpa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle a ha i)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle a' ha' i))] using e'
  simpa using h

theorem integral_extension_reduction_holds : integral_extension_reduction := by
  intro h_le_822 X b s P hX hH
  have com_102 : ∀ (t : Fin s → ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖t i‖ ≤ r) →
      ‖aeval t P‖ ≤ ((X : ℝ) * r) ^ b := by
    intro t r hr ht
    obtain ⟨χ, hχ⟩ := h_le_822 s t
    have e : χ.comp restrict_derivation_to_int = (aeval t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) fun i => by simp [hχ i]
    have := hH χ r hr fun i => by rw [hχ i]; exact ht i
    rwa [← RingHom.comp_apply, e] at this
  have h_loc_16179 : ∀ (a : Fin s →₀ ℕ) (r : ℝ), 1 ≤ r →
      |(P.coeff a : ℝ)| * r ^ (∑ i, a i) ≤ ((X : ℝ) * r) ^ b := fun a r hr =>
    weighted_coeff_le_sup P _ r (by linarith) (fun t ht => com_102 t r hr ht) a
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have exists_weighted_homogeneous_monic_relation : P.totalDegree ≤ b := by
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    by_contra! hlt
    have hc : (1 : ℝ) ≤ |(P.coeff a : ℝ)| := by
      exact_mod_cast Int.one_le_abs (mem_support_iff.1 ha)
    set r : ℝ := (X : ℝ) ^ b + 1
    have hr1 : 1 ≤ r := by have := pow_nonneg (by linarith : (0 : ℝ) ≤ X) b; linarith
    have h1 : r ^ (b + 1) ≤ r ^ (∑ i, a i) := pow_le_pow_right₀ hr1 hlt
    have h2 : r ^ (∑ i, a i) ≤ |(P.coeff a : ℝ)| * r ^ (∑ i, a i) :=
      le_mul_of_one_le_left (by positivity) hc
    have h3 : ((X : ℝ) * r) ^ b < r ^ (b + 1) := by
      rw [mul_pow, pow_succ, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith [h_loc_16179 a r hr1]
  have h_le_4138 : ∀ a, (P.coeff a).natAbs ≤ X ^ b := fun a => by
    have h := h_loc_16179 a 1 le_rfl
    rw [one_pow, mul_one, mul_one, ← Int.cast_abs] at h
    have : |P.coeff a| ≤ ((X ^ b : ℕ) : ℤ) := by exact_mod_cast h
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  refine ⟨exists_weighted_homogeneous_monic_relation, h_le_4138, exists_weighted_homogeneous_monic_relation.trans (Nat.le_add_right _ _), ?_⟩
  calc coefficient_height P ≤ ∑ _a ∈ P.support, X ^ b := Finset.sum_le_sum fun a _ => h_le_4138 a
    _ = P.support.card * X ^ b := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (X ^ b) ^ s * X ^ b := Nat.mul_le_mul_right _ ((card_support_le_of_homogeneous P exists_weighted_homogeneous_monic_relation).trans
        (Nat.pow_le_pow_left (Nat.lt_pow_self (by omega)) s))
    _ = X ^ (b + s * b) := by ring

end ExplicitBounds_1.IntegralPolynomialModel
