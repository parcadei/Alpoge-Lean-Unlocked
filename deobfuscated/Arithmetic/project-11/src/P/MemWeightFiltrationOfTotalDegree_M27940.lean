import P.UpInjective_M21827
import P.ExistsHomogeneousExtension_M23914

noncomputable section

namespace ExplicitBounds_1.weighted_order_bound

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem uniform_support_eq_coeff_zero_pow [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  have : CharP (Pol_101 K fun _ : ι => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (Pol_101 K fun _ : ι => n) p := ExpChar.prime Fact.out
  have h : (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Pol_101 K fun _ : ι => n) p (n - 1)).comp
        (WittVector.constantCoeff.comp (aeval (exists_universal_support_polynomial p (fun _ : ι => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp [iterateFrobenius_def, disjoint_average_norm_dist_bounds]
  exact RingHom.congr_fun h F

private def single_variable_term (m : ℕ) (l : ι) : RelationTerm fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem universal_witt_coeff_zero (m : ℕ) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 = X (single_variable_term m l) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem lift_variable_eq_prime_power (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X (single_variable_term m l) ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, universal_witt_coeff_zero, Nat.add_sub_cancel]

private theorem scaled_variable_weight_eq (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * exists_monic_division_degree_bound p (single_variable_term m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, single_variable_term, Nat.cast_pow, zero_add, pow_succ]
  field_simp

theorem constant_power_mem_submodule (m : ℕ) {κ : Type} (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => m + 1)) (k : ℕ)
    (i : κ) (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ w_arith.associated_submodule_2 p K (m + 1) k r := by
  have hd : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) (Finsupp.single (single_variable_term m i) (p ^ m)) = 1 := by
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
    exact scaled_variable_weight_eq m 1 i
  have hs : ∀ a ∈ (X (single_variable_term m i) ^ p ^ m : Pol_101 K fun _ : κ => m + 1).support,
      a = Finsupp.single (single_variable_term m i) (p ^ m) := fun a ha => by
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (single_variable_term m i) ^ p ^ m,
    Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 fun a ha => ?_, mem_iff_support_weight_le.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (single_variable_term m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem mem_weight_filtration_of_total_degree (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K F ∈ weight_filtration_1 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := MultivariatePolynomialCoefficients.exists_support_preimage_of_power_substitution (f := single_variable_term m)
    (e := fun _ => p ^ m) (fun l => lift_variable_eq_prime_power m l) hb
  have hw : finrank_adjoin_le_card_of_galois_labels p τ (MultivariatePolynomialCoefficients.up (single_variable_term m) (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    MultivariatePolynomialCoefficients.weight_up_eq (fun l => scaled_variable_weight_eq m τ l) a
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by exact_mod_cast le_totalDegree ha
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, t₀ * a l :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ ≤ t₀ * F.totalDegree := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle ht

theorem eval_witt_lift_eq_frobenius_eval [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (integer_witt_lift p K z) (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K F) =
      eval (fun l => (z l : K)) F := by
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [← AlgHom.comp_apply, disjoint_average_norm_dist_bounds, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [universal_witt_coeff_zero, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  change WittVector.constantCoeff (z l : WittVector p K) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

theorem integral_polynomial_model_criterion : IntegralPolynomialModel.polynomial_weight_condition_5 := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => uniform_support_eq_coeff_zero_pow (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => mem_weight_filtration_of_total_degree m F τ t₀ ht hτ, fun F z => eval_witt_lift_eq_frobenius_eval m F z⟩
  rw [Nat.add_sub_cancel]
  exact constant_power_mem_submodule m r k i hk

end ExplicitBounds_1.weighted_order_bound
