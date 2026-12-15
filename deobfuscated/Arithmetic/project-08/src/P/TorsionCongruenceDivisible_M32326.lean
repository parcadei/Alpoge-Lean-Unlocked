module
public import P.ThetaCoordinatesNeZero_M09210

public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 PowerSeries Function.Periodic Real

namespace FinitePrimeSet

def weighted_moment_condition (P : PowerSeries ℤ) (q x : ℂ) : Prop :=
  Summable (fun m => ‖((coeff m P : ℤ) : ℂ) * q ^ m‖) ∧ HasSum (fun m => ((coeff m P : ℤ) : ℂ) * q ^ m) x

theorem weighted_moment_monomial (r : ℕ) (q : ℂ) : weighted_moment_condition (X ^ r) q (q ^ r) := by
  have h : HasSum (fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) (q ^ r) := by
    convert hasSum_single (f := fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) r
      (fun m hm => by simp [coeff_X_pow, hm]) using 1
    simp [coeff_X_pow]
  refine ⟨?_, h⟩
  exact (hasSum_single (f := fun m => ‖((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m‖) r
    (fun m hm => by simp [coeff_X_pow, hm])).summable

theorem weighted_moment_condition.mul {P Q : PowerSeries ℤ} {q x y : ℂ} (hP : weighted_moment_condition P q x) (hQ : weighted_moment_condition Q q y) :
    weighted_moment_condition (P * Q) q (x * y) := by
  have key : (fun m => ((coeff m (P * Q) : ℤ) : ℂ) * q ^ m) = fun m =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, (((coeff kl.1 P : ℤ) : ℂ) * q ^ kl.1) * (((coeff kl.2 Q : ℤ) : ℂ) * q ^ kl.2) := by
    funext m
    rw [coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_local_transform => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_local_transform
    rw [← exists_compatible_local_transform, pow_add]
    push_cast
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.1 hQ.1
  refine ⟨(summable_congr fun m => congrArg norm (congrFun key m)).mpr hs, ?_⟩
  rw [key]
  convert hs.of_norm.hasSum using 1
  rw [← hP.2.tsum_eq, ← hQ.2.tsum_eq]
  exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.1 hQ.1

theorem weighted_moment_condition.pow {P : PowerSeries ℤ} {q x : ℂ} (hP : weighted_moment_condition P q x) (s : ℕ) :
    weighted_moment_condition (P ^ s) q (x ^ s) := by
  induction s with
  | zero => simpa using weighted_moment_monomial 0 q
  | succ s ih => simpa [pow_succ] using ih.mul hP

noncomputable def expansion_of_width_one (p : ℕ) (P : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun m => if p ∣ m then coeff (m / p) P else 0

theorem weighted_moment_condition.weighted_moment_width_one_expansion {P : PowerSeries ℤ} {p : ℕ} (hp : 0 < p) {q x : ℂ}
    (hP : weighted_moment_condition P (q ^ p) x) : weighted_moment_condition (expansion_of_width_one p P) q x := by
  have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b h => by
    simpa [hp.ne'] using h
  have hcomp : (fun m => ((coeff m (expansion_of_width_one p P) : ℤ) : ℂ) * q ^ m) ∘ (fun k : ℕ => p * k) =
      fun k => ((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k := by
    funext k
    simp [FinitePrimeSet.expansion_of_width_one, coeff_mk, hp.ne', pow_mul]
  have house_zero_2 : ∀ m ∉ Set.range (fun k : ℕ => p * k),
      ((coeff m (expansion_of_width_one p P) : ℤ) : ℂ) * q ^ m = 0 := by
    intro m hm
    have : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [FinitePrimeSet.expansion_of_width_one, coeff_mk, this]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun m hm => by simp [house_zero_2 m hm])]
    have : (fun m => ‖((coeff m (expansion_of_width_one p P) : ℤ) : ℂ) * q ^ m‖) ∘ (fun k : ℕ => p * k) =
        fun k => ‖((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k‖ := by
      funext k
      exact congrArg norm (congrFun hcomp k)
    rw [this]
    exact hP.1
  · rw [← hinj.hasSum_iff house_zero_2, hcomp]
    exact hP.2

theorem torsion_congruence_divisible {p n s k : ℕ} (h : torsion_bound_condition_1 p n s k) : 24 ∣ n + s * p := by
  rcases h with ⟨hn, h_loc_9582, ⟨h3, rfl, -⟩ | ⟨h3, rfl, -⟩⟩ <;> omega

end FinitePrimeSet

open FinitePrimeSet in
theorem prime_residue_condition_transfer (wed_100 : period_coordinate_integral_q_expansion) (he : euler_product_integer_series_expansion) :
    prime_residue_condition_41 := by
  intro p n s k _ κ hp ht hκ x
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear⟩ := wed_100 p n κ hp ht.1 hκ x
  obtain ⟨c, -, hc⟩ := he
  obtain ⟨r, hr⟩ := torsion_congruence_divisible ht
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun m => coeff m (X ^ r * PowerSeries.mk b * expansion_of_width_one p (PowerSeries.mk c ^ s)), b, fun τ => ⟨?_, (hb τ).2⟩, analytic_polynomial_condition_of_special_linear⟩
  have h_lt_457 : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have h1 : qParam 1 (τ : ℂ) = qParam p (τ : ℂ) ^ p := by
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hE : weighted_moment_condition (PowerSeries.mk c) (qParam p (τ : ℂ) ^ p) (∏' m : ℕ, (1 - qParam 1 (τ : ℂ) ^ (m + 1))) := by
    rw [← h1]
    simpa [weighted_moment_condition, coeff_mk] using hc _ (norm_qParam_lt_one one_pos τ.im_pos)
  have hB : weighted_moment_condition (PowerSeries.mk b) (qParam p (τ : ℂ)) (period_coordinate_value κ τ x / qParam (24 * p) τ ^ n) := by
    simpa [weighted_moment_condition, coeff_mk] using hb τ
  have szp_100 := ((weighted_moment_monomial r _).mul hB).mul ((hE.pow s).weighted_moment_width_one_expansion hp0)
  convert szp_100.2 using 1
  have hq : qParam p (τ : ℂ) ^ r = qParam (24 * p) (τ : ℂ) ^ n * qParam 24 (τ : ℂ) ^ s := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have : ((n : ℂ) + s * p) = 24 * r := by exact_mod_cast hr
    push_cast
    field_simp
    linear_combination (-(τ : ℂ)) * this
  have hQ : qParam (24 * p) (τ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
  rw [torsion_coordinate_value, ModularForm.eta, hq]
  field_simp
  ring

end w_arith.Variants_1.is_surjective_mod_prime
