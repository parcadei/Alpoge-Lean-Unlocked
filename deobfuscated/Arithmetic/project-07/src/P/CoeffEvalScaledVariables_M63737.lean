module
public import P.ValuationEvalLowerBound_M91772
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Corollaries_1

noncomputable def prime_power_series_1 (A : Type) [CommRing A] (p : ℕ) (c : ℕ → ℤ) : PowerSeries A :=
  PowerSeries.mk fun r => if p ∣ r then ((c (r / p) : ℤ) : A) else 0

private def additive_valuation_subring {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) : Subring Ω where
  carrier := {z | 0 ≤ ν z}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp [AddValuation.map_one]
  add_mem' {a b} ha hb := AddValuation.map_le_add ν ha hb
  zero_mem' := by simp [AddValuation.map_zero]
  neg_mem' {a} ha := by simpa [AddValuation.map_neg] using ha

private def valuation_threshold_ideal {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) (Λ : ℝ) :
    Ideal (additive_valuation_subring ν) where
  carrier := {z | ((Λ : ℝ) : WithTop ℝ) ≤ ν (z : Ω)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact AddValuation.map_le_add ν ha hb
  zero_mem' := by simp [AddValuation.map_zero]
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, AddValuation.map_mul] at *
    calc ((Λ : ℝ) : WithTop ℝ) = 0 + ((Λ : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ ν (c : Ω) + ν (z : Ω) := add_le_add c.2 hz

private noncomputable def witt_unit_substitution {A R : Type} [CommRing A] [CommRing R] (h_ne_zero_319 : A →+* R)
    (x0 : R) (I : Ideal R) (n : ℕ) (hn : 1 ≤ n) (hx : x0 ^ n ∈ I) :
    PowerSeries A →+* R ⧸ I where
  toFun f := Ideal.Quotient.mk I ((PowerSeries.trunc n f).eval₂ h_ne_zero_319 x0)
  map_one' := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
  map_mul' f g := by
    change Ideal.Quotient.mk I ((PowerSeries.trunc n (f * g)).eval₂ h_ne_zero_319 x0) =
      Ideal.Quotient.mk I ((PowerSeries.trunc n f).eval₂ h_ne_zero_319 x0) *
        Ideal.Quotient.mk I ((PowerSeries.trunc n g).eval₂ h_ne_zero_319 x0)
    rw [← map_mul, ← Polynomial.eval₂_mul, Ideal.Quotient.eq, ← PowerSeries.trunc_trunc_mul_trunc,
      ← Polynomial.coe_mul]
    set P := PowerSeries.trunc n f * PowerSeries.trunc n g
    obtain ⟨Q, hQ⟩ : Polynomial.X ^ n ∣ P - PowerSeries.trunc n (P : PowerSeries A) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      simp [PowerSeries.coeff_trunc, hd]
    have h : (P - PowerSeries.trunc n (P : PowerSeries A)).eval₂ h_ne_zero_319 x0 =
        x0 ^ n * Q.eval₂ h_ne_zero_319 x0 := by
      rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [Polynomial.eval₂_sub] at h
    rw [show (PowerSeries.trunc n (P : PowerSeries A)).eval₂ h_ne_zero_319 x0 - P.eval₂ h_ne_zero_319 x0 =
      -(x0 ^ n * Q.eval₂ h_ne_zero_319 x0) by rw [← h]; ring]
    exact I.neg_mem (I.mul_mem_right _ hx)
  map_zero' := by simp
  map_add' f g := by simp [Polynomial.eval₂_add]

private lemma coeff_eval_scaled_variables_1 {σ R : Type} [CommRing R] (τ : σ → R)
    (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C (τ i) * MvPolynomial.X i) P).coeff m =
      (m.prod fun i k => τ i ^ k) * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : MvPolynomial.aeval (fun i => MvPolynomial.C (τ i) * MvPolynomial.X i)
        (MvPolynomial.monomial u a) =
        MvPolynomial.monomial u (a * u.prod fun i k => τ i ^ k) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq,
        MvPolynomial.C_mul, mul_assoc]
      congr 1
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
    rw [key, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      ring
    · simp
  | add P Q hP hQ => simp [hP, hQ, mul_add]

private lemma map_permutation_orbit_polynomial_3 {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S]
    (f : R →+* S) (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (permutation_orbit_polynomial E y) = permutation_orbit_polynomial E fun a => f (y a) := by
  simp [permutation_orbit_polynomial, map_prod, map_sub, map_sum, map_mul]

private lemma orbit_polynomial_is_homogeneous {ι R : Type} [Fintype ι] [CommRing R]
    (E : Finset (Equiv.Perm ι)) (y : ι → R) : (permutation_orbit_polynomial E y).IsHomogeneous E.card := by
  have h := MvPolynomial.IsHomogeneous.prod E
    (fun e => MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))
    (fun _ => 1) fun e _ => (MvPolynomial.isHomogeneous_X R none).sub
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
        simpa using (MvPolynomial.isHomogeneous_X R (some a)).mul
          (MvPolynomial.isHomogeneous_C (Option ι) (y (e a))))
  simpa [permutation_orbit_polynomial] using h

private lemma orbit_polynomial_coeff_smul {ι R : Type} [Fintype ι] [CommRing R]
    (E : Finset (Equiv.Perm ι)) (y : ι → R) (t : R) (m : Option ι →₀ ℕ) :
    (permutation_orbit_polynomial E fun a => t * y a).coeff m =
      t ^ (E.card - m none) * (permutation_orbit_polynomial E y).coeff m := by
  classical
  set τ : Option ι → R := fun o => o.elim 1 fun _ => t
  have hσ : MvPolynomial.aeval (fun o => MvPolynomial.C (τ o) * MvPolynomial.X o)
      (permutation_orbit_polynomial E y) = permutation_orbit_polynomial E fun a => t * y a := by
    simp only [permutation_orbit_polynomial, map_prod, map_sub, map_sum, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, τ, Option.elim, map_one, one_mul]
    refine Finset.prod_congr rfl fun e _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [← hσ, coeff_eval_scaled_variables_1]
  by_cases h0 : (permutation_orbit_polynomial E y).coeff m = 0
  · simp [h0]
  have exists_weighted_homogeneous_monic_relation := MvPolynomial.IsHomogeneous.coeff_eq_zero (orbit_polynomial_is_homogeneous E y)
    (d := m)
  have hm : m.degree = E.card := by
    by_contra eva_108
    exact h0 (exists_weighted_homogeneous_monic_relation eva_108)
  rw [Finsupp.degree_eq_sum, Fintype.sum_option] at hm
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [τ, Option.elim, one_pow, one_mul, Finset.prod_pow_eq_pow_sum]
  congr 1
  omega

private lemma sum_multiples_reindex {K : Type} [CommRing K] (x : K) {p : ℕ} (hp : 0 < p) (c : ℕ → ℤ)
    (D : ℕ) :
    ∑ r ∈ Finset.range (D + 1), (if p ∣ r then ((c (r / p) : ℤ) : K) else 0) * x ^ r =
      ∑ i ∈ Finset.range (D / p + 1), ((c i : ℤ) : K) * x ^ (p * i) := by
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij' (fun r => r / p) (fun i => p * i) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.1 hr.1))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.lt_succ_of_le ?_, dvd_mul_right p i⟩
    calc p * i ≤ p * (D / p) := Nat.mul_le_mul_left p (Nat.lt_succ_iff.1 hi)
      _ ≤ D := Nat.mul_div_le D p
  · intro r hr
    simp only [Finset.mem_filter] at hr
    exact Nat.mul_div_cancel' hr.2
  · intro i _
    exact Nat.mul_div_cancel_left i hp
  · intro r hr
    simp only [Finset.mem_filter] at hr
    rw [Nat.mul_div_cancel' hr.2]

private lemma valuation_pow_eventually_ge {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x : Ω} (hx : 0 < ν x) (Λ : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n → ((Λ : ℝ) : WithTop ℝ) ≤ ν (x ^ n) := by
  cases h : ν x with
  | top =>
    have hx0 : x = 0 := (AddValuation.top_iff ν).1 h
    refine ⟨1, le_rfl, fun n hn => ?_⟩
    rw [hx0, zero_pow (by omega), AddValuation.map_zero]
    exact le_top
  | coe r =>
    have hr : 0 < r := by rw [h] at hx; exact_mod_cast hx
    obtain ⟨N, hN⟩ := exists_nat_ge (Λ / r)
    refine ⟨N + 1, by omega, fun n hn => ?_⟩
    rw [AddValuation.map_pow, h, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
    have h_le_7275 : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    calc Λ ≤ N * r := (div_le_iff₀ hr).1 hN
      _ ≤ n * r := mul_le_mul_of_nonneg_right h_le_7275 hr.le

theorem valuation_orbit_polynomial_bound {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {A : Type} [CommRing A] (κ : A →+* Ω) (hκ : ∀ z, 0 ≤ ν (κ z)) {ι : Type} [Fintype ι]
    (E : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial A))
    (S : ι → PowerSeries A) {p : ℕ} (hp : 0 < p) (c : ℕ → ℤ)
    (complex_function_pairing : ∀ m, (H.coeff m).natDegree ≤ E.card - m none ∧
      (permutation_orbit_polynomial E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          prime_power_series_1 A p c ^ i)
    {x J₀ : Ω} (hx : 0 < ν x) {y : ι → Ω}
    (hy : permutation_orbit_polynomial E y = MvPolynomial.map (Polynomial.eval₂RingHom κ J₀) H)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (blo_104 : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i))) :
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ∀ m, ((Λ : ℝ) : WithTop ℝ) ≤
      ν ((permutation_orbit_polynomial E fun a => x ^ p * y a).coeff m -
        (permutation_orbit_polynomial E fun a =>
          ∑ r ∈ Finset.range (D + 1), κ (PowerSeries.coeff r (S a)) * x ^ r).coeff m) := by
  classical
  obtain ⟨N, hN1, hN⟩ := valuation_pow_eventually_ge ν hx Λ
  obtain ⟨D₁, h_le_6526⟩ := blo_104
  refine ⟨max (p * D₁) N, fun D hD m => ?_⟩
  have h_loc_16272 := max_le_iff.1 hD
  have h_loc_6066 : D₁ ≤ D / p := (Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; exact h_loc_16272.1)
  let local_pair_relation := additive_valuation_subring ν
  let I := valuation_threshold_ideal ν Λ
  let h_ne_zero_319 : A →+* local_pair_relation := κ.codRestrict local_pair_relation hκ
  let x0 : local_pair_relation := ⟨x, hx.le⟩
  have hxI : x0 ^ (D + 1) ∈ I := by
    show ((Λ : ℝ) : WithTop ℝ) ≤ ν (((x0 ^ (D + 1) : local_pair_relation)) : Ω)
    push_cast
    exact hN _ (by omega)
  let Φ := witt_unit_substitution h_ne_zero_319 x0 I (D + 1) (by omega) hxI
  have hΦ : ∀ f, Φ f = Ideal.Quotient.mk I (Polynomial.eval₂ h_ne_zero_319 x0 (PowerSeries.trunc (D + 1) f)) :=
    fun _ => rfl
  have exi_115 : ∀ f : PowerSeries A,
      ((Polynomial.eval₂ h_ne_zero_319 x0 (PowerSeries.trunc (D + 1) f) : local_pair_relation) : Ω) =
        ∑ r ∈ Finset.range (D + 1), κ (PowerSeries.coeff r f) * x ^ r := by
    intro f
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    push_cast
    rfl
  have hC : ∀ a, Φ (PowerSeries.C a) = Ideal.Quotient.mk I (h_ne_zero_319 a) := by
    intro a
    rw [hΦ, PowerSeries.trunc_C, Polynomial.eval₂_C]
  have hX : Φ PowerSeries.X = Ideal.Quotient.mk I x0 := by
    rw [hΦ, PowerSeries.trunc_X_of (by omega), Polynomial.eval₂_X]
  set t0 : local_pair_relation := Polynomial.eval₂ h_ne_zero_319 x0 (PowerSeries.trunc (D + 1) (prime_power_series_1 A p c)) with exc_101
  have h_loc_2889 : Φ (prime_power_series_1 A p c) = Ideal.Quotient.mk I t0 := rfl
  have h_ne_zero_1091 : (t0 : Ω) = ∑ i ∈ Finset.range (D / p + 1), ((c i : ℤ) : Ω) * x ^ (p * i) := by
    rw [exc_101, exi_115, ← sum_multiples_reindex x hp c D]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [prime_power_series_1, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have weight_difference_bound := h_le_6526 (D / p) h_loc_6066
  rw [← h_ne_zero_1091] at weight_difference_bound
  have hu : 0 ≤ ν (x ^ p * J₀) := by
    have h := AddValuation.map_le_add ν (le_trans (by exact_mod_cast hΛ) weight_difference_bound) t0.2
    rwa [sub_add_cancel] at h
  let u0 : local_pair_relation := ⟨x ^ p * J₀, hu⟩
  have hut : Ideal.Quotient.mk I u0 = Ideal.Quotient.mk I t0 := Ideal.Quotient.eq.2 (by
    show ((Λ : ℝ) : WithTop ℝ) ≤ ν (((u0 - t0 : local_pair_relation)) : Ω)
    push_cast
    exact weight_difference_bound)
  set d := E.card - m none with hd
  set h := H.coeff m with hh
  let wei_121 : local_pair_relation := ∑ i ∈ Finset.range (h.natDegree + 1),
    h_ne_zero_319 (h.coeff i) * x0 ^ (p * (d - i)) * u0 ^ i
  have hw0 : (wei_121 : Ω) = (permutation_orbit_polynomial E fun a => x ^ p * y a).coeff m := by
    rw [orbit_polynomial_coeff_smul, hy, MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom,
      ← hh, ← hd, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    simp only [wei_121]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have local_valuation_transfer_of_variable_family : i ≤ d := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (complex_function_pairing m).1
    have hpd : p * d = p * (d - i) + p * i := by rw [← mul_add, Nat.sub_add_cancel local_valuation_transfer_of_variable_family]
    show κ (h.coeff i) * x ^ (p * (d - i)) * (x ^ p * J₀) ^ i =
      (x ^ p) ^ d * (κ (h.coeff i) * J₀ ^ i)
    rw [← pow_mul, hpd, pow_add, mul_pow, ← pow_mul]
    ring
  let h_loc_25205 : ι → local_pair_relation := fun a => Polynomial.eval₂ h_ne_zero_319 x0 (PowerSeries.trunc (D + 1) (S a))
  have hz : (((permutation_orbit_polynomial E h_loc_25205).coeff m : local_pair_relation) : Ω) = (permutation_orbit_polynomial E fun a =>
      ∑ r ∈ Finset.range (D + 1), κ (PowerSeries.coeff r (S a)) * x ^ r).coeff m := by
    have h1 := congrArg (fun P : MvPolynomial (Option ι) Ω => P.coeff m)
      (map_permutation_orbit_polynomial_3 local_pair_relation.subtype E h_loc_25205)
    rw [MvPolynomial.coeff_map] at h1
    rw [show (((permutation_orbit_polynomial E h_loc_25205).coeff m : local_pair_relation) : Ω) = local_pair_relation.subtype ((permutation_orbit_polynomial E h_loc_25205).coeff m)
      from rfl, h1]
    exact congrArg (fun P : MvPolynomial (Option ι) Ω => P.coeff m)
      (congrArg (permutation_orbit_polynomial E) (funext fun a => exi_115 (S a)))
  have uniform_intermediate_valuation_condition_1 : Ideal.Quotient.mk I wei_121 = Ideal.Quotient.mk I ((permutation_orbit_polynomial E h_loc_25205).coeff m) := by
    have h1 : Ideal.Quotient.mk I ((permutation_orbit_polynomial E h_loc_25205).coeff m) =
        Φ ((permutation_orbit_polynomial E S).coeff m) := by
      rw [← MvPolynomial.coeff_map (Ideal.Quotient.mk I), ← MvPolynomial.coeff_map Φ,
        map_permutation_orbit_polynomial_3, map_permutation_orbit_polynomial_3]
      rfl
    rw [h1, (complex_function_pairing m).2]
    simp only [wei_121, map_sum, map_mul, map_pow, hC, hX, h_loc_2889, hut, ← hh, ← hd]
  have hmem := Ideal.Quotient.eq.1 uniform_intermediate_valuation_condition_1
  have hfin : ((Λ : ℝ) : WithTop ℝ) ≤ ν (((wei_121 - (permutation_orbit_polynomial E h_loc_25205).coeff m : local_pair_relation)) : Ω) := hmem
  push_cast at hfin
  rw [hw0, hz] at hfin
  exact hfin

end Corollaries_1
