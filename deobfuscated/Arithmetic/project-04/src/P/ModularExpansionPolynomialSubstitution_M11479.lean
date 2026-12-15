module
public import P.CoeffEvalScaledVariables_M63737
public import P.ModularTorsionCoordinate_M25666
public import P.HasModularExpansion_M72242
import P.FgAdjoinAndIsTranscendenceBasis_M91905
import P.PlaneInterpolationBound_M76427

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane

section ResidueLinearAlgebra_2

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private lemma map_permutation_orbit_polynomial {S : Type} [CommRing S] (φ : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map φ (permutation_orbit_polynomial E y) = permutation_orbit_polynomial E (φ ∘ y) := by
  simp [permutation_orbit_polynomial, map_prod, map_sub, map_sum, map_mul]

private lemma permutation_orbit_polynomial_insert {E : Finset (Equiv.Perm ι)} {e : Equiv.Perm ι} (he : e ∉ E)
    (y : ι → R) : permutation_orbit_polynomial (insert e E) y =
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) *
        permutation_orbit_polynomial E y := by
  unfold permutation_orbit_polynomial
  rw [Finset.prod_insert he]

private lemma coeff_linear_factor_mul (y : ι → R) (e : Equiv.Perm ι)
    (Q : MvPolynomial (Option ι) R) (m : Option ι →₀ ℕ) :
    ((MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) * Q).coeff m =
      (if none ∈ m.support then Q.coeff (m - Finsupp.single none 1) else 0) -
        ∑ a, y (e a) * (if some a ∈ m.support then Q.coeff (m - Finsupp.single (some a) 1)
          else 0) := by
  rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', Finset.sum_mul,
    MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (MvPolynomial.X _) (MvPolynomial.C _), mul_assoc, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X_mul']

private lemma orbit_coeff_eq_zero_of_card_lt (E : Finset (Equiv.Perm ι)) (y : ι → R)
    (m : Option ι →₀ ℕ) (hm : E.card < m none) : (permutation_orbit_polynomial E y).coeff m = 0 := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm
    simp [permutation_orbit_polynomial, MvPolynomial.coeff_one, Ne.symm hm0]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he] at hm
    rw [permutation_orbit_polynomial_insert he, coeff_linear_factor_mul]
    have h1 : (if none ∈ m.support then (permutation_orbit_polynomial s y).coeff (m - Finsupp.single none 1)
        else 0) = 0 := by
      split_ifs
      · exact ih _ (by simp; omega)
      · rfl
    rw [h1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · rw [ih _ (by simp; omega), mul_zero]
    · rw [mul_zero]

private lemma coeff_permutation_orbit_polynomial_smul (E : Finset (Equiv.Perm ι)) (t : R) (y : ι → R)
    (m : Option ι →₀ ℕ) :
    (permutation_orbit_polynomial E fun i => t * y i).coeff m =
      t ^ (E.card - m none) * (permutation_orbit_polynomial E y).coeff m := by
  induction E using Finset.induction_on generalizing m with
  | empty => simp [permutation_orbit_polynomial]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hL := coeff_linear_factor_mul (fun i => t * y i) e (permutation_orbit_polynomial s fun i => t * y i) m
    rw [permutation_orbit_polynomial_insert he, permutation_orbit_polynomial_insert he, hL, coeff_linear_factor_mul]
    have hA : (if none ∈ m.support then
          (permutation_orbit_polynomial s fun i => t * y i).coeff (m - Finsupp.single none 1) else 0) =
        t ^ (s.card + 1 - m none) * (if none ∈ m.support then
          (permutation_orbit_polynomial s y).coeff (m - Finsupp.single none 1) else 0) := by
      split_ifs with h
      · rw [ih]
        have hn : m none ≠ 0 := Finsupp.mem_support_iff.1 h
        have hδ : (m - Finsupp.single none 1 : Option ι →₀ ℕ) none = m none - 1 := by simp
        rw [hδ]
        by_cases hle : m none - 1 ≤ s.card
        · rw [show s.card - (m none - 1) = s.card + 1 - m none by omega]
        · rw [orbit_coeff_eq_zero_of_card_lt s y _ (by rw [hδ]; omega), mul_zero, mul_zero]
      · rw [mul_zero]
    have hB : ∀ a, t * y (e a) * (if some a ∈ m.support then
          (permutation_orbit_polynomial s fun i => t * y i).coeff (m - Finsupp.single (some a) 1) else 0) =
        t ^ (s.card + 1 - m none) * (y (e a) * (if some a ∈ m.support then
          (permutation_orbit_polynomial s y).coeff (m - Finsupp.single (some a) 1) else 0)) := by
      intro a
      split_ifs
      · rw [ih]
        have hδ : (m - Finsupp.single (some a) 1 : Option ι →₀ ℕ) none = m none := by simp
        rw [hδ]
        by_cases hle : m none ≤ s.card
        · rw [show s.card + 1 - m none = s.card - m none + 1 by omega, pow_succ]
          ring
        · rw [orbit_coeff_eq_zero_of_card_lt s y _ (by rw [hδ]; omega)]
          ring
      · ring
    rw [hA, Finset.sum_congr rfl fun a _ => hB a, ← Finset.mul_sum, ← mul_sub]

end ResidueLinearAlgebra_2

section Series

private lemma has_modular_expansion_sum {p A : ℕ} {α : Type} (s : Finset α) {f : α → ℍ → ℂ}
    {φ : α → PowerSeries ℂ} (h : ∀ i ∈ s, has_modular_expansion p A (f i) (φ i)) :
    has_modular_expansion p A (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, φ i) := by
  intro τ
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact hasSum_sum fun i hi => h i hi τ

private lemma has_modular_expansion_one (p : ℕ) : has_modular_expansion p 0 (fun _ => 1) 1 := by
  intro τ
  simp only [pow_zero, mul_one, PowerSeries.coeff_one]
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext n
  split_ifs <;> simp_all

private lemma has_modular_expansion.eq_of_same_modular_expansion {p : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hf : has_modular_expansion p 0 f φ) (hg : has_modular_expansion p 0 g φ) : f = g := by
  funext τ
  have h1 := hf τ
  have h2 := hg τ
  simp only [pow_zero, one_mul] at h1 h2
  exact h1.unique h2

private def prime_series_subring (p : ℕ) (hp : 0 < p) : Subring (PowerSeries ℂ) where
  carrier := {φ | ∃ f : ℍ → ℂ, has_modular_expansion p 0 f φ}
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.mul hp hg⟩
  one_mem' := ⟨_, has_modular_expansion_one p⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  zero_mem' := ⟨fun _ => 0, fun τ => by simp⟩
  neg_mem' := by
    rintro φ ⟨f, hf⟩
    have e : PowerSeries.C (-1 : ℂ) * φ = -φ := by simp
    exact ⟨_, e ▸ hf.expansion_const_mul (-1)⟩

private lemma mem_modular_series_iff {p : ℕ} {hp : 0 < p} {φ : PowerSeries ℂ} :
    φ ∈ prime_series_subring p hp ↔ ∃ f : ℍ → ℂ, has_modular_expansion p 0 f φ := Iff.rfl

private noncomputable def modular_series_representative {p : ℕ} {hp : 0 < p} (φ : prime_series_subring p hp) : ℍ → ℂ :=
  (mem_modular_series_iff.1 φ.2).choose

private lemma has_modular_expansion_at_zero {p : ℕ} {hp : 0 < p} (φ : prime_series_subring p hp) : has_modular_expansion p 0 (modular_series_representative φ) φ :=
  (mem_modular_series_iff.1 φ.2).choose_spec

private noncomputable def modular_evaluation_hom (p : ℕ) (hp : 0 < p) : prime_series_subring p hp →+* (ℍ → ℂ) where
  toFun := modular_series_representative
  map_one' := (has_modular_expansion_at_zero 1).eq_of_same_modular_expansion (has_modular_expansion_one p)
  map_mul' φ ψ := (has_modular_expansion_at_zero (φ * ψ)).eq_of_same_modular_expansion ((has_modular_expansion_at_zero φ).mul hp (has_modular_expansion_at_zero ψ))
  map_zero' := (has_modular_expansion_at_zero 0).eq_of_same_modular_expansion fun τ => by simp
  map_add' φ ψ := (has_modular_expansion_at_zero (φ + ψ)).eq_of_same_modular_expansion ((has_modular_expansion_at_zero φ).add (has_modular_expansion_at_zero ψ))

private lemma has_modular_expansion_discriminant {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : fourier_expansion_condition 1 1 modular_discriminant fun n => (c n : ℂ)) :
    has_modular_expansion p p modular_discriminant (prime_power_series_1 ℂ p c) := by
  intro τ
  set T := Function.Periodic.qParam p (τ : ℂ)
  have hq : Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) = T ^ p := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [T, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h := hc.2 τ
  rw [hq, pow_one] at h
  have hinj : Function.Injective fun n : ℕ => p * n := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hp hab
  refine (hinj.hasSum_iff fun r hr => ?_).1 ?_
  · have hd : ¬ p ∣ r := fun ⟨k, hk⟩ => hr ⟨k, hk.symm⟩
    simp [prime_power_series_1, PowerSeries.coeff_mk, hd]
  · convert h using 2 with n
    simp [prime_power_series_1, PowerSeries.coeff_mk, pow_mul, Nat.mul_div_cancel_left n hp]

end Series

theorem modular_expansion_polynomial_substitution {p : ℕ} (hp : 0 < p) {A : Subring ℂ} {ι : Type}
    [Fintype ι] (E : Finset (Equiv.Perm ι)) (f : ι → ℍ → ℂ) (S : ι → PowerSeries A)
    (hS : ∀ i, has_modular_expansion p p (f i) ((S i).map A.subtype))
    (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, permutation_orbit_polynomial E (fun i => f i τ) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modular_discriminant τ)) H)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc : fourier_expansion_condition 1 1 modular_discriminant fun n => (c n : ℂ))
    (m : Option ι →₀ ℕ) :
    (H.coeff m).natDegree ≤ E.card - m none ∧
      (permutation_orbit_polynomial E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          prime_power_series_1 A p c ^ i := by
  classical
  set h := H.coeff m with hh
  set N := h.natDegree with hN
  set d := E.card - m none with hd
  set Φ := (permutation_orbit_polynomial E S).coeff m with hΦ
  set J := prime_power_series_1 ℂ p c with h_loc_2352
  let g : ι → ℍ → ℂ := fun i τ => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
  have hg : ∀ i, has_modular_expansion p 0 (g i) ((S i).map A.subtype) := fun i τ => by
    simpa only [g, pow_zero, one_mul] using hS i τ
  let S₀ : ι → prime_series_subring p hp := fun i => ⟨(S i).map A.subtype, g i, hg i⟩
  have h_mem_1460 : ∀ i, modular_evaluation_hom p hp (S₀ i) = g i := fun i => (has_modular_expansion_at_zero (S₀ i)).eq_of_same_modular_expansion (hg i)
  set P := permutation_orbit_polynomial E S₀ with hP
  have h_loc_23987 : ((P.coeff m : prime_series_subring p hp) : PowerSeries ℂ) = Φ.map A.subtype := by
    have e := congrArg (fun Q : MvPolynomial (Option ι) (PowerSeries ℂ) => Q.coeff m)
      ((map_permutation_orbit_polynomial (prime_series_subring p hp).subtype E S₀).trans
        (map_permutation_orbit_polynomial (PowerSeries.map A.subtype) E S).symm)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at e
    exact e
  have com_102 : ∀ τ, (permutation_orbit_polynomial E fun i => g i τ).coeff m = modular_evaluation_hom p hp (P.coeff m) τ := by
    intro τ
    have e : permutation_orbit_polynomial E (fun i => g i τ) =
        MvPolynomial.map ((Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (modular_evaluation_hom p hp)) P := by
      rw [hP, map_permutation_orbit_polynomial]
      congr 1
      funext i
      show g i τ = modular_evaluation_hom p hp (S₀ i) τ
      rw [h_mem_1460]
    rw [e, MvPolynomial.coeff_map]
    rfl
  have hlo_102 : has_modular_expansion p 0 (fun τ => (permutation_orbit_polynomial E fun i => g i τ).coeff m)
      (Φ.map A.subtype) := by
    have e := has_modular_expansion_at_zero (P.coeff m)
    rw [h_loc_23987] at e
    convert e using 1
    funext τ
    exact com_102 τ
  let F : ℍ → ℂ := fun τ => Polynomial.eval₂ A.subtype (modular_discriminant τ) h
  have hF : has_modular_expansion p (p * d) F (Φ.map A.subtype) := by
    intro τ
    have e2 : (permutation_orbit_polynomial E fun i => g i τ).coeff m =
        (Function.Periodic.qParam p (τ : ℂ) ^ p) ^ d * F τ := by
      rw [show (fun i => g i τ) = fun i => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
        from rfl, coeff_permutation_orbit_polynomial_smul, hH τ, MvPolynomial.coeff_map]
      rfl
    rw [pow_mul, ← e2]
    simpa only [pow_zero, one_mul] using hlo_102 τ
  have h_le_6943 : ∀ K, d ≤ K →
      has_modular_expansion p (p * K) F (PowerSeries.X ^ (p * (K - d)) * Φ.map A.subtype) := by
    intro K hK
    have e := hF.has_modular_expansion_shift (p * (K - d))
    rwa [← mul_add, Nat.add_sub_cancel' hK] at e
  have blo_104 := has_modular_expansion_discriminant hp hc
  have hji : ∀ K i, i ≤ K →
      has_modular_expansion p (p * K) (fun τ => modular_discriminant τ ^ i) (PowerSeries.X ^ (p * (K - i)) * J ^ i) := by
    intro K i hi
    have e := (blo_104.pow hp i).has_modular_expansion_shift (p * (K - i))
    rwa [mul_comm i p, ← mul_add, Nat.add_sub_cancel' hi] at e
  have h_mem_1830 : ∀ K, N ≤ K → has_modular_expansion p (p * K) F (∑ i ∈ Finset.range (N + 1),
      PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (K - i)) * J ^ i)) := by
    intro K hK
    have e := has_modular_expansion_sum (Finset.range (N + 1)) fun i hi =>
      (hji K i (by rw [Finset.mem_range] at hi; omega)).expansion_const_mul (A.subtype (h.coeff i))
    convert e using 1
    funext τ
    exact Polynomial.eval₂_eq_sum_range _ _
  have h_loc_16021 : PowerSeries.constantCoeff J = 1 := by
    simp [h_loc_2352, prime_power_series_1, PowerSeries.constantCoeff_mk, hc0]
  have h_loc_1758 : N ≤ d := by
    by_contra hlt'
    have hlt : d < N := not_le.1 hlt'
    have e := congrArg PowerSeries.constantCoeff
      (has_modular_expansion.plane_interpolation_bound hp (h_le_6943 N hlt.le) (h_mem_1830 N le_rfl))
    have hpos : p * (N - d) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
    have h_loc_5629 : ∀ i ∈ Finset.range N, PowerSeries.constantCoeff
        (PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (N - i)) * J ^ i)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : p * (N - i) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
      simp [hi']
    rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero h_loc_5629] at e
    simp [hpos, h_loc_16021] at e
    have e' : h.coeff N = 0 := by exact_mod_cast e.symm
    have log_height_linear_family : h = 0 := Polynomial.leadingCoeff_eq_zero.1 e'
    have : N = 0 := by rw [hN, log_height_linear_family, Polynomial.natDegree_zero]
    omega
  refine ⟨h_loc_1758, ?_⟩
  have h_loc_5482 := has_modular_expansion.plane_interpolation_bound hp (h_le_6943 d le_rfl) (h_mem_1830 d h_loc_1758)
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul] at h_loc_5482
  have h_loc_2067 : PowerSeries.map A.subtype (prime_power_series_1 A p c) = J := by
    ext r
    simp only [h_loc_2352, prime_power_series_1, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  apply PowerSeries.map_injective A.subtype Subtype.val_injective
  rw [h_loc_5482]
  simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, h_loc_2067, mul_assoc]

end Corollaries_1
