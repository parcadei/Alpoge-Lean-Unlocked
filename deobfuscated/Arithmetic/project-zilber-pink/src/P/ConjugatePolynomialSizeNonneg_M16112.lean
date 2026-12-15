import Mathlib
import P.FinitelyGeneratedRelAlgClosedBase_M36900
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4
open MvPolynomial

section
variable {σ : Type} [DecidableEq σ]

def conjugate_polynomial_size (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : ℝ := ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖

theorem conjugate_size_eq_sum_of_support_subset (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ)) (h : p.support ⊆ S) :
    conjugate_polynomial_size τ p = ∑ μ ∈ S, ‖τ (p.coeff μ)‖ :=
  Finset.sum_subset h fun μ _ hμ => by rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, norm_zero]

theorem conjugate_polynomial_size_nonneg (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : 0 ≤ conjugate_polynomial_size τ p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem conjugate_size_zero (τ : ℂ ≃+* ℂ) : conjugate_polynomial_size τ (0 : MvPolynomial σ ℂ) = 0 := by
  simp [conjugate_polynomial_size]

theorem conjugate_size_add_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : conjugate_polynomial_size τ (p + q) ≤ conjugate_polynomial_size τ p + conjugate_polynomial_size τ q := by
  rw [conjugate_size_eq_sum_of_support_subset τ (p + q) _ MvPolynomial.support_add, conjugate_size_eq_sum_of_support_subset τ p _ Finset.subset_union_left,
    conjugate_size_eq_sum_of_support_subset τ q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
  exact norm_add_le _ _

theorem conjugate_size_neg (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : conjugate_polynomial_size τ (-p) = conjugate_polynomial_size τ p := by
  simp [conjugate_polynomial_size, MvPolynomial.support_neg]

theorem conjugate_size_sub_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : conjugate_polynomial_size τ (p - q) ≤ conjugate_polynomial_size τ p + conjugate_polynomial_size τ q := by
  rw [sub_eq_add_neg, ← conjugate_size_neg τ q]; exact conjugate_size_add_le τ p (-q)

theorem conjugate_size_sum_le {ι : Type} (τ : ℂ ≃+* ℂ) (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    conjugate_polynomial_size τ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, conjugate_polynomial_size τ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjugate_size_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (conjugate_size_add_le τ _ _).trans (add_le_add le_rfl ih)

theorem conjugate_size_smul_le (τ : ℂ ≃+* ℂ) (c : ℂ) (p : MvPolynomial σ ℂ) : conjugate_polynomial_size τ (c • p) ≤ ‖τ c‖ * conjugate_polynomial_size τ p := by
  rw [conjugate_size_eq_sum_of_support_subset τ (c • p) p.support MvPolynomial.support_smul, conjugate_polynomial_size, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun μ _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul, norm_mul]

theorem conjugate_size_nsmul_le (τ : ℂ ≃+* ℂ) (n : ℕ) (p : MvPolynomial σ ℂ) : conjugate_polynomial_size τ (n • p) ≤ n * conjugate_polynomial_size τ p := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  refine (conjugate_size_smul_le τ _ p).trans (le_of_eq ?_)
  rw [map_natCast, Complex.norm_natCast]

theorem conjugate_size_monomial_le (τ : ℂ ≃+* ℂ) (μ : σ →₀ ℕ) (c : ℂ) : conjugate_polynomial_size τ (monomial μ c) ≤ ‖τ c‖ := by
  rw [conjugate_size_eq_sum_of_support_subset τ _ {μ} MvPolynomial.support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem conjugate_size_mul_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : conjugate_polynomial_size τ (p * q) ≤ conjugate_polynomial_size τ p * conjugate_polynomial_size τ q := by
  have h : p * q = ∑ α ∈ p.support, ∑ β ∈ q.support, monomial (α + β) (p.coeff α * q.coeff β) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  have e : conjugate_polynomial_size τ p * conjugate_polynomial_size τ q = ∑ α ∈ p.support, ∑ β ∈ q.support, ‖τ (p.coeff α)‖ * ‖τ (q.coeff β)‖ := by
    unfold conjugate_polynomial_size; rw [Finset.sum_mul_sum]
  rw [h, e]
  refine (conjugate_size_sum_le τ _ _).trans (Finset.sum_le_sum fun α _ => (conjugate_size_sum_le τ _ _).trans (Finset.sum_le_sum fun β _ => ?_))
  refine (conjugate_size_monomial_le τ _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul]

theorem pderiv_eq_sum_monomials (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i p = ∑ α ∈ p.support, monomial (α - Finsupp.single i 1) (p.coeff α * α i) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [MvPolynomial.pderiv_monomial]

theorem conjugate_size_pderiv_le (τ : ℂ ≃+* ℂ) (i : σ) (p : MvPolynomial σ ℂ) (D : ℕ) (hD : ∀ μ ∈ p.support, μ.degree ≤ D) :
    conjugate_polynomial_size τ (pderiv i p) ≤ D * conjugate_polynomial_size τ p := by
  have e : (D : ℝ) * conjugate_polynomial_size τ p = ∑ α ∈ p.support, D * ‖τ (p.coeff α)‖ := by unfold conjugate_polynomial_size; rw [Finset.mul_sum]
  rw [pderiv_eq_sum_monomials, e]
  refine (conjugate_size_sum_le τ _ _).trans (Finset.sum_le_sum fun α hα => (conjugate_size_monomial_le τ _ _).trans ?_)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.le_degree i α).trans (hD α hα)) (norm_nonneg _)

def complex_polynomial_complexity_bound (p : MvPolynomial σ ℂ) (t N : ℕ) : Prop := ∀ μ ∈ p.support, μ.degree + t = N

theorem polynomial_complexity_zero (t N : ℕ) : complex_polynomial_complexity_bound (0 : MvPolynomial σ ℂ) t N := by
  intro μ h; simp at h

theorem polynomial_complexity_add {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : complex_polynomial_complexity_bound p t N) (hq : complex_polynomial_complexity_bound q t N) :
    complex_polynomial_complexity_bound (p + q) t N := fun μ h => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h | h
  exacts [hp μ h, hq μ h]

theorem polynomial_complexity_neg {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : complex_polynomial_complexity_bound p t N) : complex_polynomial_complexity_bound (-p) t N := fun μ h =>
  hp μ (by rwa [MvPolynomial.support_neg] at h)

theorem polynomial_complexity_sub {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : complex_polynomial_complexity_bound p t N) (hq : complex_polynomial_complexity_bound q t N) :
    complex_polynomial_complexity_bound (p - q) t N := by
  rw [sub_eq_add_neg]; exact polynomial_complexity_add hp (polynomial_complexity_neg hq)

theorem polynomial_complexity_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) {t N : ℕ} (h : ∀ j ∈ s, complex_polynomial_complexity_bound (f j) t N) :
    complex_polynomial_complexity_bound (∑ j ∈ s, f j) t N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_complexity_zero (σ := σ) t N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact polynomial_complexity_add (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem polynomial_complexity_nsmul (n : ℕ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : complex_polynomial_complexity_bound p t N) : complex_polynomial_complexity_bound (n • p) t N := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]; exact fun μ h => hp μ (MvPolynomial.support_smul h)

theorem polynomial_complexity_mul {p q : MvPolynomial σ ℂ} {t₁ N₁ t₂ N₂ : ℕ} (hp : complex_polynomial_complexity_bound p t₁ N₁) (hq : complex_polynomial_complexity_bound q t₂ N₂) :
    complex_polynomial_complexity_bound (p * q) (t₁ + t₂) (N₁ + N₂) := fun μ h => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q h)
  have h1 := hp a ha; have h2 := hq b hb; rw [map_add]; omega

theorem polynomial_complexity_mono {p : MvPolynomial σ ℂ} {t N t' N' : ℕ} (hp : complex_polynomial_complexity_bound p t N) (h : ∀ s, s + t = N → s + t' = N') :
    complex_polynomial_complexity_bound p t' N' := fun μ hμ => h _ (hp μ hμ)

theorem add_single_mem_support_of_pderiv (i : σ) (p : MvPolynomial σ ℂ) (ν : σ →₀ ℕ) (h : ν ∈ (pderiv i p).support) :
    ν + Finsupp.single i 1 ∈ p.support := by
  rw [MvPolynomial.mem_support_iff, pderiv_eq_sum_monomials, MvPolynomial.coeff_sum] at h
  obtain ⟨α, hα, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_monomial] at eva_108
  split_ifs at eva_108 with he
  · have h1 : α i ≠ 0 := by intro h0; apply eva_108; simp [h0]
    have h2 : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1)
    rw [← he, tsub_add_cancel_of_le h2]; exact hα
  · exact absurd rfl eva_108

theorem complexity_pderiv (i : σ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : complex_polynomial_complexity_bound p t N) : complex_polynomial_complexity_bound (pderiv i p) (t + 1) N :=
  fun ν h => by
  have := hp _ (add_single_mem_support_of_pderiv i p ν h); rw [map_add, Finsupp.degree_single] at this; omega

theorem complexity_of_homogeneous (p : MvPolynomial σ ℂ) (D : ℕ) (h : p.IsHomogeneous D) : complex_polynomial_complexity_bound p 0 D := by
  intro μ hμ
  have := h (MvPolynomial.mem_support_iff.mp hμ)
  rw [add_zero, Finsupp.degree_eq_weight_one]; exact this

def coefficients_in_subring (S : Subring ℂ) (p : MvPolynomial σ ℂ) : Prop := ∀ μ, p.coeff μ ∈ S

theorem coefficients_in_subring_add_1 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coefficients_in_subring S p) (hq : coefficients_in_subring S q) : coefficients_in_subring S (p + q) :=
  fun μ => by rw [MvPolynomial.coeff_add]; exact add_mem (hp μ) (hq μ)

theorem coefficients_in_subring_sub {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coefficients_in_subring S p) (hq : coefficients_in_subring S q) : coefficients_in_subring S (p - q) :=
  fun μ => by rw [coeff_sub]; exact sub_mem (hp μ) (hq μ)

theorem coefficients_in_subring_mul {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coefficients_in_subring S p) (hq : coefficients_in_subring S q) : coefficients_in_subring S (p * q) :=
  fun μ => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem coefficients_in_subring_sum {S : Subring ℂ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (h : ∀ j ∈ s, coefficients_in_subring S (f j)) :
    coefficients_in_subring S (∑ j ∈ s, f j) := fun μ => by
  rw [coeff_sum]; exact sum_mem fun j hj => h j hj μ

theorem coefficients_in_subring_nsmul {S : Subring ℂ} (n : ℕ) {p : MvPolynomial σ ℂ} (hp : coefficients_in_subring S p) : coefficients_in_subring S (n • p) := fun μ => by
  rw [← Nat.cast_smul_eq_nsmul ℂ, coeff_smul, smul_eq_mul]; exact mul_mem (natCast_mem S n) (hp μ)

theorem coefficients_in_subring_pderiv {S : Subring ℂ} (i : σ) {p : MvPolynomial σ ℂ} (hp : coefficients_in_subring S p) : coefficients_in_subring S (pderiv i p) :=
  fun μ => by
  rw [pderiv_eq_sum_monomials, coeff_sum]
  refine sum_mem fun α _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact mul_mem (hp α) (natCast_mem S _)
  · exact zero_mem S

theorem derivation_aeval_single {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (D : Derivation ℂ R R) (i : σ) (u : R)
    (hD : ∀ j, D (x j) = if j = i then u else 0) (p : MvPolynomial σ ℂ) :
    D (aeval x p) = aeval x (pderiv i p) * u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p j hp =>
    have e1 : D (aeval x (p * X j)) = aeval x p * D (x j) + x j * D (aeval x p) := by
      rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [e1, e2, hp, hD, pderiv_X]
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; simp only [Pi.single_eq_same, map_add, map_mul, map_one, aeval_X]; ring
    · rw [if_neg h]; simp only [Pi.single_eq_of_ne h, map_add, map_mul, map_zero, aeval_X]; ring

theorem norm_monomial_le_pow_degree_1 [Fintype σ] (z : σ → ℂ) (α : σ →₀ ℕ) : ‖∏ i ∈ α.support, z i ^ α i‖ ≤ ‖z‖ ^ α.degree := by
  rw [norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _

theorem conjugate_aeval_norm_bound [Fintype σ] {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (p : MvPolynomial σ ℂ) (t N : ℕ) (hp : complex_polynomial_complexity_bound p t N) :
    ‖χ (aeval x p)‖ * ‖χ ∘ x‖ ^ t ≤ conjugate_polynomial_size τ p * ‖χ ∘ x‖ ^ N := by
  have e : conjugate_polynomial_size τ p * ‖χ ∘ x‖ ^ N = ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖ * ‖χ ∘ x‖ ^ N := by
    unfold conjugate_polynomial_size; rw [Finset.sum_mul]
  rw [e]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [aeval_monomial, map_mul, hχ, Finsupp.prod, map_prod, norm_mul, mul_assoc, ← hp μ hμ, pow_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  simp only [map_pow]
  exact norm_monomial_le_pow_degree_1 (χ ∘ x) μ

theorem sum_count_eq_length [Fintype σ] (l : List σ) : ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem factorial_length_le_pow_mul_factorials [Fintype σ] (l : List σ) :
    l.length.factorial ≤ Fintype.card σ ^ l.length * ∏ i, (l.count i).factorial := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset σ) (fun i => l.count i)
  rw [sum_count_eq_length] at h1
  have h2 : Nat.multinomial Finset.univ (fun i => l.count i) ≤ Fintype.card σ ^ l.length := by
    have h3 := Finset.sum_pow_eq_sum_piAntidiag (R := ℕ) (Finset.univ : Finset σ) (fun _ => 1) l.length
    simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    rw [h3]
    exact Finset.single_le_sum (f := fun k => Nat.multinomial Finset.univ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_piAntidiag.mpr ⟨sum_count_eq_length l, fun i _ => Finset.mem_univ i⟩)
  rw [← h1, mul_comm]; exact Nat.mul_le_mul_right _ h2

theorem support_card_le_of_complexity [Fintype σ] (p : MvPolynomial σ ℂ) (D : ℕ) (hp : complex_polynomial_complexity_bound p 0 D) :
    p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  have : p.support.card ≤ (Finset.univ : Finset (σ → Fin (D + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun μ i => ⟨min (μ i) D, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      (by intro a _; simp) ?_
    intro μ hμ ν hν h
    ext i
    have h1 : min (μ i) D = min (ν i) D := congrArg Fin.val (congrFun h i)
    have h_loc_12518 : μ i ≤ D := (Finsupp.le_degree i μ).trans (by have := hp μ hμ; omega)
    have h_loc_3788 : ν i ≤ D := (Finsupp.le_degree i ν).trans (by have := hp ν hν; omega)
    rwa [min_eq_left h_loc_12518, min_eq_left h_loc_3788] at h1
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

end

theorem pow_div_le_exp (n k F e : ℕ) (β L T : ℝ) (hF : 0 < F) (h_le_5527 : (n.factorial : ℝ) ≤ (e + 1 : ℝ) ^ n * F)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hT : 1 ≤ T) (hq : β * (e + 1) * Real.exp 1 ≤ Real.exp T) :
    (β * (k + n + L)) ^ n / F ≤ Real.exp (L + (k + n) * T) := by
  have hx : 0 ≤ (k + n + L : ℝ) := by positivity
  have h1 : (k + n + L : ℝ) ^ n ≤ Real.exp (k + n + L) * n.factorial := by
    have := Real.pow_div_factorial_le_exp _ hx n
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_iff₀ (by exact_mod_cast hF)]
  calc (β * (k + n + L)) ^ n = β ^ n * (k + n + L) ^ n := mul_pow _ _ _
    _ ≤ β ^ n * (Real.exp (k + n + L) * n.factorial) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ n)
    _ ≤ β ^ n * (Real.exp (k + n + L) * ((e + 1) ^ n * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_5527 (Real.exp_pos _).le) (pow_nonneg hβ n)
    _ = (β * (e + 1) * Real.exp 1) ^ n * Real.exp (k + L) * F := by
        rw [mul_pow, mul_pow, show (k + n + L : ℝ) = n * 1 + (k + L) by ring, Real.exp_add, Real.exp_nat_mul]; ring
    _ ≤ Real.exp T ^ n * Real.exp (k + L) * F := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hq n
    _ = Real.exp (n * T + (k + L)) * F := by rw [Real.exp_add (n * T) (k + L), Real.exp_nat_mul]
    _ ≤ Real.exp (L + (k + n) * T) * F := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hT)]

theorem exp_product_le_exp_pow (e d : ℕ) (Y MultiplicativeBifiltration : ℝ) (hY : (d + 2 : ℝ) ≤ Y) (h_ne_zero_861 : 0 ≤ MultiplicativeBifiltration) (hA : MultiplicativeBifiltration ≤ (d + 2 : ℝ) ^ (e + 1)) :
    ((2 * d + 1) * (MultiplicativeBifiltration * Real.exp Y) + 1) * (e + 1) * Real.exp 1 ≤ Real.exp (Y ^ (2 * e + 5)) := by
  set E := Real.exp Y with hE
  have h_le_5311 : (2 : ℝ) ≤ Y := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hYE : Y + 1 ≤ E := Real.add_one_le_exp Y
  have double_block_equiv_1 : (2 : ℝ) ≤ E := by linarith
  have h_loc_1940 : 0 ≤ E := by linarith
  have he1 : Real.exp 1 ≤ E := Real.exp_le_exp.mpr (by linarith)
  have h_loc_8194 : (e + 1 : ℝ) ≤ E ^ e := by
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    have h2 : ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) double_block_equiv_1 e)
  have h_ne_zero_699 : 0 ≤ Y ^ (e + 1) * E := by positivity
  have hB : (2 * d + 1) * (MultiplicativeBifiltration * E) + 1 ≤ 2 * Y ^ (e + 2) * E := by
    have h1 : MultiplicativeBifiltration * E ≤ Y ^ (e + 1) * E :=
      mul_le_mul_of_nonneg_right (hA.trans (pow_le_pow_left₀ (by positivity) hY _)) h_loc_1940
    have h2 : 1 ≤ Y ^ (e + 1) * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    have h3 : (2 * d + 2 : ℝ) ≤ 2 * Y := by linarith
    calc (2 * d + 1) * (MultiplicativeBifiltration * E) + 1 ≤ (2 * d + 1) * (Y ^ (e + 1) * E) + Y ^ (e + 1) * E :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      _ = (2 * d + 2) * (Y ^ (e + 1) * E) := by ring
      _ ≤ 2 * Y * (Y ^ (e + 1) * E) := mul_le_mul_of_nonneg_right h3 h_ne_zero_699
      _ = 2 * Y ^ (e + 2) * E := by ring
  have prime_measure_eq_2 : Y ^ (e + 2) ≤ E ^ (e + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have coefficient_linear_map_3 : ((2 * e + 5 : ℕ) : ℝ) * Y ≤ Y ^ (2 * e + 5) := by
    have h1 : 2 * e + 5 ≤ 2 ^ (2 * e + 4) := Nat.lt_two_pow_self
    have h2 : ((2 * e + 5 : ℕ) : ℝ) ≤ ((2 ^ (2 * e + 4) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    have h3 : (2 : ℝ) ^ (2 * e + 4) ≤ Y ^ (2 * e + 4) := pow_le_pow_left₀ (by norm_num) h_le_5311 _
    rw [pow_succ]
    nlinarith
  calc ((2 * d + 1) * (MultiplicativeBifiltration * E) + 1) * (e + 1) * Real.exp 1 ≤ (2 * Y ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul (mul_le_mul hB h_loc_8194 (by positivity) (by positivity)) he1 (Real.exp_pos _).le (by positivity)
    _ ≤ (E * E ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) h_loc_1940
        exact mul_le_mul_of_nonneg_right (mul_le_mul double_block_equiv_1 prime_measure_eq_2 (by positivity) h_loc_1940) h_loc_1940
    _ = E ^ (2 * e + 5) := by ring
    _ = Real.exp (((2 * e + 5 : ℕ) : ℝ) * Y) := by rw [hE, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Y ^ (2 * e + 5)) := Real.exp_le_exp.mpr coefficient_linear_map_3

theorem integral_conjugates_bounded (z : ℂ) (hz : IsIntegral ℚ z) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ B := by
  have hn : ∀ a ∈ ((minpoly ℚ z).aroots ℂ).map (‖·‖), (0 : ℝ) ≤ a := by
    intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact norm_nonneg _
  refine ⟨(((minpoly ℚ z).aroots ℂ).map (‖·‖)).sum, Multiset.sum_nonneg hn, fun τ => ?_⟩
  have hr : τ z ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hz, ?_⟩
    have := Polynomial.aeval_algHom_apply (τ.toRingHom.toRatAlgHom) z (minpoly ℚ z)
    rw [minpoly.aeval, map_zero] at this
    exact this
  exact Multiset.single_le_sum hn _ (Multiset.mem_map_of_mem _ hr)

theorem exists_uniform_conjugate_size_bound {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ) (hq : ∀ μ, IsIntegral ℚ (q.coeff μ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ ≃+* ℂ, conjugate_polynomial_size τ q ≤ M := by
  choose B hB0 hB using fun μ => integral_conjugates_bounded (q.coeff μ) (hq μ)
  exact ⟨∑ μ ∈ q.support, B μ, Finset.sum_nonneg fun μ _ => hB0 μ,
    fun τ => by unfold conjugate_polynomial_size; exact Finset.sum_le_sum fun μ _ => hB μ τ⟩

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

def eval_polynomial_family (x : σ → R) (φ : Fin m → R) (P : Fin m → MvPolynomial σ ℂ) : R := ∑ b, aeval x (P b) * φ b

def iterated_polynomial_derivative (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (i : σ) (n : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) : Fin m → MvPolynomial σ ℂ :=
  fun b => pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b - n • (pderiv i 𝔇 * P b)

def iterated_polynomial_transform_1 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (P₀ : Fin m → MvPolynomial σ ℂ) :
    List σ → Fin m → MvPolynomial σ ℂ
  | [] => P₀
  | i :: l => iterated_polynomial_derivative 𝔇 Q i l.length (iterated_polynomial_transform_1 𝔇 Q P₀ l)

def conjugate_polynomial_height (τ : ℂ ≃+* ℂ) (P : Fin m → MvPolynomial σ ℂ) : ℝ := ∑ b, conjugate_polynomial_size τ (P b)

theorem differential_system_aeval_rule (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = eval_polynomial_family x φ (Q i a)) (i : σ) (n : ℕ) (P : Fin m → MvPolynomial σ ℂ) :
    eval_polynomial_family x φ (iterated_polynomial_derivative 𝔇 Q i n P) = δ i (eval_polynomial_family x φ P) - ((n : R) * aeval x (pderiv i 𝔇)) * eval_polynomial_family x φ P := by
  have hD : ∀ j, δ i (x j) = if j = i then aeval x 𝔇 else 0 := by
    intro j; split_ifs with h
    · subst h; exact hxi j
    · exact hxl i j h
  have hc := derivation_aeval_single x (δ i) i (aeval x 𝔇) hD
  have h1 : δ i (eval_polynomial_family x φ P) = ∑ b, aeval x (pderiv i (P b) * 𝔇) * φ b + ∑ b, aeval x (∑ a, P a * Q i a b) * φ b := by
    have e1 : δ i (eval_polynomial_family x φ P) = ∑ b, (aeval x (P b) * eval_polynomial_family x φ (Q i b) + φ b * (aeval x (pderiv i (P b)) * aeval x 𝔇)) := by
      unfold eval_polynomial_family
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, hQ]
      rfl
    rw [e1, Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    · unfold eval_polynomial_family
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
  have h2 : ((n : R) * aeval x (pderiv i 𝔇)) * eval_polynomial_family x φ P = ∑ b, aeval x (n • (pderiv i 𝔇 * P b)) * φ b := by
    unfold eval_polynomial_family
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_nsmul, map_mul, nsmul_eq_mul]; ring
  rw [h1, h2]
  unfold eval_polynomial_family iterated_polynomial_derivative
  simp only [map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem derivation_eval_formula (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = eval_polynomial_family x φ (Q i a)) (P₀ : Fin m → MvPolynomial σ ℂ) (l : List σ) :
    eval_polynomial_family x φ (iterated_polynomial_transform_1 𝔇 Q P₀ l) = iterated_twisted_derivation x δ 𝔇 l (eval_polynomial_family x φ P₀) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [iterated_polynomial_transform_1, differential_system_aeval_rule x δ 𝔇 φ Q hxi hxl hQ, ih]
    simp only [iterated_twisted_derivation, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl

theorem iterated_system_complexity_bound (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (h_ne_23 : complex_polynomial_complexity_bound 𝔇 0 (d + 1)) (h_loc_6632 : ∀ i a b, complex_polynomial_complexity_bound (Q i a b) (κ b) (κ a + d)) (i : σ) (n N : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, complex_polynomial_complexity_bound (P b) (κ b) N) (b : Fin m) :
    complex_polynomial_complexity_bound (iterated_polynomial_derivative 𝔇 Q i n P b) (κ b) (N + d) := by
  unfold iterated_polynomial_derivative
  refine polynomial_complexity_sub (polynomial_complexity_add ?_ ?_) ?_
  · exact polynomial_complexity_mono (polynomial_complexity_mul (complexity_pderiv i (hP b)) h_ne_23) (fun s hs => by omega)
  · exact polynomial_complexity_sum _ _ fun a _ => polynomial_complexity_mono (polynomial_complexity_mul (hP a) (h_loc_6632 i a b)) (fun s hs => by omega)
  · exact polynomial_complexity_nsmul n (polynomial_complexity_mono (polynomial_complexity_mul (complexity_pderiv i h_ne_23) (hP b)) (fun s hs => by omega))

theorem iterated_polynomial_degree_bound (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (h_ne_23 : complex_polynomial_complexity_bound 𝔇 0 (d + 1)) (h_loc_6632 : ∀ i a b, complex_polynomial_complexity_bound (Q i a b) (κ b) (κ a + d)) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, complex_polynomial_complexity_bound (P₀ b) (κ b) k) (l : List σ) (b : Fin m) :
    complex_polynomial_complexity_bound (iterated_polynomial_transform_1 𝔇 Q P₀ l b) (κ b) (k + l.length * d) := by
  induction l generalizing b with
  | nil => simpa [iterated_polynomial_transform_1] using h0 b
  | cons i l ih =>
    have e : k + (i :: l).length * d = k + l.length * d + d := by rw [List.length_cons]; ring
    rw [e]
    exact iterated_system_complexity_bound 𝔇 Q κ d h_ne_23 h_loc_6632 i _ _ _ ih b

theorem iterated_derivative_coefficients (S : Subring ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (h_ne_23 : coefficients_in_subring S 𝔇) (hQ : ∀ i a b, coefficients_in_subring S (Q i a b)) (P₀ : Fin m → MvPolynomial σ ℂ)
    (h0 : ∀ b, coefficients_in_subring S (P₀ b)) (l : List σ) (b : Fin m) : coefficients_in_subring S (iterated_polynomial_transform_1 𝔇 Q P₀ l b) := by
  induction l generalizing b with
  | nil => exact h0 b
  | cons i l ih =>
    exact coefficients_in_subring_sub (coefficients_in_subring_add_1 (coefficients_in_subring_mul (coefficients_in_subring_pderiv i (ih b)) h_ne_23)
      (coefficients_in_subring_sum _ _ fun a _ => coefficients_in_subring_mul (ih a) (hQ i a b))) (coefficients_in_subring_nsmul _ (coefficients_in_subring_mul (coefficients_in_subring_pderiv i h_ne_23) (ih b)))

theorem iterated_system_conjugate_bound (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (h_ne_23 : complex_polynomial_complexity_bound 𝔇 0 (d + 1)) (hA : conjugate_polynomial_size τ 𝔇 ≤ A) (i : σ) (hL : ∀ a, ∑ b, conjugate_polynomial_size τ (Q i a b) ≤ L)
    (n N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, complex_polynomial_complexity_bound (P b) (κ b) N) :
    conjugate_polynomial_height τ (iterated_polynomial_derivative 𝔇 Q i n P) ≤ (N * A + L + n * ((d + 1) * A)) * conjugate_polynomial_height τ P := by
  have exists_weighted_homogeneous_monic_relation : ∀ b, ∀ μ ∈ (P b).support, μ.degree ≤ N := fun b μ hμ => by have := hP b μ hμ; omega
  have h_le_442 : ∀ μ ∈ 𝔇.support, μ.degree ≤ d + 1 := fun μ hμ => by have := h_ne_23 μ hμ; omega
  have h_ne_zero_861 : 0 ≤ A := (conjugate_polynomial_size_nonneg τ 𝔇).trans hA
  have hpd : conjugate_polynomial_size τ (pderiv i 𝔇) ≤ (d + 1) * A := by
    refine (conjugate_size_pderiv_le τ i 𝔇 (d + 1) h_le_442).trans ?_
    push_cast; exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hb : ∀ b, conjugate_polynomial_size τ (iterated_polynomial_derivative 𝔇 Q i n P b) ≤
      (N * A + n * ((d + 1) * A)) * conjugate_polynomial_size τ (P b) + ∑ a, conjugate_polynomial_size τ (P a) * conjugate_polynomial_size τ (Q i a b) := by
    intro b
    unfold iterated_polynomial_derivative
    have t1 : conjugate_polynomial_size τ (pderiv i (P b) * 𝔇) ≤ N * conjugate_polynomial_size τ (P b) * A :=
      (conjugate_size_mul_le τ _ _).trans (mul_le_mul (conjugate_size_pderiv_le τ i (P b) N (exists_weighted_homogeneous_monic_relation b)) hA (conjugate_polynomial_size_nonneg τ 𝔇)
        (mul_nonneg (Nat.cast_nonneg _) (conjugate_polynomial_size_nonneg τ _)))
    have t2 : conjugate_polynomial_size τ (∑ a, P a * Q i a b) ≤ ∑ a, conjugate_polynomial_size τ (P a) * conjugate_polynomial_size τ (Q i a b) :=
      (conjugate_size_sum_le τ _ _).trans (Finset.sum_le_sum fun a _ => conjugate_size_mul_le τ _ _)
    have matrix_submodule_bound_combined : conjugate_polynomial_size τ (n • (pderiv i 𝔇 * P b)) ≤ n * ((d + 1) * A * conjugate_polynomial_size τ (P b)) :=
      (conjugate_size_nsmul_le τ n _).trans (mul_le_mul_of_nonneg_left ((conjugate_size_mul_le τ _ _).trans
        (mul_le_mul_of_nonneg_right hpd (conjugate_polynomial_size_nonneg τ _))) (Nat.cast_nonneg n))
    have integral_base_of_positive_level := conjugate_size_sub_le τ (pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b) (n • (pderiv i 𝔇 * P b))
    have valuation_of_lie_reduction_1 := conjugate_size_add_le τ (pderiv i (P b) * 𝔇) (∑ a, P a * Q i a b)
    calc _ ≤ N * conjugate_polynomial_size τ (P b) * A + ∑ a, conjugate_polynomial_size τ (P a) * conjugate_polynomial_size τ (Q i a b) + n * ((d + 1) * A * conjugate_polynomial_size τ (P b)) := by
          linarith
      _ = _ := by ring
  unfold conjugate_polynomial_height
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have : ∑ a, ∑ b, conjugate_polynomial_size τ (P a) * conjugate_polynomial_size τ (Q i a b) ≤ L * ∑ a, conjugate_polynomial_size τ (P a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL a) (conjugate_polynomial_size_nonneg τ _)
  nlinarith [this]

theorem iterated_derivative_size_bound (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (h_ne_23 : complex_polynomial_complexity_bound 𝔇 0 (d + 1)) (h_loc_6632 : ∀ i a b, complex_polynomial_complexity_bound (Q i a b) (κ b) (κ a + d))
    (hA : conjugate_polynomial_size τ 𝔇 ≤ A) (hL : ∀ i a, ∑ b, conjugate_polynomial_size τ (Q i a b) ≤ L) (h_lt_325 : 0 ≤ L) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, complex_polynomial_complexity_bound (P₀ b) (κ b) k) (l : List σ) :
    conjugate_polynomial_height τ (iterated_polynomial_transform_1 𝔇 Q P₀ l) ≤ (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * conjugate_polynomial_height τ P₀ := by
  have h_ne_zero_861 : 0 ≤ A := (conjugate_polynomial_size_nonneg τ 𝔇).trans hA
  have h_ne_zero_1056 : 0 ≤ (2 * d + 1) * A + 1 := by positivity
  induction l with
  | nil => simp [iterated_polynomial_transform_1]
  | cons i l ih =>
    have hs := iterated_system_conjugate_bound τ 𝔇 Q κ d A L h_ne_23 hA i (hL i) l.length (k + l.length * d) (iterated_polynomial_transform_1 𝔇 Q P₀ l)
      (iterated_polynomial_degree_bound 𝔇 Q κ d h_ne_23 h_loc_6632 k P₀ h0 l)
    have form_nonneg_of_mem : 0 ≤ conjugate_polynomial_height τ (iterated_polynomial_transform_1 𝔇 Q P₀ l) := Finset.sum_nonneg fun _ _ => conjugate_polynomial_size_nonneg τ _
    have hr0 : 0 ≤ conjugate_polynomial_height τ P₀ := Finset.sum_nonneg fun _ _ => conjugate_polynomial_size_nonneg τ _
    have hf : ((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A) ≤
        ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) := by
      have key : ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) - (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A))
          = 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by push_cast; ring
      have : 0 ≤ 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by positivity
      linarith
    have ten_101 : (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length ≤
        (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_1056) _
    simp only [iterated_polynomial_transform_1, List.length_cons]
    push_cast
    calc conjugate_polynomial_height τ (iterated_polynomial_derivative 𝔇 Q i l.length (iterated_polynomial_transform_1 𝔇 Q P₀ l))
        ≤ (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A)) * conjugate_polynomial_height τ (iterated_polynomial_transform_1 𝔇 Q P₀ l) := hs
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * conjugate_polynomial_height τ P₀) :=
          mul_le_mul hf ih form_nonneg_of_mem (by positivity)
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length * conjugate_polynomial_height τ P₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ten_101 hr0) (by positivity)
      _ = _ := by ring

theorem aeval_monomial_mul (x : σ → R) (μ : σ →₀ ℕ) (c : ℂ) (r : R) :
    aeval x (monomial μ c) * r = c • (aeval x (monomial μ (1 : ℂ)) * r) := by
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, Algebra.smul_def, mul_assoc]

theorem plane_curve_data_of_coefficients (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (K : Set ℂ) (hSK : ∀ c ∈ S, c ∈ K)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, complex_polynomial_complexity_bound (P b) (κ b) N) (hS : ∀ b, coefficients_in_subring S (P b)) :
    PlaneCurveParametrizationData x φ κ K N (eval_polynomial_family x φ P) := by
  unfold PlaneCurveParametrizationData eval_polynomial_family
  refine AddSubmonoid.sum_mem _ fun b _ => ?_
  rw [(P b).as_sum, map_sum, Finset.sum_mul]
  refine AddSubmonoid.sum_mem _ fun μ hμ => AddSubmonoid.subset_closure
    ⟨(P b).coeff μ, hSK _ (hS b μ), aeval x (monomial μ (1 : ℂ)) * φ b, ⟨b, μ, hP b μ hμ, rfl⟩, aeval_monomial_mul x μ _ _⟩

theorem exists_bounded_polynomial_family_2 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (N : ℕ) (r : R)
    (h : PlaneCurveParametrizationData x φ κ (S : Set ℂ) N r) :
    ∃ P : Fin m → MvPolynomial σ ℂ, r = eval_polynomial_family x φ P ∧ (∀ b, complex_polynomial_complexity_bound (P b) (κ b) N) ∧ ∀ b, coefficients_in_subring S (P b) := by
  unfold PlaneCurveParametrizationData at h
  induction h using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨c, hc, g, ⟨a, μ, hμ, rfl⟩, rfl⟩ := hu
    refine ⟨Pi.single a (monomial μ c), ?_, ?_, ?_⟩
    · unfold eval_polynomial_family
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
      exact (aeval_monomial_mul x μ c (φ a)).symm
    · intro b
      by_cases hb : b = a
      · subst hb
        intro ν hν
        rw [Pi.single_eq_same] at hν
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
        exact hμ
      · rw [Pi.single_eq_of_ne hb]; exact polynomial_complexity_zero _ _
    · intro b ν
      by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same, coeff_monomial]
        split_ifs
        · exact hc
        · exact zero_mem S
      · rw [Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem S
  | zero =>
    exact ⟨0, by simp [eval_polynomial_family], fun b => polynomial_complexity_zero _ _, fun b μ => by simp [zero_mem]⟩
  | add u v _ _ hu wed_100 =>
    obtain ⟨P, rfl, hP1, hP2⟩ := hu
    obtain ⟨P', rfl, h_ne_zero_1213, h_le_2622⟩ := wed_100
    refine ⟨P + P', ?_, fun b => polynomial_complexity_add (hP1 b) (h_ne_zero_1213 b), fun b => coefficients_in_subring_add_1 (hP2 b) (h_le_2622 b)⟩
    simp only [eval_polynomial_family, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem plane_curve_evaluation_bound (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (C₀ : ℝ) (hφ : ∀ b, ‖χ (φ b)‖ ≤ Real.exp C₀ * ‖χ ∘ x‖ ^ κ b)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, complex_polynomial_complexity_bound (P b) (κ b) N) :
    ‖χ (eval_polynomial_family x φ P)‖ ≤ Real.exp C₀ * conjugate_polynomial_height τ P * ‖χ ∘ x‖ ^ N := by
  unfold eval_polynomial_family conjugate_polynomial_height
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [map_mul, norm_mul]
  calc ‖χ (aeval x (P b))‖ * ‖χ (φ b)‖ ≤ ‖χ (aeval x (P b))‖ * (Real.exp C₀ * ‖χ ∘ x‖ ^ κ b) :=
        mul_le_mul_of_nonneg_left (hφ b) (norm_nonneg _)
    _ = Real.exp C₀ * (‖χ (aeval x (P b))‖ * ‖χ ∘ x‖ ^ κ b) := by ring
    _ ≤ Real.exp C₀ * (conjugate_polynomial_size τ (P b) * ‖χ ∘ x‖ ^ N) :=
        mul_le_mul_of_nonneg_left (conjugate_aeval_norm_bound x τ χ hχ (P b) (κ b) N (hP b)) (Real.exp_pos _).le
    _ = _ := by ring

end

theorem analytic_polynomial_of_torsion : polynomial_atlas_prime_condition := by
  intro e
  refine ⟨2 * e + 5, ?_⟩
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ h_loc_9833 hY
  obtain ⟨-, -, -, has_deriv_at_radial_eval, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (has_deriv_at_radial_eval i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (has_deriv_at_radial_eval i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = eval_polynomial_family x φ P ∧
      (∀ b, complex_polynomial_complexity_bound (P b) (κ b) (κ a + d)) ∧ ∀ b, coefficients_in_subring quadratic_form_smul_sub (P b) :=
    fun i a => exists_bounded_polynomial_family_2 x φ κ quadratic_form_smul_sub (κ a + d) _ ((hφ a).2 i)
  choose Q hQ h_loc_6632 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M first_period_eq hM using fun i a b => exists_uniform_conjugate_size_bound (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have h_lt_325 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => first_period_eq i a b
  have hL : ∀ τ i a, ∑ b, conjugate_polynomial_size τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => first_period_eq i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => first_period_eq i' a' b) (Finset.mem_univ i)))
  have h_loc_21102 : complex_polynomial_complexity_bound 𝔇 0 (d + 1) := complexity_of_homogeneous 𝔇 (d + 1) hh
  have h_loc_24874 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, conjugate_polynomial_size τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold conjugate_polynomial_size
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (h_loc_9833 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_loc_13737 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := support_card_le_of_complexity 𝔇 (d + 1) h_loc_21102
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have h_finite_53 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (h_loc_9833 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => h_finite_53 z hz
  let local_section_transform_1 : Subring ℂ := K.toSubalgebra.toSubring
  have h_loc_22692 : coefficients_in_subring local_section_transform_1 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem local_section_transform_1
  have h_le_4909 : ∀ i a b, coefficients_in_subring local_section_transform_1 (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem local_section_transform_1
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have h_loc_5497 : eval_polynomial_family x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold eval_polynomial_family
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, complex_polynomial_complexity_bound (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact polynomial_complexity_zero _ _
  have h_loc_19071 : ∀ b, coefficients_in_subring local_section_transform_1 (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem local_section_transform_1
      · exact zero_mem local_section_transform_1
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem local_section_transform_1
  have h_le_1960 := derivation_eval_formula x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [h_loc_5497] at h_le_1960
  have h_monic_45 := iterated_polynomial_degree_bound 𝔇 Q κ d h_loc_21102 h_loc_6632 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← h_le_1960]
    exact plane_curve_data_of_coefficients x φ κ local_section_transform_1 K (fun c hc => hc) _ _ h_monic_45 (iterated_derivative_coefficients local_section_transform_1 𝔇 Q h_loc_22692 h_le_4909 P₀ h_loc_19071 l)
  · intro τ χ hχ
    have hr0 : conjugate_polynomial_height τ P₀ ≤ 1 := by
      unfold conjugate_polynomial_height
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, conjugate_size_zero])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (conjugate_size_monomial_le τ μ 1).trans (by simp)
    have exists_strip_exp_power := iterated_derivative_size_bound τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L h_loc_21102 h_loc_6632 (hA τ) (hL τ) h_lt_325 k P₀ h0 l
    have hb := plane_curve_evaluation_bound x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ h_monic_45
    have h_ne_zero_1056 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg h_loc_24874 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < commutator_invariant_under_normalizer l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h_le_5527 : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (commutator_invariant_under_normalizer l : ℕ) := by
      have := factorial_length_le_pow_mul_factorials l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := exp_product_le_exp_pow e d Y _ hY h_loc_24874 h_loc_13737
    have twisted_real_part_cosine_bound := pow_div_le_exp l.length k (commutator_invariant_under_normalizer l) e _ L (Y ^ (2 * e + 5)) hF h_le_5527 h_ne_zero_1056 h_lt_325 hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (commutator_invariant_under_normalizer l : ℂ))‖ = 1 / (commutator_invariant_under_normalizer l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold frobenius_descent_of_stable
    rw [Algebra.smul_def, map_mul, hχ, ← h_le_1960, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (commutator_invariant_under_normalizer l : ℝ) * ‖χ (eval_polynomial_family x φ (iterated_polynomial_transform_1 𝔇 Q P₀ l))‖
        ≤ 1 / (commutator_invariant_under_normalizer l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exists_strip_exp_power.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / commutator_invariant_under_normalizer l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left twisted_real_part_cosine_bound (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring

end finite_scale_index.IntegralFieldExtensions_4
