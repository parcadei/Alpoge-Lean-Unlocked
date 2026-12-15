import P.MemWeightFiltrationMono_M23824
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

private theorem exists_smul_of_coeff_frobenius_pow_ne_zero {R σ : Type} [CommRing R] [CharP R p]
    (k : ℕ) (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) :
    ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, (ite_ne_right_iff.1 hm).1.symm⟩

private theorem prime_pow_mul_ratio_eq_one_1 (hn : 0 < n) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← Nat.sub_add_cancel hn, pow_succ, Nat.add_sub_cancel]
  field_simp

private theorem unit_weight_nonneg (I : Mat_100 fun _ : ι => n) : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I :=
  degree_nonneg_of_effective (fun _ => zero_le_one) I

private theorem one_le_scaled_weight_of_ne_zero (hn : 0 < n) {m : Mat_100 fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * finrank_adjoin_le_card_of_galois_labels p 1 m := by
  have hw : 1 ≤ relation_term_weight_2 p m := by
    obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.1 hm
    calc 1 ≤ p ^ v.1.2 * m v := Nat.one_le_iff_ne_zero.2
          (mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) wed_100)
      _ ≤ relation_term_weight_2 p m := by
        rw [relation_term_weight_2, Finsupp.weight_apply, mul_comm]
        exact Finset.single_le_sum (f := fun v ↦ m v • p ^ v.1.2) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.2 wed_100)
  rw [weight_at_one, mul_left_comm, prime_pow_mul_ratio_eq_one_1 hn, mul_one]
  exact_mod_cast hw

private theorem one_le_weight_of_derivative_ne_zero [CharP K p] (hn : 0 < n) (Z : Pol_101 K fun _ : ι => n)
    {J : Mat_100 fun _ : ι => n} (blo_104 : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) :
    1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J := by
  rw [derivation_eq_sum_pderiv_1, map_pow] at h
  obtain ⟨m, rfl⟩ := exists_smul_of_coeff_frobenius_pow_ne_zero (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact blo_104 (smul_zero _)
  have e : finrank_adjoin_le_card_of_galois_labels p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * finrank_adjoin_le_card_of_galois_labels p 1 m := by
    rw [finrank_adjoin_le_card_of_galois_labels, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact one_le_scaled_weight_of_ne_zero hn hm

private theorem eval_mem_weight_filtration_2 {σ : Type} (φ : WittVector p K →+* Pol_101 K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ weight_filtration_1 p (fun _ : ι => n) K 1 0) (x : σ → Pol_101 K fun _ : ι => n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ l, x l ∈ weight_filtration_1 p (fun _ : ι => n) K 1 δ)
    (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [eval₂Hom_monomial]
  have height_bound_prod : ∀ t : Finset σ,
      ∏ i ∈ t, x i ^ s i ∈ weight_filtration_1 p (fun _ : ι => n) K 1 ((∑ i ∈ t, s i : ℕ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hx i) (s i)) ih
  refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (hφ (F.coeff s)) (height_bound_prod s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

private theorem coeff_pow_mem_weight_filtration [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ} (hF : F.totalDegree ≤ c) :
    (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈
      weight_filtration_1 p (fun _ : ι => n) K 1 c := by
  classical
  have hx : ∀ l, WittVector.constantCoeff (exists_universal_support_polynomial p (fun _ : ι => n) K l) ∈
      weight_filtration_1 p (fun _ : ι => n) K 1 ((p : ℝ) / (p : ℝ) ^ n) := fun l ↦ by
    refine mem_iff_support_weight_le.2 fun a ha ↦ ?_
    rw [show WittVector.constantCoeff (exists_universal_support_polynomial p (fun _ : ι => n) K l) =
        (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 from rfl,
      MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
    simp [exists_monic_division_degree_bound, MultivariatePolynomialTheory.relation_term_of_lt]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (Pol_101 K fun _ : ι => n)))) a ∈ weight_filtration_1 p (fun _ : ι => n) K 1 0 :=
    fun a ↦ by
      refine mem_iff_support_weight_le.2 fun m hm ↦ ?_
      rw [RingHom.comp_apply, show ∀ y : WittVector p (Pol_101 K fun _ : ι => n),
          WittVector.constantCoeff y = y.coeff 0 from fun _ ↦ rfl, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq] at hm
      simp [eq_zero_of_mem_support_const hm, weighted_rank_zero]
  have hF' := eval_mem_weight_filtration_2 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine mem_weight_filtration_mono_2 ?_ (pow_mem_weight_filtration_4 hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, prime_pow_mul_ratio_eq_one_1 hn, mul_one]
  exact_mod_cast hF

private theorem mul_mem_mul_weight_filtration {N : Submodule K (Pol_101 K fun _ : ι => n)} {x y : Pol_101 K fun _ : ι => n}
    {γ δ : ℝ} (hx : x ∈ N * weight_filtration_1 p (fun _ : ι => n) K 1 γ)
    (hy : y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * weight_filtration_1 p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ mul_mem_weight_filtration_add_2 ha hb) h

omit [Fact p.Prime] in
private theorem weight_filtration_span_bound {y : Pol_101 K fun _ : ι => n} {γ : ℝ}
    (hy : y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : Pol_101 K fun _ : ι => n)} * weight_filtration_1 p (fun _ : ι => n) K 1 γ := by
  rwa [← Submodule.one_eq_span, one_mul]

variable [Finite ι] {g : Pol_101 K fun _ : ι => n} {c : ℕ}

private theorem derivative_pow_mem_submodule (hg : g ∈ weight_filtration_1 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : Mat_100 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J) :
    ∀ (N k : ℕ) (I : Mat_100 fun _ : ι => n), k ≤ N → finrank_adjoin_le_card_of_galois_labels p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * weight_filtration_1 p (fun _ : ι => n) K 1 (c * k) := by
  classical
  have := Fintype.ofFinite ι
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact weight_filtration_span_bound (mem_weight_filtration_mono_2 (sub_le_self _ (unit_weight_nonneg I))
      (derivative_mem_weight_filtration_2 I (one_mem_weight_filtration_zero_1 le_rfl)))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', derivative_mul_antidiagonal]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 I = finrank_adjoin_le_card_of_galois_labels p 1 q.1 + finrank_adjoin_le_card_of_galois_labels p 1 q.2 := by rw [← hq, support_partial_degree_add]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, degree_zero_1, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
          (ih k I (by omega) hI)
        rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ',
          show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine weight_filtration_span_bound         (mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 hg (derivative_mem_weight_filtration_2 I (pow_mem_weight_filtration_4 hg N))))
        have := unit_weight_nonneg        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      have h1 := hD q.1 h0 hz
      have h2 := unit_weight_nonneg (p := p) q.2
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := by
        refine Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ?_)
        linarith
      have h4 := ih k q.2 (by omega) (by push_cast at hI; linarith)
      rw [show N - k = N + 1 - (k + 1) by omega] at h4
      rw [mul_comm (D p K q.1 g)]
      refine mul_le_mul' le_rfl (mem_weight_filtration_mono_2 ?_) (mul_mem_mul_weight_filtration h4 (derivative_mem_weight_filtration_2 q.1 hg))
      push_cast
      linarith

private theorem derivative_weight_bound (hg : g ∈ weight_filtration_1 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : Mat_100 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J) (a e : ℕ) (b : ℝ)
    {A : Pol_101 K fun _ : ι => n} (hA : A ∈ weight_filtration_1 p (fun _ : ι => n) K 1 b) (I : Mat_100 fun _ : ι => n)
    (hI : finrank_adjoin_le_card_of_galois_labels p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈
      Submodule.span K {g ^ a} * weight_filtration_1 p (fun _ : ι => n) K 1 (b + c * e) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 :=
    Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ((unit_weight_nonneg I).trans_lt hI))
  rw [derivative_mul_antidiagonal]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 I = finrank_adjoin_le_card_of_galois_labels p 1 q.1 + finrank_adjoin_le_card_of_galois_labels p 1 q.2 := by rw [← hq, support_partial_degree_add]
  have h0 := unit_weight_nonneg (p := p) q.2
  have h1 := derivative_pow_mem_submodule hg hD (a + (k + 1)) k q.1 (by omega) (by push_cast at hI; linarith)
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ, ← Set.singleton_mul_singleton,
    ← Submodule.span_mul_span, mul_assoc] at h1
  have h2 := mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy ↦ mul_mem_weight_filtration_add_2
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 hg) hx) hy) h1
  refine mul_le_mul' le_rfl (mem_weight_filtration_mono_2 ?_) (mul_mem_mul_weight_filtration h2 (derivative_mem_weight_filtration_2 q.2 hA))
  push_cast
  linarith

private theorem pow_mul_derivative_weight_bound (hg : g ∈ weight_filtration_1 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : Mat_100 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J)
    (A : Pol_101 K fun _ : ι => n) :
    ∀ (e : ℕ) (I : Mat_100 fun _ : ι => n), finrank_adjoin_le_card_of_galois_labels p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ finrank_adjoin_le_card_of_galois_labels p 1 I ∧
        x = D p K I' (g * A)} * weight_filtration_1 p (fun _ : ι => n) K 1 (c * e) := by
  classical
  have := Fintype.ofFinite ι
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact unit_weight_nonneg I))
  | succ e ih =>
    intro I hI
    have key := derivative_mul_antidiagonal (p := p) I g A
    have hmem : ((0 : Mat_100 fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [degree_zero_1, Module.End.one_apply] at key
    rw [pow_succ, mul_assoc, eq_sub_of_add_eq key.symm, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq ↦ ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span ⟨I, le_rfl, rfl⟩)
        (mem_weight_filtration_mono_2 ?_ (pow_mem_weight_filtration_4 hg e))
      push_cast
      nlinarith
    obtain ⟨eva_108, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 I = finrank_adjoin_le_card_of_galois_labels p 1 q.1 + finrank_adjoin_le_card_of_galois_labels p 1 q.2 := by rw [← hq, support_partial_degree_add]
    have h0 : q.1 ≠ 0 := fun h ↦ eva_108 (Prod.ext h (by rw [← hq, h, zero_add]))
    by_cases hz : D p K q.1 g = 0
    · rw [hz, zero_mul, mul_zero]
      exact Submodule.zero_mem _
    have h1 := hD q.1 h0 hz
    have h4 := ih q.2 (by push_cast at hI; linarith)
    have h5 : Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ finrank_adjoin_le_card_of_galois_labels p 1 q.2 ∧ x = D p K I' (g * A)} ≤
        Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ finrank_adjoin_le_card_of_galois_labels p 1 I ∧ x = D p K I' (g * A)} :=
      Submodule.span_mono fun x ⟨I', hI', hx⟩ ↦ ⟨I', by linarith, hx⟩
    rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = g ^ e * D p K q.2 A * D p K q.1 g by ring]
    refine mul_le_mul' le_rfl (mem_weight_filtration_mono_2 ?_)
      (mul_mem_mul_weight_filtration (mul_le_mul' h5 le_rfl h4) (derivative_mem_weight_filtration_2 q.1 hg))
    push_cast
    linarith

theorem cartier_image_property (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    IntegralPolynomialModel.polynomial_degree_condition_57 p K n := by
  intro ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ weight_filtration_1 p (fun _ : ι => n) K 1 c := coeff_pow_mem_weight_filtration hn F hF
  have hD : ∀ J : Mat_100 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J :=
    fun J blo_104 h ↦ one_le_weight_of_derivative_ne_zero hn _ blo_104 h
  refine ⟨?_, fun a b hA ↦ derivative_weight_bound hg hD a e b hA I hI⟩
  exact_mod_cast pow_mul_derivative_weight_bound hg hD A e I hI

end ExplicitBounds_1.PolynomialDegreeBounds_1
