module
public import P.WeightedNormMulLe_M44174

@[expose] public section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

namespace uniform_ideal_estimate

theorem weighted_eval_mem_filtration {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0) (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have ten_101 : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have h_monic_17 : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add, Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (ten_101 v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (h_monic_17 m))

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem witt_evaluation_submodule_mono : Monotone (witt_evaluation_submodule p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, mem_iff_support_weight_le.2 fun m hm => (mem_iff_support_weight_le.1 hQ m hm).trans hab, rfl⟩

theorem mul_mem_witt_evaluation_submodule {a b : ℝ} {y z : S} (hy : y ∈ witt_evaluation_submodule p K n x a) (hz : z ∈ witt_evaluation_submodule p K n x b) :
    y * z ∈ witt_evaluation_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mul_mem_weight_filtration_add_2 hQ hR, by simp⟩

theorem one_mem_witt_evaluation_zero : (1 : S) ∈ witt_evaluation_submodule p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, mem_iff_support_weight_le.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [finrank_adjoin_le_card_of_galois_labels]
  · exact absurd rfl hm

theorem int_mul_mem_witt_evaluation (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ witt_evaluation_submodule p K n x γ) :
    (m : S) * y ∈ witt_evaluation_submodule p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem witt_matrix_lift_bound (v : RelationTerm fun _ : η => n) : (x v.1.1).coeff v.1.2 ∈ witt_evaluation_submodule p K n x (exists_monic_division_degree_bound p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, mem_iff_support_weight_le.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

theorem aeval_esymm_mem_witt_submodule {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ witt_evaluation_submodule p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with h_le_3292 | h_le_3292
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact h_le_3292)]
    simp
  · have height_bound_prod : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [height_bound_prod, hcard, Nat.sub_sub_self h_le_3292] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have qua_113 : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [qua_113]
    have wed_100 : (x l).coeff 0 ∈ witt_evaluation_submodule p K n x ((p : ℝ) / p ^ n) := by
      simpa [exists_monic_division_degree_bound] using witt_matrix_lift_bound (K := K) x (⟨(l, 0), hn⟩ : RelationTerm fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using wed_100
    · simpa using neg_mem wed_100

theorem sum_pow_mem_witt_evaluation_submodule {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ witt_evaluation_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      witt_evaluation_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := int_mul_mem_witt_evaluation x (N : ℤ) (one_mem_witt_evaluation_zero (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := int_mul_mem_witt_evaluation x ((-1) ^ (a + 1) * a) (aeval_esymm_mem_witt_submodule (K := K) x e hn he ha)
        push_cast at h
        refine witt_evaluation_submodule_mono (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, nor_101⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have h_le_6513 : 0 < c.1 ∧ c.1 < a := by simpa using nor_101
        have h := int_mul_mem_witt_evaluation x ((-1) ^ c.1)
          (mul_mem_witt_evaluation_submodule x (aeval_esymm_mem_witt_submodule (K := K) x e hn he h_le_6513.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine witt_evaluation_submodule_mono (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a

variable (K n) in
def bounded_coordinate_submodule_1 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ witt_evaluation_submodule p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

theorem bounded_coordinate_submodule_mono {N : ℕ} (e : Fin N → S) : Monotone (bounded_coordinate_submodule_1 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, witt_evaluation_submodule_mono x (by linarith) hs, rfl⟩

theorem one_mem_bounded_coordinate_submodule {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ bounded_coordinate_submodule_1 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using one_mem_witt_evaluation_zero (K := K) (n := n) x, by funext i; simp⟩

theorem mul_mem_bounded_coordinate_submodule {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ bounded_coordinate_submodule_1 K n x e a) (hg : g ∈ bounded_coordinate_submodule_1 K n x e b) : f * g ∈ bounded_coordinate_submodule_1 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold bounded_coordinate_submodule_1 at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, witt_evaluation_submodule_mono x (le_of_eq ?_) (mul_mem_witt_evaluation_submodule x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

theorem sum_mem_witt_evaluation_submodule {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ bounded_coordinate_submodule_1 K n x e γ) : ∑ i, f i ∈ witt_evaluation_submodule p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : bounded_coordinate_submodule_1 K n x e γ ≤ (witt_evaluation_submodule p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := mul_mem_witt_evaluation_submodule x hs (sum_pow_mem_witt_evaluation_submodule (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ witt_evaluation_submodule p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h

end

end uniform_ideal_estimate

open uniform_ideal_estimate in
theorem prime_field_polynomial_bound : sum_mem_witt_submodule_of_const_base_change := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sum_mem_witt_evaluation_submodule x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine weighted_eval_mem_filtration (bounded_coordinate_submodule_1 K n x e) (bounded_coordinate_submodule_mono x e) (one_mem_bounded_coordinate_submodule x e)
    (fun a b f g => mul_mem_bounded_coordinate_submodule x e) (fun v => (1 : Option η → ℝ) v.1.1 * exists_monic_division_degree_bound p v) _ ?_ Q k
    fun m hm => mem_iff_support_weight_le.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, witt_evaluation_submodule_mono x (le_of_eq (by simp [exists_monic_division_degree_bound]))
        (one_mem_witt_evaluation_zero (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [exists_monic_division_degree_bound] using witt_matrix_lift_bound (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end w_arith.V.SeparatingFormFamily
