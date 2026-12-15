import P.WeightedNormMulLe_M19410
import Q.ArithmeticAction_M31110
import Mathlib

section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section exists_bihomogeneous_coordinates
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem witt_evaluation_submodule_mono : Monotone (witt_evaluation_submodule p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_iff_support_weight_le.2 fun d hd => (mem_iff_support_weight_le.1 hQ d hd).trans hab

theorem algebra_map_mem_witt_evaluation (c : K) : algebraMap K S c ∈ witt_evaluation_submodule p K n x 0 := by
  classical
  refine ⟨C c, mem_iff_support_weight_le.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [finrank_adjoin_le_card_of_galois_labels]
    · exact absurd rfl hd
  · simp

theorem one_mem_witt_evaluation_zero : (1 : S) ∈ witt_evaluation_submodule p K n x 0 := by
  simpa using algebra_map_mem_witt_evaluation p K n x 1

theorem mul_mem_witt_evaluation_submodule {a b : ℝ} {y z : S} (hy : y ∈ witt_evaluation_submodule p K n x a)
    (hz : z ∈ witt_evaluation_submodule p K n x b) :
    y * z ∈ witt_evaluation_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_weight_filtration_add_2 hQ hR, by simp⟩

theorem pow_mem_witt_evaluation_submodule_1 {a : ℝ} {y : S} (hy : y ∈ witt_evaluation_submodule p K n x a) (e : ℕ) :
    y ^ e ∈ witt_evaluation_submodule p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem_witt_evaluation_zero p K n x
  | succ e ih =>
    have h := mul_mem_witt_evaluation_submodule p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem aeval_mem_witt_submodule {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ witt_evaluation_submodule p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ witt_evaluation_submodule p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_evaluation_submodule_mono p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ witt_evaluation_submodule p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_witt_evaluation_zero p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_witt_evaluation_submodule p K n x (pow_mem_witt_evaluation_submodule_1 p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem variable_mem_weight_filtration_const_two (v : RelationTerm fun _ : η => n) :
    (X v : Pol_101 K fun _ : η => n) ∈ weight_filtration_1 p (fun _ : η => n) K 1 (exists_monic_division_degree_bound p v) :=
  mem_iff_support_weight_le.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

theorem bounded_adjoin_generator_2 (l : η) : bounded_adjoin_representation p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, variable_mem_weight_filtration_const_two p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem bounded_adjoin_int_cast (m : ℤ) : bounded_adjoin_representation p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
      zero_div]
  exact algebra_map_mem_witt_evaluation p K n x _

def witt_weight_filtration : MultivariatePolynomial_2.Mri_100 S where
  F z := (witt_evaluation_submodule p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem_witt_evaluation_zero p K n x
  mul := fun ha hb => by
    have h := mul_mem_witt_evaluation_submodule p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem witt_weight_coefficient_condition {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    bounded_adjoin_representation p K n x c a ↔ MultivariatePolynomial_2.witt_coefficient_condition (witt_weight_filtration p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end exists_bihomogeneous_coordinates

theorem witt_evaluation_submodule_laws : polynomial_elimination_condition_70 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨witt_evaluation_submodule_mono p K n x, one_mem_witt_evaluation_zero p K n x, fun a b y z => mul_mem_witt_evaluation_submodule p K n x,
    bounded_adjoin_generator_2 p K n x, bounded_adjoin_int_cast p K n x, fun c a b ha hb => ?_,
        fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (witt_weight_coefficient_condition p K n x hn).1 ha
      have hb' := (witt_weight_coefficient_condition p K n x hn).1 hb
      exact ⟨(witt_weight_coefficient_condition p K n x hn).2 (ha'.add hb'), (witt_weight_coefficient_condition p K n x hn).2 ha'.exi_106⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (witt_weight_coefficient_condition p K n x hn).1 ha
      have hb' := (witt_weight_coefficient_condition p K n x hn).1 hb
      exact (witt_weight_coefficient_condition p K n x hn).2 ((ha'.mul hb').ideal_morphism_transport (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine aeval_mem_witt_submodule p K n x (fun v : RelationTerm fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * exists_monic_division_degree_bound p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : RelationTerm fun _ : η' => n => (c : ℝ) * exists_monic_division_degree_bound p v) d =
          c * finrank_adjoin_le_card_of_galois_labels p 1 d := by
        rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hQ d hd) (Nat.cast_nonneg c)

end w_arith.V.SeparatingFormFamily

end

end

section

namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem iterate_verschiebung_coeff_eq_zero_1 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem iterate_verschiebung_coeff_self (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem mul_iterate_verschiebung (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius),
          Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem iterate_frobenius_coeff_zero_1 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

def restrict_series_degree (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def witt_component (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem restrict_add_witt_component (a : WittVector p S) (j : ℕ) : restrict_series_degree a j + witt_component a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [restrict_series_degree, witt_component, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [restrict_series_degree, witt_component, WittVector.coeff_mk]; split_ifs <;> simp

theorem witt_component_eq_iterate_verschiebung (a : WittVector p S) (j : ℕ) :
    witt_component a j = (⇑WittVector.verschiebung)^[j] ((witt_component a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [witt_component, WittVector.coeff_mk, hi]

theorem coeff_add_iterate_verschiebung (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      restrict_series_degree y j + (⇑WittVector.verschiebung)^[j] ((witt_component y j).shift j + e) := by
    rw [iterate_map_add, ← witt_component_eq_iterate_verschiebung, ← add_assoc, restrict_add_witt_component]
  rw [hsum, WittVector.coeff_add_of_disjoint, iterate_verschiebung_coeff_self,
      WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [restrict_series_degree, witt_component, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (iterate_verschiebung_coeff_eq_zero_1 _ hi)
    · exact Or.inl (by simp [restrict_series_degree, WittVector.coeff_mk, hi])

theorem eval_coeff_zero_congr (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero,
                     WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero,
                       WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero,
                      WittVector.mul_coeff_zero, hp]

theorem witt_eval_coeff_taylor [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (restrict_series_degree θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have prime_bound_le : (witt_component θ j).coeff 0 = 0 := by simp [witt_component, WittVector.coeff_mk, hj]
  have hd : ((witt_component θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, witt_component, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (restrict_series_degree θ j) (witt_component θ j)
  have key : g.eval θ = g.eval (restrict_series_degree θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (restrict_series_degree θ j) + k * witt_component θ j) *
        (witt_component θ j).shift j) := by
    rw [← mul_iterate_verschiebung, ← witt_component_eq_iterate_verschiebung]
    conv_lhs => rw [← restrict_add_witt_component θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (restrict_series_degree θ j) + k * witt_component θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, prime_bound_le, mul_zero, add_zero]
    exact eval_coeff_zero_congr _ (by simp [restrict_series_degree, WittVector.coeff_mk, hj])
  rw [key, coeff_add_iterate_verschiebung, WittVector.mul_coeff_zero,
      iterate_frobenius_coeff_zero_1, hd, hw]

end Witt

def affine_recursive_degree_bound (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * affine_recursive_degree_bound G c j

theorem recursive_degree_bound_mono_1 (G c : ℕ) : Monotone (affine_recursive_degree_bound G c) :=
  monotone_nat_of_le_succ fun j => by
    show affine_recursive_degree_bound G c j ≤ 2 * c + (G + 1) * affine_recursive_degree_bound G c j
    nlinarith [Nat.zero_le (affine_recursive_degree_bound G c j), Nat.zero_le G]

end w_arith.V.SeparatingFormFamily

end

section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Polynomial

variable {S : Type} [CommRing S]

theorem prod_erase_mul_eq_eval {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j)))
      (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring

theorem prod_comp_add_const {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring

theorem scaled_hasse_taylor (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1),
        (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring

theorem coeff_prod_linear {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S)
    (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have h_loc_11380 : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [h_loc_11380] at hη
  have h_ne_zero_699 : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have height_bound_prod : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have exists_root_action_scalar : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, height_bound_prod, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have grading_compatibility_of_conjugation : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, prod_comp_add_const, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, exists_root_action_scalar, grading_compatibility_of_conjugation⟩
  apply mul_left_cancel₀ h_ne_zero_699
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη

theorem modular_matrix_count_bound : weighted_norm_specialization_condition := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => prod_erase_mul_eq_eval Θ ϑ u i
  exact ⟨h1, fun j hj => coeff_prod_linear Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => scaled_hasse_taylor a M ha ϑ (Θ i) (ε i) η (h1 i)⟩

end w_arith.V.SeparatingFormFamily

end

end
