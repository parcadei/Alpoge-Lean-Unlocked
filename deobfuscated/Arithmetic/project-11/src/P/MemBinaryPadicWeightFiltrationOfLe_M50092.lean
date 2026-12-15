import P.MemIffSupportWeightLe_M28137
import P.DisjointAverageNormDistBounds_M58801
import P.TruncateEqIffCoeffEq_M14500

noncomputable section

namespace ExplicitBounds_1.PolynomialElimination_2

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem weighted_degree_eq_sum (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem mem_binary_padic_weight_filtration_of_le {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) :
    Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem mem_weight_filtration_mono_2 {x y : ℝ} (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y :=
  fun _ hQ => mem_binary_padic_weight_filtration_of_le hQ h

theorem one_mem_weight_filtration_zero_1 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

theorem weight_mul_le (x y : ℝ) :
    weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y ≤ weight_filtration_1 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weight_filtration_add_2 ha hb

theorem fin_prod_mem_weight_filtration_mul {α : Type} (S : Finset α) (f : α → Pol_101 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weight_filtration_add_2 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_mul_weight_filtration_mono (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P : Pol_101 K dep}
    (hP : P ∈ M * weight_filtration_1 p dep K ω x) (h : x ≤ y) : P ∈ M * weight_filtration_1 p dep K ω y :=
  mul_le_mul' le_rfl (mem_weight_filtration_mono_2 h) hP

theorem mem_mul_weight_filtration_zero (M : Submodule K (Pol_101 K dep)) {P : Pol_101 K dep} (hP : P ∈ M) :
    P ∈ M * weight_filtration_1 p dep K ω 0 :=
  mul_one P ▸ Submodule.mul_mem_mul hP one_mem_weight_filtration_zero_1

theorem mul_mem_mul_weight_filtration_1 (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ M * weight_filtration_1 p dep K ω x) (hQ : Q ∈ weight_filtration_1 p dep K ω y) :
    P * Q ∈ M * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_le_mul' le_rfl (weight_mul_le x y) h1

theorem mul_mem_weight_filtration_product (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ weight_filtration_1 p dep K ω x) (hQ : Q ∈ M * weight_filtration_1 p dep K ω y) :
    P * Q ∈ M * weight_filtration_1 p dep K ω (y + x) := by
  rw [mul_comm P Q]
  exact mul_mem_mul_weight_filtration_1 M hQ hP

theorem weight_filtration_mul (A B : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ A * weight_filtration_1 p dep K ω x) (hQ : Q ∈ B * weight_filtration_1 p dep K ω y) :
    P * Q ∈ (A * B) * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_filtration_1 p dep K ω x * (B * weight_filtration_1 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_le_mul' le_rfl (weight_mul_le x y) h1

theorem uniform_bound_of_component_bounds {α : Type} (M : Submodule K (Pol_101 K dep))
    (A : α → Submodule K (Pol_101 K dep)) (y : α → Pol_101 K dep) {a b c e β : ℝ} (h_le_1699 : e + a ≤ β)
    (h_loc_2926 : b ≤ β) (h_le_7790 : c ≤ β) (hA : ∀ i, A i ≤ weight_filtration_1 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_filtration_1 p dep K ω a ⊔ M * weight_filtration_1 p dep K ω b)
    (hc : ∀ i, y i ∈ weight_filtration_1 p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_filtration_1 p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_filtration_1 p dep K ω (S.card * a) ⊔
        M * weight_filtration_1 p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Submodule.one_le.2 one_mem_weight_filtration_zero_1,
      Submodule.mem_sup_left (mem_mul_weight_filtration_zero 1 (Submodule.one_le.1 le_rfl))⟩
  | insert j S hj ih =>
    obtain ⟨h_arg_9163, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨(mul_le_mul' (hA j) h_arg_9163).trans ((weight_mul_le _ _).trans (mem_weight_filtration_mono_2 ?_)), ?_⟩
    · push_cast
      linarith
    obtain ⟨x1, hx1, deformed_anticommutator, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, h_loc_7969⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_1148 : x1 ∈ weight_filtration_1 p dep K ω (S.card * e + S.card * a) :=
      (mul_le_mul' h_arg_9163 le_rfl).trans (weight_mul_le _ _) hx1
    have e1 : y j * (x1 + deformed_anticommutator) = mixed_anticommutator_eq_scaled_delta * x1 + y2 * x1 + y j * deformed_anticommutator := by rw [← h_loc_7969]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_filtration_mono _ (weight_filtration_mul _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_filtration_mono _ (mul_mem_mul_weight_filtration_1 M hy2 h_mem_1148)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_1699 hn])
    · exact mem_mul_weight_filtration_mono _ (mul_mem_weight_filtration_product M (hc j) hx2) (by push_cast; nlinarith)

private theorem aeval_binary_monomial (U : Fin 2 → Pol_101 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Algebra.smul_def]

private theorem support_degree_le_product {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  omega

private theorem pow_sub_pow_mem_weight_filtration (M : Submodule K (Pol_101 K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : Pol_101 K dep}
    (hu : u ∈ weight_filtration_1 p dep K ω e) (hu' : u' ∈ weight_filtration_1 p dep K ω e) (hd : u - u' ∈ M * weight_filtration_1 p dep K ω 0)
    (n : ℕ) : u ^ n - u' ^ n ∈ M * weight_filtration_1 p dep K ω (n * e) := by
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ weight_filtration_1 p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i hi => mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hu i) (pow_mem_weight_filtration_4 hu' _)) ?_
    have h1 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i + (n - 1 - i) ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  rw [← geom_sum₂_mul, mul_comm _ (u - u')]
  simpa using mul_mem_mul_weight_filtration_1 M hd hs

theorem aeval_mem_weight_filtration_1 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → Pol_101 K dep)
    (hU : ∀ i, U i ∈ weight_filtration_1 p dep K ω e) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h ∈ weight_filtration_1 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_binary_monomial]
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hU 0) _) (pow_mem_weight_filtration_4 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_le_product hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem weight_filtration_congr (M : Submodule K (Pol_101 K dep)) {e : ℝ} (he : 0 ≤ e)
    (U U' : Fin 2 → Pol_101 K dep) (hU : ∀ i, U i ∈ weight_filtration_1 p dep K ω e) (hU' : ∀ i, U' i ∈ weight_filtration_1 p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * weight_filtration_1 p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h - aeval U' h ∈ M * weight_filtration_1 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_binary_monomial, aeval_binary_monomial, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [show U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) by ring]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_le_product hh hs
  refine add_mem (mem_mul_weight_filtration_mono M (mul_mem_mul_weight_filtration_1 M
      (pow_sub_pow_mem_weight_filtration M he (hU 0) (hU' 0) (hd 0) _) (pow_mem_weight_filtration_4 (hU 1) _)) ?_)
    (mem_mul_weight_filtration_mono M (mul_mem_weight_filtration_product M (pow_mem_weight_filtration_4 (hU' 0) _)
      (pow_sub_pow_mem_weight_filtration M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem map_homogeneous_mem_weight_filtration {σ : Type} (φ : MvPolynomial σ K →ₐ[K] Pol_101 K dep) {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ weight_filtration_1 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : φ f ∈ weight_filtration_1 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ a.support, (a i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at h1
    exact_mod_cast h1
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← exists_weighted_homogeneous_monic_relation, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (fin_prod_mem_weight_filtration_mul _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_weight_filtration_4 (hX i) _)

private theorem lifted_variable_mem_weight_filtration_one {l : ι} (hl : 1 ≤ dep l) : disjoint_average_norm_dist_bounds p dep K (X l) ∈ weight_filtration_1 p dep K 1 1 := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hl, X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single,
    nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, MultivariatePolynomialTheory.relation_term_of_lt, Pi.one_apply, one_mul, hk, Nat.add_sub_cancel, Nat.cast_pow,
    zero_add, pow_one]
  field_simp
  exact (pow_succ (p : ℝ) k).ge

theorem average_mem_weight_filtration (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : disjoint_average_norm_dist_bounds p dep K f ∈ weight_filtration_1 p dep K 1 δ := by
  simpa using map_homogeneous_mem_weight_filtration (disjoint_average_norm_dist_bounds p dep K) (fun l => lifted_variable_mem_weight_filtration_one (h0 l)) hf

end ExplicitBounds_1.PolynomialElimination_2

end
