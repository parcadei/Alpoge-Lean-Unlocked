import P.MappedPolynomialMemWittRelationSpan_M63488
import P.WeightSingle_M81211

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

namespace PolynomialComposition_1

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem weighted_degree_eq_sum (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem mem_binary_padic_weight_filtration_of_le {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) : Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem one_mem_weight_filtration_zero_1 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

theorem weight_mul_le (x y : ℝ) : weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y ≤ weight_filtration_1 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weight_filtration_add_2 ha hb

theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (Pol_101 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : Pol_101 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mem_weight_filtration_mono_2 {x y : ℝ} (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y := fun _ hQ => mem_binary_padic_weight_filtration_of_le hQ h

theorem mul_mem_mul_weight_filtration_1 (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ M * weight_filtration_1 p dep K ω x) (hQ : Q ∈ weight_filtration_1 p dep K ω y) : P * Q ∈ M * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_mul_of_le_of_le le_rfl (weight_mul_le x y) h1

theorem mul_mem_weight_filtration_product (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ weight_filtration_1 p dep K ω x) (hQ : Q ∈ M * weight_filtration_1 p dep K ω y) : P * Q ∈ M * weight_filtration_1 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_weight_filtration_1 M hQ hP

theorem weight_filtration_mul (A B : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ A * weight_filtration_1 p dep K ω x) (hQ : Q ∈ B * weight_filtration_1 p dep K ω y) : P * Q ∈ (A * B) * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_filtration_1 p dep K ω x * (B * weight_filtration_1 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_mul_of_le_of_le le_rfl (weight_mul_le x y) h1

theorem mem_mul_weight_filtration_mono (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P : Pol_101 K dep} (hP : P ∈ M * weight_filtration_1 p dep K ω x) (h : x ≤ y) :
    P ∈ M * weight_filtration_1 p dep K ω y :=
  mem_mul_of_le_of_le le_rfl (mem_weight_filtration_mono_2 h) hP

theorem mem_mul_weight_filtration_zero (M : Submodule K (Pol_101 K dep)) {P : Pol_101 K dep} (hP : P ∈ M) : P ∈ M * weight_filtration_1 p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (one_mem_weight_filtration_zero_1 (p := p) (ω := ω))

theorem fin_prod_mem_weight_filtration_mul {α : Type} (S : Finset α) (f : α → Pol_101 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weight_filtration_add_2 (h j (Finset.mem_insert_self _ _)) (ih fun i enlarged_index_coordinate_polynomial => h i (Finset.mem_insert_of_mem enlarged_index_coordinate_polynomial))

end gen

section exists_field_endomorphism_of_stable_prime
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem uniform_bound_of_component_bounds {α : Type} [DecidableEq α] (M : Submodule K (Pol_101 K dep)) (A : α → Submodule K (Pol_101 K dep))
    (y : α → Pol_101 K dep) {a b c e β : ℝ} (h_le_1699 : e + a ≤ β) (h_loc_2926 : b ≤ β) (h_le_7790 : c ≤ β)
    (hA : ∀ i, A i ≤ weight_filtration_1 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_filtration_1 p dep K ω a ⊔ M * weight_filtration_1 p dep K ω b) (hc : ∀ i, y i ∈ weight_filtration_1 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_filtration_1 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_filtration_1 p dep K ω (S.card * a) ⊔ M * weight_filtration_1 p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weight_filtration_zero_1
    · have h1 : (1 : Pol_101 K dep) ∈ (1 : Submodule K (Pol_101 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_weight_filtration_zero_1 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨h_arg_9163, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (hA j hx) (h_arg_9163 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, deformed_anticommutator, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, h_loc_7969⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_1148 : x1 ∈ weight_filtration_1 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v wed_100 => mul_mem_weight_filtration_add_2 (h_arg_9163 hu) wed_100) hx1
    have e1 : y j * (x1 + deformed_anticommutator) = mixed_anticommutator_eq_scaled_delta * x1 + y2 * x1 + y j * deformed_anticommutator := by rw [← h_loc_7969]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_filtration_mono _ (weight_filtration_mul _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_filtration_mono _ (mul_mem_mul_weight_filtration_1 M hy2 h_mem_1148) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_1699 hn])
    · exact mem_mul_weight_filtration_mono _ (mul_mem_weight_filtration_product M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_binary_monomial (U : Fin 2 → Pol_101 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem support_degree_le_product {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aeval_mem_weight_filtration_1 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → Pol_101 K dep) (hU : ∀ i, U i ∈ weight_filtration_1 p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ weight_filtration_1 p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_binary_monomial]
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hU 0) _) (pow_mem_weight_filtration_4 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_le_product hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem pow_sub_pow_mem_weight_filtration (M : Submodule K (Pol_101 K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : Pol_101 K dep}
    (hu : u ∈ weight_filtration_1 p dep K ω e) (hu' : u' ∈ weight_filtration_1 p dep K ω e) (hd : u - u' ∈ M * weight_filtration_1 p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * weight_filtration_1 p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ weight_filtration_1 p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i enlarged_index_coordinate_polynomial => mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hu i) (pow_mem_weight_filtration_4 hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 enlarged_index_coordinate_polynomial
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using mul_mem_mul_weight_filtration_1 M hd hs

theorem weight_filtration_congr (M : Submodule K (Pol_101 K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → Pol_101 K dep)
    (hU : ∀ i, U i ∈ weight_filtration_1 p dep K ω e) (hU' : ∀ i, U' i ∈ weight_filtration_1 p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * weight_filtration_1 p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * weight_filtration_1 p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_binary_monomial, aeval_binary_monomial, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_le_product hh hs
  refine add_mem (mem_mul_weight_filtration_mono M (mul_mem_mul_weight_filtration_1 M (pow_sub_pow_mem_weight_filtration M he (hU 0) (hU' 0) (hd 0) _) (pow_mem_weight_filtration_4 (hU 1) _)) ?_)
    (mem_mul_weight_filtration_mono M (mul_mem_weight_filtration_product M (pow_mem_weight_filtration_4 (hU' 0) _) (pow_sub_pow_mem_weight_filtration M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

end exists_field_endomorphism_of_stable_prime

section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem average_mem_weight_filtration {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : disjoint_average_norm_dist_bounds p dep K f ∈ weight_filtration_1 p dep K 1 δ :=
  MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem h0 hf)

theorem pointed_extension_power_series_relation {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem witt_coeff_zero_eq_constant_coeff {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl

theorem eval_witt_variable {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : WittCoordinateLift p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (exists_universal_support_polynomial p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [exists_universal_support_polynomial, WittVector.coeff_mk]
  rw [disjoint_average_norm_dist_bounds, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_variable (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem witt_variable_eval_eq_frobenius {r m : ℕ} (l : IntegralLieBracketBasis r) : disjoint_average_norm_dist_bounds p (block_index r m) K (X l) = (exists_universal_support_polynomial p (block_index r m) K l).coeff 0 ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  show (exists_universal_support_polynomial p (block_index r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]

variable (K) in
def idempotent_equations (r : ℕ) : Fin 2 → MvPolynomial (IntegralLieBracketBasis r) K := ![X IntegralLieBracketBasis.a, X IntegralLieBracketBasis.c - X IntegralLieBracketBasis.a]
variable (K) in
def idempotent_equations_1 (r : ℕ) : Fin 2 → MvPolynomial (IntegralLieBracketBasis r) K := ![X IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * X IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, X IntegralLieBracketBasis.loc_100 ^ r * X IntegralLieBracketBasis.exi_122]

theorem witt_transform_aeval_block {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p K r m) (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) K h) = disjoint_average_norm_dist_bounds p (block_index r m) K (aeval (idempotent_equations_1 K r) h) := by
  have key : (ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p K r m)).comp (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) K) =
      (disjoint_average_norm_dist_bounds p (block_index r m) K).comp (aeval (idempotent_equations_1 K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, eval_witt_variable]
    fin_cases i
    · simp only [binary_witt_lift_2, idempotent_equations_1, Fin.zero_eta, Matrix.cons_val_zero]
      rw [witt_coeff_zero_eq_constant_coeff, map_mul, map_pow, ← witt_coeff_zero_eq_constant_coeff, ← witt_coeff_zero_eq_constant_coeff, map_mul, map_pow, witt_variable_eval_eq_frobenius, witt_variable_eval_eq_frobenius]
      ring
    · simp only [binary_witt_lift_2, idempotent_equations_1, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [witt_coeff_zero_eq_constant_coeff, map_mul, map_pow, ← witt_coeff_zero_eq_constant_coeff, ← witt_coeff_zero_eq_constant_coeff, map_mul, map_pow, witt_variable_eval_eq_frobenius, witt_variable_eval_eq_frobenius]
      ring
  exact DFunLike.congr_fun key h

theorem map_first_coordinate_relation (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (IntegralLieBracketBasis r) K) = idempotent_equations K r 0 - idempotent_equations_1 K r 0 := by
  simp [rel, idempotent_equations, idempotent_equations_1]

theorem map_second_coordinate_relation (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (IntegralLieBracketBasis r) K) = idempotent_equations K r 1 - idempotent_equations_1 K r 1 := by
  simp [rel, idempotent_equations, idempotent_equations_1]
  ring

theorem indexed_coordinate_eq_rename {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    enlarged_index_coordinate_polynomial K d r h i = rename (fun y => (y, i)) (aeval (idempotent_equations K r) h) := by
  rw [pointed_extension_power_series_relation, enlarged_index_coordinate_polynomial]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [idempotent_equations]

theorem is_homogeneous_linear_coordinate {r : ℕ} (j : Fin 2) : (idempotent_equations K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

theorem is_homogeneous_block_coordinate {r : ℕ} (j : Fin 2) : (idempotent_equations_1 K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)

theorem block_polynomial_mem_weight_filtration {r m : ℕ} (j : Fin 2) : disjoint_average_norm_dist_bounds p (block_index r m) K (idempotent_equations K r j) ∈ weight_filtration_1 p (block_index r m) K 1 1 := by
  simpa using average_mem_weight_filtration (p := p) (dep := block_index r m) (fun _ => Nat.le_add_left 1 m) (is_homogeneous_linear_coordinate (K := K) (r := r) j)

theorem block_coordinate_mem_weight_filtration {r m : ℕ} (j : Fin 2) : disjoint_average_norm_dist_bounds p (block_index r m) K (idempotent_equations_1 K r j) ∈ weight_filtration_1 p (block_index r m) K 1 ((r : ℝ) + 1) := by
  simpa using average_mem_weight_filtration (p := p) (dep := block_index r m) (fun _ => Nat.le_add_left 1 m) (is_homogeneous_block_coordinate (K := K) (r := r) j)

end copy

section analytic_growth_bound_of_local_estimates
variable {p : ℕ} [Fact p.Prime]

theorem witt_transform_substitution_sub (hR : mapped_polynomial_mem_witt_relation_span) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations _ r) h) - disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations_1 _ r) h) ∈
      witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k * weight_filtration_1 p (block_index r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [pointed_extension_power_series_relation, pointed_extension_power_series_relation]
  refine weight_filtration_congr _ (by positivity) _ _ (fun i => mem_binary_padic_weight_filtration_of_le (block_polynomial_mem_weight_filtration i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => block_coordinate_mem_weight_filtration i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show idempotent_equations (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r ((fun i => i) ⟨0, by omega⟩) - idempotent_equations_1 _ r ((fun i => i) ⟨0, by omega⟩) =
      idempotent_equations _ r 0 - idempotent_equations_1 _ r 0 from rfl, ← map_first_coordinate_relation]
    exact mem_mul_weight_filtration_zero _ (hR p r m k 2 hk)
  · rw [show idempotent_equations (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r ((fun i => i) ⟨1, by omega⟩) - idempotent_equations_1 _ r ((fun i => i) ⟨1, by omega⟩) =
      idempotent_equations _ r 1 - idempotent_equations_1 _ r 1 from rfl, ← map_second_coordinate_relation, map_add]
    exact mem_mul_weight_filtration_zero _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))

end analytic_growth_bound_of_local_estimates

section polynomial_atlas_of_integral_idempotents
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem polynomial_atlas_of_integral_idempotents {Q : Pol_101 K (block_index r m)} (ω : IntegralLieBracketBasis r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) A) (h2 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122}) A)
    (h3 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling}) B) (h4 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100}) B)
    (h5 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ)) 0) :
    Q ∈ weight_filtration_1 p (block_index r m) K ω (ω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * A + ω IntegralLieBracketBasis.exi_122 * A + ω IntegralLieBracketBasis.exists_bounded_projective_scaling * B + ω IntegralLieBracketBasis.loc_100 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} x + ω IntegralLieBracketBasis.exi_122 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122} x + ω IntegralLieBracketBasis.exists_bounded_projective_scaling * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling} x +
      ω IntegralLieBracketBasis.loc_100 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100} x + (∑ y, ω y) * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (MultivariatePolynomials_1.coefficient_bound_nonneg {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} x)
    have power_growth_estimate_of_le_pow := mul_nonneg (hω IntegralLieBracketBasis.exi_122) (MultivariatePolynomials_1.coefficient_bound_nonneg {IntegralLieBracketBasis.exi_122} x)
    have polynomial_bound_by_sixth_power := mul_nonneg (hω IntegralLieBracketBasis.exists_bounded_projective_scaling) (MultivariatePolynomials_1.coefficient_bound_nonneg {IntegralLieBracketBasis.exists_bounded_projective_scaling} x)
    have eight_mul_sq_le_add_three_cube := mul_nonneg (hω IntegralLieBracketBasis.loc_100) (MultivariatePolynomials_1.coefficient_bound_nonneg {IntegralLieBracketBasis.loc_100} x)
    have mixed_sum_le_cube := mul_nonneg hS (MultivariatePolynomials_1.coefficient_bound_nonneg ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) x)
    by_cases hx : x ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100} : Finset (IntegralLieBracketBasis r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} (IntegralLieBracketBasis.exists_polynomial_circuit_coefficients : IntegralLieBracketBasis r) = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [this] at n1 ⊢; linarith
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122} (IntegralLieBracketBasis.exi_122 : IntegralLieBracketBasis r) = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [this] at power_growth_estimate_of_le_pow ⊢; linarith
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling} (IntegralLieBracketBasis.exists_bounded_projective_scaling : IntegralLieBracketBasis r) = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [this] at polynomial_bound_by_sixth_power ⊢; linarith
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100} (IntegralLieBracketBasis.loc_100 : IntegralLieBracketBasis r) = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [this] at eight_mul_sq_le_add_three_cube ⊢; linarith
    · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) x = 1 := by
        show (if x ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ : Finset (IntegralLieBracketBasis r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at mixed_sum_le_cube ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have e : finrank_adjoin_le_card_of_galois_labels p (fun x => ω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} x + ω IntegralLieBracketBasis.exi_122 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122} x + ω IntegralLieBracketBasis.exists_bounded_projective_scaling * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling} x +
      ω IntegralLieBracketBasis.loc_100 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100} x + (∑ y, ω y) * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) x) a =
      ω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) a + ω IntegralLieBracketBasis.exi_122 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122}) a + ω IntegralLieBracketBasis.exists_bounded_projective_scaling * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling}) a +
      ω IntegralLieBracketBasis.loc_100 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100}) a + (∑ y, ω y) * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ)) a := by
    simp only [weighted_degree_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h1 a ha) (hω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients)
  have mul_106 := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h2 a ha) (hω IntegralLieBracketBasis.exi_122)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h3 a ha) (hω IntegralLieBracketBasis.exists_bounded_projective_scaling)
  have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h4 a ha) (hω IntegralLieBracketBasis.loc_100)
  have connected_invariant_open_comparison := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h5 a ha) hS
  have := adjoint_bound_mono (p := p) hle a
  rw [e] at this
  linarith

end polynomial_atlas_of_integral_idempotents

theorem complexity_sum_le {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (cross_ratios_in_subfield m * (l + s)) + 2 * (cross_ratios_in_subfield m * (l + 2 * s * r)) ≤ cross_ratio_block_bound r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : cross_ratios_in_subfield m * (l + 2 * s * r) ≤ cross_ratios_in_subfield m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (cross_ratios_in_subfield m * (l + s)) + 2 * (cross_ratios_in_subfield m * (l + 2 * s * r))
      ≤ 2 * (cross_ratios_in_subfield m * (l + s)) + 2 * (cross_ratios_in_subfield m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (cross_ratios_in_subfield m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (cross_ratios_in_subfield m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = cross_ratio_block_bound r s l m := by unfold cross_ratio_block_bound; ring

def idempotent_weight_parameter (r s l m : ℕ) (τ : IntegralLieBracketBasis r → ℝ) : ℝ :=
  τ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) + τ IntegralLieBracketBasis.exi_122 * ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) +
    τ IntegralLieBracketBasis.exists_bounded_projective_scaling * ((cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) + τ IntegralLieBracketBasis.loc_100 * ((cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ)

def bounded_presentation_atlas (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : IntegralLieBracketBasis r → ℝ) : Set (Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)) :=
  {Q | Q ∈ (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_degree_map ^ (cross_ratios_in_subfield m * (l - (2 * s + 1)))} ⊔
      witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k) * weight_filtration_1 p (block_index r m) _ 1 (cross_ratio_block_bound r s l m) ∧
    Q ∈ weight_filtration_1 p (block_index r m) _ 1 (cross_ratio_block_bound r s l m) ∧ Q ∈ weight_filtration_1 p (block_index r m) _ τ (idempotent_weight_parameter r s l m τ)}

section h_arg_8285
variable {p : ℕ} [Fact p.Prime]

theorem ordinary_witt_lift_bound (r m : ℕ) (j : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (binary_witt_lift_2 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m j) := by
  have hu : ∀ y : IntegralLieBracketBasis r, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ) 1 m
      (exists_universal_support_polynomial p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) y) := fun y =>
    (witt_coeff_universal_support (n := m + 1) Finset.univ y m).ideal_morphism_transport (by simp)
  fin_cases j
  · exact (((hu IntegralLieBracketBasis.exists_bounded_projective_scaling).pow r).mul (hu IntegralLieBracketBasis.exists_polynomial_circuit_coefficients)).ideal_morphism_transport (by push_cast; ring)
  · exact (((hu IntegralLieBracketBasis.loc_100).pow r).mul (hu IntegralLieBracketBasis.exi_122)).ideal_morphism_transport (by push_cast; ring)

theorem weight_filtration_reduction (h_finite_128 : witt_coordinate_lift_weight_bounds) (h_le_1210 : polynomial_family_condition_7) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : cross_ratio_block_bound r s l m ≤ k) (τ : IntegralLieBracketBasis r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1))}
    (hx : x ∈ perturbed_joint_filtration p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p _ r m) x ∈
      Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (bounded_presentation_atlas p r s l m k τ) *
        weight_filtration_1 p (block_index r m) _ 1 (2 * polynomial_complexity_bound_2 r s l m + ((r : ℝ) + 1) * δ) := by
  have commuting_matrix_polynomial_relation : perturbed_joint_filtration p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (bounded_presentation_atlas p r s l m k τ) *
        weight_filtration_1 p (block_index r m) _ 1 (2 * polynomial_complexity_bound_2 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨WittCoordinateLift, hE, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := h_finite_128 p r s l m P hr hl hp hP
    have hK := h_le_1210 p r s l m k P WittCoordinateLift hr hl hp hk hP hE
    have h_le_3987 := polynomial_atlas_of_integral_idempotents (p := p) 1 (fun _ => zero_le_one) evr_100 blm_100 def_100 par_102 auxiliary_height_bound
    have h_le_8571 := complexity_sum_le s l m hr
    have h_loc_11712 : WittCoordinateLift ∈ bounded_presentation_atlas p r s l m k τ := by
      refine ⟨hK, mem_binary_padic_weight_filtration_of_le h_le_3987 ?_, polynomial_atlas_of_integral_idempotents τ hτ evr_100 blm_100 def_100 par_102 auxiliary_height_bound⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (cross_ratios_in_subfield m * (l + s)) + 2 * (cross_ratios_in_subfield m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (cross_ratio_block_bound r s l m : ℝ) := by
        exact_mod_cast h_le_8571
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : IntegralLieBracketBasis r, idempotent_block_polynomial p _ r m y ∈ weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := fun y => by
      show disjoint_average_norm_dist_bounds p (block_index r m) _ (X y) ∈ _
      simpa using average_mem_weight_filtration (p := p) (dep := block_index r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) y)
    have hab : idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p _ r m IntegralLieBracketBasis.loc_100 ∈ weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (1 + 1) :=
      mul_mem_weight_filtration_add_2 (hX IntegralLieBracketBasis.exists_bounded_projective_scaling) (hX IntegralLieBracketBasis.loc_100)
    have h_loc_10077 := MultivariatePolynomials_1.witt_coefficient_weight_bound (p := p) (dep := block_index r m) (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := binary_witt_lift_2 p _ r m) (ordinary_witt_lift_bound r m) hA
    rw [show (idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p _ r m IntegralLieBracketBasis.loc_100) ^ polynomial_complexity_bound_2 r s l m * WittCoordinateLift *
        ev (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p _ r m) A =
        WittCoordinateLift * ((idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p _ r m IntegralLieBracketBasis.loc_100) ^ polynomial_complexity_bound_2 r s l m *
          ev (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span h_loc_11712) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hab _) h_loc_10077) ?_)
    push_cast; linarith
  exact commuting_matrix_polynomial_relation hx

end h_arg_8285

section weighted_product_bound_2
variable {p : ℕ} [Fact p.Prime]

theorem map_mem_submodule_mul {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

theorem weight_filtration_estimate_1 {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n} {j : ℕ} {x : Pol_101 K fun _ : ι => n}
    (h1 : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 k) (h2 : x ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U j) *
      weight_filtration_1 p (fun _ : ι => n) K 1 k) :
    x ∈ w_arith.null p K n k rr τ γ U (j + 1) := by
  rw [w_arith.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem padic_matrix_level_one (h_arg_13439 : mv_polynomial_expansion) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 x).map (box_slices p _ d r m i).toLinearMap ≤
      weight_filtration_1 p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (h_arg_13439 p d r m k i).2.2 1 x Q hQ

theorem span_mul_weight_filtration (h_arg_13439 : mv_polynomial_expansion) (d r m k : ℕ) (i : Fin d) (S : Set (Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)))
    (a b : ℝ) {x : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)}
    (hx : x ∈ Submodule.span _ S * weight_filtration_1 p (block_index r m) _ 1 a ⊔ witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k * weight_filtration_1 p (block_index r m) _ 1 b) :
    box_slices p _ d r m i x ∈ Submodule.span _ ((box_slices p _ d r m i).toLinearMap '' S) * weight_filtration_1 p (presentation_degree d r m) _ 1 a ⊔
      witt_polynomial_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k * weight_filtration_1 p (presentation_degree d r m) _ 1 b := by
  obtain ⟨u, hu, v, wed_100, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := map_mem_submodule_mul (box_slices p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact mem_mul_of_le_of_le le_rfl (padic_matrix_level_one h_arg_13439 d r m k i a) this
  · exact mem_mul_of_le_of_le (h_arg_13439 p d r m k i).1 (padic_matrix_level_one h_arg_13439 d r m k i b) (map_mem_submodule_mul _ wed_100)

theorem idempotent_power_witt_span (h_arg_13439 : mv_polynomial_expansion) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)}
    (hQ : Q ∈ (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_degree_map ^ G} ⊔ witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k) *
      weight_filtration_1 p (block_index r m) _ 1 x) :
    box_slices p _ d r m i Q ∈ (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (X (IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ G} ⊔
      witt_polynomial_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k) * weight_filtration_1 p (presentation_degree d r m) _ 1 x := by
  refine mem_mul_of_le_of_le ?_ (padic_matrix_level_one h_arg_13439 d r m k i x) (map_mem_submodule_mul (box_slices p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (h_arg_13439 p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, idempotent_block_polynomial, (h_arg_13439 p d r m k i).2.1, rename_X]

theorem lifted_variable_mem_weight_filtration_one (d r m : ℕ) (y : IntegralLieBracketBasis r × Fin d) :
    disjoint_average_norm_dist_bounds p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (X y) ∈ weight_filtration_1 p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
  simpa using average_mem_weight_filtration (p := p) (dep := presentation_degree d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) y)

theorem presentation_weight_filtration_bound {d r s l m κ k : ℕ} (τ : IntegralLieBracketBasis r → ℝ)
    (hk : d * (cross_ratio_block_bound r s l m + cross_ratios_in_subfield m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (presentation_degree d r m))
    (hg : ∀ i, g i ∈ weight_filtration_1 p (presentation_degree d r m) _ 1 (cross_ratio_block_bound r s l m) ∧
      g i ∈ weight_filtration_1 p (presentation_degree d r m) _ (fun x => τ x.1) (idempotent_weight_parameter r s l m τ) ∧
      g i ∈ (Submodule.span _ {disjoint_average_norm_dist_bounds p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (X (IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ (cross_ratios_in_subfield m * (l - (2 * s + 1)))} ⊔
        witt_polynomial_span p _ d r m k) * weight_filtration_1 p (presentation_degree d r m) _ 1 (cross_ratio_block_bound r s l m)) :
    ∏ i, g i ∈ bounded_polynomial_subspace_1 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k τ (recursive_weight_bound d r s l m κ τ) (bilinear_mem_span_of_mem_span d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((cross_ratios_in_subfield m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (cross_ratio_block_bound r s l m : ℝ) := Nat.cast_nonneg _
  have h_loc_23798 : (d : ℝ) * ((cross_ratio_block_bound r s l m : ℝ) + ((cross_ratios_in_subfield m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)
      {disjoint_average_norm_dist_bounds p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (X (IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ (cross_ratios_in_subfield m * (l - (2 * s + 1)))} ≤
      weight_filtration_1 p (presentation_degree d r m) _ 1 ((cross_ratios_in_subfield m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one d r m (IntegralLieBracketBasis.exists_bounded_degree_map, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)
      {disjoint_average_norm_dist_bounds p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (X (IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ (cross_ratios_in_subfield m * (l - (2 * s + 1)))} *
        weight_filtration_1 p (presentation_degree d r m) _ 1 (cross_ratio_block_bound r s l m) ⊔ witt_polynomial_span p _ d r m k * weight_filtration_1 p (presentation_degree d r m) _ 1 (cross_ratio_block_bound r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (uniform_bound_of_component_bounds (witt_polynomial_span p _ d r m k) _ g (β := ((cross_ratios_in_subfield m * (l - (2 * s + 1)) : ℕ) : ℝ) + cross_ratio_block_bound r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, disjoint_average_norm_dist_bounds p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (X (IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ (cross_ratios_in_subfield m * (l - (2 * s + 1))) =
      (∏ i, disjoint_average_norm_dist_bounds p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (X (height_data_reindex r 0, i))) ^ bilinear_mem_span_of_mem_span d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine weight_filtration_estimate_1 (rr := polynomial_presentation_data p _ d r m) (τ := fun x => τ x.1) (γ := recursive_weight_bound d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, disjoint_average_norm_dist_bounds p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (X (height_data_reindex r j, i))) ^ bilinear_mem_span_of_mem_span d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg has_matrix_derivative_at_ratio hG]
  · refine mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, recursive_weight_bound, idempotent_weight_parameter]
    push_cast; ring
  · obtain ⟨u, hu, v, wed_100, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_mul_of_le_of_le ?_ (mem_weight_filtration_mono_2 (by nlinarith [mul_nonneg has_matrix_derivative_at_ratio hG])) hu)
      (mem_mul_of_le_of_le (le_sup_right.trans le_sup_left) (mem_weight_filtration_mono_2 (by linarith)) wed_100)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end weighted_product_bound_2

theorem weighted_complexity_le_half {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (cross_ratio_block_bound r s l m + 2 * polynomial_complexity_bound_2 r s l m + (r + 1) * δ) ≤ pow_mul_unit_identity d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : cross_ratio_block_bound r s l m = 36 * (r ^ 4 * (cross_ratios_in_subfield m * (l + s))) := by unfold cross_ratio_block_bound; ring
  have hg : polynomial_complexity_bound_2 r s l m ≤ r ^ 4 * (cross_ratios_in_subfield m * l) := by
    unfold polynomial_complexity_bound_2
    calc cross_ratios_in_subfield m * ((r - 1) * l - s * r) ≤ cross_ratios_in_subfield m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (cross_ratios_in_subfield m * l) := by ring
      _ ≤ r ^ 4 * (cross_ratios_in_subfield m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (cross_ratios_in_subfield m * l) ≤ r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (cross_ratios_in_subfield m * (l + s)) ≤ r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h_le_5658 : κ + 1 ≤ configuration_permutation_subgroup d κ (d + 1) := by
    unfold configuration_permutation_subgroup
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * configuration_permutation_subgroup d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) h_le_5658)
  have e2 : pow_mul_unit_identity d r s l m κ / 2 = d * (50 * (r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1))) + 50 * r ^ 4 * configuration_permutation_subgroup d κ (d + 1)) := by
    unfold pow_mul_unit_identity
    rw [show 100 * d * r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1))) + 50 * r ^ 4 * configuration_permutation_subgroup d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem shifted_complexity_le {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (cross_ratio_block_bound r s l m + cross_ratios_in_subfield m * (l - (2 * s + 1))) ≤ pow_mul_unit_identity d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : cross_ratio_block_bound r s l m = 36 * (r ^ 4 * (cross_ratios_in_subfield m * (l + s))) := by unfold cross_ratio_block_bound; ring
  have h0 : cross_ratios_in_subfield m * (l - (2 * s + 1)) ≤ r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (cross_ratios_in_subfield m * (l + s)) ≤ r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : pow_mul_unit_identity d r s l m κ = d * (100 * (r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1))) + 100 * (r ^ 4 * configuration_permutation_subgroup d κ (d + 1))) := by
    unfold pow_mul_unit_identity; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

end PolynomialComposition_1

open PolynomialComposition_1 in
theorem polynomial_support_condition_holds_2 : polynomial_weight_filtration_estimate := by
  intro h_le_6544 hR h_arg_13439 h_finite_128 h_le_1210 s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ h_loc_16015 τ hτ
  obtain ⟨rea_104, -, h_arg_13955⟩ := h_le_6544 s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have h_le_8571 : cross_ratio_block_bound r s l m ≤ k := by omega
  have val_151 : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have bounded_field_representation_one : disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations _ r) h) ∈
      Submodule.span _ (bounded_presentation_atlas p r s l m k τ) * weight_filtration_1 p (block_index r m) _ 1 (2 * polynomial_complexity_bound_2 r s l m + ((r : ℝ) + 1) * δ) ⊔
        witt_relation_span p _ r m k * weight_filtration_1 p (block_index r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := weight_filtration_reduction h_finite_128 h_le_1210 hr hl hrp h_le_8571 τ hτ δ h_loc_16015
    rw [witt_transform_aeval_block] at hE
    rw [← sub_add_cancel (disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations _ r) h)) (disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations_1 _ r) h))]
    exact add_mem (Submodule.mem_sup_right (witt_transform_substitution_sub hR r m k val_151 h δ htd)) (Submodule.mem_sup_left hE)
  have h_loc_18111 : disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations _ r) h) ∈ weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (δ * 1) := by
    rw [pointed_extension_power_series_relation]; exact aeval_mem_weight_filtration_1 zero_le_one _ (fun j => block_polynomial_mem_weight_filtration j) h δ htd
  have hyi : ∀ i, disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (enlarged_index_coordinate_polynomial _ d r h i) =
      box_slices p _ d r m i (disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations _ r) h)) := fun i => by
    rw [indexed_coordinate_eq_rename]; exact ((h_arg_13439 p d r m k i).2.1 _).symm
  have h_mem_1663 : disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ 0) =
      ∏ i, box_slices p _ d r m i (disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [auxiliary_coefficient_polynomial_1]
  rw [h_mem_1663]
  have hg0 : (0 : ℝ) ≤ polynomial_complexity_bound_2 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ cross_ratio_block_bound r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have prime_bound_le : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_loc_5041 := mul_nonneg hr0 prime_bound_le
  have h_le_8091 : ∀ i, Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ((box_slices p _ d r m i).toLinearMap '' bounded_presentation_atlas p r s l m k τ) ≤
      weight_filtration_1 p (presentation_degree d r m) _ 1 (cross_ratio_block_bound r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (h_arg_13439 p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (uniform_bound_of_component_bounds (witt_polynomial_span p _ d r m k) (fun i => Submodule.span _ ((box_slices p _ d r m i).toLinearMap '' bounded_presentation_atlas p r s l m k τ))
    (fun i => box_slices p _ d r m i (disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval (idempotent_equations _ r) h)))
    (β := (cross_ratio_block_bound r s l m : ℝ) + (2 * polynomial_complexity_bound_2 r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) h_le_8091
    (fun i => span_mul_weight_filtration h_arg_13439 d r m k i _ _ _ bounded_field_representation_one) (fun i => (h_arg_13439 p d r m k i).2.2 1 _ _ h_loc_18111) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (weighted_complexity_le_half s l m κ δ hd hr hδ)
  push_cast at hb
  have projective_residue_value_3 : ∏ i, Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ((box_slices p _ d r m i).toLinearMap '' bounded_presentation_atlas p r s l m k τ) ≤
      bounded_polynomial_subspace_1 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k τ (recursive_weight_bound d r s l m κ τ) (bilinear_mem_span_of_mem_span d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finset_prod] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine presentation_weight_filtration_bound τ ((shifted_complexity_le s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h_loc_21465⟩ := hg (Finset.mem_univ i)
    rw [← h_loc_21465]
    exact ⟨(h_arg_13439 p d r m k i).2.2 1 _ Q hQ.2.1, (h_arg_13439 p d r m k i).2.2 τ _ Q hQ.2.2, idempotent_power_witt_span h_arg_13439 d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, wed_100, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (mem_mul_of_le_of_le (projective_residue_value_3.trans le_sup_left) (mem_weight_filtration_mono_2 ?_) hu) (mem_mul_of_le_of_le le_sup_right (mem_weight_filtration_mono_2 ?_) wed_100)
  · nlinarith [mul_nonneg has_matrix_derivative_at_ratio hK0]
  · nlinarith

end w_arith.A
