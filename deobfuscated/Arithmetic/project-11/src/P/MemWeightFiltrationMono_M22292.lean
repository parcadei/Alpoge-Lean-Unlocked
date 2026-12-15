import P.ShiftedEntryEqDiagonalEntry_M23768
import P.WeightSingle_M81211

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps.PolynomialRelations_9
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem meb_100 {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) :
    Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem mem_weight_filtration_mono_2 {x y : ℝ} (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y :=
  fun _ hQ => meb_100 hQ h

theorem one_mem_weight_filtration_zero_1 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

theorem constant_mem_unit_weight_filtration {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω x := by
  rw [← mul_one (C c : Pol_101 K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (meb_100 one_mem_weight_filtration_zero_1 hx)

theorem weight_filtration_mul_le_add_index (x y : ℝ) : weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y ≤ weight_filtration_1 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weight_filtration_add_2 ha hb

theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (Pol_101 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : Pol_101 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mul_mem_mul_weight_filtration_1 (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ M * weight_filtration_1 p dep K ω x) (hQ : Q ∈ weight_filtration_1 p dep K ω y) :
        P * Q ∈ M * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_mul_of_le_of_le le_rfl (weight_filtration_mul_le_add_index x y) h1

theorem mul_mem_weight_filtration_product (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ weight_filtration_1 p dep K ω x) (hQ : Q ∈ M * weight_filtration_1 p dep K ω y) :
        P * Q ∈ M * weight_filtration_1 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_weight_filtration_1 M hQ hP

theorem weight_filtration_mul (A B : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ A * weight_filtration_1 p dep K ω x) (hQ : Q ∈ B * weight_filtration_1 p dep K ω y) :
        P * Q ∈ (A * B) * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_filtration_1 p dep K ω x * (B * weight_filtration_1 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_mul_of_le_of_le le_rfl (weight_filtration_mul_le_add_index x y) h1

theorem mem_mul_weight_filtration_mono_1 (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P : Pol_101 K dep}
    (hP : P ∈ M * weight_filtration_1 p dep K ω x)
    (h : x ≤ y) : P ∈ M * weight_filtration_1 p dep K ω y :=
  mem_mul_of_le_of_le le_rfl (mem_weight_filtration_mono_2 h) hP

theorem mem_mul_weight_filtration_2 (M : Submodule K (Pol_101 K dep)) {x : ℝ} (hx : 0 ≤ x) {P : Pol_101 K dep}
    (hP : P ∈ M) :
    P ∈ M * weight_filtration_1 p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (meb_100 (one_mem_weight_filtration_zero_1 (p := p) (ω := ω)) hx)

theorem fin_prod_mem_weight_filtration_mul {α : Type} (S : Finset α) (f : α → Pol_101 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weight_filtration_add_2 (h j (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem polynomial_submodule_bound_1 {α : Type} [DecidableEq α] (M : Submodule K (Pol_101 K dep))
    (A : α → Submodule K (Pol_101 K dep))
    (y : α → Pol_101 K dep) {a b c e β : ℝ} (h_le_1699 : e + a ≤ β) (h_loc_2926 : b ≤ β) (h_le_7790 : c ≤ β)
    (hA : ∀ i, A i ≤ weight_filtration_1 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_filtration_1 p dep K ω a ⊔ M * weight_filtration_1 p dep K ω b) (hc : ∀ i, y i ∈ weight_filtration_1 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_filtration_1 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_filtration_1 p dep K ω (S.card * a) ⊔ M * weight_filtration_1 p dep K ω
        (S.card * β) := by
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
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
        meb_100 (mul_mem_weight_filtration_add_2 (hA j hx) (h_arg_9163 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, deformed_anticommutator, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, h_loc_7969⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_1148 : x1 ∈ weight_filtration_1 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v wed_100 => mul_mem_weight_filtration_add_2 (h_arg_9163 hu) wed_100) hx1
    have e1 : y j * (x1 + deformed_anticommutator) = mixed_anticommutator_eq_scaled_delta * x1 + y2 * x1 + y j * deformed_anticommutator := by rw [← h_loc_7969]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
        (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_filtration_mono_1 _ (weight_filtration_mul _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_filtration_mono_1 _ (mul_mem_mul_weight_filtration_1 M hy2 h_mem_1148)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_1699 hn])
    · exact mem_mul_weight_filtration_mono_1 _ (mul_mem_weight_filtration_product M (hc j) hx2) (by push_cast; nlinarith)

theorem prod_mem_and_sub_prod_mem {α : Type} [DecidableEq α] (M : Submodule K (Pol_101 K dep)) (x y : α → Pol_101 K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * weight_filtration_1 p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ weight_filtration_1 p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ weight_filtration_1 p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * weight_filtration_1 p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have h_mem_2158 : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi))
        (fun i hi => hx i (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact mem_mul_weight_filtration_mono_1 _ (mul_mem_weight_filtration_product M (hx j h_mem_2158) ih') (by linarith)
    · exact mem_mul_weight_filtration_mono_1 _ (mul_mem_mul_weight_filtration_1 M (hxy j h_mem_2158)
        (fin_prod_mem_weight_filtration_mul S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem pow_sub_pow_mem_weight_filtration (M : Submodule K (Pol_101 K dep)) {x y : Pol_101 K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * weight_filtration_1 p dep K ω b) (hx : x ∈ weight_filtration_1 p dep K ω c) (hy : y ∈ weight_filtration_1 p dep K ω c)
    (n : ℕ) :
    x ^ n - y ^ n ∈ M * weight_filtration_1 p dep K ω (b + n * c) := by
  have key := prod_mem_and_sub_prod_mem M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => mem_mul_weight_filtration_mono_1 M hxy (by linarith)) (fun _ _ => hx)
        (fun _ _ => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end degrees

section filtered_piece_le_homogeneous_image
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem weight_filtration_congr (M : Submodule K (Pol_101 K dep)) (x y : Fin 2 → Pol_101 K dep) {b c : ℝ}
    (hc : 0 ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * weight_filtration_1 p dep K ω b) (hx : ∀ j, x j ∈ weight_filtration_1 p dep K ω c)
    (hy : ∀ j, y j ∈ weight_filtration_1 p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : h.totalDegree ≤ δ) :
    aeval x h - aeval y h ∈ M * weight_filtration_1 p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := prod_mem_and_sub_prod_mem M (fun j => x j ^ s j) (fun j => y j ^ s j) b
      (fun j => (s j : ℝ) * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => pow_sub_pow_mem_weight_filtration M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => pow_mem_weight_filtration_4 (hx j) (s j))
    (fun j _ => pow_mem_weight_filtration_4 (hy j) (s j))
  refine mem_mul_weight_filtration_mono_1 M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem aeval_scaled_algebra_map_of_homogeneous {S : Type} [CommRing S] [Algebra K S]
    {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v j) h =
        g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

def binary_polynomial_component (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

theorem aeval_binary_polynomial_component {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2) K)
    (v : Fin 2 → S) :
    aeval v (binary_polynomial_component j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [binary_polynomial_component, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]

theorem binary_component_ne_zero (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0) :
    binary_polynomial_component j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [aeval_binary_polynomial_component, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K)
            j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

theorem binary_polynomial_component_is_homogeneous (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) :
    (binary_polynomial_component j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)
      i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [binary_polynomial_component, aeval_def]
  exact this

end filtered_piece_le_homogeneous_image

section weighted_product_bound_2
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem lifted_variable_mem_weight_filtration_one {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    disjoint_average_norm_dist_bounds p (fun _ : κ => n + 1) K (X l) ∈ weight_filtration_1 p (fun _ : κ => n + 1) K 1 1 := by
  simpa using MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem (p := p) (K := K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))

theorem variable_pow_mem_filtration {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (l : κ)
    (e : ℕ) : disjoint_average_norm_dist_bounds p (fun _ : κ => n + 1) K (X l) ^ e ∈ weight_filtration_1 p (fun _ : κ => n + 1) K 1 e := by
  simpa using pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one (p := p) (K := K) n l) e

theorem eval_weighted_polynomial (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1} {γ : ℝ} (hP : P ∈ weighted_polynomial_subspace p _ _ 1 γ) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P ∈
      weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := by
  have hz : ∀ j, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (packing_count N q t + 1) Finset.univ) 1 (packing_count N q t) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a j) := by
    intro j
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun b _ => ?_
    have h1 : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (packing_count N q t + 1) Finset.univ) 0 (packing_count N q t)
        (WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
          fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact MultivariatePolynomials_1.algebra_map_mem_witt_filtration_zero _
    have h2 := witt_coeff_universal_support (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
      (dep := fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (n := packing_count N q t + 1) Finset.univ
      (auxiliary_variable_index_1.y b j, i) (packing_count N q t)
    exact (h1.mul h2).ideal_morphism_transport (by simp)
  simpa using MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hz (MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule hP)

theorem witt_substitution_mem_weighted_submodule (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1} {γ : ℝ} (hP : P ∈ weighted_polynomial_subspace p _ _ 1 γ) :
    witt_polynomial_substitution p N q d t (packing_count N q t + 1) i a P ∈
      weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (packing_degree_bound_1 N q d t + γ) :=
  mul_mem_weight_filtration_add_2 (variable_pow_mem_filtration (packing_count N q t) _ _) (eval_weighted_polynomial i a hP)

end weighted_product_bound_2

section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem weighted_matrix_height_estimate (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {LieDirectSumDecomposition : ℝ} (hDs : 0 ≤ LieDirectSumDecomposition)
    (val_151 : (d : ℝ) * witt_degree_bound N q d t ≤ self_pairing_eq_one_of_not_isomorphic N q d t u)
    (valuation_condition_of_analytic_hypotheses : (d : ℝ) * (packing_degree_bound_1 N q d t + witt_degree_bound N q d t) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u)
    (x r : Fin d → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
    (hr1 : ∀ i, r i ∈ weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t))
    (rea_104 : ∀ i, r i ∈ weight_filtration_1 p _ _ (fun x => auxiliary_variable_weight_2 N q d t c h' x.1) (recursive_packing_degree_estimate N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) * weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
        {disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_scaled_comparison_maps, i)) ^ packing_degree_bound_1 N q d t} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) * weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t))
    (hxg : ∀ i, x i ∈ weight_filtration_1 p _ _ 1 (packing_degree_bound_1 N q d t + LieDirectSumDecomposition)) :
    ∏ i, x i ∈ (auxiliary_polynomial_weight p N q d σ (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u) (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (auxiliary_variable_weight_2 N q d t c h') (recursive_packing_degree_estimate N q d t u h') (iterated_packing_bound N q d t u) 1 ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) *
        weight_filtration_1 p _ _ 1 (d * (packing_degree_bound_1 N q d t + LieDirectSumDecomposition + witt_degree_bound N q d t)) := by
  classical
  have adj_101 : (0 : ℝ) ≤ packing_degree_bound_1 N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ witt_degree_bound N q d t := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
      {disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.exists_scaled_comparison_maps, i)) ^ packing_degree_bound_1 N q d t} ≤
        weight_filtration_1 p _ _ 1 (packing_degree_bound_1 N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact variable_pow_mem_filtration (packing_count N q t) _ (packing_degree_bound_1 N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
      {disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.exists_scaled_comparison_maps, i)) ^ packing_degree_bound_1 N q d t} *
        weight_filtration_1 p _ _ 1 (witt_degree_bound N q d t : ℝ) ⊔ (associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
                (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) * weight_filtration_1 p _ _ 1
                (witt_degree_bound N q d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (polynomial_submodule_bound_1 (associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
      (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) _ r (a := (witt_degree_bound N q d t : ℝ))
          (b := (witt_degree_bound N q d t : ℝ)) (c := (witt_degree_bound N q d t : ℝ)) (e := (packing_degree_bound_1 N q d t : ℝ))
              (β := (packing_degree_bound_1 N q d t : ℝ) + (witt_degree_bound N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have int_109 : ∏ i, r i ∈ auxiliary_polynomial_weight p N q d σ (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
      (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (auxiliary_variable_weight_2 N q d t c h') (recursive_packing_degree_estimate N q d t u h') (iterated_packing_bound N q d t u) 1 := by
    simp only [auxiliary_polynomial_weight, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact meb_100 (fin_prod_mem_weight_filtration_mul _ _ (fun _ => (witt_degree_bound N q d t : ℝ)) fun i _ => hr1 i)
          (by simpa using val_151)
    · refine meb_100 (fin_prod_mem_weight_filtration_mul _ _ (fun _ => recursive_packing_degree_estimate N q d t u h' 0 / d) fun i _ => rea_104 i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v wed_100 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (mem_weight_filtration_mono_2 val_151 wed_100))
        (Submodule.mul_le.2 fun u hu v wed_100 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (mem_weight_filtration_mono_2 valuation_condition_of_analytic_hypotheses wed_100))) key
  have hdiff := prod_mem_and_sub_prod_mem (associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
      (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) x r 0
          (fun _ => (packing_degree_bound_1 N q d t : ℝ) + LieDirectSumDecomposition + (witt_degree_bound N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => mem_mul_weight_filtration_mono_1 _ (hxr i) (by linarith))
        (fun i _ => meb_100 (hxg i) (by linarith))
    (fun i _ => meb_100 (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact mem_mul_of_le_of_le le_sup_right (mem_weight_filtration_mono_2 (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact mem_mul_weight_filtration_2 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (Submodule.mem_sup_left int_109)

end product

section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}

theorem binary_form_submodule_condition {ScaledLaurentMonomialData : Type} (V : Submodule K (Pol_101 K dep)) (adm : ScaledLaurentMonomialData → Prop)
    (ψ : Fin d → Pol_101 K dep)
    (x : Fin d → ScaledLaurentMonomialData → Pol_101 K dep) (Num_100 : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → Pol_101 K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → ScaledLaurentMonomialData, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * weight_filtration_1 p dep K 1 δ₀)
    (eva_108 : ∃ c, adm c) (h_loc_10850 : ∀ i (coordinate_linear_map_2 : Submodule K (Pol_101 K dep)), (∀ c, adm c → x i c ∈ coordinate_linear_map_2) →
      ∃ h ∈ Num_100 i, form i h ∈ coordinate_linear_map_2 * weight_filtration_1 p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ Num_100 i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * weight_filtration_1 p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ Num_100 i) ∧
      ∀ ch : Fin d → ScaledLaurentMonomialData, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * weight_filtration_1 p dep K 1
            (δ₀ + s.card * b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → ScaledLaurentMonomialData) → Fin d → Pol_101 K dep :=
          fun ch i => if i ∈ s then form i (h i) else x i (ch i)
      let coef : (Fin d → ScaledLaurentMonomialData) → Pol_101 K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → ScaledLaurentMonomialData) (z : Pol_101 K dep) (g : Fin d → Pol_101 K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi h_ne_zero_181
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), h_ne_zero_181]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let coordinate_linear_map_2 : Submodule K (Pol_101 K dep) := ⨅ (ch : Fin d → ScaledLaurentMonomialData) (_ : ∀ i, adm (ch i)),
        (V * weight_filtration_1 p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ coordinate_linear_map_2 := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i
            (Function.update ch j c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨differentiable_matrix_germ, h_le_8357, hjm⟩ := h_loc_10850 j coordinate_linear_map_2 hNN
      refine ⟨Function.update h j differentiable_matrix_germ, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using h_le_8357
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j differentiable_matrix_germ) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : coordinate_linear_map_2 * weight_filtration_1 p dep K 1 b ≤
            (V * weight_filtration_1 p dep K 1 (δ₀ + (insert j s).card * b)).comap
                (LinearMap.mulLeft K (coef ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine mem_mul_weight_filtration_mono_1 _ (mul_mem_mul_weight_filtration_1 V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := eva_108
  simpa using hh (fun _ => c0) fun _ => hc0
end binary

section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_mem_weight_filtration_1 (x : Fin 2 → Pol_101 K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ weight_filtration_1 p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) :
        aeval x h ∈ weight_filtration_1 p dep K ω (δ * c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (meb_100 (fin_prod_mem_weight_filtration_mul _ _ (fun j => (s j : ℝ) * c)
    fun j _ => pow_mem_weight_filtration_4 (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem column_minor_mem_weight_filtration [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (j : Fin N) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j) ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1
            ((N - 1 : ℕ) : ℝ) := by
  have e : disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K
          (X (y b (skip_index j i)))).det := by
    simp only [column_minor_polynomial, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : Pol_101 K fun _ : ι => m + 1) ∈ weight_filtration_1 p _ K 1 0 := by
    simpa using pow_mem_weight_filtration_4 (neg_mem (one_mem_weight_filtration_zero_1 (p := p) (ω := (1 : ι → ℝ))
        (dep := fun _ : ι => m + 1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) =>
      disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X (y b (skip_index j i)))).det ∈
      weight_filtration_1 p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := fin_prod_mem_weight_filtration_mul (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X (y b (skip_index j i)))) (s i) i) (fun _ => 1)
      (fun i _ => lifted_variable_mem_weight_filtration_one (p := p) (K := K) m _)
    simpa using this
  simpa using mul_mem_weight_filtration_add_2 h1 h2

end pair

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps.PolynomialRelations_9
