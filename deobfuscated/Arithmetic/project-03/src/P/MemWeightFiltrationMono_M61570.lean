import P.LieRepresentationOfAdjointGeneration_M55809
import P.WeightSingle_M81211

noncomputable section
namespace w_arith.D
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1 (map_val_1 map_rename_universal_witt rename_mem_weight_filtration weight_rename_of_proportional)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

abbrev polynomial_multi_index (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

def coordinate_algebra_map (K : Type) [CommRing K] {d : ℕ} (i : Fin d) : Pol_101 K not_independent_of_single_generator →ₐ[K] Pol_101 K (polynomial_multi_index d) :=
  rename (map_val_1 (fun l : Fin 5 => (l, i)) (h_loc_2562 := not_independent_of_single_generator) (dep := polynomial_multi_index d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem meb_100 {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) : Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem mem_weight_filtration_mono_2 {x y : ℝ} (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y := fun _ hQ => meb_100 hQ h

theorem one_mem_weight_filtration_zero_1 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

theorem weight_filtration_mul_le_add_index (x y : ℝ) : weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y ≤ weight_filtration_1 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weight_filtration_add_2 ha hb

theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (Pol_101 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : Pol_101 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mul_mem_mul_weight_filtration_1 (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ M * weight_filtration_1 p dep K ω x) (hQ : Q ∈ weight_filtration_1 p dep K ω y) : P * Q ∈ M * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_mul_of_le_of_le le_rfl (weight_filtration_mul_le_add_index x y) h1

theorem mul_mem_weight_filtration_product (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ weight_filtration_1 p dep K ω x) (hQ : Q ∈ M * weight_filtration_1 p dep K ω y) : P * Q ∈ M * weight_filtration_1 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_weight_filtration_1 M hQ hP

theorem weight_filtration_mul (A B : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ A * weight_filtration_1 p dep K ω x) (hQ : Q ∈ B * weight_filtration_1 p dep K ω y) : P * Q ∈ (A * B) * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_filtration_1 p dep K ω x * (B * weight_filtration_1 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_mul_of_le_of_le le_rfl (weight_filtration_mul_le_add_index x y) h1

theorem mem_mul_weight_filtration_mono_1 (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P : Pol_101 K dep} (hP : P ∈ M * weight_filtration_1 p dep K ω x)
    (h : x ≤ y) : P ∈ M * weight_filtration_1 p dep K ω y :=
  mem_mul_of_le_of_le le_rfl (mem_weight_filtration_mono_2 h) hP

theorem fin_prod_mem_weight_filtration_mul {α : Type} (S : Finset α) (f : α → Pol_101 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weight_filtration_add_2 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem weight_filtration_scale {c γ : ℝ} (hc : 0 ≤ c) {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K (fun l => c * ω l) (c * γ) := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := mem_iff_support_weight_le.1 hQ a ha
  have e : finrank_adjoin_le_card_of_galois_labels p (fun l => c * ω l) a = c * finrank_adjoin_le_card_of_galois_labels p ω a := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem polynomial_submodule_bound_1 {α : Type} [DecidableEq α] (M : Submodule K (Pol_101 K dep)) (A : α → Submodule K (Pol_101 K dep))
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
    refine ⟨Submodule.mul_le.2 fun x hx z hz => meb_100 (mul_mem_weight_filtration_add_2 (hA j hx) (h_arg_9163 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, deformed_anticommutator, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, h_loc_7969⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_1148 : x1 ∈ weight_filtration_1 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v wed_100 => mul_mem_weight_filtration_add_2 (h_arg_9163 hu) wed_100) hx1
    have e1 : y j * (x1 + deformed_anticommutator) = mixed_anticommutator_eq_scaled_delta * x1 + y2 * x1 + y j * deformed_anticommutator := by rw [← h_loc_7969]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_filtration_mono_1 _ (weight_filtration_mul _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_filtration_mono_1 _ (mul_mem_mul_weight_filtration_1 M hy2 h_mem_1148)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_1699 hn])
    · exact mem_mul_weight_filtration_mono_1 _ (mul_mem_weight_filtration_product M (hc j) hx2) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {h_loc_2562 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

theorem eval_comp_rename (φ : κ → ι) (h : ∀ k, h_loc_2562 k = dep (φ k)) (z : WittCoordinateLift p ι S) :
    ev K h_loc_2562 (fun k => z (φ k)) = (ev K dep z).comp (rename (map_val_1 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_variable, ev_variable]
  rfl

theorem rename_mem_weighted_submodule (φ : κ → ι) (h : ∀ k, h_loc_2562 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : Pol_101 K h_loc_2562}
    (hQ : Q ∈ weighted_polynomial_submodule_1 p h_loc_2562 K (fun k => ω (φ k)) γ) : rename (map_val_1 φ h) Q ∈ weighted_polynomial_submodule_1 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ finrank_adjoin_le_card_of_galois_labels p ω _
  rw [weight_rename_of_proportional]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem map_binary_specialization {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    lie_representation_of_adjoint_generation (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (lie_representation_of_adjoint_generation G m0 q) := by
  fin_cases q
  · simp only [lie_representation_of_adjoint_generation, reindex_block_relation, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [lie_representation_of_adjoint_generation]

theorem witt_map_coordinate (i : Fin d) :
    (WittVector.map (p := p) (coordinate_algebra_map K i : Pol_101 K not_independent_of_single_generator →+* Pol_101 K (polynomial_multi_index d))).comp
      (WittVector.map (p := p) (C : K →+* Pol_101 K not_independent_of_single_generator)) = WittVector.map (p := p) (C : K →+* Pol_101 K (polynomial_multi_index d)) := by
  ext x j
  simp [WittVector.map_coeff, coordinate_algebra_map]

variable {R : Type} [CommRing R]

def witt_coordinate_polynomial_lift (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    WittCoordinateLift p (Fin 2) (Pol_101 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (exists_universal_support_polynomial p not_independent_of_single_generator K) (lie_representation_of_adjoint_generation (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

def quadratic_polynomial_atlas_1 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    WittCoordinateLift p (Fin 2 × Fin d) (Pol_101 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => exists_universal_support_polynomial p (polynomial_multi_index d) K (l, q.2)) (lie_representation_of_adjoint_generation G m0 q.1)

theorem polynomial_family_eq_coordinatewise (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) :
    WittCoordinateLift.map (coordinate_algebra_map K i : Pol_101 K not_independent_of_single_generator →+* Pol_101 K (polynomial_multi_index d)) (witt_coordinate_polynomial_lift σ G m0 i) = fun j => quadratic_polynomial_atlas_1 σ G m0 (j, i) := by
  funext j
  simp only [WittCoordinateLift.map, witt_coordinate_polynomial_lift, quadratic_polynomial_atlas_1]
  rw [map_binary_specialization, eval₂_comp_left, eval₂_map, witt_map_coordinate]
  congr 1
  funext l
  exact map_rename_universal_witt (φ := fun l : Fin 5 => (l, i)) (h_loc_2562 := not_independent_of_single_generator) (dep := polynomial_multi_index d) (fun _ => rfl) l

omit [Fact p.Prime] in
theorem eval_coordinate_algebra_map (w : WittCoordinateLift p (Fin 5 × Fin d) K) (i : Fin d) (P : Pol_101 K not_independent_of_single_generator) :
    ev K (polynomial_multi_index d) w (coordinate_algebra_map K i P) = ev K not_independent_of_single_generator (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (eval_comp_rename (h_loc_2562 := not_independent_of_single_generator) (dep := polynomial_multi_index d) (fun l : Fin 5 => (l, i))
    (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
theorem coordinate_map_mem_weight_filtration (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ} {Q : Pol_101 K not_independent_of_single_generator}
    (hQ : Q ∈ weight_filtration_1 p not_independent_of_single_generator K (fun l => ω (l, i)) γ) : coordinate_algebra_map K i Q ∈ weight_filtration_1 p (polynomial_multi_index d) K ω γ :=
  rename_mem_weight_filtration (φ := fun l : Fin 5 => (l, i)) (h_loc_2562 := not_independent_of_single_generator) (dep := polynomial_multi_index d) (fun _ => rfl) hQ

theorem coordinate_variable_estimate (i : Fin d) (l : Fin 5) :
    coordinate_algebra_map K i (disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X l)) = disjoint_average_norm_dist_bounds p (polynomial_multi_index d) K (X (l, i)) := by
  rw [disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← map_rename_universal_witt (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (h_loc_2562 := not_independent_of_single_generator) (dep := polynomial_multi_index d)
    (fun _ => rfl) l, WittVector.map_coeff]
  rfl

theorem coordinate_map_range_le_submodule (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (associated_submodule_2 p K 2 k (witt_coordinate_polynomial_lift σ G m0 i)).map (coordinate_algebra_map K i).toLinearMap ≤ associated_submodule_2 p K 2 k' (quadratic_polynomial_atlas_1 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (map_val_1 (fun j : Fin 2 => (j, i)) (h_loc_2562 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weighted_submodule (ω := 1) _ _ hA'.1, rename_mem_weight_filtration (ω := 1) _ (meb_100 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [map_coordinate_eval, polynomial_family_eq_coordinatewise]
  exact (DFunLike.congr_fun (eval_comp_rename (h_loc_2562 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (quadratic_polynomial_atlas_1 σ G m0)) A).symm

theorem variable_power_estimate (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R)
    (n k polynomial_degree_bound_1 : ℕ) (hk : polynomial_degree_bound_1 ≤ k) (i : Fin d) {P : Pol_101 K not_independent_of_single_generator}
    (hP : P ∈ (Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 polynomial_degree_bound_1 (witt_coordinate_polynomial_lift σ G m0 i)) *
      weight_filtration_1 p not_independent_of_single_generator K 1 polynomial_degree_bound_1) :
    coordinate_algebra_map K i P ∈ Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d) K (X (0, i)) ^ (n + 1)} * weight_filtration_1 p (polynomial_multi_index d) K 1 polynomial_degree_bound_1 ⊔
      associated_submodule_2 p K 2 k (quadratic_polynomial_atlas_1 σ G m0) * weight_filtration_1 p (polynomial_multi_index d) K 1 polynomial_degree_bound_1 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 polynomial_degree_bound_1 (witt_coordinate_polynomial_lift σ G m0 i) ≤
      (Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d) K (X (0, i)) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 k (quadratic_polynomial_atlas_1 σ G m0)).comap
        (coordinate_algebra_map K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, coordinate_variable_estimate]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (coordinate_map_range_le_submodule σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 polynomial_degree_bound_1 (witt_coordinate_polynomial_lift σ G m0 i)) *
      weight_filtration_1 p not_independent_of_single_generator K 1 polynomial_degree_bound_1 ≤ ((Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d) K (X (0, i)) ^ (n + 1)} ⊔
        associated_submodule_2 p K 2 k (quadratic_polynomial_atlas_1 σ G m0)) * weight_filtration_1 p (polynomial_multi_index d) K 1 polynomial_degree_bound_1).comap (coordinate_algebra_map K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v wed_100 => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (coordinate_map_mem_weight_filtration (ω := 1) i wed_100)
  exact h2 hP

end conj

theorem analytic_domain_condition_holds_1 : analytic_domain_condition_1 := by
  intro a N d k p _ R _ σ G m0 z h_loc_20110 hτ hk hP
  classical
  choose P hP1 hP2 h_loc_4302 h_le_3288 using hP
  have ultrafilter_prime_weight : degree_sum_le_cubic_bound a N + 1 ≤ polynomial_degree_bound_1 a N := by unfold polynomial_degree_bound_1; omega
  have h_loc_7855 : (d : ℝ) * polynomial_degree_bound_1 a N ≤ k := by
    have : d * polynomial_degree_bound_1 a N ≤ k := (Nat.mul_le_mul_right (polynomial_degree_bound_1 a N) (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have h_loc_20615 : (d : ℝ) * (2 * polynomial_degree_bound_1 a N) ≤ k := by
    have : d * (2 * polynomial_degree_bound_1 a N) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, coordinate_algebra_map (padic_matrix_set_transform p) i (P i), ?_, ?_⟩
  · have exists_weighted_homogeneous_monic_relation : ∏ i, coordinate_algebra_map (padic_matrix_set_transform p) i (P i) ∈ weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 k := by
      refine meb_100 (fin_prod_mem_weight_filtration_mul _ _ (fun _ => (polynomial_degree_bound_1 a N : ℝ)) fun i _ => coordinate_map_mem_weight_filtration (ω := 1) i (hP1 i)) ?_
      simpa using h_loc_7855
    have hwt : ∏ i, coordinate_algebra_map (padic_matrix_set_transform p) i (P i) ∈
        weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) (fun q => h_loc_20110 * wt a q.1) (d * degree_sum_le_cubic_bound a N * h_loc_20110) := by
      refine meb_100 (fin_prod_mem_weight_filtration_mul _ _ (fun _ => h_loc_20110 * (degree_sum_le_cubic_bound a N : ℝ)) fun i _ =>
        coordinate_map_mem_weight_filtration (ω := fun q => h_loc_20110 * wt a q.1) i (weight_filtration_scale hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have h_loc_3471 : ∏ i, coordinate_algebra_map (padic_matrix_set_transform p) i (P i) ∈
        (Submodule.span (padic_matrix_set_transform p) {(∏ i : Fin d, disjoint_average_norm_dist_bounds p (polynomial_multi_index d) (padic_matrix_set_transform p) (X (0, i))) ^ (degree_sum_le_cubic_bound a N + 1)} ⊔
          associated_submodule_2 p (padic_matrix_set_transform p) 2 k (quadratic_polynomial_atlas_1 σ G m0)) * weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (polynomial_multi_index d) (padic_matrix_set_transform p) (X (0, i)) ^ (degree_sum_le_cubic_bound a N + 1)} ≤
          weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 ((degree_sum_le_cubic_bound a N + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : disjoint_average_norm_dist_bounds p (polynomial_multi_index d) (padic_matrix_set_transform p) (X (0, i)) ∈ weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 ((1 : ℕ) : ℝ) :=
          MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using pow_mem_weight_filtration_4 hx (degree_sum_le_cubic_bound a N + 1)
      have hy := fun i : Fin d => variable_power_estimate σ G m0 (degree_sum_le_cubic_bound a N) k (polynomial_degree_bound_1 a N)
        ((Nat.le_mul_of_pos_left (polynomial_degree_bound_1 a N) (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_loc_4302 i)
      have hc : ∀ i : Fin d, coordinate_algebra_map (padic_matrix_set_transform p) i (P i) ∈ weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 (polynomial_degree_bound_1 a N : ℝ) :=
        fun i => coordinate_map_mem_weight_filtration (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ polynomial_degree_bound_1 a N := Nat.cast_nonneg _
      have h_le_1699 : ((degree_sum_le_cubic_bound a N + 1 : ℕ) : ℝ) + polynomial_degree_bound_1 a N ≤ 2 * polynomial_degree_bound_1 a N := by
        have : ((degree_sum_le_cubic_bound a N + 1 : ℕ) : ℝ) ≤ polynomial_degree_bound_1 a N := by exact_mod_cast ultrafilter_prime_weight
        linarith
      have key := (polynomial_submodule_bound_1 _ _ _ h_le_1699 (by linarith : (polynomial_degree_bound_1 a N : ℝ) ≤ 2 * polynomial_degree_bound_1 a N)
        (by linarith : (polynomial_degree_bound_1 a N : ℝ) ≤ 2 * polynomial_degree_bound_1 a N) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v wed_100 => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (mem_weight_filtration_mono_2 h_loc_7855 wed_100))
        (Submodule.mul_le.2 fun u hu v wed_100 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (mem_weight_filtration_mono_2 h_loc_20615 wed_100))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨exists_weighted_homogeneous_monic_relation, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => h_loc_3471⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [eval_coordinate_algebra_map]; exact h_le_3288 i

end w_arith.D
