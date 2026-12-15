import P.AtlasEndomorphism_M69338

noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section DifferentialCoordinateSystem

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

private theorem mem_binary_padic_weight_filtration_of_le {Q : Pol_101 K dep} {γ γ' : ℝ} (h : Q ∈ weight_filtration_1 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weight_filtration_1 p dep K 1 γ' :=
  (mem_iff_support_weight_le (p := p)).2 fun a ha => ((mem_iff_support_weight_le (p := p)).1 h a ha).trans hγ

private theorem one_mem_weight_filtration : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 0 := by
  simpa using pow_mem_weight_filtration_4 (p := p) (ω := 1) (γ := 0) (Q := (0 : Pol_101 K dep)) (zero_mem _) 0

private theorem exists_filtered_polynomial_pair {S T C V : Pol_101 K dep} (hS : S ∈ weight_filtration_1 p dep K 1 1)
    (hT : T ∈ weight_filtration_1 p dep K 1 1) (hC : C ∈ weight_filtration_1 p dep K 1 1) (hV : V ∈ weight_filtration_1 p dep K 1 1) (a G : ℕ) :
    ∃ α β : Pol_101 K dep, α ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weight_filtration_1 p dep K 1 2 := mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hT) (by norm_num)
  have h_loc_16063 : C * V ∈ weight_filtration_1 p dep K 1 2 := mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST h_loc_16063
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G h_loc_25199 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_loc_19997, e₂⟩ := h_loc_25199
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hα₁) ?_)
          (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 h_loc_16063 hα₂) ?_),
        Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hST hβ₁) ?_)
          (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC h_loc_19997) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem exists_filtered_geometric_sum {B : Pol_101 K dep} (hB : B ∈ weight_filtration_1 p dep K 1 2) (N : ℕ) :
    ∃ γ : Pol_101 K dep, γ ∈ weight_filtration_1 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ weight_filtration_1 p dep K 1 2 :=
    Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le one_mem_weight_filtration (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le hγ (by push_cast; linarith))
      (mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem exists_filtered_triple {S T C V : Pol_101 K dep} (hS : S ∈ weight_filtration_1 p dep K 1 1)
    (hT : T ∈ weight_filtration_1 p dep K 1 1) (hC : C ∈ weight_filtration_1 p dep K 1 1) (hV : V ∈ weight_filtration_1 p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : Pol_101 K dep, α ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ weight_filtration_1 p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hT) (by norm_num))
      (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC hV) (by norm_num))) (mem_binary_padic_weight_filtration_of_le one_mem_weight_filtration (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := exists_filtered_polynomial_pair hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := exists_filtered_geometric_sum hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (mem_binary_padic_weight_filtration_of_le hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

private theorem witt_eval_constant_coeff_pow (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (exists_universal_support_polynomial p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      disjoint_average_norm_dist_bounds p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (Pol_101 K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (Pol_101 K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (disjoint_average_norm_dist_bounds p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Pol_101 K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (exists_universal_support_polynomial p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, disjoint_average_norm_dist_bounds]
      rfl
  exact (RingHom.congr_fun h P).symm

private theorem weight_single_prime_power_eq_one {n : ℕ} (hn : 0 < n) (v : RelationTerm fun _ : σ => n)
    (wed_100 : v.1.2 = 0) : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, Pi.one_apply, one_mul, exists_monic_division_degree_bound, wed_100, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [Fact p.Prime] in
private theorem support_prime_power_singleton [Nontrivial K] {n : ℕ} (v : RelationTerm fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : Pol_101 K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

private theorem top_variable_pow_mem_filtration [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : RelationTerm fun _ : σ => n) (wed_100 : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : Pol_101 K fun _ : σ => n) ∈ weight_filtration_1 p (fun _ : σ => n) K 1 1 :=
  (mem_iff_support_weight_le (p := p)).2 fun b hb => by
    rw [support_prime_power_singleton, Finset.mem_singleton] at hb
    rw [hb, weight_single_prime_power_eq_one hn v wed_100]

end DifferentialCoordinateSystem

variable {ι κ φ : Type} {n s k : ℕ}

theorem indexed_polynomial_weight_bound (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : homogeneous_extension_parameter_space κ φ s) :
    ((tower_witt_lift (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom _)
        (weighted_coordinate_polynomial n k τ ρ u i)) :=
  witt_eval_constant_coeff_pow _ n _

theorem tower_polynomial_coeff_bound (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : homogeneous_extension_parameter_space κ φ s) :
    ((tower_witt_lift (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      w_arith.associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p n k τ ρ u) :=
          by
  let v : RelationTerm fun _ : homogeneous_extension_parameter_space κ φ s => n := ⟨(i, 0), hn⟩
  have exists_weighted_homogeneous_monic_relation := weight_single_prime_power_eq_one (p := p) hn v rfl
  have hsupp := support_prime_power_singleton (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) v
  have hk' : (1 : ℝ) ≤ polynomial_degree_bound_12 k := by
    unfold polynomial_degree_bound_12
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(mem_filtration_iff_support (p := p)).2 ?_,
    (mem_iff_support_weight_le (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, exists_weighted_homogeneous_monic_relation]
  · simpa [hsupp, exists_weighted_homogeneous_monic_relation] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

theorem exists_filtered_bezout_triple (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : tower_index ι φ s => n),
      α ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧
      γ ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧
      1 = constant_depth_atlas p _ n hn ^ a * α + disjoint_average_norm_dist_bounds p _ _ (X (block_coordinate_index_1 j f 0)) ^ G * β +
        ((tower_witt_lift (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : tower_index ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) p
  have : ExpChar (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : tower_index ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 =
      X (σ := RelationTerm fun _ : tower_index ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [exists_universal_support_polynomial, hn]
  let x : tower_index ι φ s → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : tower_index ι φ s => n :=
    fun l => (exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ weight_filtration_1 p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := fun l => by
    simp only [x, hc]
    exact top_variable_pow_mem_filtration hn _ rfl
  have hB : ((tower_witt_lift (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (block_coordinate_index_1 j f 2) * x distinguished_tower_index + x (block_coordinate_index_1 j f 3) * x (block_coordinate_index_1 j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (X (block_coordinate_index_1 j f 2) * X distinguished_tower_index + X (block_coordinate_index_1 j f 3) * X (block_coordinate_index_1 j f 0) - 1 :
        MvPolynomial (tower_index ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : constant_depth_atlas p _ n hn = x distinguished_tower_index := by
    rw [show x distinguished_tower_index = _ from congrArg (· ^ p ^ (n - 1)) (hc distinguished_tower_index)]
    rfl
  have hV : disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (block_coordinate_index_1 j f 0)) = x (block_coordinate_index_1 j f 0) := by
    simp only [disjoint_average_norm_dist_bounds, aeval_X, x]
  rw [hV, hB, hT]
  exact exists_filtered_triple (hx _) (hx _) (hx _) (hx _) a G

end ExplicitBounds_1.polynomial_lifting_property
