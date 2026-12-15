import P.AtlasEndomorphism_M69338

open scoped BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

omit [Fact p.Prime] in
private theorem weighted_degree_transform (m : ℕ) :
    weighted_degree_1 (φ := φ) (s := s) p n k τ (Finsupp.single (uniform_relation_term n hn) m) = m := by
  rw [weighted_degree_1, Finsupp.weight_single]
  simp [uniform_relation_term, distinguished_tower_index, extended_weight_3]

omit [Fact p.Prime] in
private theorem weighted_degree_add_1 (a b : Mat_100 (fun _ : tower_index ι φ s => n)) :
    weighted_degree_1 p n k τ (a + b) = weighted_degree_1 p n k τ a + weighted_degree_1 p n k τ b :=
  map_add _ a b

omit [Fact p.Prime] in
private theorem homogenization_monomial_sum (N : ℕ) (F : Pol_101 K (fun _ : tower_index ι φ s => n))
    {S : Finset (Mat_100 (fun _ : tower_index ι φ s => n))} (hS : F.support ⊆ S) :
    weighted_homogenization_2 p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (uniform_relation_term n hn) (N - weighted_degree_1 p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

omit [Fact p.Prime] in
theorem weighted_transform_add (N : ℕ) (F G : Pol_101 K (fun _ : tower_index ι φ s => n)) :
    weighted_homogenization_2 p K n k hn τ N (F + G) =
      weighted_homogenization_2 p K n k hn τ N F + weighted_homogenization_2 p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [homogenization_monomial_sum N _ hS,
    homogenization_monomial_sum N F Finset.subset_union_left,
    homogenization_monomial_sum N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

omit [Fact p.Prime] in
theorem weighted_transform_smul (N : ℕ) (c : K) (F : Pol_101 K (fun _ : tower_index ι φ s => n)) :
    weighted_homogenization_2 p K n k hn τ N (c • F) = c • weighted_homogenization_2 p K n k hn τ N F := by
  rw [homogenization_monomial_sum N _ support_smul, weighted_homogenization_2, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

private def weighted_polynomial_transform_3 (N : ℕ) :
    Pol_101 K (fun _ : tower_index ι φ s => n) →ₗ[K] Pol_101 K (fun _ : tower_index ι φ s => n) where
  toFun := weighted_homogenization_2 p K n k hn τ N
  map_add' := weighted_transform_add N
  map_smul' := weighted_transform_smul N

omit [Fact p.Prime] in
private theorem weighted_transform_sum {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → Pol_101 K (fun _ : tower_index ι φ s => n)) :
    weighted_homogenization_2 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, weighted_homogenization_2 p K n k hn τ N (f i) :=
  map_sum (weighted_polynomial_transform_3 (p := p) (k := k) (hn := hn) (τ := τ) N) f S

omit [Fact p.Prime] in
private theorem weighted_transform_monomial (N : ℕ) (b : Mat_100 (fun _ : tower_index ι φ s => n)) (c : K) :
    weighted_homogenization_2 p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (uniform_relation_term n hn) (N - weighted_degree_1 p n k τ b)) c := by
  classical
  rw [homogenization_monomial_sum N _ support_monomial_subset, Finset.sum_singleton]
  simp

omit [Fact p.Prime] in
private theorem weighted_transform_mem (N : ℕ) (F : Pol_101 K (fun _ : tower_index ι φ s => n))
    {S : Set (Mat_100 (fun _ : tower_index ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (uniform_relation_term n hn) (N - weighted_degree_1 p n k τ a) ∈ S) :
    weighted_homogenization_2 p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

omit [Fact p.Prime] in
private theorem weighted_degree_le_of_mem_support_1 {N : ℕ}
    {F : Pol_101 K (fun _ : tower_index ι φ s => n)} (hF : F ∈ weighted_polynomial_atlas_submodule p K n k τ N)
    {a : Mat_100 (fun _ : tower_index ι φ s => n)} (ha : a ∈ F.support) :
    weighted_degree_1 p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
theorem weighted_transform_mul {N N' : ℕ} {F G : Pol_101 K (fun _ : tower_index ι φ s => n)}
    (hF : F ∈ weighted_polynomial_atlas_submodule p K n k τ N) (hG : G ∈ weighted_polynomial_atlas_submodule p K n k τ N') :
    weighted_homogenization_2 p K n k hn τ (N + N') (F * G) =
      weighted_homogenization_2 p K n k hn τ N F * weighted_homogenization_2 p K n k hn τ N' G := by
  have hFG : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, homogenization_monomial_sum N F subset_rfl,
    homogenization_monomial_sum N' G subset_rfl, Finset.sum_mul_sum, weighted_transform_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [weighted_transform_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [weighted_transform_monomial]
  have := weighted_degree_le_of_mem_support_1 hF ha
  have := weighted_degree_le_of_mem_support_1 hG hb
  rw [monomial_mul_monomial, weighted_degree_add_1,
    show N + N' - (weighted_degree_1 p n k τ a + weighted_degree_1 p n k τ b) =
      (N - weighted_degree_1 p n k τ a) + (N' - weighted_degree_1 p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

omit [Fact p.Prime] in
theorem weighted_polynomial_transform_spec (N : ℕ) :
    weighted_homogenization_2 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (uniform_relation_term n hn) ^ N := by
  rw [← C_1, C_apply, weighted_transform_monomial, X_pow_eq_monomial]
  simp [weighted_degree_1]

omit [Fact p.Prime] in
theorem weighted_transform_mem_1 {N : ℕ} {F : Pol_101 K (fun _ : tower_index ι φ s => n)}
    (hF : F ∈ weighted_polynomial_atlas_submodule p K n k τ N) :
    weighted_homogenization_2 p K n k hn τ N F ∈ tower_polynomial_subspace p K n k τ N := by
  refine weighted_transform_mem N F fun a ha => ?_
  have := weighted_degree_le_of_mem_support_1 hF ha
  simp only [Set.mem_ofPred_eq, weighted_degree_add_1, weighted_degree_transform]
  omega

private theorem weight_add_index_term (ω : tower_index ι φ s → ℝ)
    (a : Mat_100 (fun _ : tower_index ι φ s => n)) (m : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (a + Finsupp.single (uniform_relation_term n hn) m) =
      finrank_adjoin_le_card_of_galois_labels p ω a + m * (ω distinguished_tower_index / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have h_loc_17015 : exists_monic_division_degree_bound p (uniform_relation_term (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [exists_monic_division_degree_bound, uniform_relation_term, zero_add, pow_one, hpn]
    field_simp
  rw [finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, map_add, Finsupp.weight_single, nsmul_eq_mul, h_loc_17015, mul_one_div]
  rfl

theorem weighted_transform_mem_filtration_1 {N : ℕ} {F : Pol_101 K (fun _ : tower_index ι φ s => n)} {d : ℝ}
    (hF : F ∈ weight_filtration_1 p _ K 1 d) :
    weighted_homogenization_2 p K n k hn τ N F ∈ weight_filtration_1 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine weighted_transform_mem N F fun a ha => ?_
  have h1 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - weighted_degree_1 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, weight_add_index_term, Pi.one_apply, mul_one_div]
  gcongr

theorem atlas_filtration_estimate {N : ℕ} {F : Pol_101 K (fun _ : tower_index ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ weight_filtration_1 p _ K (tower_last_indicator (ι := ι) (φ := φ) (s := s)) d) :
    weighted_homogenization_2 p K n k hn τ N F ∈ weight_filtration_1 p _ K tower_last_indicator d := by
  refine weighted_transform_mem N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, weight_add_index_term]
  simpa [tower_last_indicator, distinguished_tower_index] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
private theorem prime_family_weight_eq (l : tower_index ι φ s) :
    prime_family_weight n k τ l = extended_weight_3 n k τ l := by
  rcases l with l | _ | _ <;> simp [prime_family_weight, extended_weight_3]

private theorem weight_eq_degree_div (a : Mat_100 (fun _ : tower_index ι φ s => n)) :
    finrank_adjoin_le_card_of_galois_labels p (prime_family_weight n k τ) a = (weighted_degree_1 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, weighted_degree_1, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [exists_monic_division_degree_bound, prime_family_weight_eq, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

theorem weighted_submodule_mem_iff (E : ℕ) (F : Pol_101 K (fun _ : tower_index ι φ s => n)) :
    F ∈ weight_filtration_1 p _ K (prime_family_weight n k τ) E ↔ F ∈ weighted_polynomial_atlas_submodule p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have h_loc_4613 : {a : Mat_100 (fun _ : tower_index ι φ s => n) | finrank_adjoin_le_card_of_galois_labels p (prime_family_weight n k τ) a ≤ E} =
      {a | weighted_degree_1 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, weight_eq_degree_div, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [weight_filtration_1, weighted_polynomial_atlas_submodule, h_loc_4613]

omit [Fact p.Prime] in
private theorem atlas_endomorphism_monomial (e : Mat_100 (fun _ : tower_index ι φ s => n))
    (he : e (uniform_relation_term n hn) = 0) (m : ℕ) (c : K) :
    atlas_endomorphism K n hn (monomial (e + Finsupp.single (uniform_relation_term n hn) m) c) = monomial e c := by
  have h1 : atlas_endomorphism K n hn (X (uniform_relation_term (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [atlas_endomorphism]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, atlas_endomorphism, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v wed_100 => ?_
  have : v ≠ uniform_relation_term n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp wed_100 he
  simp [this]

omit [Fact p.Prime] in
theorem weighted_transform_atlas_endomorphism {N : ℕ} {G : Pol_101 K (fun _ : tower_index ι φ s => n)}
    (hG : G ∈ tower_polynomial_subspace p K n k τ N) :
    weighted_homogenization_2 p K n k hn τ N (atlas_endomorphism K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, weighted_transform_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : weighted_degree_1 p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (uniform_relation_term n hn) b
  rw [← hsplit, weighted_degree_add_1, weighted_degree_transform] at hw
  conv_lhs => rw [← hsplit]
  rw [atlas_endomorphism_monomial _ Finsupp.erase_same, weighted_transform_monomial,
    show N - weighted_degree_1 p n k τ (b.erase (uniform_relation_term n hn)) = b (uniform_relation_term n hn) by omega,
    hsplit]

end

end ExplicitBounds_1.polynomial_lifting_property
