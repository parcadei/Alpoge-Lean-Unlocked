import P.ExistsNonzeroIntegerSpecialization_M38878
import P.MemIffSupportWeightLe_M28137
import P.MemBinaryWeightFiltrationOfLe_M67784
import P.DisjointAverageNormDistBounds_M58801

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem weight_map_domain_2 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem weight_const_mul_2 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem weight_up_eq {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (MultivariatePolynomialCoefficients.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [MultivariatePolynomialCoefficients.up_single, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem finsupp_weight_mono {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact Nat.mul_le_mul_left _ (h u)

private theorem monomial_mem_restrict_support {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)} {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section disjoint_average_norm_dist_bounds
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev augmented_exponent_hom : (augmented_variable_index ι φ s →₀ ℕ) →+ Mat_100 (fun _ : augmented_variable_index ι φ s => n) :=
  MultivariatePolynomialCoefficients.up (MultivariatePolynomialCoefficients.box_parametrization_bot (dep := fun _ : augmented_variable_index ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

private theorem transform_variable (K : Type) [Field K] (l : augmented_variable_index ι φ s) :
    disjoint_average_norm_dist_bounds p (fun _ : augmented_variable_index ι φ s => n) K (X l) =
      X (MultivariatePolynomialCoefficients.box_parametrization_bot (dep := fun _ : augmented_variable_index ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos hn]
  rfl

private theorem augmented_map_monomial (K : Type) [Field K] (b : augmented_variable_index ι φ s →₀ ℕ) (c : K) :
    disjoint_average_norm_dist_bounds p (fun _ : augmented_variable_index ι φ s => n) K (monomial b c) = monomial (augmented_exponent_hom p hn b) c :=
  MultivariatePolynomialCoefficients.map_monomial_of_map_variable_pow (transform_variable p hn K) b c

private theorem transform_sum_monomials (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → augmented_variable_index ι φ s →₀ ℕ) (c : α → ℤ) :
    disjoint_average_norm_dist_bounds p (fun _ : augmented_variable_index ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (augmented_exponent_hom p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, augmented_map_monomial]

private theorem augmented_polynomial_support_expansion (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → augmented_variable_index ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → augmented_variable_index ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

private theorem weighted_index_monomial (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    weighted_monomial_index p n k τ (augmented_exponent_hom (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (exists_integral_lift_of_integer n k τ) a := by
  rw [weighted_monomial_index, weight_up_eq, weight_map_domain_2, ← weight_const_mul_2]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [MultivariatePolynomialCoefficients.box_parametrization_bot, pow_zero, mul_one]
  rfl

end disjoint_average_norm_dist_bounds

section exists_bihomogeneous_coordinates
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ} [Fact p.Prime]
  {K : Type} [Field K]

private theorem polynomial_relation_existence_condition.weighted_transform_mul_2 (hHL : polynomial_relation_existence_condition) {N N' : ℕ} {F G : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)}
    (hF : F ∈ augmented_weight_submodule p K n k τ N) (hG : G ∈ augmented_weight_submodule p K n k τ N') :
    weighted_atlas_transform p K n k hn τ (N + N') (F * G) = weighted_atlas_transform p K n k hn τ N F * weighted_atlas_transform p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem polynomial_relation_existence_condition.weighted_transform_of_polynomial_relation (hHL : polynomial_relation_existence_condition) (N : ℕ) :
    weighted_atlas_transform (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (adjoint_relation_of_comparison n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem polynomial_relation_existence_condition.weighted_transform_add_1 (hHL : polynomial_relation_existence_condition) (N : ℕ) (F G : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    weighted_atlas_transform p K n k hn τ N (F + G) = weighted_atlas_transform p K n k hn τ N F + weighted_atlas_transform p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem polynomial_relation_existence_condition.weighted_transform_mem_filtration (hHL : polynomial_relation_existence_condition) (N : ℕ) {F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} {d : ℝ}
    (hF : F ∈ weight_filtration_1 p _ K 1 d) : weighted_atlas_transform p K n k hn τ N F ∈ weight_filtration_1 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem polynomial_relation_existence_condition.mem_augmented_filtration_iff (hHL : polynomial_relation_existence_condition) (E : ℕ) (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    F ∈ weight_filtration_1 p _ K (augmented_weights n k τ) E ↔ F ∈ augmented_weight_submodule p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

private theorem weighted_monomial_homogenization (N : ℕ) (m : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) (c : K) :
    weighted_atlas_transform p K n k hn τ N (monomial m c) = monomial (m + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [weighted_atlas_transform, hc]
  · rw [weighted_atlas_transform, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private theorem polynomial_relation_existence_condition.weighted_transform_sum_1 (hHL : polynomial_relation_existence_condition) (N : ℕ) {α : Type} (S : Finset α) (F : α → Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    weighted_atlas_transform p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, weighted_atlas_transform p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weighted_atlas_transform]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.weighted_transform_add_1 hn τ, ih]

private theorem polynomial_relation_existence_condition.weighted_transform_pow (hHL : polynomial_relation_existence_condition) {B : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} {E : ℕ}
    (hB : B ∈ weight_filtration_1 p _ K (augmented_weights n k τ) E) (m : ℕ) :
    weighted_atlas_transform p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = weighted_atlas_transform p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.weighted_transform_of_polynomial_relation hn τ, pow_zero]
  | succ m ih =>
    have weight_le : B ^ m ∈ augmented_weight_submodule p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := pow_mem_weight_filtration_4 hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.mem_augmented_filtration_iff hn τ _ _).1 h
    have h_mem_1474 : B ∈ augmented_weight_submodule p K n k τ (p ^ (n - 1) * E) := (hHL.mem_augmented_filtration_iff hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.weighted_transform_mul_2 hn τ weight_le h_mem_1474]
    congr 1
    ring

end exists_bihomogeneous_coordinates

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]

private theorem polynomial_relation_existence_condition.eval_rename_inl_1 (hHL : polynomial_relation_existence_condition) (U : MvPolynomial ι ℤ) :
    weighted_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (p ^ (n - 1) * weighted_degree (exists_integral_lift_of_integer n k τ) U)
        (disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (rename (Sum.inl : ι → augmented_variable_index ι φ s) U))) =
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (hom (s := s) (φ := φ) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) U) U)) := by
  rw [augmented_polynomial_support_expansion, hom, transform_sum_monomials p hn, transform_sum_monomials p hn, hHL.weighted_transform_sum_1 hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [weighted_monomial_homogenization, weighted_index_monomial, map_add, MultivariatePolynomialCoefficients.up_single, ← mul_tsub]
  rfl

include hn in
private theorem weighted_transform_degree_bound_1 (U : MvPolynomial ι ℤ) :
    disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (rename (Sum.inl : ι → augmented_variable_index ι φ s) U)) ∈
      augmented_weight_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (p ^ (n - 1) * weighted_degree (exists_integral_lift_of_integer n k τ) U) := by
  rw [augmented_polynomial_support_expansion, transform_sum_monomials p hn]
  refine Submodule.sum_mem _ fun a ha => monomial_mem_restrict_support ?_ _
  show weighted_monomial_index p n k τ _ ≤ _
  rw [weighted_index_monomial]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (exists_integral_lift_of_integer n k τ) a) ha)

include hn in
private theorem augmented_filtration_base_case {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (rename (Sum.inl : ι → augmented_variable_index ι φ s) U)) ∈
      weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 d := by
  rw [augmented_polynomial_support_expansion, transform_sum_monomials p hn]
  refine Submodule.sum_mem _ fun a ha => monomial_mem_restrict_support ?_ _
  show finrank_adjoin_le_card_of_galois_labels p 1 _ ≤ (d : ℝ)
  rw [MultivariatePolynomialCoefficients.scaled_weight_eq_degree (fun _ => hn), weight_map_domain_2]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

private theorem linear_bounds_le_degree {n k G c0 weighted_degree : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k) (hc0 : c0 = (n + 1) * k ^ 2)
    (h_le_374 : weighted_degree ≤ c0 * k) :
    G * weighted_degree + c0 * k + n * k ≤ triple_packing_mul_cube n k ∧ G * k + 2 * G + n * k ≤ triple_packing_mul_cube n k := by
  have hE : triple_packing_mul_cube n k = 12 * (c0 * k ^ 3) := by rw [triple_packing_mul_cube, packing_parameter_bound_1, hc0]; ring
  have prime_measure_eq_4 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have valuation_condition_of_analytic_hypotheses : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have h_le_515 : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * weighted_degree ≤ c0 * k ^ 3 :=
    calc G * weighted_degree ≤ k * (c0 * k) := Nat.mul_le_mul hG h_le_374
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ prime_measure_eq_4
  have spe_100 : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := valuation_condition_of_analytic_hypotheses
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have finite_prime_condition_of_max_valuation_diff : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have integral_polynomial_hypothesis_of_aux_conditions : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem extension_height_bound : height_bound_of_extension := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f exists_weighted_homogeneous_monic_relation hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have h_le_4696 : ∀ l, exists_integral_lift_of_integer n k τ l ≤ c0 := fun l => by
    rw [exists_integral_lift_of_integer, Nat.ceil_le, hc0, packing_parameter_bound_1]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2 (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have h_le_374 : weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) ≤ c0 * k := by
    unfold weighted_degree
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans exists_weighted_homogeneous_monic_relation
    calc Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          finsupp_weight_mono (fun l => by rw [mul_one]; exact h_le_4696 l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := weight_const_mul_2 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h_le_3265, h_loc_5268⟩ := linear_bounds_le_degree hk hnk hg hc0 h_le_374
  have hGE : g j f * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) ≤ triple_packing_mul_cube n k := by omega
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, h_loc_4302, h_le_3288⟩ := hPL ι φ n s k hn τ p (PrimeLocalAnalysis.padic_matrix_set_transform p) A
  have h_mem_2343 : A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (exists_integral_lift_of_integer n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine Alg_101.meb_100 (ω' := fun _ => (c0 : ℝ)) (fun l => by exact_mod_cast h_le_4696 l) le_rfl ?_
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    rw [Alg_101.constant_label_weight]
    exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, h_arg_745⟩ := h_loc_4302 k ((c0 : ℝ) * k) hA h_mem_2343
  have hφ : augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (padic_polynomial_transform_1 p n u g j f * A) =
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (rename (Sum.inl : ι → augmented_variable_index ι φ s) (u j f))) ^ g j f *
        augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ A := by
    rw [map_mul, show padic_polynomial_transform_1 p n u g j f = disjoint_average_norm_dist_bounds p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, h_le_3288]
  have h_mem_1474 := weighted_transform_degree_bound_1 (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have h_loc_19750 := (hHL.mem_augmented_filtration_iff hn τ _ _).2 h_mem_1474
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine Alg_101.meb_100 (fun _ => le_rfl) ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_19750 (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 h_le_3265
    push_cast at h
    linarith
  have hA2 : augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ A ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) ((triple_packing_mul_cube n k - g j f * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) : ℕ) : ℝ) := by
    refine Alg_101.meb_100 (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 h_le_3265
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have h_loc_2200 := (hHL.mem_augmented_filtration_iff hn τ _ _).1 hA2
  have h_loc_9236 : disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (rename (Sum.inl : ι → augmented_variable_index ι φ s) (u j f))) ^ g j f ∈
      augmented_weight_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (p ^ (n - 1) * (g j f * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f))) := by
    have h := pow_mem_weight_filtration_4 h_loc_19750 (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.mem_augmented_filtration_iff hn τ _ _).1 h
  have hsplit := hHL.weighted_transform_mul_2 hn τ h_loc_9236 h_loc_2200
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (triple_packing_mul_cube n k) = weighted_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (p ^ (n - 1) * triple_packing_mul_cube n k) from rfl,
    hsplit, hHL.weighted_transform_pow hn τ h_loc_19750, hHL.eval_rename_inl_1 hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have height_ratio_le : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.weighted_transform_mem_filtration (k := k) hn τ (p ^ (n - 1) * (triple_packing_mul_cube n k - g j f * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f))) h_arg_745
  rw [height_ratio_le] at hH
  have h_le_6454 := hHL.weighted_transform_mem_filtration (k := k) hn τ (p ^ (n - 1) * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f))
    (augmented_filtration_base_case (φ := φ) (s := s) hn p (u j f) exists_weighted_homogeneous_monic_relation)
  rw [height_ratio_le, hHL.eval_rename_inl_1 hn τ p] at h_le_6454
  have hX1 : ∀ l : augmented_variable_index ι φ s, disjoint_average_norm_dist_bounds p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈
      weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := fun l => by
    have h := homogeneous_transform_mem (p := p) (dep := fun _ : augmented_variable_index ι φ s => n) (fun _ => hn) (isHomogeneous_X (PrimeLocalAnalysis.padic_matrix_set_transform p) l)
    rw [Nat.cast_one] at h
    exact Alg_101.mem_weight_filtration_of_mem_unit_submodule h
  obtain ⟨h_loc_779, h_loc_14896⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have hlo_150 : augmented_polynomial_family n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f)) (u j f) - X (augmented_variable ⟨j, hj⟩ f 0) * X (augmented_variable ⟨j, hj⟩ f 1) := rfl
  rw [h_loc_779, hlo_150] at h_loc_14896
  simp only [map_sub, map_mul, map_X] at h_loc_14896
  have h_loc_3097 : augmented_relation (s := s) p n g j f = disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (augmented_variable (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [augmented_relation, determinant_equations_of_special_linear, dif_pos hj, map_X]
  rw [h_loc_3097]
  generalize disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f)) (u j f))) = Y at h_le_6454 h_loc_14896 ⊢
  generalize weighted_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (p ^ (n - 1) * (triple_packing_mul_cube n k - g j f * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f)))
    (augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (augmented_variable ⟨j, hj⟩ f 0)
  have he1 := hX1 (augmented_variable ⟨j, hj⟩ f 1)
  generalize disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (augmented_variable (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 h_loc_14896 ⊢
  generalize disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (augmented_variable (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = uniform_arithmetic_bounds at he1 h_loc_14896 ⊢
  have hD0 : (0 : ℝ) ≤ k + weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) + 2 := by positivity
  have h_loc_5800 := Alg_101.meb_100 (fun _ => le_rfl) (by linarith) h_le_6454 (γ' := k + weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) + 2)
  have hxD := Alg_101.meb_100 (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f))]) (mul_mem_weight_filtration_add_2 hv1 he1)
    (γ' := k + weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * uniform_arithmetic_bounds) ^ (g j f - 1 - i)) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (g j f * (k + weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine Alg_101.meb_100 (fun _ => le_rfl) ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_5800 i) (pow_mem_weight_filtration_4 hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have h_loc_24468 := geom_sum₂_mul Y (bv * uniform_arithmetic_bounds) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (uniform_arithmetic_bounds ^ g j f * H) +
      (Y - bv * uniform_arithmetic_bounds) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * uniform_arithmetic_bounds) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * h_loc_24468
  have hcs : ((triple_packing_mul_cube n k - g j f * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) : ℕ) : ℝ) =
      triple_packing_mul_cube n k - (g j f : ℝ) * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 h_loc_5268
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have h_loc_2252 : (0 : ℝ) ≤ (g j f : ℝ) * weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right h_loc_14896) ?_)
  · refine Alg_101.meb_100 (fun _ => le_rfl) ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine Alg_101.meb_100 (fun _ => le_rfl) ?_ (mul_mem_weight_filtration_add_2 hQ hH)
    rw [hcs]
    linarith

end w_arith.E.finsupp_integer_weight_compatibility
