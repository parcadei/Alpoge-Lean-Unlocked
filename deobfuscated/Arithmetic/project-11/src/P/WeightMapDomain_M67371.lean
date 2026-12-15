import P.WeightedSubmoduleMemIff_M05615
import P.RelationWeightBound_M51915
import P.MemBinaryPadicWeightFiltrationOfLe_M86572
import P.MemIffSupportWeightLe_M28137
import P.MemBinaryWeightFiltrationOfLe_M67784
import P.DisjointAverageNormDistBounds_M58801
import P.BoxParametrizationBot_M08473

open scoped BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

private theorem weight_map_domain_2 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem finsupp_weight_scale_1 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem weight_up_eq {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (MultivariatePolynomialCoefficients.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [MultivariatePolynomialCoefficients.up_single, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem finsupp_weight_mono {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section disjoint_average_norm_dist_bounds
variable (p : ℕ) (hn : 0 < n)

private abbrev tower_exponent_embedding : (tower_index ι φ s →₀ ℕ) →+ Mat_100 (fun _ : tower_index ι φ s => n) :=
  MultivariatePolynomialCoefficients.up (MultivariatePolynomialCoefficients.box_parametrization_bot (dep := fun _ : tower_index ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

private theorem transform_variable (K : Type) [Field K] (l : tower_index ι φ s) :
    disjoint_average_norm_dist_bounds p (fun _ : tower_index ι φ s => n) K (X l) =
      X (MultivariatePolynomialCoefficients.box_parametrization_bot (dep := fun _ : tower_index ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

private theorem transform_sum_monomials (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → tower_index ι φ s →₀ ℕ) (c : α → ℤ) :
    disjoint_average_norm_dist_bounds p (fun _ : tower_index ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (tower_exponent_embedding p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => MultivariatePolynomialCoefficients.map_monomial_of_map_variable_pow (transform_variable p hn K) _ _

private theorem augmented_polynomial_support_expansion (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → tower_index ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

private theorem weighted_degree_tower_embedding (τ : ι → ℝ) (a : ι →₀ ℕ) :
    weighted_degree_1 p n k τ (tower_exponent_embedding (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (weighted_coordinate_degree n k τ) a := by
  rw [weighted_degree_1, weight_up_eq, weight_map_domain_2, ← finsupp_weight_scale_1]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [MultivariatePolynomialCoefficients.box_parametrization_bot, pow_zero, mul_one]
  rfl

end disjoint_average_norm_dist_bounds

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

omit [Fact p.Prime] in
private theorem weighted_transform_monomial (N : ℕ) (m : Mat_100 (fun _ : tower_index ι φ s => n)) (c : K) :
    weighted_homogenization_2 p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (uniform_relation_term n hn) (N - weighted_degree_1 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [weighted_homogenization_2, hc]
  · simp [weighted_homogenization_2, support_monomial, hc]

private theorem weighted_transform_sum (N : ℕ) {α : Type} (S : Finset α)
    (F : α → Pol_101 K (fun _ : tower_index ι φ s => n)) :
    weighted_homogenization_2 p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, weighted_homogenization_2 p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (weighted_transform_add (hn := hn) (τ := τ) N)) F S

private theorem weighted_transform_pow_1 {B : Pol_101 K (fun _ : tower_index ι φ s => n)} {E : ℕ}
    (hB : B ∈ weight_filtration_1 p _ K (prime_family_weight n k τ) E) (m : ℕ) :
    weighted_homogenization_2 p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      weighted_homogenization_2 p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, weighted_polynomial_transform_spec, pow_zero]
  | succ m ih =>
    have weight_le := (weighted_submodule_mem_iff _ _).1
      (by simpa only [← Nat.cast_mul] using pow_mem_weight_filtration_4 hB m)
    rw [pow_succ, pow_succ, ← ih, ← weighted_transform_mul weight_le ((weighted_submodule_mem_iff _ _).1 hB)]
    congr 1
    ring

variable (p)

private theorem tower_rename_preserves_norm (U : MvPolynomial ι ℤ) :
    weighted_homogenization_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (p ^ (n - 1) * weighted_degree_2 (weighted_coordinate_degree n k τ) U)
        (disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → tower_index ι φ s) U))) =
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (exists_homogeneous_extension (s := s) (φ := φ)
        (weighted_coordinate_degree n k τ) (weighted_degree_2 (weighted_coordinate_degree n k τ) U) U)) := by
  rw [augmented_polynomial_support_expansion, exists_homogeneous_extension, transform_sum_monomials p hn, transform_sum_monomials p hn, weighted_transform_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [weighted_transform_monomial, weighted_degree_tower_embedding, map_add, MultivariatePolynomialCoefficients.up_single,
    ← mul_tsub]
  rfl

include hn in
private theorem weighted_transform_degree_bound_2 (U : MvPolynomial ι ℤ) :
    disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (rename (Sum.inl : ι → tower_index ι φ s) U)) ∈
      weighted_polynomial_atlas_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (p ^ (n - 1) * weighted_degree_2 (weighted_coordinate_degree n k τ) U) := by
  rw [augmented_polynomial_support_expansion, transform_sum_monomials p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change weighted_degree_1 p n k τ _ ≤ _
  rw [weighted_degree_tower_embedding]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
private theorem tower_norm_bound_of_total_degree {d : ℕ} (V : MvPolynomial (tower_index ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) V) ∈
      weight_filtration_1 p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 d := by
  have h := transform_sum_monomials p hn (PrimeLocalAnalysis.padic_matrix_set_transform p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change finrank_adjoin_le_card_of_galois_labels p 1 _ ≤ (d : ℝ)
  rw [MultivariatePolynomialCoefficients.scaled_weight_eq_degree (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

private theorem linear_bounds_le_degree {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ atlas_endomorphism_degree_bound n k ∧ G * k + 2 * G + n * k ≤ atlas_endomorphism_degree_bound n k := by
  have hE : atlas_endomorphism_degree_bound n k = 12 * (c * k ^ 3) := by rw [atlas_endomorphism_degree_bound, monomial_count_1, hc]; ring
  have valuation_condition_of_analytic_hypotheses : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have prime_measure_eq_4 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have nor_101 : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ prime_measure_eq_4
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (valuation_condition_of_analytic_hypotheses.trans prime_measure_eq_4)
  have spe_100 : k ^ 2 ≤ c * k ^ 3 := nor_101.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have finite_prime_condition_of_max_valuation_diff : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have integral_polynomial_hypothesis_of_aux_conditions : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem degree_bound_of_family (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n}
    (hA : A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) :
    specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (tower_polynomial_family p n u g j f * A) ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (prime_family_weight n k τ) (atlas_endomorphism_degree_bound n k) ∧
      tower_atlas p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (atlas_endomorphism_degree_bound n k)
          (specialize_option_vars (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (tower_polynomial_family p n u g j f * A)) ∈
        (Submodule.span _ {tower_polynomial_atlas (s := s) p n g j f} ⊔
            w_arith.associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p n k τ ρ
                u)) *
          weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * (atlas_endomorphism_degree_bound n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, weighted_coordinate_degree n k τ l ≤ c := fun l => by
    rw [weighted_coordinate_degree, Nat.ceil_le, hc, monomial_count_1]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := weighted_coordinate_degree n k τ
  set U := weighted_degree_2 w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          finsupp_weight_mono (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsupp_weight_scale_1 c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h_le_3265, h_loc_5268⟩ := linear_bounds_le_degree hk hnk hg hc hU
  have hGU : G * U ≤ atlas_endomorphism_degree_bound n k := by omega
  have h_loc_2200 : A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine Alg_101.meb_100 (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (mem_iff_support_weight_le.2 fun a ha => ?_)
    rw [Alg_101.constant_label_weight]
    exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, h_arg_745⟩ := specialize_option_vars_filtration (s := s) (φ := φ) k τ hn hA h_loc_2200
  set Φ := specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ A
  set B := disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → tower_index ι φ s) (u j f)))
  have hφ : specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (tower_polynomial_family p n u g j f * A) =
      B ^ G * Φ := by
    simp only [tower_polynomial_family, map_mul, map_pow, specialize_integer_polynomial, B, Φ, G]
  have h_mem_1474 := weighted_transform_degree_bound_2 (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (weighted_submodule_mem_iff _ _).2 h_mem_1474
  have h_loc_11840 : (G : ℝ) * U + c * k + n * k ≤ atlas_endomorphism_degree_bound n k := by exact_mod_cast h_le_3265
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine Alg_101.meb_100 (fun _ => le_rfl) ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hB G) hφA)
    linarith
  have hΦ : Φ ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (prime_family_weight n k τ)
      ((atlas_endomorphism_degree_bound n k - G * U : ℕ) : ℝ) := by
    refine Alg_101.meb_100 (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have h_lt_646 : B ^ G ∈ weighted_polynomial_atlas_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (p ^ (n - 1) * (G * U)) :=
    (weighted_submodule_mem_iff _ _).1 (by simpa only [← Nat.cast_mul] using pow_mem_weight_filtration_4 hB G)
  have hsplit := weighted_transform_mul (hn := hn) h_lt_646 ((weighted_submodule_mem_iff _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, tower_atlas, hsplit, weighted_transform_pow_1 hn τ hB, tower_rename_preserves_norm p hn τ]
  have height_ratio_le : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := weighted_transform_mem_filtration_1 (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (atlas_endomorphism_degree_bound n k - G * U)) h_arg_745
  rw [height_ratio_le] at hH
  have hY := weighted_transform_mem_filtration_1 (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (tower_norm_bound_of_total_degree p hn (rename (Sum.inl : ι → tower_index ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [height_ratio_le, tower_rename_preserves_norm p hn τ] at hY
  have hX : ∀ l : tower_index ι φ s, disjoint_average_norm_dist_bounds p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈
      weight_filtration_1 p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := fun l => by
    simpa using tower_norm_bound_of_total_degree p hn (X l) (totalDegree_X l).le
  have hrel := tower_polynomial_coeff_bound (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [indexed_polynomial_weight_bound hn τ ρ u p] at hrel
  have hlo_150 : weighted_coordinate_polynomial n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      exists_homogeneous_extension (s := s) (φ := φ) w U (u j f) -
        X (block_coordinate_index_1 ⟨j, hj⟩ f 0) * X (block_coordinate_index_1 ⟨j, hj⟩ f 1) := rfl
  rw [hlo_150] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have h_loc_5752 : tower_polynomial_atlas (s := s) p n g j f =
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (block_coordinate_index_1 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [tower_polynomial_atlas, tower_generator_index, hj, ↓reduceDIte, map_X, G]
  rw [h_loc_5752]
  generalize disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _)
    (exists_homogeneous_extension (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize weighted_homogenization_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (p ^ (n - 1) * (atlas_endomorphism_degree_bound n k - G * U))
    Φ = H at hH ⊢
  have wed_100 := hX (block_coordinate_index_1 ⟨j, hj⟩ f 0)
  have he := hX (block_coordinate_index_1 ⟨j, hj⟩ f 1)
  generalize disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (block_coordinate_index_1 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at wed_100 hrel ⊢
  generalize disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (block_coordinate_index_1 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have h_loc_5800 : Y ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 D := Alg_101.meb_100 (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have h_mem_1252 : v * e ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 D := Alg_101.meb_100 (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (mul_mem_weight_filtration_add_2 wed_100 he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => Alg_101.meb_100 (fun _ => le_rfl) ?_
      (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_5800 i) (pow_mem_weight_filtration_4 h_mem_1252 _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((atlas_endomorphism_degree_bound n k - G * U : ℕ) : ℝ) = atlas_endomorphism_degree_bound n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have h_loc_9596 : (G : ℝ) * k + 2 * G + n * k ≤ atlas_endomorphism_degree_bound n k := by exact_mod_cast h_loc_5268
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine Alg_101.meb_100 (fun _ => le_rfl) ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine Alg_101.meb_100 (fun _ => le_rfl) ?_ (mul_mem_weight_filtration_add_2 hQ hH)
    simp only [D]
    linarith

end ExplicitBounds_1.polynomial_lifting_property
