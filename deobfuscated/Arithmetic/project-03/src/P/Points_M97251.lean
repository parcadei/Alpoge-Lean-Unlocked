module
public import P.ExistsNearbyValueWithBoundedFinset_M10931
public import P.PrimeIdealExtensionStep_M04317

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

variable (η v B) in
def poi_100 : Set (K →+* ℂ) := ⋃ j ∈ Set.Iic B, η.exists_nearby_value_with_bounded_finset v.embedding (prime_ideal_extension_step j)

variable (η v B) in
def valued_linear_size (u : K) : ℝ := ⨆ φ : η.poi_100 v B, ‖φ.1 u‖

omit [NumberField F] in
private theorem embedding_of_mem_points {φ : K →+* ℂ} (hφ : φ ∈ η.poi_100 v B) :
    φ.comp (algebraMap F K) = v.embedding ∧ ∃ j ≤ B, φ η.T = prime_ideal_extension_step j := by
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hφ
  exact ⟨h.1, j, hj, h.2⟩

omit [NumberField F] in
private theorem norm_map_of_point {φ : K →+* ℂ} (hφ : φ ∈ η.poi_100 v B) (c : F) : ‖φ (algebraMap F K c)‖ = v c := by
  rw [← RingHom.comp_apply, (embedding_of_mem_points hφ).1, InfinitePlace.norm_embedding_eq]

omit [NumberField F] in
private theorem zero_locus_subset_points {j : ℕ} (hj : j ≤ B) : η.exists_nearby_value_with_bounded_finset v.embedding (prime_ideal_extension_step j) ⊆ η.poi_100 v B :=
  fun _ h ↦ Set.mem_iUnion₂.mpr ⟨j, Set.mem_Iic.mpr hj, h⟩

omit [NumberField F] in
private theorem derivation_aeval_eq {φ : K →+* ℂ} (hφ : φ.comp (algebraMap F K) = v.embedding) {τ : ℂ} (hT : φ η.T = τ)
    (Q : F[X]) : φ (aeval η.T Q) = (Q.map v.embedding).eval τ := by
  rw [aeval_def, hom_eval₂, hφ, hT, eval_map]

omit [NumberField F] in
private theorem norm_coeff_map_embedding (Q : F[X]) (i : ℕ) : ‖(Q.map v.embedding).coeff i‖ = v (Q.coeff i) := by
  rw [coeff_map, InfinitePlace.norm_embedding_eq]

theorem exists_homogeneous_denominator : (η.poi_100 v B).Finite := by
  refine (Set.finite_Iic B).biUnion fun j _ ↦ ?_
  obtain ⟨φ, hφ, -⟩ := adjoin_relation_factorization η v.embedding (transcendental_parameter j)
  exact hφ ▸ Set.finite_range φ

theorem points_nonempty : (η.poi_100 v B).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := adjoin_relation_factorization η v.embedding (transcendental_parameter 0)
  have : Nonempty (Fin η.residue_degree_eq_finrank_of_surjective) := ⟨⟨0, η.degree_pos_of_homogeneous_zero⟩⟩
  exact ((Set.range_nonempty φ).mono hφ.le).mono (zero_locus_subset_points (Nat.zero_le B))

theorem embedding_norm_le_local_size {φ : K →+* ℂ} (hφ : φ ∈ η.poi_100 v B) (u : K) : ‖φ u‖ ≤ η.valued_linear_size v B u := by
  have := (exists_homogeneous_denominator (η := η) (v := v) (B := B)).to_subtype
  exact le_ciSup (f := fun φ : η.poi_100 v B ↦ ‖φ.1 u‖) (Finite.bddAbove_range _) ⟨φ, hφ⟩

theorem exists_embedding_attaining_size (u : K) : ∃ φ ∈ η.poi_100 v B, η.valued_linear_size v B u = ‖φ u‖ := by
  have := (exists_homogeneous_denominator (η := η) (v := v) (B := B)).to_subtype
  have := (points_nonempty (η := η) (v := v) (B := B)).to_subtype
  obtain ⟨φ, hφ⟩ := exists_eq_ciSup_of_finite (f := fun φ : η.poi_100 v B ↦ ‖φ.1 u‖)
  exact ⟨φ.1, φ.2, hφ.symm⟩

theorem valued_linear_size_nonneg (u : K) : 0 ≤ η.valued_linear_size v B u := by
  obtain ⟨φ, -, h⟩ := η.exists_embedding_attaining_size (v := v) (B := B) u
  exact h ▸ norm_nonneg _

theorem frame_size_add_le (u w : K) : η.valued_linear_size v B (u + w) ≤ η.valued_linear_size v B u + η.valued_linear_size v B w := by
  obtain ⟨φ, hφ, h⟩ := η.exists_embedding_attaining_size (v := v) (B := B) (u + w)
  rw [h, map_add]
  exact (norm_add_le _ _).trans (add_le_add (embedding_norm_le_local_size hφ u) (embedding_norm_le_local_size hφ w))

omit [NumberField F] in
theorem valued_linear_size_smul (c : F) (u : K) : η.valued_linear_size v B (c • u) = v c * η.valued_linear_size v B u := by
  have h : ∀ φ : η.poi_100 v B, ‖φ.1 (c • u)‖ = v c * ‖φ.1 u‖ := fun φ ↦ by
    rw [Algebra.smul_def, map_mul, norm_mul, norm_map_of_point φ.2]
  simp only [valued_linear_size, h]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm

theorem valued_linear_size_mul_le (u w : K) : η.valued_linear_size v B (u * w) ≤ η.valued_linear_size v B u * η.valued_linear_size v B w := by
  obtain ⟨φ, hφ, h⟩ := η.exists_embedding_attaining_size (v := v) (B := B) (u * w)
  rw [h, map_mul, norm_mul]
  exact mul_le_mul (embedding_norm_le_local_size hφ u) (embedding_norm_le_local_size hφ w) (norm_nonneg _) (valued_linear_size_nonneg u)

theorem valued_linear_size_prod_le {ι : Type*} (s : Finset ι) (u : ι → K) :
    η.valued_linear_size v B (∏ i ∈ s, u i) ≤ ∏ i ∈ s, η.valued_linear_size v B (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨φ, -, h⟩ := η.exists_embedding_attaining_size (v := v) (B := B) 1
    simp [h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (valued_linear_size_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (valued_linear_size_nonneg _))

theorem valued_linear_size_pow (u : K) (j : ℕ) : η.valued_linear_size v B (u ^ j) = η.valued_linear_size v B u ^ j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, h⟩ := η.exists_embedding_attaining_size (v := v) (B := B) (u ^ j)
    rw [h, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (embedding_norm_le_local_size hφ u) j
  · obtain ⟨φ, hφ, h⟩ := η.exists_embedding_attaining_size (v := v) (B := B) u
    rw [h, ← norm_pow, ← map_pow]
    exact embedding_norm_le_local_size hφ _

theorem valued_size_aeval_le {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) {M : ℝ} (h : ∀ i, v (Q.coeff i) ≤ M) :
    η.valued_linear_size v B (aeval η.T Q) ≤ (D + 1) * M := by
  obtain ⟨φ, hφ, he⟩ := η.exists_embedding_attaining_size (v := v) (B := B) (aeval η.T Q)
  obtain ⟨hσ, j, -, hT⟩ := embedding_of_mem_points hφ
  rw [he, derivation_aeval_eq hσ hT]
  exact norm_eval_le_of_coeff_le ((natDegree_map_le).trans hQ) (fun i ↦ (norm_coeff_map_embedding Q i).trans_le (h i)) j

theorem local_value_condition.valued_linear_size_bound_1 {u : K} (hu : η.local_value_condition B u) (i : ℕ) :
    v ((η.polynomial_of_adjoin_element u).coeff i) ≤ degree_constant_1 B * η.residue_degree_eq_finrank_of_surjective * η.valued_linear_size v B u := by
  rw [mul_assoc, ← norm_coeff_map_embedding]
  refine norm_coeff_le_of_eval_le ((natDegree_map_le).trans hu.adjoin_polynomial_degree_le) (fun j hj ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := adjoin_relation_factorization η v.embedding (transcendental_parameter j)
  rw [eval_map, (he u hu.1).1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖φ a u‖ ≤ ∑ _a : Fin η.residue_degree_eq_finrank_of_surjective, η.valued_linear_size v B u :=
        Finset.sum_le_sum fun a _ ↦ embedding_norm_le_local_size (zero_locus_subset_points hj (hφ ▸ Set.mem_range_self a)) u
    _ = η.residue_degree_eq_finrank_of_surjective * η.valued_linear_size v B u := by simp

theorem local_value_condition.valued_linear_size_power_bound {D : ℕ} {u : K} (hu : η.local_value_condition D u) (hD : η.residue_degree_eq_finrank_of_surjective * D ≤ B) (i j : ℕ) :
    v (((η.adjoin_relation_polynomial u).coeff j).coeff i) ≤
      degree_constant_1 B * 2 ^ η.residue_degree_eq_finrank_of_surjective * max 1 (η.valued_linear_size v B u) ^ η.residue_degree_eq_finrank_of_surjective := by
  rw [mul_assoc, ← norm_coeff_map_embedding]
  have exists_weighted_homogeneous_monic_relation : (((η.adjoin_relation_polynomial u).coeff j).map v.embedding).natDegree ≤ B :=
    (natDegree_map_le).trans ((hu.nat_degree_relation_coeff_le j).trans
      ((Nat.mul_le_mul_right D (Nat.sub_le _ _)).trans hD))
  refine norm_coeff_le_of_eval_le exists_weighted_homogeneous_monic_relation (fun k hk ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := adjoin_relation_factorization η v.embedding (transcendental_parameter k)
  have hc := congrArg (fun P ↦ P.coeff j) (he u hu.1).2
  simp only [coeff_map, coe_eval₂RingHom] at hc
  rw [eval_map, hc]
  have hM : ∀ a, ‖φ a u‖ ≤ max 1 (η.valued_linear_size v B u) := fun a ↦
    (embedding_norm_le_local_size (zero_locus_subset_points hk (hφ ▸ Set.mem_range_self a)) u).trans (le_max_right _ _)
  refine (norm_coeff_prod_sub_le _ (zero_le_one.trans (le_max_left _ _)) hM j).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)) (by positivity)

end Frame

end w_arith.scalar_extension_condition_1
