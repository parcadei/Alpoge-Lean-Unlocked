import P.ExistsHomogeneousExtension_M82765
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def polynomial_coordinate_endomorphism (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    Pol_101 K (fun _ : ι × Fin d => n) →ₐ[K] Pol_101 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c q.2 a) *
      exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (q.1, a))

section h_arg_6022

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def atlas_complexity_filtration (ω : σ → ℝ) (s : ℝ) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F γ := (weighted_polynomial_subspace p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using pow_mem_weighted_polynomial_subspace (zero_mem (weighted_polynomial_subspace p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using mul_mem_filtration_add ha hb

variable {p}

private theorem weighted_coordinate_mem_subspace (ω : σ → ℝ) (v : RelationTerm dep) :
    (X v : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp [mem_weighted_polynomial_subspace_iff, support_X, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

private theorem const_mem_weight_zero (ω : σ → ℝ) (x : K) : (C x : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω 0 := by
  rw [mem_weighted_polynomial_subspace_iff]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, map_zero]

private theorem mem_scaled_filtration_iff {ω : σ → ℝ} {s : ℝ} {γ : ℤ} {x : Pol_101 K dep} :
    x ∈ (atlas_complexity_filtration p ω s).F γ ↔ x ∈ weighted_polynomial_subspace p dep K ω (s * γ) := Iff.rfl

end h_arg_6022

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem lifted_variable_mem_weight_filtration (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : RelationTerm fun _ : ι × Fin d => n) :
    polynomial_coordinate_endomorphism p K ι d n c (X v) ∈
      weighted_polynomial_subspace p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (ω v.1.1.1 * exists_monic_division_degree_bound p v) := by
  let Φ := atlas_complexity_filtration p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have exists_weighted_homogeneous_monic_relation (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 v.1.2 (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [mem_scaled_filtration_iff, exists_weighted_homogeneous_monic_relation]
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with h
    · exact weighted_coordinate_mem_subspace (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (Pol_101 K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [mem_scaled_filtration_iff, Int.cast_zero, mul_zero, algebraMap_eq]
    exact const_mem_weight_zero _ x
  have height_bihomogeneous_le := MultivariatePolynomial_2.witt_coefficient_condition.arithmeticAction_1 hC c huni v.1.1.2 v.1.2 le_rfl
  rw [mem_scaled_filtration_iff, exists_weighted_homogeneous_monic_relation] at height_bihomogeneous_le
  rw [polynomial_coordinate_endomorphism, ev_variable]
  exact height_bihomogeneous_le

theorem transformed_monomial_mem_weighted_subspace (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (a : Mat_100 (fun _ : ι × Fin d => n)) :
    polynomial_coordinate_endomorphism p K ι d n c (monomial a 1) ∈
      weighted_polynomial_subspace p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (finrank_adjoin_le_card_of_galois_labels p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero => simpa [finrank_adjoin_le_card_of_galois_labels] using const_mem_weight_zero (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow, support_partial_degree_add]
    convert mul_mem_filtration_add (pow_mem_weighted_polynomial_subspace (lifted_variable_mem_weight_filtration c ω v) k) ih using 2
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

theorem eval_comp_coordinate_endomorphism (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : WittCoordinateLift p (ι × Fin d) S) :
    (ev K (fun _ : ι × Fin d => n) z).comp (polynomial_coordinate_endomorphism p K ι d n c) =
      ev K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [polynomial_coordinate_endomorphism]
  have is_unit_of_matrix_base_change (Q : Pol_101 K (fun _ : ι × Fin d => n)) := map_coordinate_eval (ev K (fun _ : ι × Fin d => n) z)
    (fun q => ∑ a : Fin d, WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c q.2 a) *
      exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext is_unit_of_matrix_base_change).trans (ev_eq_of_truncate_eq fun q => ?_)
  simp only [WittCoordinateLift.map, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_
    (truncate_eval_universal_witt (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a))
  congr 1
  ext i
  simp [WittVector.map_coeff]

theorem eval_universal_variable_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    polynomial_coordinate_endomorphism p K ι d n c (disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) K (X q)) =
      disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have house_zero_2 : polynomial_coordinate_endomorphism p K ι d n c ((exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) * (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [exists_universal_support_polynomial]
    · rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hn, polynomial_coordinate_endomorphism, ev_variable]
      dsimp only [MultivariatePolynomialTheory.relation_term_of_lt]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [disjoint_average_norm_dist_bounds, aeval_X, map_pow, house_zero_2, sum_pow_char_pow, map_sum, map_mul, mul_pow, aeval_C,
    algebraMap_eq]

end ExplicitBounds_1.ArithmeticCoefficients
