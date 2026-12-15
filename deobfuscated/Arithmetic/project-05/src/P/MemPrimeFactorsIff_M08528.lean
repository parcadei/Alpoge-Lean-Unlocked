module

public import P.TendstoLogRatioAndDepthNonneg_M96899

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
namespace ResidueDerivationData

theorem mem_prime_factors_iff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ ultrametric_theta_torsion_criterion m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem theta_torsion_singleton (ℓ : Nat.Primes) : ultrametric_theta_torsion_criterion ℓ = {ℓ} := by
  ext galois_coordinate_eq
  rw [mem_prime_factors_iff, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem sum_log_primes_of_squarefree {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem squarefree_prod_primes {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : UltrafilterScale} (S : ResidueDerivationData R)

abbrev torus_realization_of_sequences (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.TorusCoordinateRealization :=
  fun i ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_local_dist {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) {x z : S.X} {y y'} (hy : S.SubmoduleLimitModel y x.1)
    (hy' : S.SubmoduleLimitModel y' z.1) : Tendsto (S.torus_coordinate_gap u (S.torus_realization_of_sequences u y) (S.torus_realization_of_sequences u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.exists_alg_closed_valuation_extension (.fin u)).ν x) ((S.exists_alg_closed_valuation_extension (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.filter_of_affine_relations h).submodule_limit_compatibility x y hy
  obtain ⟨b', e'⟩ := (S.filter_of_affine_relations h).submodule_limit_compatibility z y' hy'
  rw [e, e']
  exact (S.filter_of_affine_relations h).dist_eq_sqrt_sum_sq _ _ b b'

theorem normalized_local_dist_sq {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.torus_coordinate_gap u (S.torus_realization_of_sequences u y) (S.torus_realization_of_sequences u y') i =
      (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ * dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [torus_coordinate_gap]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [torus_realization_of_sequences, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (mem_prime_factors_iff.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem local_idempotent_distance_le {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h_loc_1138 : Nat.Primes} (hP : P i = h_loc_1138) (supported_relation_weight : ∀ ℓ ∈ ultrametric_theta_torsion_criterion (u i),
      dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y' i)) ≤ dist ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (y' i))) :
    S.torus_coordinate_gap u (S.torus_realization_of_sequences u y) (S.torus_realization_of_sequences u y') i ≤ S.torus_coordinate_gap P (S.torus_realization_of_sequences P y) (S.torus_realization_of_sequences P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log h_loc_1138 := Real.log_pos (by exact_mod_cast h_loc_1138.2.one_lt)
  rw [S.normalized_local_dist_sq h, S.normalized_local_dist_sq (hP ▸ h_loc_1138.2.squarefree), hP, theta_torsion_singleton, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_log_primes_of_squarefree h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (supported_relation_weight ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem finite_affine_relation_system {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ ultrametric_theta_torsion_criterion (u i)) : (PadicComplexValuation.fin fun i => (ℓ i : ℕ)).AffineRelationSystem R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [PadicComplexValuation.u, algebraic_relation_of_cofinite_specializations, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (mem_prime_factors_iff.1 mem)

theorem valuation_distance_le {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.exists_alg_closed_valuation_extension (.fin u)).ν x) ((S.exists_alg_closed_valuation_extension (.fin u)).ν z) ≤
        dist ((S.exists_alg_closed_valuation_extension (.fin P)).ν x) ((S.exists_alg_closed_valuation_extension (.fin P)).ν z) := by
  have pick : ∀ i, ∃ h_loc_1138 : Nat.Primes, 2 ≤ u i → h_loc_1138 ∈ ultrametric_theta_torsion_criterion (u i) ∧ ∀ ℓ ∈ ultrametric_theta_torsion_criterion (u i),
      dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (S.rep x i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (S.rep z i)) ≤
        dist ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (S.rep x i)) ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨h_loc_1138, h₀⟩ := (ultrametric_theta_torsion_criterion (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (S.rep x i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, mem_prime_factors_iff.2 hp⟩
      exact ⟨h_loc_1138, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ ultrametric_theta_torsion_criterion (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => mem_prime_factors_iff.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendsto_local_dist h (S.rep_limit_model x) (S.rep_limit_model z))
    (S.tendsto_local_dist (finite_affine_relation_system h mem) (S.rep_limit_model x) (S.rep_limit_model z)) ?_)
  exact h.1.mono fun i hi => S.local_idempotent_distance_le (sq i) hi rfl (hℓ i hi).2

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
