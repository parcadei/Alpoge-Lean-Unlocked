module
public import P.TendstoLogRatioAndDepthNonneg_M96899

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
namespace ResidueDerivationData

theorem mem_prime_factors_iff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ ultrametric_theta_torsion_criterion m ↔ (ℓ : ℕ) ∈ m.primeFactors :=
  Finset.mem_subtype

theorem theta_torsion_singleton (ℓ : Nat.Primes) : ultrametric_theta_torsion_criterion ℓ = {ℓ} := by
  ext q
  rw [mem_prime_factors_iff, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩

theorem sum_log_primes_of_squarefree {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ = Real.log m := by
  have hm : m ≠ 0 := by rintro rfl; exact not_squarefree_zero h
  refine (Finset.sum_subtype_eq_sum_filter (s := m.primeFactors) (fun p : ℕ => Real.log p)).trans ?_
  rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp,
    ← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne',
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]

theorem squarefree_prod_primes {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ P ∈ s, P.Prime := fun P hP => h P (Finset.mem_insert_of_mem hP)
    have hcop : a.Coprime (∏ P ∈ s, P) := Nat.Coprime.prod_right fun P hP =>
      (Nat.coprime_primes (h a (Finset.mem_insert_self a s)) (hs P hP)).2 fun e => ha (e ▸ hP)
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨(h a (Finset.mem_insert_self a s)).prime.squarefree, ih hs⟩

variable {R : UltrafilterScale} (S : ResidueDerivationData R)

abbrev torus_realization_of_sequences (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.TorusCoordinateRealization :=
  fun i ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_local_dist {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) {x z : S.X} {y y'} (hy : S.SubmoduleLimitModel y x.1)
    (hy' : S.SubmoduleLimitModel y' z.1) : Tendsto (S.torus_coordinate_gap u (S.torus_realization_of_sequences u y) (S.torus_realization_of_sequences u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.exists_alg_closed_valuation_extension (.fin u)).ν x) ((S.exists_alg_closed_valuation_extension (.fin u)).ν z) ^ 2)) := by
  have L := S.filter_of_affine_relations h
  obtain ⟨hb, hx⟩ := L.submodule_limit_compatibility x y hy
  obtain ⟨hb', hz⟩ := L.submodule_limit_compatibility z y' hy'
  rw [hx, hz]
  exact L.dist_eq_sqrt_sum_sq _ _ hb hb'

theorem normalized_local_dist_sq {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.torus_coordinate_gap u (S.torus_realization_of_sequences u y) (S.torus_realization_of_sequences u y') i =
      (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ * dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  unfold torus_coordinate_gap torus_realization_of_sequences
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hf : (u i).factorization ℓ = 1 :=
    Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (mem_prime_factors_iff.1 hℓ))
  simp [hf]

theorem local_idempotent_distance_le {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h_loc_1138 : Nat.Primes} (hP : P i = h_loc_1138) (supported_relation_weight : ∀ ℓ ∈ ultrametric_theta_torsion_criterion (u i),
      dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y' i)) ≤ dist ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (y' i))) :
    S.torus_coordinate_gap u (S.torus_realization_of_sequences u y) (S.torus_realization_of_sequences u y') i ≤ S.torus_coordinate_gap P (S.torus_realization_of_sequences P y) (S.torus_realization_of_sequences P y') i := by
  have hPi : Squarefree (P i) := hP ▸ h_loc_1138.2.prime.squarefree
  rw [S.normalized_local_dist_sq h y y', S.normalized_local_dist_sq hPi y y', hP, theta_torsion_singleton, Finset.sum_singleton]
  have hl : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hl₀ : 0 < Real.log (h_loc_1138 : ℕ) := Real.log_pos (by exact_mod_cast h_loc_1138.2.one_lt)
  have hsum : ∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ * dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (y' i)) ^ 2 ≤
      Real.log (u i) * dist ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (y' i)) ^ 2 := by
    rw [← sum_log_primes_of_squarefree h, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (supported_relation_weight ℓ hℓ) 2) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  calc _ ≤ Real.log (u i) * dist ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (y i)) ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (y' i)) ^ 2 /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum (mul_nonneg hl.le (sq_nonneg _))
    _ = _ := by rw [mul_div_mul_left _ _ hl.ne', mul_div_mul_left _ _ hl₀.ne']

theorem finite_affine_relation_system {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ ultrametric_theta_torsion_criterion (u i)) : (PadicComplexValuation.fin fun i => (ℓ i : ℕ)).AffineRelationSystem R := by
  obtain ⟨h2, ⟨C, hC⟩, -⟩ := h
  refine ⟨Filter.Eventually.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun v wed_100 => PadicComplexValuation.noConfusion wed_100⟩
  filter_upwards [hC, hℓ, h2] with i hi hl h2i
  have hu : (u i : ℕ) ≠ 0 := by change 2 ≤ u i at h2i; omega
  have hle : (ℓ i : ℕ) ≤ u i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.dvd_of_mem_primeFactors (mem_prime_factors_iff.1 hl))
  change |(((u i : ℕ) : ℤ) : ℝ)| ≤ _ at hi
  change |((((ℓ i : ℕ)) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_natCast, Nat.abs_cast] at hi ⊢
  exact le_trans (by exact_mod_cast hle) hi

theorem valuation_distance_le {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.exists_alg_closed_valuation_extension (.fin u)).ν x) ((S.exists_alg_closed_valuation_extension (.fin u)).ν z) ≤
        dist ((S.exists_alg_closed_valuation_extension (.fin P)).ν x) ((S.exists_alg_closed_valuation_extension (.fin P)).ν z) := by
  have key : ∀ i, ∃ h_loc_1138 : Nat.Primes, (ultrametric_theta_torsion_criterion (u i)).Nonempty → h_loc_1138 ∈ ultrametric_theta_torsion_criterion (u i) ∧ ∀ ℓ ∈ ultrametric_theta_torsion_criterion (u i),
      dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (S.rep x i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (S.rep z i)) ≤
        dist ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (S.rep x i)) ((S.A.pl h_loc_1138).exists_fixed_tripotent_of_idempotent (S.rep z i)) := by
    intro i
    by_cases hs : (ultrametric_theta_torsion_criterion (u i)).Nonempty
    · obtain ⟨h_loc_1138, hm, hmax⟩ := Finset.exists_max_image _
        (fun ℓ : Nat.Primes => dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (S.rep x i)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (S.rep z i))) hs
      exact ⟨h_loc_1138, fun _ => ⟨hm, hmax⟩⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h' => absurd h' hs⟩
  choose ℓ hℓ using key
  have h2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := h.1
  have eva_108 : ∀ᶠ i in (R.U : Filter ℕ), (ultrametric_theta_torsion_criterion (u i)).Nonempty := h2.mono fun i hi =>
    ⟨⟨(u i).minFac, Nat.minFac_prime (by omega)⟩,
      mem_prime_factors_iff.2 (Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)⟩
  have hmem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ ultrametric_theta_torsion_criterion (u i) := eva_108.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, hmem.mono fun i hi => mem_prime_factors_iff.1 hi, ?_⟩
  have hle := le_of_tendsto_of_tendsto (S.tendsto_local_dist h (S.rep_limit_model x) (S.rep_limit_model z))
    (S.tendsto_local_dist (finite_affine_relation_system h hmem) (S.rep_limit_model x) (S.rep_limit_model z)) (by
      filter_upwards [h2, eva_108] with i hi hn
      exact S.local_idempotent_distance_le (sq i) hi rfl (hℓ i hn).2)
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hle

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
