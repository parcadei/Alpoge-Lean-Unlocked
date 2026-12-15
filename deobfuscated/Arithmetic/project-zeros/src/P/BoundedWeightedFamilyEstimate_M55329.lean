module
public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteIndexData.IsometricOrbits
open Ari_102 Ari_102.PrimeLocalAnalysis

abbrev prime_measure_product (I : Finset prime_measure_index) : Type := (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))

theorem uniform_criterion_iff_congruent {S : Finset prime_measure_index} {ω ω' : characteristic_locus} : (exists_common_exceptional_integer S) ω ω' ↔ ∀ n ∉ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m
    funext m
    exact h m.1 m.2

theorem invariant_pair_approximation_iff {S : Finset prime_measure_index} {ω ω' : characteristic_locus} : (exists_integral_tuple_of_valuation_bound S) ω ω' ↔ ∀ n ∈ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : S => ω m) = fun m : S => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : S => ω m) = fun m : S => ω' m
    funext m
    exact h m.1 m.2

theorem renaming_of_coordinate_dependence {g : Equiv.Perm characteristic_locus} {S : Finset prime_measure_index} (h₁ : ∀ ω, ∀ n ∉ S, g ω n = ω n)
    (h₂ : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → ∀ n ∈ S, g ω n = g ω' n) : Renaming g S :=
  ⟨fun ω => uniform_criterion_iff_congruent.2 (h₁ ω), fun ω ω' h => invariant_pair_approximation_iff.2 (h₂ ω ω' (invariant_pair_approximation_iff.1 h))⟩

def flat_bound_of_surjective_tests (I : Finset prime_measure_index) (ω : characteristic_locus) (x : prime_measure_product I) : characteristic_locus := fun n => if h : n ∈ I then x ⟨n, h⟩ else ω n

theorem flat_bound_coordinate_projection (I : Finset prime_measure_index) (ω : characteristic_locus) : flat_bound_of_surjective_tests I ω (fin_110 I ω) = ω := by
  funext n
  unfold flat_bound_of_surjective_tests fin_110
  split_ifs <;> rfl

theorem projection_update (I : Finset prime_measure_index) (ω : characteristic_locus) (x : prime_measure_product I) : fin_110 I (flat_bound_of_surjective_tests I ω x) = x := by
  funext n
  simp [flat_bound_of_surjective_tests, fin_110, n.2]

theorem update_apply_of_not_mem {I : Finset prime_measure_index} (ω : characteristic_locus) (x : prime_measure_product I) {n : prime_measure_index} (h : n ∉ I) : flat_bound_of_surjective_tests I ω x n = ω n := by
  simp [flat_bound_of_surjective_tests, h]

theorem extend_apply_of_mem {I : Finset prime_measure_index} (ω : characteristic_locus) (x : prime_measure_product I) {n : prime_measure_index} (h : n ∈ I) : flat_bound_of_surjective_tests I ω x n = x ⟨n, h⟩ := by
  simp [flat_bound_of_surjective_tests, h]

theorem update_update (I : Finset prime_measure_index) (ω : characteristic_locus) (x y : prime_measure_product I) : flat_bound_of_surjective_tests I (flat_bound_of_surjective_tests I ω x) y = flat_bound_of_surjective_tests I ω y := by
  funext n
  unfold flat_bound_of_surjective_tests
  split_ifs <;> rfl

def semilinear_degree_transfer (I : Finset prime_measure_index) (Φ : characteristic_locus → Equiv.Perm (prime_measure_product I))
    (hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω') : Equiv.Perm characteristic_locus where
  toFun ω := flat_bound_of_surjective_tests I ω (Φ ω (fin_110 I ω))
  invFun ω := flat_bound_of_surjective_tests I ω ((Φ ω).symm (fin_110 I ω))
  left_inv ω := by
    have h : Φ (flat_bound_of_surjective_tests I ω (Φ ω (fin_110 I ω))) = Φ ω := hΦ _ _ fun n hn => update_apply_of_not_mem _ _ hn
    simp only [h, projection_update, Equiv.symm_apply_apply, update_update, flat_bound_coordinate_projection]
  right_inv ω := by
    have h : Φ (flat_bound_of_surjective_tests I ω ((Φ ω).symm (fin_110 I ω))) = Φ ω := hΦ _ _ fun n hn => update_apply_of_not_mem _ _ hn
    simp only [h, projection_update, Equiv.apply_symm_apply, update_update, flat_bound_coordinate_projection]

section Twist

variable {I : Finset prime_measure_index} {Φ : characteristic_locus → Equiv.Perm (prime_measure_product I)} {hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω'}

theorem projection_bound_eq (ω : characteristic_locus) : semilinear_degree_transfer I Φ hΦ ω = flat_bound_of_surjective_tests I ω (Φ ω (fin_110 I ω)) := rfl

theorem inverse_coordinate_replacement (ω : characteristic_locus) : (semilinear_degree_transfer I Φ hΦ).symm ω = flat_bound_of_surjective_tests I ω ((Φ ω).symm (fin_110 I ω)) := rfl

theorem renaming_of_degree_transfer {S : Finset prime_measure_index} (hIS : I ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → Φ ω = Φ ω') :
    Renaming (semilinear_degree_transfer I Φ hΦ) S := by
  refine renaming_of_coordinate_dependence (fun ω n hn => update_apply_of_not_mem _ _ fun h => hn (hIS h)) fun ω ω' h n hn => ?_
  rw [projection_bound_eq, projection_bound_eq, hS ω ω' h]
  have hx : fin_110 I ω = fin_110 I ω' := funext fun m => h m.1 (hIS m.2)
  rw [hx]
  by_cases hn' : n ∈ I
  · rw [extend_apply_of_mem _ _ hn', extend_apply_of_mem _ _ hn']
  · rw [update_apply_of_not_mem _ _ hn', update_apply_of_not_mem _ _ hn', h n hn]

end Twist

def bounded_weighted_family_estimate (D : Finset prime_measure_index) (σ : characteristic_locus → (n : prime_measure_index) → Equiv.Perm (Fin (SizedAtLeastTwo.size n)))
    (hD : ∀ ω n, n ∉ D → σ ω n = 1) (hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω') : Equiv.Perm characteristic_locus where
  toFun ω n := σ ω n (ω n)
  invFun ω n := (σ ω n).symm (ω n)
  left_inv ω := by
    have h : σ (fun n => σ ω n (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.symm_apply_apply]
  right_inv ω := by
    have h : σ (fun n => (σ ω n).symm (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.apply_symm_apply]

section ExtendedAuxiliaryPolynomialBounds

variable {D : Finset prime_measure_index} {σ : characteristic_locus → (n : prime_measure_index) → Equiv.Perm (Fin (SizedAtLeastTwo.size n))}
  {hD : ∀ ω n, n ∉ D → σ ω n = 1} {hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω'}

theorem weighted_family_apply (ω : characteristic_locus) (n : prime_measure_index) : bounded_weighted_family_estimate D σ hD hσ ω n = σ ω n (ω n) := rfl

theorem coordinate_permutation_symm_apply (ω : characteristic_locus) (n : prime_measure_index) : (bounded_weighted_family_estimate D σ hD hσ).symm ω n = (σ ω n).symm (ω n) := rfl

theorem family_eq_self_off_set (ω : characteristic_locus) {n : prime_measure_index} (hn : n ∉ D) : bounded_weighted_family_estimate D σ hD hσ ω n = ω n := by
  rw [weighted_family_apply, hD ω n hn]
  rfl

theorem inverse_outside_support (ω : characteristic_locus) {n : prime_measure_index} (hn : n ∉ D) : (bounded_weighted_family_estimate D σ hD hσ).symm ω n = ω n := by
  rw [coordinate_permutation_symm_apply, hD ω n hn]
  rfl

theorem renaming_of_bounded_family {S : Finset prime_measure_index} (h_mem_2232 : D ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → σ ω = σ ω') :
    Renaming (bounded_weighted_family_estimate D σ hD hσ) S := by
  refine renaming_of_coordinate_dependence (fun ω n hn => family_eq_self_off_set ω fun h => hn (h_mem_2232 h)) fun ω ω' h n hn => ?_
  rw [weighted_family_apply, weighted_family_apply, hS ω ω' h, h n hn]

end ExtendedAuxiliaryPolynomialBounds

end ExtendedRiemannHypothesis_1.FiniteIndexData.IsometricOrbits
