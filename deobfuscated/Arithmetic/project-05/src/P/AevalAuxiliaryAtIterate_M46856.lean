module
public import P.AevalSmulOfIsHomogeneous_M41998

@[expose] public section

noncomputable section

namespace Corollaries_1

open MvPolynomial ridout_form_condition

namespace ProjectiveLineMap

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveLineMap F d) (β : F)

def algebraic_iterate_condition (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  aeval ![a, 1] (f.binary_auxiliary_polynomial_1 β i) = 0 ∧ ∀ s < i, aeval ![a, 1] (f.binary_auxiliary_polynomial_1 β s) ≠ 0

def algebraic_element_condition (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  f.algebraic_iterate_condition β i a ∧ aeval ![a, 1] (pderiv 0 (f.binary_auxiliary_polynomial_1 β i)) ≠ 0

theorem root_index_unique {i j : ℕ} {a : AlgebraicClosure F} (hi : f.algebraic_iterate_condition β i a)
    (hj : f.algebraic_iterate_condition β j a) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

theorem eventually_avoids_finite_set {E : Set (AlgebraicClosure F)} (hE : E.Finite) :
    ∃ L, ∀ i ≥ L, ∀ a ∈ E, ¬ f.algebraic_iterate_condition β i a := by
  have hfin : {i | ∃ a ∈ E, f.algebraic_iterate_condition β i a}.Finite := by
    refine (hE.biUnion fun a _ => Set.Subsingleton.finite (s := {i | f.algebraic_iterate_condition β i a})
      fun i hi j hj => f.root_index_unique β hi hj).subset ?_
    rintro i ⟨a, ha, h⟩
    exact Set.mem_biUnion ha h
  obtain ⟨L, hL⟩ := hfin.bddAbove
  exact ⟨L + 1, fun i hi a ha h => by have := hL ⟨a, ha, h⟩; omega⟩


theorem algebra_map_iterate_apply (k : ℕ) (x : Fin 2 → F) :
    algebraMap F (AlgebraicClosure F) ∘ (f.apply^[k] x) = f.algebraic_pair_transform^[k] (algebraMap F _ ∘ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext e
    simp only [Function.comp_apply, apply, algebraic_pair_transform]
    rw [MvPolynomial.aeval_algebraMap_apply]
    rfl

theorem aeval_auxiliary_at_iterate (s k : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval (f.algebraic_pair_transform^[k] x) (f.binary_auxiliary_polynomial_1 β s) = aeval x (f.binary_auxiliary_polynomial_1 β (s + k)) := by
  rw [auxiliary_polynomial_add_iterates, aeval_bind₁, aeval_iterate_forms]

theorem eventually_avoids_affine_orbit : ∃ L, ∀ i ≥ L, ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
    ¬ f.algebraic_iterate_condition β i (algebraMap F _ (hypersurface_of_finite_trdeg (f.apply^[k] ![β, 1]))) := by
  set b : Fin 2 → AlgebraicClosure F := ![algebraMap F _ β, 1] with hb
  have key : ∀ i k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      f.algebraic_iterate_condition β i (algebraMap F _ (hypersurface_of_finite_trdeg (f.apply^[k] ![β, 1]))) →
      aeval b (f.binary_auxiliary_polynomial_1 β (i + k)) = 0 ∧ ∀ s < i, aeval b (f.binary_auxiliary_polynomial_1 β (s + k)) ≠ 0 := by
    intro i k hk h
    have hz : f.algebraic_pair_transform^[k] b = algebraMap F _ ∘ (f.apply^[k] ![β, 1]) := by
      rw [algebra_map_iterate_apply]
      congr 1
      funext e
      fin_cases e <;> simp [hb]
    have coordinate_height_bound_one : (f.algebraic_pair_transform^[k] b) 1 ≠ 0 := by simpa [hz] using hk
    have h_loc_12351 : f.algebraic_pair_transform^[k] b = (f.algebraic_pair_transform^[k] b) 1 •
        ![algebraMap F _ (hypersurface_of_finite_trdeg (f.apply^[k] ![β, 1])), 1] := by
      rw [hz]
      funext e
      fin_cases e
      · simp only [Function.comp_apply, hypersurface_of_finite_trdeg, map_div₀, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        field_simp [by simpa using hk]
      · simp
    have aev_102 : ∀ s, aeval b (f.binary_auxiliary_polynomial_1 β (s + k)) = (f.algebraic_pair_transform^[k] b) 1 ^ d ^ s *
        aeval ![algebraMap F _ (hypersurface_of_finite_trdeg (f.apply^[k] ![β, 1])), 1] (f.binary_auxiliary_polynomial_1 β s) := by
      intro s
      rw [← aeval_auxiliary_at_iterate, ← aeval_smul_of_is_homogeneous
        (f.binary_auxiliary_is_homogeneous β s), ← h_loc_12351]
    exact ⟨by rw [aev_102, h.1, mul_zero], fun s hs => by
      rw [aev_102]
      exact mul_ne_zero (pow_ne_zero _ coordinate_height_bound_one) (h.2 s hs)⟩
  by_cases hper : ∃ m, 1 ≤ m ∧ aeval b (f.binary_auxiliary_polynomial_1 β m) = 0
  · obtain ⟨m, hm1, hm⟩ := hper
    have hy : f.algebraic_pair_transform^[m] b = (f.algebraic_pair_transform^[m] b) 1 • b := by
      have hT := hm
      rw [show m = 0 + m by simp, ← aeval_auxiliary_at_iterate] at hT
      simp only [binary_auxiliary_polynomial_1, iterate_forms, map_sub, map_mul, aeval_X, aeval_C] at hT
      funext e
      fin_cases e
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hb,
          Matrix.cons_val_zero]
        linear_combination hT
      · simp [hb]
    have hmul : ∀ q, aeval b (f.binary_auxiliary_polynomial_1 β (q * m)) = 0 := by
      intro q
      induction q with
      | zero => simp [hb, binary_auxiliary_polynomial_1, iterate_forms]
      | succ q ih =>
        rw [Nat.succ_mul, ← aeval_auxiliary_at_iterate, hy,
          aeval_smul_of_is_homogeneous (f.binary_auxiliary_is_homogeneous β _), ih, mul_zero]
    refine ⟨m + 1, fun i hi k hk h => ?_⟩
    obtain ⟨-, stable_subspace_of_commuting_span⟩ := key i k hk h
    have h1 : k < k / m * m + m := Nat.lt_div_mul_add (by omega)
    have h2 : k / m * m ≤ k := Nat.div_mul_le_self k m
    refine stable_subspace_of_commuting_span ((k / m + 1) * m - k) (by rw [Nat.succ_mul]; omega) ?_
    rw [show (k / m + 1) * m - k + k = (k / m + 1) * m by rw [Nat.succ_mul]; omega]
    exact hmul _
  · push Not at hper
    exact ⟨1, fun i hi k hk h => hper (i + k) (by omega) (key i k hk h).1⟩

theorem finite_set_orbit_avoidance {i D : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.algebraic_element_condition β i a) (hD : D ≤ s.card) (eva_108 : s.Nonempty)
    (h_mem_847 : ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      ¬ f.algebraic_iterate_condition β i (algebraMap F _ (hypersurface_of_finite_trdeg (f.apply^[k] ![β, 1])))) :
    ∃ g h : Polynomial F, D ≤ g.natDegree ∧ f.root_multiplicity_condition β i g ∧
      exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) = g * h ∧ IsCoprime g h := by
  classical
  set P := exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) with h_loc_20177
  set Q := Polynomial.derivative P * ∏ s ∈ Finset.range i, exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β s) with h_loc_22225
  have hQ : ∀ a : AlgebraicClosure F, Polynomial.aeval a Q ≠ 0 ↔
      Polynomial.aeval a (Polynomial.derivative P) ≠ 0 ∧
        ∀ s < i, Polynomial.aeval a (exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β s)) ≠ 0 := fun a => by
    simp [h_loc_22225, Finset.prod_ne_zero_iff]
  obtain ⟨a₀, ha₀⟩ := eva_108
  have hP0 : P ≠ 0 := fun h => (hs a₀ ha₀).2 (by
    rw [← aeval_reindexed_coordinate, ← specialization_commutes_with_partial_derivative, ← h_loc_20177, h]; simp)
  set g := ((UniqueFactorizationMonoid.normalizedFactors P).filter fun q => IsCoprime q Q).prod
    with h_arg_11927
  have scaled_root_bound : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 ↔
      Polynomial.aeval a P = 0 ∧ Polynomial.aeval a Q ≠ 0 := fun a => by
    rw [h_arg_11927, map_multiset_prod, Multiset.prod_eq_zero_iff]
    constructor
    · rintro hmem
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hmem
      obtain ⟨hq, hcop⟩ := Multiset.mem_filter.1 hq
      refine ⟨Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq) hqa, ?_⟩
      exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) q
        Q).1 hcop a).resolve_left (not_not.mpr hqa)
    · rintro ⟨hPa, hQa⟩
      have height_bound_prod : Polynomial.aeval a (UniqueFactorizationMonoid.normalizedFactors P).prod = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
          (UniqueFactorizationMonoid.prod_normalizedFactors hP0).symm.dvd hPa
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at height_bound_prod
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 height_bound_prod
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hcop : IsCoprime q Q := (Irreducible.coprime_iff_not_dvd hirr).2 fun hdvd =>
        hQa (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hqa)
      exact Multiset.mem_map.2 ⟨q, Multiset.mem_filter.2 ⟨hq, hcop⟩, hqa⟩
  have hmonic : g.Monic := by
    rw [h_arg_11927, ← Multiset.map_id' (Multiset.filter _ _)]
    refine Polynomial.monic_multiset_prod_of_monic _ _ fun q hq => ?_
    have hq := (Multiset.mem_filter.1 hq).1
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
  obtain ⟨h, hgh⟩ : g ∣ P := (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    (UniqueFactorizationMonoid.prod_normalizedFactors hP0).dvd
  have hderiv : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a (Polynomial.derivative g) * Polynomial.aeval a h ≠ 0 := fun a ha => by
    have := ((hQ a).1 ((scaled_root_bound a).1 ha).2).1
    rwa [hgh, Polynomial.derivative_mul, map_add, map_mul, map_mul, ha, zero_mul,
      add_zero] at this
  have hcop : ∀ p : Polynomial F, (∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a p ≠ 0) → IsCoprime g p := fun p hp =>
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) g p).2 fun a =>
      (em (Polynomial.aeval a g = 0)).elim (fun ha => Or.inr (hp a ha)) Or.inl
  refine ⟨g, h, ?_, ⟨hmonic, ?_, ⟨h, hgh⟩, fun t ht => ?_, fun k hk hc => ?_⟩, hgh, ?_⟩
  · refine hD.trans ((Finset.card_le_card
      (t := (g.map (algebraMap F (AlgebraicClosure F))).roots.toFinset) fun a ha => ?_).trans
      ((Multiset.toFinset_card_le _).trans ?_))
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      refine ⟨Polynomial.map_ne_zero hmonic.ne_zero, (scaled_root_bound a).2 ⟨?_, (hQ a).2 ⟨?_, ?_⟩⟩⟩
      · rw [h_loc_20177, aeval_reindexed_coordinate]
        exact (hs a ha).1.1
      · rw [h_loc_20177, specialization_commutes_with_partial_derivative, aeval_reindexed_coordinate]
        exact (hs a ha).2
      · intro t ht
        rw [aeval_reindexed_coordinate]
        exact (hs a ha).1.2 t ht
    · exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · exact hcop _ fun a ha => left_ne_zero_of_mul (hderiv a ha)
  · exact hcop _ fun a ha => ((hQ a).1 ((scaled_root_bound a).1 ha).2).2 t ht
  · apply h_mem_847 k hk
    have hz : Polynomial.aeval (algebraMap F (AlgebraicClosure F)
        (hypersurface_of_finite_trdeg (f.apply^[k] ![β, 1]))) g = 0 := by
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hc, map_zero]
    obtain ⟨hPa, hQa⟩ := (scaled_root_bound _).1 hz
    refine ⟨by rwa [h_loc_20177, aeval_reindexed_coordinate] at hPa, fun t ht => ?_⟩
    rw [← aeval_reindexed_coordinate]
    exact ((hQ _).1 hQa).2 t ht
  · exact hcop _ fun a ha => right_ne_zero_of_mul (hderiv a ha)

end ProjectiveLineMap

end Corollaries_1
