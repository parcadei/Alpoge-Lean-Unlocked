import P.TruncationIdeal_M62238

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section h_arg_5402
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def relation_term_weight_2 (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : Mat_100 dep) : ℕ :=
  Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) a

private def polynomial_parameter_hom (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    Pol_101 K dep →ₐ[K] Polynomial (Pol_101 K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def augmented_substitution (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    WittCoordinateLift p ν (Pol_101 K fun _ : ν ⊕ ν => m + 1) :=
  fun i => exists_universal_support_polynomial p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + exists_universal_support_polynomial p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def split_variables_hom_1 (m : ℕ) (K σ ν : Type) [Field K] :
    (Pol_101 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] Pol_101 (Pol_101 K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem scaled_weight_eq_weights [Fact p.Prime] {κ : Type} (a : Mat_100 fun _ : κ => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m = relation_term_weight_2 p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have wed_100 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem support_weight_lower_bound_1 {κ : Type} {t k : ℕ} {M : Pol_101 K fun _ : κ => m + 1}
    (hM : M ∈ weighted_polynomial_submodule_1 p (fun _ : κ => m + 1) K 1 t ⊓ weight_filtration_1 p (fun _ : κ => m + 1) K 1 k)
    {a : Mat_100 fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ relation_term_weight_2 p _ a ∧ relation_term_weight_2 p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := scaled_weight_eq_weights (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this

private theorem monomial_mem_weight_intersection {κ : Type} {k : ℕ} {a : Mat_100 fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ relation_term_weight_2 p _ a) (h2 : relation_term_weight_2 p _ a ≤ k * p ^ m) :
    monomial a c ∈ weighted_polynomial_submodule_1 p (fun _ : κ => m + 1) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := scaled_weight_eq_weights (p := p) a
  have h_loc_21736 : (1 : ℝ) * (p : ℝ) ^ m ≤ finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h_loc_21736 hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem weight_map_monomial {κ : Type} {dep : κ → ℕ} (b : Mat_100 dep) (c : K) :
    polynomial_parameter_hom p K dep (monomial b c) =
      Polynomial.monomial (relation_term_weight_2 p dep b) (monomial b c) := by
  classical
  rw [polynomial_parameter_hom, aeval_monomial, monomial_eq, relation_term_weight_2, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_weight_map_eq_ite {κ : Type} {dep : κ → ℕ} (P : Pol_101 K dep) (e : ℕ)
    (a : Mat_100 dep) :
    ((polynomial_parameter_hom p K dep P).coeff e).coeff a = if relation_term_weight_2 p dep a = e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [weight_map_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : relation_term_weight_2 p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem witt_map_universal_polynomial_1 {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (polynomial_parameter_hom p K dep).toRingHom (exists_universal_support_polynomial p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (exists_universal_support_polynomial p dep K l) := by
  ext n
  rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2, WittVector.map_coeff, WittVector.map_coeff]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polynomial_parameter_hom]
    erw [aeval_X]
  · simp

private theorem witt_sum_coeff_weighted_homogeneous {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : RelationTerm dep => p ^ v.1.2)
      ((exists_universal_support_polynomial p dep K l + exists_universal_support_polynomial p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : polynomial_parameter_hom p K dep ((exists_universal_support_polynomial p dep K l + exists_universal_support_polynomial p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((exists_universal_support_polynomial p dep K l + exists_universal_support_polynomial p dep K l').coeff j) := by
    have h := WittVector.map_coeff (polynomial_parameter_hom p K dep).toRingHom (exists_universal_support_polynomial p dep K l + exists_universal_support_polynomial p dep K l') j
    rw [map_add, witt_map_universal_polynomial_1, witt_map_universal_polynomial_1, ← mul_add, ← map_add,
      MultivariatePolynomial_2.teichmuller_mul_coeff_2, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := coeff_weight_map_eq_ite (p := p) ((exists_universal_support_polynomial p dep K l + exists_universal_support_polynomial p dep K l').coeff j)
    (relation_term_weight_2 p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra eva_108
  rw [if_neg fun h' => eva_108 (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem augmented_monomial_weighted_homogeneous {ν : Type} (a : Mat_100 fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : RelationTerm fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (augmented_substitution p m K ν) (monomial a c)) (relation_term_weight_2 p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, relation_term_weight_2, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (witt_sum_coeff_weighted_homogeneous _ _ _ _).pow _

private theorem exists_support_of_equal_weight {ν : Type} {M : AnalyticCoordinateData K (m + 1) ν}
    {b : Mat_100 fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (augmented_substitution p m K ν) M).support) :
    ∃ a ∈ M.support, relation_term_weight_2 p _ b = relation_term_weight_2 p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, augmented_monomial_weighted_homogeneous a _ eva_108⟩

private theorem split_variables_monomial_one {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : Mat_100 fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : Mat_100 fun _ : σ ⊕ ν => m + 1) (a : Mat_100 fun _ : ν => m + 1),
      split_variables_hom_1 m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      relation_term_weight_2 p _ b = relation_term_weight_2 p _ a + ∑ i, exists_ring_maps_with_nilpotent_images p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [relation_term_weight_2, exists_ring_maps_with_nilpotent_images]⟩ ?_
  rintro ⟨⟨i | i, j⟩, wed_100⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), wed_100⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, split_variables_hom_1]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [relation_term_weight_2, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), wed_100⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, split_variables_hom_1]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [relation_term_weight_2, exists_ring_maps_with_nilpotent_images, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : RelationTerm (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), wed_100⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring

private theorem split_variables_monomial {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : Mat_100 fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : Mat_100 fun _ : σ ⊕ ν => m + 1) (a : Mat_100 fun _ : ν => m + 1),
      split_variables_hom_1 m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      relation_term_weight_2 p _ b = relation_term_weight_2 p _ a + ∑ i, exists_ring_maps_with_nilpotent_images p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := split_variables_monomial_one (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : Pol_101 K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem split_coeff_weight_bound {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : AnalyticCoordinateData K (m + 1) ν}
    (hM : M ∈ weighted_polynomial_submodule_1 p (fun _ : ν => m + 1) K 1 t ⊓ weight_filtration_1 p (fun _ : ν => m + 1) K 1 k)
    (I : Mat_100 fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, exists_ring_maps_with_nilpotent_images p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (split_variables_hom_1 m K σ ν (ev K _ (augmented_substitution p m K ν) M)).coeff I ∈
      weighted_polynomial_submodule_1 p (fun _ : ν => m + 1) K 1 1 ⊓ weight_filtration_1 p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (augmented_substitution p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := split_variables_monomial (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with h_loc_18809
  · subst h_loc_18809
    obtain ⟨a', ha', hwa⟩ := exists_support_of_equal_weight (p := p) hb
    obtain ⟨h1, h2⟩ := support_weight_lower_bound_1 hM ha'
    have e1 : relation_term_weight_2 p _ a + ∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) = relation_term_weight_2 p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact monomial_mem_weight_intersection _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem add_coeff_eq_of_first_two_eq {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have h_loc_18247 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, h_loc_18247])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end h_arg_5402

theorem prime_finite_family_bound : witt_eval_coeff_mem_coordinate_span := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (Pol_101 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] Pol_101 S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (split_variables_hom_1 m K σ ν) with hχ
  have h_loc_24996 : ∀ v : RelationTerm fun _ : ν => m + 1,
      χ ((augmented_substitution p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((augmented_substitution p m K ν i).coeff j) =
      (WittVector.map C (r i) + exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((augmented_substitution p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (augmented_substitution p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, augmented_substitution, map_add]
    refine add_coeff_eq_of_first_two_eq j (fun j' h_ne_zero_123 => ?_) (fun j' h_ne_zero_123 => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, split_variables_hom_1]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, split_variables_hom_1]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (augmented_substitution p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext h_loc_24996]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (split_coeff_weight_bound hM I hI)

end w_arith.FixedDegree_1
