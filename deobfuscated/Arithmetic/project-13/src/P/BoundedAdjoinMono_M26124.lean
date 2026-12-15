import P.ExistsChartForParameterFiber_M12801
import P.MatrixMeasureMulLe_M23272
import P.RadicalMapMaximalIdealOfReducedFibers_M83655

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
    ((polynomial_parameter_hom p K dep P).coeff e).coeff a = if relation_term_weight_2 p dep a =
        e then P.coeff a else 0 := by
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
        (WittVector.map C (r v.1.1) + exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff
            v.1.2 := by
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

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace auxiliary_estimate_of_growth

private lemma submodule_mul_mono_of_le_of_le {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma witt_evaluation_submodule_mul_le (hS : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    witt_evaluation_submodule p K n w a * witt_evaluation_submodule p K n w b ≤ witt_evaluation_submodule p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma mul_witt_evaluation_le (hS : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * witt_evaluation_submodule p K n w a * witt_evaluation_submodule p K n w b ≤ A * witt_evaluation_submodule p K n w c := by
  rw [mul_assoc]
  exact submodule_mul_mono_of_le_of_le le_rfl ((witt_evaluation_submodule_mul_le hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma witt_evaluation_submodule_sup_bound (hS : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * witt_evaluation_submodule p K n w a ⊔ R ≤ (A ⊔ R) * witt_evaluation_submodule p K n w a := by
  refine sup_le (submodule_mul_mono_of_le_of_le le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx)
      ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma boa_100 (hS : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : bounded_adjoin_representation p K n w c a) (hc : c ≤ c') : bounded_adjoin_representation p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma sum_powers_le_next_power {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤
    a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma pow_five_add_triple_mul_le_pow_eleven {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := sum_powers_le_next_power ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end auxiliary_estimate_of_growth

open auxiliary_estimate_of_growth in
theorem auxiliary_growth_estimate : auxiliary_estimate_of_growth := by
  intro hS hU hW hTop hCS h_finite_24 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc
      hΓ hk h_le_2504
    hj₁ h_loc_11385
  set R := witt_coordinate_span p m k ρ z
  set J := witt_evaluation_submodule p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have h_loc_21592 : ∀ I' : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, exists_ring_maps_with_nilpotent_images p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := h_finite_24 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (h_loc_11385 (j + 1) (by omega) (by omega)) I' hI' hn
      exact submodule_mul_mono_of_le_of_le le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have hlo_147 : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [hlo_147, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk h_le_2504 hI' hn
      have hcs : P.indexed_block_matrix z (j : ℕ) = P.indexed_block_matrix z s := by rw [hlo_147]
      rw [hcs]
      have h' := submodule_mul_mono_of_le_of_le (witt_evaluation_submodule_sup_bound hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine mul_witt_evaluation_le hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ weight_filtration_1 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.witt_auxiliary_polynomial_of_char_p.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, bounded_adjoin_representation p K (m + 1) w (g : ℝ) (P.valuation_comparison_of_linear_forms z j l a) := by
      intro l a
      unfold SplitIndexSystem.valuation_comparison_of_linear_forms
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact boa_100 hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact boa_100 hS h (by positivity)
    have hcols : ∀ l a, bounded_adjoin_representation p K (m + 1) w ((g + g : ℕ) : ℝ) (P.indexed_block_matrix z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have h_lt_654 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.eq_zero_of_grid_vanishing
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.indexed_block_matrix z j) w _ I i (by omega)
          (by have := hc.size; have := hc.g_lt_prime; omega) h_lt_654 hQ hc.directional_derivative_eval
      hcols h_le_2504 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := submodule_mul_mono_of_le_of_le (submodule_mul_mono_of_le_of_le (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine mul_witt_evaluation_le hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have h_loc_10976 := hc.degree_lt
    exact_mod_cast pow_five_add_triple_mul_le_pow_eleven ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := sum_powers_le_next_power ha4 hba
      refine Submodule.mem_sup_right (submodule_mul_mono_of_le_of_le le_rfl (hmono ?_) (h_loc_21592 I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have h_lt_1077 : wit_100 p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        submodule_mul_mono_of_le_of_le le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (h_le_2504 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk h_lt_1077 h_loc_21592 hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.eval2_pderiv_sum_smul_map z (some j) f)).1
      have hb := sum_powers_le_next_power ha4 hba
      refine sup_le_sup (submodule_mul_mono_of_le_of_le le_rfl (hE ?_)) (mul_witt_evaluation_le hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

namespace iterated_height_le_exp_recursive_degree

theorem degree_bound_monotone (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    recursive_bound_with_fourfold_iterate d n L ≤ recursive_bound_with_fourfold_iterate d n L' := by
  unfold recursive_bound_with_fourfold_iterate hei_104
  gcongr

end iterated_height_le_exp_recursive_degree

theorem polynomial_family_degree : iterated_height_le_exp_recursive_degree := by
  intro d n s
  induction s with
  | zero => intro L; simp [iterated_height_bound]
  | succ s ih =>
    intro L
    have hL : L + log_height_bound_1 d + s * log_height_bound_1 d = L + (s + 1) * log_height_bound_1 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (iterated_height_le_exp_recursive_degree.degree_bound_monotone d n (by omega))
    · simpa [hL] using ih (L + log_height_bound_1 d)

end w_arith.FixedDegree_1
