import P.FinitePrimeHeight_M41134
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem witt_lift_map_comp {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f
    : A →+* B)
    (z : WittCoordinateLift p ι A) : WittCoordinateLift.map g (WittCoordinateLift.map f z) = WittCoordinateLift.map (g.comp f) z := by
  funext l
  ext j
  simp only [WittCoordinateLift.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem map_universal_support_polynomial_1 {A B : Type} [CommRing A] [CommRing B] (f : Pol_101 A dep →+* Pol_101 B dep)
    (hf : ∀ v, f (X v) = X v) : WittCoordinateLift.map f (exists_universal_support_polynomial p dep A) = exists_universal_support_polynomial p dep B := by
  funext l
  ext1 j
  rw [WittCoordinateLift.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hj, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hj, hf]
  · simp [exists_universal_support_polynomial, hj]

private theorem coeff_eval_universal_shift (x : WittCoordinateLift p ι S) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    (ev K dep (WittCoordinateLift.map (C : S →+* Pol_101 S dep) x + exists_universal_support_polynomial p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (eventually_distance_bound_of_rationality p dep K Q) =
      ev K dep (WittCoordinateLift.map (C : S →+* Pol_101 S dep) x + exists_universal_support_polynomial p dep S) Q := by
    rw [eventually_distance_bound_of_rationality, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, witt_lift_map_comp,
      map_universal_support_polynomial_1 (A := Pol_101 K dep) (B := S) _ fun v => by
          rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
    rw [WittCoordinateLift.map, WittCoordinateLift.map, WittVector.map_coeff, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hj]
    exact (map_C _ _).trans (congrArg C (ev_variable x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor

section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N :
    ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

private def coordinate_witt_lift : WittCoordinateLift p (Fin N) (Pol_101 S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then exists_universal_support_polynomial p (fun _ : Fin N => m + 1) S l else 0

private def transform_witt_lift (z : WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S)) :
    WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 S fun _ : Fin N => m + 1)) :=
  WittCoordinateLift.map ((mapAlgHom (IsScalarTower.toAlgHom K S (Pol_101 S fun _ : Fin N => m + 1)) :
      MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 S fun _ : Fin N => m + 1)) : _ →+* _) z +
    WittCoordinateLift.map ((IsScalarTower.toAlgHom K (Pol_101 S fun _ : Fin N => m + 1)
      (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 S fun _ : Fin N => m + 1)) :
      (Pol_101 S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 S fun _ :
          Fin N => m + 1)) :
        _ →+* _) (coordinate_witt_lift p S m j₁ j₂)

private def universal_witt_pair (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (Pol_101 S fun _ : Fin N => m +
    1) :=
  fun i => WittVector.map (C : S →+* Pol_101 S fun _ : Fin N => m + 1) (u
      i) + coordinate_witt_lift p S m j₁ j₂ (![j₁, j₂] i)
end Shift

section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

omit [Fact (Nat.Prime p)] in
private theorem prime_height_filter (a : Mat_100 fun _ : Fin N => m + 1) :
    finite_prime_height_1 m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = finite_prime_height_1 m j₁ j₂ p a :=
        by
  have h0 : finite_prime_height_1 m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [finite_prime_height_1, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v wed_100 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at wed_100
    rw [relation_term_degree_2, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold finite_prime_height_1 at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem eq_zero_of_prime_height {f : Mat_100 fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : finite_prime_height_1 m j₁ j₂ p f = 0) : f = 0 := by
  rw [finite_prime_height_1, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra eva_108
  obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.1 eva_108
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 wed_100
  have h := h0 v hmem
  rw [relation_term_degree_2, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact wed_100 ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact (Nat.Prime p)] in
private theorem eval_off_pair_constant {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S))
    (hz : ∀ v : RelationTerm (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : Mat_100 fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * finite_prime_height_1 m j₁
        j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v wed_100
    rw [hz v (ha v wed_100).1 (ha v wed_100).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, finite_prime_height_1, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v wed_100 => ?_
  rw [relation_term_degree_2, if_neg (not_or.2 (ha v wed_100)), smul_eq_mul]
  ring

private theorem relation_map_monomial_off_pair (a : Mat_100 fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    relation_polynomial_map m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [relation_polynomial_map, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v wed_100 => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v wed_100).1, if_neg (ha v wed_100).2]

private theorem witt_pair_constant_coeff {S : Type} [CommRing S] [Algebra K S] (eva_108 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (a : Mat_100 fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : Pol_101 K fun _ : Fin 2 => m + 1, relation_polynomial_map m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial
          a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : RelationTerm fun _ : Fin 2 => m
      + 1) ^ a v,
    ?_, ?_⟩
  · rw [relation_polynomial_map, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v wed_100 => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v wed_100)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff
      v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v wed_100 => ?_).trans
        (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (ev_variable u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v wed_100; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => eva_108 (e.symm.trans h)
      rw [if_neg h', h, h2]

private theorem prime_height_support_reduction {S : Type} [CommRing S] [Algebra K S] (eva_108 : j₁ ≠ j₂)
    (P : Pol_101 K fun _ : Fin N => m + 1) (b : Mat_100 fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (stable_subspace_of_commuting_span : ∀ a ∈ P.support, finite_prime_height_1 m j₁ j₂ p b ≤ finite_prime_height_1 m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m +
        1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (hz : ∀ v : RelationTerm (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * finite_prime_height_1 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (binary_polynomial_atlas m j₁ j₂
          K b P) := by
  rw [binary_polynomial_atlas]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have eval2_smul_of_is_homogeneous : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [eval2_smul_of_is_homogeneous, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂
      := by
    intro v wed_100
    rw [Finsupp.support_filter, Finset.mem_filter] at wed_100
    exact wed_100.2
  have combine_arithmetic_bounds : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠
      j₂) := by
    intro v wed_100
    rw [Finsupp.support_filter, Finset.mem_filter] at wed_100
    exact wed_100.2
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := witt_pair_constant_coeff (K := K) eva_108 u z h1 h2 _ combine_arithmetic_bounds
  have hw : finite_prime_height_1 m j₁ j₂ p b ≤ finite_prime_height_1 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1
      ≠ j₂) := by
    rw [prime_height_filter]
    exact stable_subspace_of_commuting_span α hα
  rw [hsplit, map_mul, map_mul, eval_off_pair_constant t z hz _ hout, relation_map_monomial_off_pair _
      hout, tangent_size_one_of_height_axioms,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine eq_zero_of_prime_height (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v wed_100 => hb v (Finsupp.support_tsub wed_100)) ?_
      have h4 : finite_prime_height_1 m j₁ j₂ p b = finite_prime_height_1 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧
          v.1.1 ≠ j₂) +
          finite_prime_height_1 m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (relation_term_degree_2 m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, rat_norm_inv_two_le_one]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]

private theorem coeff_pair_projection {S : Type} [CommRing S] (v : RelationTerm fun _ : Fin N => m + 1) :
    (coordinate_witt_lift p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [coordinate_witt_lift]
  split_ifs
  · exact MultivariatePolynomialTheory.support_polynomial_top_coeff v
  · exact WittVector.zero_coeff _ _ _

private theorem coeff_extend_binary_monomial {S : Type} [CommRing S] [Algebra K S]
    (J : Mat_100 fun _ : Fin N => m + 1) (I : Mat_100 fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (coordinate_witt_lift p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I) =
      if J = Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [coeff_pair_projection]
  by_cases blo_104 : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v wed_100 => by rw [if_pos (blo_104 v wed_100)]
    rw [e, coeff_monomial]
  · push_neg at blo_104
    obtain ⟨v, wed_100, hv'⟩ := blo_104
    have hrange : v ∉ Set.range (extend_binary_relation_term m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero wed_100 (by
          rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 wed_100)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 wed_100 (by
        rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem binary_relation_substitution (eva_108 : j₁ ≠ j₂) :
    Function.Injective (extend_binary_relation_term m j₁ j₂ : RelationTerm (fun _ : Fin 2 => m + 1) → RelationTerm fun _ : Fin N =>
        m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [extend_binary_relation_term, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact eva_108 e | exact eva_108 e.symm
  exact key _ _ h'.1

private theorem binary_projection_coeff {S : Type} [CommRing S] [Algebra K S]
    (z : WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S)) (P : Pol_101 K fun _ : Fin N => m +
        1)
    (b : Mat_100 fun _ : Fin N => m + 1) (I : Mat_100 fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (transform_witt_lift p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I)
          P)).coeff b := by
  have key : ∀ (F : MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S) (c : Pol_101 S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (Pol_101 S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (Pol_101 S fun _ : Fin N => m + 1)
          (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply,
        coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [transform_witt_lift, exists_eval_sub_eq_sum _ _ P (s := insert (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I) (eventually_distance_bound_of_rationality p _ K
      P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← map_coordinate_eval, ← map_coordinate_eval, key, coeff_extend_binary_monomial, if_pos rfl, mul_one]
  · intro J _ blo_104
    rw [← map_coordinate_eval, ← map_coordinate_eval, key, coeff_extend_binary_monomial, if_neg blo_104, mul_zero]

private theorem eval_binary_witt_lift {S : Type} [CommRing S] [Algebra K S] (eva_108 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : Mat_100 fun _ : Fin 2 => m + 1) (Q : Pol_101 K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (universal_witt_pair p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← coeff_eval_universal_shift u I Q, ← coeff_rename_mapDomain _ (binary_relation_substitution eva_108)]
  refine congrArg (fun F : Pol_101 S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (extend_binary_relation_term
      m j₁ j₂) I)) ?_
  have h := map_coordinate_eval ((rename (extend_binary_relation_term m j₁ j₂)).restrictScalars K :
    (Pol_101 S fun _ : Fin 2 => m + 1) →ₐ[K] Pol_101 S fun _ : Fin N => m + 1)
    (WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : Fin 2 => m + 1) u + exists_universal_support_polynomial p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := Pol_101 S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [universal_witt_pair, WittCoordinateLift.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun k hk => ?_
    have hσ : coordinate_witt_lift p S m j₁ j₂ (![j₁, j₂] i) = exists_universal_support_polynomial p (fun _ : Fin N => m + 1) S (![j₁, j₂]
        i) := by
      simp only [coordinate_witt_lift]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : Fin N => m + 1) (l :=
        ![j₁, j₂] i) hk,
      MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem constant_coeff_transform_witt_lift {S : Type} [CommRing S] [Algebra K S]
    (z : WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (transform_witt_lift p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* Pol_101 S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        coordinate_witt_lift p S m j₁ j₂ l := by
  simp only [transform_witt_lift, Pi.add_apply, WittCoordinateLift.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]

private theorem eval_constant_complement {S : Type} [CommRing S] [Algebra K S]
    (z : WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : RelationTerm (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : RelationTerm fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (transform_witt_lift p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : Pol_101 S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : coordinate_witt_lift p S m j₁ j₂ v.1.1 = 0 := by
    simp only [coordinate_witt_lift]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [transform_witt_lift, Pi.add_apply, WittCoordinateLift.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract

theorem auxiliary_polynomial_condition_3 : polynomial_substitution_condition_39 := by
  intro p _ K _ S _ _ N m j₁ j₂ eva_108 P b hb stable_subspace_of_commuting_span u t z coordinate_height_bound_one hz2 hz I
  have h_loc_9725 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := prime_height_support_reduction (S := Pol_101 S fun _ : Fin N => m + 1) eva_108 P b hb stable_subspace_of_commuting_span
    (universal_witt_pair p S m j₁ j₂ u) (C t) (transform_witt_lift p K S m j₁ j₂ z)
    (by rw [constant_coeff_transform_witt_lift, coordinate_height_bound_one]; simp [universal_witt_pair])
    (by rw [constant_coeff_transform_witt_lift, h_loc_9725]; simp [universal_witt_pair])
    (fun v h1 h2 => eval_constant_complement z t hz v h1 h2)
  rw [← binary_projection_coeff z P b I, hE, ← map_pow, coeff_C_mul, eval_binary_witt_lift eva_108 u I]

end ExplicitBounds_1.EffectiveSubspace_1
