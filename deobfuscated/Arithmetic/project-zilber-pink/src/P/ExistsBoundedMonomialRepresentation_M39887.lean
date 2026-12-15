module
public import P.FactorialMemPrimeOfLogNormBound_M17682
public import P.PolynomialRelationOfIndependentSubfami_M39986
public import P.InvariantSiegelFamily_M67256

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def exists_bounded_monomial_representation (l : ι) (k : ℕ) (h : k < dep l) : RelationTerm dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem universal_witt_coeff (l : ι) {k : ℕ} (h : k < dep l) : (exists_universal_support_polynomial p dep A l).coeff k = X (exists_bounded_monomial_representation l k h) := by
  simp [exists_universal_support_polynomial, exists_bounded_monomial_representation, h]

omit [Fintype ι] [DecidableEq ι] in
theorem witt_character_prod {α : Type} (s : Finset α) {T : α → Pol_101 A dep} (h : ∀ i ∈ s, WittCharacter p (T i)) :
    WittCharacter p (∏ i ∈ s, T i) := by
  refine ⟨by rw [map_prod]; exact Finset.prod_eq_one fun i hi => (h i hi).zero, fun S _ _ x y => ?_⟩
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem witt_eval_congr {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    witt_coordinate_eval_1 c n ξ ν = witt_coordinate_eval_1 c n η ν := by
  unfold witt_coordinate_eval_1; exact Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

omit [Fintype ι] [DecidableEq ι] in
private theorem nat_cast_eq_zero_of_base (hp : (p : A) = 0) : (p : Pol_101 A dep) = 0 := by
  simpa only [map_natCast, map_zero] using congrArg (C : A →+* Pol_101 A dep) hp

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_scaling_coeff (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l).coeff k = X (exists_bounded_monomial_representation l k hk) ^ p ^ i := by
  simp only [WittCoordinateLift.frobenius_scaling_of_pow_mem_subring]; rw [witt_frobenius_iterate_coefficient (nat_cast_eq_zero_of_base hp), universal_witt_coeff l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_scaling_specialization {S : Type} [CommRing S] [Algebra A S] (φ : Pol_101 A dep →ₐ[A] S) (l : ι) (i : ℕ)
    (ν : A) : φ (factorial_mem_prime_of_log_norm_bound p dep c l i ν) = witt_coordinate_eval_1 c (dep l)
      (WittVector.map (φ : Pol_101 A dep →+* S) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l))
      (algebraMap A S ν) := by
  unfold factorial_mem_prime_of_log_norm_bound; rw [← algHom_C φ ν]; exact map_witt_coordinate_eval_1 c (dep l) (φ : Pol_101 A dep →+* S) _ (C ν)

omit [Fintype ι] [DecidableEq ι] in
theorem eval_witt_character (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (integer_witt_lift p A z) (factorial_mem_prime_of_log_norm_bound p dep c l i ν) = witt_coordinate_eval_1 c (dep l) (z l : WittVector p A) ν := by
  rw [frobenius_scaling_specialization, Algebra.algebraMap_self, RingHom.id_apply]
  refine witt_eval_congr (fun k hk => ?_) ν
  have hz := congrArg (·.coeff k) (iterate_frobenius_int_cast (p := p) (S := A) (z l) i)
  simp only [witt_frobenius_iterate_coefficient hp] at hz
  rwa [WittVector.map_coeff, frobenius_scaling_coeff hp l i hk, RingHom.coe_coe, map_pow, ev_variable]

theorem univariate_eval_coeff {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∀ u, u ≠ v → a u = 0
    · obtain ⟨n, rfl⟩ : ∃ n, a = Finsupp.single v n := ⟨a v, Finsupp.ext fun u => if hu : u = v
        then by rw [hu, Finsupp.single_eq_same] else by rw [ha u hu, Finsupp.single_eq_of_ne hu]⟩
      rw [Finsupp.prod_single_index (by simp), if_pos rfl, Polynomial.coeff_X_pow]
      simp only [(Finsupp.single_injective v).eq_iff, eq_comm (a := e)]; split_ifs <;> simp
    push_neg at ha; obtain ⟨u, hu, hau⟩ := ha
    have h0 : (a.prod fun w k => (if w = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau)
        (by beta_reduce; rw [if_neg hu, zero_pow hau])
    rw [h0, Polynomial.coeff_zero, mul_zero,
      if_neg fun h => hau (by rw [h, Finsupp.single_eq_of_ne hu])]

omit [Fintype ι] in
theorem witt_action_single_coeff (hc : WittExponentialCoefficients p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ)
    (ν : A) : (factorial_mem_prime_of_log_norm_bound p dep c l i ν).coeff (Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) = ν := by
  rw [← univariate_eval_coeff, frobenius_scaling_specialization, coordinate_eval_eq_sum hc.zero hl]
  · rw [WittVector.map_coeff, frobenius_scaling_coeff hp l i hl, RingHom.coe_coe, map_pow (aeval _),
      aeval_X, if_pos rfl, pow_zero, pow_one, Polynomial.algebraMap_eq, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 1]
    · rw [hc.one, Nat.cast_one, one_mul, pow_one, mul_comm, Polynomial.coeff_C_mul_X_pow,
        if_pos rfl]
    · refine fun s _ hs => ?_
      rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ (p ^ i * s)),
        Polynomial.coeff_natCast_mul, Polynomial.coeff_C_mul_X_pow, if_neg fun h => hs ?_, mul_zero]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (prime_pow_ne_zero_1 i))
        (h.symm.trans (mul_one _).symm)
    · simp [Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt]
  intro k hk; rw [WittVector.map_coeff]
  rcases lt_or_ge k (dep l) with hk' | hk'
  · rw [frobenius_scaling_coeff hp l i hk', RingHom.coe_coe, map_pow (aeval _), aeval_X,
      if_neg fun e => hk (congrArg (fun v : RelationTerm dep => v.1.2) e), zero_pow (prime_pow_ne_zero_1 i)]
  have h0 : (exists_universal_support_polynomial p dep A l).coeff k = 0 := by simp [exists_universal_support_polynomial, not_lt.2 hk']
  simp only [WittCoordinateLift.frobenius_scaling_of_pow_mem_subring]
  rw [witt_frobenius_iterate_coefficient (nat_cast_eq_zero_of_base hp), h0, zero_pow (prime_pow_ne_zero_1 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem refinement_add (I J : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (I + J) = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J := funext fun l => by simp [exists_ring_maps_with_nilpotent_images]

omit [Fact p.Prime] [Fintype ι] in
theorem compatible_level_operator_bound : exists_ring_maps_with_nilpotent_images p (0 : Mat_100 dep) = 0 := funext fun l => by simp [exists_ring_maps_with_nilpotent_images]

omit [Fact p.Prime] [Fintype ι] in
theorem relation_weight_single (v : RelationTerm dep) (e : ℕ) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  ext l; rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, smul_eq_mul]
  by_cases h : v.1.1 = l
  · subst h; rw [if_pos rfl, Pi.single_eq_same, mul_comm]
  · rw [if_neg h, mul_zero, Pi.single_eq_of_ne' h]

omit [Fact p.Prime] [Fintype ι] in
theorem weight_single_depth_zero {l : ι} (hl : 0 < dep l) (e : ℕ) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single (exists_bounded_monomial_representation l 0 hl) e) = Pi.single l e := by
  rw [relation_weight_single]; exact congrArg (Pi.single l) (by simp [exists_bounded_monomial_representation])

omit [Fintype ι] in
theorem weight_ne_zero_of_ne_zero {I : Mat_100 dep} (hI : I ≠ 0) : exists_ring_maps_with_nilpotent_images p I ≠ 0 := by
  obtain ⟨v, wed_100⟩ := Finsupp.support_nonempty_iff.2 hI; intro h
  have key := congrFun (refinement_add (p := p) (Finsupp.single v (I v)) (I.erase v)) v.1.1
  rw [Finsupp.single_add_erase, h, relation_weight_single, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at key
  exact Finsupp.mem_support_iff.1 wed_100
    ((mul_eq_zero.1 (add_eq_zero.1 key.symm).1).resolve_left (prime_pow_ne_zero_1 _))

omit [Fintype ι] in
private theorem single_ne_zero_of_ne_zero {l : ι} {n : ℕ} (hn : n ≠ 0) : (Pi.single l n : ι → ℕ) ≠ 0 :=
  fun e => hn (by simpa using congrFun e l)

section eventually_filtration_succ_eq
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : Inv_100 K A W}
  {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem weighted_refinement_bound (hR : AdditiveRelation R) : AdditiveRelation fun I : Mat_100 dep => R (exists_ring_maps_with_nilpotent_images p I) :=
  ⟨by simpa only [compatible_level_operator_bound] using hR.zero,
    fun a b w w' h h' => by simpa only [refinement_add] using hR.add _ _ _ _ h h'⟩

theorem factorial_valuation_estimate (hp : (p : A) = 0) (hR : AdditiveRelation R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) :
    F.GradedWittAction (fun I => R (exists_ring_maps_with_nilpotent_images p I)) (factorial_mem_prime_of_log_norm_bound p dep c l i ν) := by
  intro I
  by_cases h0 : (factorial_mem_prime_of_log_norm_bound p dep c l i ν).coeff I = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := exists_single_support_coefficient c hp l i ν I h0; show _ ∈ F.G (R (exists_ring_maps_with_nilpotent_images p I))
  rw [hz, hs, mul_comm (p ^ i), ← smul_eq_mul s, Pi.single_smul]
  exact F.nat_cast_mul_mem_weight_filtration (F.pow_mem_witt_evaluation_submodule hR hν s) z

theorem witt_action_cross_coeff (hc : WittExponentialCoefficients p c) (hp : (p : A) = 0) (hR : AdditiveRelation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {l l' : ι} (hl : 0 < dep l) (i : ℕ) {i' : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (factorial_mem_prime_of_log_norm_bound p dep c l' i' ν).coeff (Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) -
      (if l' = l ∧ i' = i then ν else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rw [witt_action_single_coeff hc hp, sub_self]; exact zero_mem _
  rw [sub_zero]
  by_cases h0 : (factorial_mem_prime_of_log_norm_bound p dep c l' i' ν).coeff (Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := exists_single_support_coefficient c hp l' i' ν _ h0; rw [weight_single_depth_zero] at hs
  have hll : l' = l := by
    by_contra eva_108; have h1 := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' eva_108] at h1; exact prime_pow_ne_zero_1 i h1
  subst hll
  have hi : p ^ i = p ^ i' * s := by
    have h1 := congrFun hs l'; rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
  rw [hz]; rcases s with _ | _ | t
  · exact absurd (hi.trans (mul_zero _)) (prime_pow_ne_zero_1 i)
  · exact (h ⟨rfl, (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (hi.trans (mul_one _))).symm⟩).elim
  have ten_101 : ν ^ (t + 1) ∈ F.G (R (Pi.single l' (p ^ i' * (t + 1)))) := by
    have h1 := F.pow_mem_witt_evaluation_submodule hR hν (t + 1); rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at h1
  rw [hi, mul_add, mul_one, Pi.single_add, pow_succ]
  exact F.nat_cast_mul_mem_weight_filtration (F.mul (fun w w' => hR' _ _ w w' (single_ne_zero_of_ne_zero (mul_ne_zero
    (prime_pow_ne_zero_1 _) t.succ_ne_zero)) (single_ne_zero_of_ne_zero (prime_pow_ne_zero_1 _))) ten_101 hν) z

theorem prod_mem_weighted_filtration (hc : WittExponentialCoefficients p c) (hp : (p : A) = 0) (hR : AdditiveRelation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {α : Type} (s : Finset α) {L : α → ι} {e : α → ℕ} {ν : α → A}
    (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, factorial_mem_prime_of_log_norm_bound p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have coefficient_linear_map_3 := Submodule.sum_mem _ fun a (ha : a ∈ s) => witt_action_cross_coeff hc hp hR hR' hl i (hν a ha)
  rw [Finset.sum_sub_distrib] at coefficient_linear_map_3
  have height_bound_prod := Inv_100.GradedWittAction.graded_witt_action_prod (P' := fun I => R' (exists_ring_maps_with_nilpotent_images p I)) (weighted_refinement_bound hR)
    (fun _ _ _ _ hI blo_104 => by rw [refinement_add]; exact hR' _ _ _ _ (weight_ne_zero_of_ne_zero hI) (weight_ne_zero_of_ne_zero blo_104))
    s (fun a ha => factorial_valuation_estimate (c := c) hp hR (hν a ha))
    (fun a ha => (witt_character_of_nilpotent hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) (Finsupp.single_ne_zero.2 (prime_pow_ne_zero_1 i))
  rw [weight_single_depth_zero] at height_bound_prod
  convert add_mem height_bound_prod coefficient_linear_map_3 using 1; ring
end eventually_filtration_succ_eq

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
