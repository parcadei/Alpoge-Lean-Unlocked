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
theorem universal_witt_coeff (l : ι) {k : ℕ} (h : k < dep l) : (exists_universal_support_polynomial p dep A l).coeff k = X (exists_bounded_monomial_representation l k h) := dite_eq_left h

omit [Fintype ι] [DecidableEq ι] in
theorem witt_character_prod {α : Type} (s : Finset α) {T : α → Pol_101 A dep} (h : ∀ i ∈ s, WittCharacter p (T i)) :
    WittCharacter p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem witt_eval_congr {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    witt_coordinate_eval_1 c n ξ ν = witt_coordinate_eval_1 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_scaling_coeff (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l).coeff k = X (exists_bounded_monomial_representation l k hk) ^ p ^ i := by
  have hp' : (p : Pol_101 A dep) = 0 := by rw [← map_natCast (C : A →+* Pol_101 A dep), hp, map_zero]
  rw [WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, witt_frobenius_iterate_coefficient hp', universal_witt_coeff l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_scaling_specialization {S : Type} [CommRing S] [Algebra A S] (φ : Pol_101 A dep →ₐ[A] S) (l : ι) (i : ℕ) (ν : A) :
    φ (factorial_mem_prime_of_log_norm_bound p dep c l i ν) = witt_coordinate_eval_1 c (dep l)
      (WittVector.map (φ : Pol_101 A dep →+* S) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l)) (algebraMap A S ν) := by
  have := map_witt_coordinate_eval_1 c (dep l) (φ : Pol_101 A dep →+* S) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem eval_witt_character (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (integer_witt_lift p A z) (factorial_mem_prime_of_log_norm_bound p dep c l i ν) = witt_coordinate_eval_1 c (dep l) (z l : WittVector p A) ν := by
  rw [frobenius_scaling_specialization]
  refine witt_eval_congr (fun k hk => ?_) ν
  rw [WittVector.map_coeff, frobenius_scaling_coeff hp l i hk, RingHom.coe_coe, map_pow, ev_variable,
    ← witt_frobenius_iterate_coefficient hp]
  exact congrArg (·.coeff k) (iterate_frobenius_int_cast (p := p) (S := A) (z l) i)

theorem univariate_eval_coeff {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz : (a.prod fun i k => (if i = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs : a = Finsupp.single v (a v) := by
        ext u
        by_cases hu : u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]

omit [Fintype ι] in
theorem witt_action_single_coeff (hc : WittExponentialCoefficients p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) (ν : A) :
    (factorial_mem_prime_of_log_norm_bound p dep c l i ν).coeff (Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) = ν := by
  rw [← univariate_eval_coeff, frobenius_scaling_specialization, coordinate_eval_eq_sum hc.zero hl]
  · rw [WittVector.map_coeff, frobenius_scaling_coeff hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have : p ^ i ≠ p ^ i * s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (prime_pow_ne_zero_1 (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk' : k < dep l
    · have : exists_bounded_monomial_representation l k hk' ≠ exists_bounded_monomial_representation l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [frobenius_scaling_coeff hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (prime_pow_ne_zero_1 i)]
    · have hp' : (p : Pol_101 A dep) = 0 := by rw [← map_natCast (C : A →+* Pol_101 A dep), hp, map_zero]
      have h0 : (exists_universal_support_polynomial p dep A l).coeff k =   0 := dite_eq_right hk'
      rw [WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, witt_frobenius_iterate_coefficient              hp', h0, zero_pow (prime_pow_ne_zero_1 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem refinement_add (I J : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (I + J) = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem compatible_level_operator_bound : exists_ring_maps_with_nilpotent_images p (0 : Mat_100 dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem relation_weight_single (v : RelationTerm dep) (e : ℕ) : exists_ring_maps_with_nilpotent_images p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  funext l
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]

omit [Fact p.Prime] [Fintype ι] in
theorem weight_single_depth_zero {l : ι} (hl : 0 < dep l) (e : ℕ) : exists_ring_maps_with_nilpotent_images p (Finsupp.single (exists_bounded_monomial_representation l 0 hl) e) = Pi.single l e := by
  simpa [exists_bounded_monomial_representation] using relation_weight_single (p := p) (exists_bounded_monomial_representation l 0 hl) e

omit [Fintype ι] in
theorem weight_ne_zero_of_ne_zero {I : Mat_100 dep} (hI : I ≠ 0) : exists_ring_maps_with_nilpotent_images p I ≠ 0 := by
  obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, refinement_add, relation_weight_single] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (prime_pow_ne_zero_1 _) wed_100

section eventually_filtration_succ_eq
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : Inv_100 K A W} {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem weighted_refinement_bound (hR : AdditiveRelation R) : AdditiveRelation fun I : Mat_100 dep => R (exists_ring_maps_with_nilpotent_images p I) :=
  ⟨by rw [compatible_level_operator_bound]; exact hR.zero, fun a b w w' h h' => by rw [refinement_add]; exact hR.add _ _ _ _ h h'⟩

theorem factorial_valuation_estimate (hp : (p : A) = 0) (hR : AdditiveRelation R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) : F.GradedWittAction (fun I => R (exists_ring_maps_with_nilpotent_images p I)) (factorial_mem_prime_of_log_norm_bound p dep c l i ν) := by
  intro I
  by_cases hI : (factorial_mem_prime_of_log_norm_bound p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := exists_single_support_coefficient c hp l i ν I hI
  have := F.nat_cast_mul_mem_weight_filtration (F.pow_mem_witt_evaluation_submodule hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this

theorem witt_action_cross_coeff (hc : WittExponentialCoefficients p c) (hp : (p : A) = 0) (hR : AdditiveRelation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {l l' : ι} (hl : 0 < dep l)
    (i : ℕ) {i' : ℕ} {ν : A} (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (factorial_mem_prime_of_log_norm_bound p dep c l' i' ν).coeff (Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) - (if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [witt_action_single_coeff hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI : (factorial_mem_prime_of_log_norm_bound p dep c l' i' ν).coeff (Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := exists_single_support_coefficient c hp l' i' ν _ hI
  rw [weight_single_depth_zero] at hs
  have hll : l' = l := by
    by_contra eva_108
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' eva_108] at this
    exact prime_pow_ne_zero_1 i this
  subst hll
  have hi : p ^ i = p ^ i' * s := by simpa using congrFun hs l'
  have eva_108 : ∀ n : ℕ, n ≠ 0 → (Pi.single l' n : ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (prime_pow_ne_zero_1 i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.nat_cast_mul_mem_weight_filtration (F.mul (fun w w' => hR' _ _ w w' (eva_108 _ ?_) (eva_108 _ (prime_pow_ne_zero_1 _))) ?_ hν) z
    · exact mul_ne_zero (prime_pow_ne_zero_1 _) s.succ_ne_zero
    · have := F.pow_mem_witt_evaluation_submodule hR hν (s + 1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this

theorem prod_mem_weighted_filtration (hc : WittExponentialCoefficients p c) (hp : (p : A) = 0) (hR : AdditiveRelation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {α : Type} (s : Finset α)
    {L : α → ι} {e : α → ℕ} {ν : α → A} (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, factorial_mem_prime_of_log_norm_bound p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h1 := Inv_100.GradedWittAction.graded_witt_action_prod (P' := fun I => R' (exists_ring_maps_with_nilpotent_images p I)) (weighted_refinement_bound hR)
    (fun I J w w' hI blo_104 h h' => by rw [refinement_add]; exact hR' _ _ _ _ (weight_ne_zero_of_ne_zero hI) (weight_ne_zero_of_ne_zero blo_104) h h') s
    (fun a ha => factorial_valuation_estimate (c := c) hp hR (hν a ha)) (fun a ha => (witt_character_of_nilpotent hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (exists_bounded_monomial_representation l 0 hl) (p ^ i)) (by simpa using prime_pow_ne_zero_1 (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha : a ∈ s) => witt_action_cross_coeff hc hp hR hR' hl i (hν a ha)
  rw [weight_single_depth_zero] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end eventually_filtration_succ_eq

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
