module
public import P.FactorialMemPrimeOfLogNormBound_M17682
public import P.EvalTwoRelationOfAlgebraicCoefficients_M30009

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : Pol_101 A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : Pol_101 K dep →ₐ[K] A := aeval fun β => ν β.1.1 (aeval_map_subring β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem gen_variable_apply (β : RelationTerm dep) : gen dep K ν (X β) = ν β.1.1 (aeval_map_subring β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem one_mem_weighted_span_zero (h : WittCharacter p T) : (1 : A) ∈ weighted_polynomial_span p K T 0 :=
  Submodule.subset_span ⟨0, compatible_level_operator_bound, h.zero.symm⟩

theorem pow_mem_weighted_span (h : WittCharacter p T) {x : A} {w : ι → ℕ} (hx : x ∈ weighted_polynomial_span p K T w) (s : ℕ) :
    x ^ s ∈ weighted_polynomial_span p K T (s • w) := by
  induction s with
  | zero => simpa using one_mem_weighted_span_zero h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.mul_mem_of_add_weights K ih hx

theorem witt_mem_weighted_span (h : WittCharacter p T) (hν : ∀ l i, ν l i ∈ weighted_polynomial_span p K T (Pi.single l (p ^ i))) (a : Mat_100 dep) :
    gen dep K ν (monomial a 1) ∈ weighted_polynomial_span p K T (exists_valuation_between_finsets p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [valuation_index_zero, monomial_zero', map_one, map_one]
    exact one_mem_weighted_span_zero h
  | add a b ha hb =>
    rw [valuation_index_add, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.mul_mem_of_add_weights K ha hb
  | single v s =>
    rw [valuation_index_single, ← X_pow_eq_monomial, map_pow, gen_variable_apply, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact pow_mem_weighted_span h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : Mat_100 dep | exists_valuation_between_finsets p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem gen_monomial_mem_hom (a : Mat_100 dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (exists_valuation_between_finsets p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem one_mem_hom_zero : (1 : A) ∈ hom p dep K ν 0 := by
  have := gen_monomial_mem_hom (p := p) (K := K) (ν := ν) (0 : Mat_100 dep)
  rwa [valuation_index_zero, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem mul_mem_hom {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := exists_add_of_mem_mul_support ha
  rw [Set.mem_ofPred_eq, valuation_index_add, show exists_valuation_between_finsets p b = w from hQ hb, show exists_valuation_between_finsets p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem coordinate_pow_mem_hom (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : RelationTerm dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := gen_monomial_mem_hom (p := p) (K := K) (ν := ν) (Finsupp.single (aeval_map_subring v) s)
      rwa [valuation_index_single, ← X_pow_eq_monomial, map_pow, gen_variable_apply, aeval_map_subring_involutive] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using one_mem_hom_zero
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def GradedWittAction (P : Pol_101 A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (exists_ring_maps_with_nilpotent_images p I)

omit [Fact p.Prime] [Fintype ι] in
theorem bounded_witt_action_one : GradedWittAction p K ν (1 : Pol_101 A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, compatible_level_operator_bound]
    exact one_mem_hom_zero
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem GradedWittAction.mul {P R : Pol_101 A dep} (hP : GradedWittAction p K ν P) (hR : GradedWittAction p K ν R) : GradedWittAction p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, refinement_add]
  exact mul_mem_hom (hP _) (hR _)

theorem factorial_valuation_estimate (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    GradedWittAction p K ν (factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := exists_single_support_coefficient c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (coordinate_pow_mem_hom hν l i s) z

theorem graded_witt_action_sum (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    GradedWittAction p K ν (∏ l, ∏ i ∈ Finset.range M, factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => GradedWittAction.mul) bounded_witt_action_one fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => GradedWittAction.mul) bounded_witt_action_one fun i _ => factorial_valuation_estimate hp hν l i

theorem witt_coordinate_eval_zero_2 (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : witt_coordinate_eval_1 c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem witt_eval_congr {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : witt_coordinate_eval_1 c n ξ x = witt_coordinate_eval_1 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem witt_frobenius_iterate_coeff {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem eval_integer_witt_lift [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (integer_witt_lift p A z) (factorial_mem_prime_of_log_norm_bound p dep c l i x) = witt_coordinate_eval_1 c (dep l) (integer_witt_lift p A z l) x := by
  have hx : (ev A dep (integer_witt_lift p A z) : Pol_101 A dep →+* A) (C x) = x := (ev A dep (integer_witt_lift p A z)).commutes x
  refine (map_witt_coordinate_eval_1 c _ (ev A dep (integer_witt_lift p A z) : Pol_101 A dep →+* A) _ _).trans ?_
  rw [hx]
  refine witt_eval_congr (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (integer_witt_lift p A z l) = integer_witt_lift p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, witt_frobenius_iterate_coeff, map_pow, ← hz, witt_frobenius_iterate_coeff]
  congr 1
  rw [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left hk]
  exact ev_variable _ _

omit [DecidableEq ι] in
theorem relation_term_prod_reindex {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : RelationTerm dep, g β.1.1 (aeval_map_subring β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : RelationTerm dep, g β.1.1 (aeval_map_subring β).1.2 = ∏ β : RelationTerm dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm aeval_map_subring aeval_map_subring_involutive) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : RelationTerm dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v wed_100 => ?_) fun v _ wed_100 => hg _ _ (not_lt.1 fun h => wed_100 ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 wed_100
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem witt_coordinate_factorial_bound [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (integer_weight_polynomial p dep c K z) =
      ev A dep (integer_witt_lift p A z) (∏ l, ∏ i ∈ Finset.range M, factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, eval_integer_witt_lift]
  rw [← relation_term_prod_reindex (fun l i => witt_coordinate_eval_1 c (dep l) (integer_witt_lift p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, witt_coordinate_eval_zero_2 hc]) hM,
    integer_weight_polynomial, map_prod]
  refine Finset.prod_congr rfl fun β _ => (map_witt_coordinate_eval_1 c _ (gen dep K ν : Pol_101 K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, gen_variable_apply, ← WittCoordinateLift.map_integer_witt_lift (gen dep K ν : Pol_101 K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem constant_coeff_integer_weight (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (integer_weight_polynomial p dep c K z) = 1 := by
  rw [integer_weight_polynomial, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [map_witt_coordinate_eval_1, constantCoeff_X, witt_coordinate_eval_zero_2 hc]

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
