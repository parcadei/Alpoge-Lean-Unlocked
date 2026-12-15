module
public import P.MvPolynomialRelationCondition_M70657

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

namespace alg_size_arithmetic_closure

def iterated_polynomial_size {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ u ∈ P.support, (P.coeff u).natAbs

theorem nested_polynomial_size_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  unfold iterated_polynomial_size
  have hP : ∑ u ∈ P.support, (P.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (P.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  have hQ : ∑ u ∈ Q.support, (Q.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (Q.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ u ∈ (P + Q).support, ((P + Q).coeff u).natAbs
      ≤ ∑ u ∈ P.support ∪ Q.support, ((P + Q).coeff u).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun u _ => Int.natAbs_add_le (P.coeff u) (Q.coeff u)

theorem polynomial_size_monomial_le {σ : Type} (u : σ →₀ ℕ) (c : ℤ) : iterated_polynomial_size (monomial u c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [iterated_polynomial_size, hc]
  · simp [iterated_polynomial_size, support_monomial, hc]

theorem polynomial_size_sum_le_1 {σ ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ i ∈ S, F i) ≤ ∑ i ∈ S, iterated_polynomial_size (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem polynomial_bound_of_coeff_nat_abs {σ : Type} {g g' : ℕ} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → ℤ) (hH : Bounded_1 g H) (hg : g ≤ g') (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs)
    (hf : ∀ s ∈ H.support, Finsupp.degree (f s) ≤ g') :
    Bounded_1 g' (∑ s ∈ H.support, monomial (f s) (c s)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · exact (totalDegree_monomial_le _ _).trans (hf s hs)
  · calc _ = iterated_polynomial_size (∑ s ∈ H.support, monomial (f s) (c s)) := rfl
      _ ≤ ∑ s ∈ H.support, iterated_polynomial_size (monomial (f s) (c s)) := polynomial_size_sum_le_1 _ _
      _ = ∑ s ∈ H.support, (H.coeff s).natAbs := by simp only [polynomial_size_monomial_le, hc]
      _ ≤ 2 ^ g := hH.2
      _ ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg

theorem sum_monomials_ne_zero {σ : Type} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ) (c : (σ →₀ ℕ) → ℤ)
    (hH : H ≠ 0) (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs) (hf : Set.InjOn f H.support) :
    ∑ s ∈ H.support, monomial (f s) (c s) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := ne_zero_iff.mp hH
  intro hP
  have hcoeff : (∑ s ∈ H.support, monomial (f s) (c s)).coeff (f t) = c t := by
    rw [coeff_sum, Finset.sum_eq_single t]
    · simp [coeff_monomial]
    · intro s hs hst
      rw [coeff_monomial, ite_eq_right_iff]
      intro h
      exact absurd (hf hs (mem_support_iff.mpr ht) h) hst
    · exact fun h => absurd (mem_support_iff.mpr ht) h
  have hct : c t = 0 := by rw [hP] at hcoeff; simpa using hcoeff.symm
  have := hc t
  rw [hct, Int.natAbs_zero] at this
  exact ht (Int.natAbs_eq_zero.mp this.symm)

theorem aeval_eq_sum_of_support_subset {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x P = ∑ s ∈ P.support, (P.coeff s : K) * s.prod fun i k => x i ^ k := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast]

theorem erase_none_add_single {τ : Type} (s : Option τ →₀ ℕ) :
    s.erase none + Finsupp.single none (s none) = s := by
  ext i
  cases i <;> simp [Finsupp.erase_ne]

theorem prod_add_single_none {τ K : Type} [CommRing K] (x : Option τ → K) (u : Option τ →₀ ℕ) (k : ℕ) :
    ((u + Finsupp.single none k).prod fun i n => x i ^ n) = (u.prod fun i n => x i ^ n) * x none ^ k := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

theorem exists_filtered_matrix_family {τ K : Type} [CommRing K] (x : Option τ → K) (s : Option τ →₀ ℕ) :
    (s.prod fun i n => x i ^ n) = ((s.erase none).prod fun i n => x i ^ n) * x none ^ s none := by
  rw [← prod_add_single_none, erase_none_add_single]

theorem prod_erase_none_congr {τ K : Type} [CommRing K] (x x' : Option τ → K) (h : ∀ i, x (some i) = x' (some i))
    (s : Option τ →₀ ℕ) :
    ((s.erase none).prod fun i n => x i ^ n) = (s.erase none).prod fun i n => x' i ^ n := by
  classical
  refine Finsupp.prod_congr fun i hi => ?_
  cases i with
  | none => simp at hi
  | some j => rw [h]

theorem degree_eq_degree_erase_add {τ : Type} (s : Option τ →₀ ℕ) :
    Finsupp.degree s = Finsupp.degree (s.erase none) + s none := by
  conv_lhs => rw [← erase_none_add_single s]
  rw [map_add, Finsupp.degree_single]

def homogenized_exponent {τ : Type} (g : ℕ) (s : Option τ →₀ ℕ) : Option τ →₀ ℕ :=
  s.erase none + Finsupp.single none (g - s none)

theorem complement_exponent_involutive {τ : Type} {g : ℕ} {s : Option τ →₀ ℕ} (hs : s none ≤ g) :
    homogenized_exponent g (homogenized_exponent g s) = s := by
  ext i
  cases i <;> simp [homogenized_exponent, Finsupp.erase_ne, Nat.sub_sub_self hs]

theorem degree_le_of_mem_support {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded_1 g H) {s : σ →₀ ℕ}
    (hs : s ∈ H.support) : Finsupp.degree s ≤ g :=
  (le_totalDegree hs).trans hH.1

theorem one_le_algebraic_size {τ K : Type} [Field K] {y : τ → K} {g : ℕ} {a : K} (h : Alg_102 g y a) : 1 ≤ g := by
  obtain ⟨H, h_ne_zero_173, hH, h_analytic_40⟩ := h
  by_contra hg
  have exists_weighted_homogeneous_monic_relation : H.totalDegree = 0 := by have := hH.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at exists_weighted_homogeneous_monic_relation
  set c := H.coeff 0
  have hc0 : c ≠ 0 := fun hc => h_ne_zero_173 (by rw [exists_weighted_homogeneous_monic_relation, hc, map_zero])
  have hnorm : c.natAbs ≤ 1 := by
    have := hH.2
    rw [show (∑ u ∈ H.support, (H.coeff u).natAbs) = iterated_polynomial_size H from rfl, exists_weighted_homogeneous_monic_relation, C_apply,
      polynomial_size_monomial_le] at this
    simpa [show g = 0 by omega] using this
  have h1 : c.natAbs = 1 := by have := Int.natAbs_ne_zero.mpr hc0; omega
  have h_le_8713 : (c : K) = 0 := by rw [exists_weighted_homogeneous_monic_relation, aeval_C] at h_analytic_40; simpa using h_analytic_40
  rcases Int.natAbs_eq c with hc | hc <;> rw [hc, h1] at h_le_8713 <;> simp at h_le_8713

theorem algebraic_size_neg {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : Alg_102 g y a) :
    Alg_102 g y (-a) := by
  classical
  obtain ⟨H, h_ne_zero_173, hH, h_analytic_40⟩ := h
  have hc : ∀ s, ((-1) ^ s none * H.coeff s).natAbs = (H.coeff s).natAbs := fun s => by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨∑ s ∈ H.support, monomial (id s) ((-1) ^ s none * H.coeff s),
    sum_monomials_ne_zero id _ h_ne_zero_173 hc (Set.injOn_id _),
    polynomial_bound_of_coeff_nat_abs id _ hH le_rfl hc fun s hs => degree_le_of_mem_support hH hs, ?_⟩
  refine Eq.trans ?_ h_analytic_40
  rw [aeval_eq_sum_of_support_subset _ H]
  simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, id]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [exists_filtered_matrix_family (fun o : Option τ => o.elim (-a) y) s, exists_filtered_matrix_family (fun o : Option τ => o.elim a y) s,
    prod_erase_none_congr (fun o : Option τ => o.elim (-a) y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
  simp only [Option.elim_none, neg_pow a, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h_loc_25190 : (-1 : K) ^ s none * (-1) ^ s none = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => Option.elim i a y ^ n) * a ^ s none) * h_loc_25190

theorem alg_of_size_inv_1 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : Alg_102 g y a) :
    Alg_102 (2 * g) y a⁻¹ := by
  classical
  have hg1 := one_le_algebraic_size h
  by_cases ha : a = 0
  · subst ha
    refine ⟨X none, X_ne_zero _, ⟨(totalDegree_X _).trans_le (by omega), ?_⟩, by simp⟩
    rw [show (∑ u ∈ (X none : MvPolynomial (Option τ) ℤ).support, ((X none : MvPolynomial (Option τ) ℤ).coeff u).natAbs)
      = iterated_polynomial_size (monomial (Finsupp.single none 1) (1 : ℤ)) from rfl, polynomial_size_monomial_le]
    exact Nat.one_le_two_pow
  obtain ⟨H, h_ne_zero_173, hH, h_analytic_40⟩ := h
  have hnone : ∀ s ∈ H.support, Finsupp.degree (s.erase none) + s none ≤ g := fun s hs => by
    rw [← degree_eq_degree_erase_add]; exact degree_le_of_mem_support hH hs
  have hinj : Set.InjOn (homogenized_exponent g) (H.support : Set (Option τ →₀ ℕ)) := by
    intro s hs t ht hst
    rw [← complement_exponent_involutive (by have := hnone s (Finset.mem_coe.mp hs); omega : s none ≤ g),
      ← complement_exponent_involutive (by have := hnone t (Finset.mem_coe.mp ht); omega : t none ≤ g), hst]
  have hc : ∀ s, (H.coeff s).natAbs = (H.coeff s).natAbs := fun _ => rfl
  refine ⟨∑ s ∈ H.support, monomial (homogenized_exponent g s) (H.coeff s), sum_monomials_ne_zero _ _ h_ne_zero_173 hc hinj,
    polynomial_bound_of_coeff_nat_abs _ _ hH (by omega) hc fun s hs => ?_, ?_⟩
  · have := hnone s hs
    rw [homogenized_exponent, map_add, Finsupp.degree_single]
    omega
  have key : aeval (fun o : Option τ => o.elim a⁻¹ y) (∑ s ∈ H.support, monomial (homogenized_exponent g s) (H.coeff s)) *
      a ^ g = aeval (fun o : Option τ => o.elim a y) H := by
    rw [aeval_eq_sum_of_support_subset _ H]
    simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hk : s none ≤ g := by have := hnone s hs; omega
    rw [homogenized_exponent, prod_add_single_none, exists_filtered_matrix_family (fun o : Option τ => o.elim a y) s,
      prod_erase_none_congr (fun o : Option τ => o.elim a⁻¹ y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
    have ten_101 : a ^ g = a ^ (g - s none) * a ^ s none := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h_loc_16477 : (a ^ (g - s none))⁻¹ * a ^ (g - s none) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
    simp only [Option.elim_none]
    rw [ten_101, inv_pow]
    linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => (fun o : Option τ => o.elim a y) i ^ n) *
      a ^ s none) * h_loc_16477
  rw [h_analytic_40] at key
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ha)

theorem alg_of_size_coordinate_3 {τ K : Type} [Field K] (y : τ → K) (i : τ) : Alg_102 1 y (y i) := by
  classical
  have hsplit : (X none - X (some i) : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some i) 1) (-1) := by
    show monomial _ 1 - monomial _ 1 = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - X (some i), fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - X (some i) : MvPolynomial (Option τ) ℤ).support,
        ((X none - X (some i) : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = iterated_polynomial_size (X none - X (some i)) from rfl,
      hsplit]
    refine (nested_polynomial_size_add_le _ _).trans ?_
    rw [polynomial_size_monomial_le, polynomial_size_monomial_le]
    norm_num

theorem alg_of_size_one_of_nat_abs_le {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Alg_102 (g + 1) y (m : K) := by
  classical
  have hsplit : (X none - C m : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial 0 (-m) := by
    show monomial _ 1 - monomial _ m = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - C m, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (m + 1) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - C m : MvPolynomial (Option τ) ℤ).support,
        ((X none - C m : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = iterated_polynomial_size (X none - C m) from rfl, hsplit]
    refine (nested_polynomial_size_add_le _ _).trans ?_
    rw [polynomial_size_monomial_le, polynomial_size_monomial_le, Int.natAbs_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    simp only [Int.natAbs_one]
    omega

end alg_size_arithmetic_closure

theorem multivariate_relation_1 : alg_size_arithmetic_closure := fun y g a =>
  ⟨fun h => ⟨alg_size_arithmetic_closure.algebraic_size_neg y g a h, alg_size_arithmetic_closure.alg_of_size_inv_1 y g a h⟩,
    alg_size_arithmetic_closure.alg_of_size_coordinate_3 y, fun m hm => alg_size_arithmetic_closure.alg_of_size_one_of_nat_abs_le y g m hm⟩

end w_arith.V.EffectiveForm_1.Pol_100
