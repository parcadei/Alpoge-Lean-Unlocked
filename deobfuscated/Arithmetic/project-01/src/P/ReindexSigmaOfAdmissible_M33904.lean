import P.ExistsEndomorphismEventuallyCongruent_M21015
import P.ExistsMapOfAevalEqZeroIff_M78531

namespace ind_102.ComputablePrimePolynomials

open val_166 Filter Polynomial

theorem exists_computable_degree_bound : ∃ (g : ℕ → ℤ[X]) (d : ℕ → ℕ), Function.Surjective g ∧ Computable d ∧
    (Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) ∧ ∀ n, (g n).natDegree ≤ d n := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℕ → List ℤ, Computable f ∧ ∀ q, f (Encodable.encode q) = q :=
    ⟨fun n => (Encodable.decode n).getD default,
      Computable.option_getD Computable.decode (Computable.const _), by simp⟩
  have hc : ∀ (l : List ℤ) i,
      (∑ i ∈ Finset.range l.length, monomial i (l.getD i 0)).coeff i = l.getD i 0 := by
    intro l i
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
  refine ⟨fun n => ∑ i ∈ Finset.range (f n).length, monomial i ((f n).getD i 0),
    fun n => (f n).length, fun P => ⟨Encodable.encode ((List.range (P.natDegree + 1)).map P.coeff), ?_⟩,
    by fun_prop, by simp only [hc]; fun_prop, fun n => natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_⟩
  · ext i
    rw [hc, hf']
    by_cases h : i < P.natDegree + 1
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [hc, List.getD_eq_default _ _ hi.le]

section
variable {Ω : Type} [Field Ω] (g : ℕ → ℤ[X]) (d : ℕ → ℕ)

def ArithmeticProjectorData (n : ℕ) : Set Ω := {z | z = 0 ∨ g n ≠ 0 ∧ ((g n).map (Int.castRingHom Ω)).IsRoot z}

def PrimeIdealModel (n : ℕ) (v : ℕ → Ω) : Prop := ∀ z, (∃ i < d n + 1, z = v (Nat.pair n i)) ↔ z ∈ ArithmeticProjectorData g n

def reindex_sigma_of_admissible (k : ℕ) : ℕ := Nat.pair k.unpair.1 (min k.unpair.2 (d k.unpair.1))

def exists_dot_product_eq_1 (q : Fin 4 → ℕ) (v : ℕ → Ω) : Prop :=
  v (reindex_sigma_of_admissible d (q 0)) * v (reindex_sigma_of_admissible d (q 1)) + v (reindex_sigma_of_admissible d (q 2)) = v (reindex_sigma_of_admissible d (q 3))

variable {g d}

theorem PrimeIdealModel.congr {n : ℕ} {v w : ℕ → Ω} (h : PrimeIdealModel g d n v)
    (e : ∀ i < d n + 1, v (Nat.pair n i) = w (Nat.pair n i)) : PrimeIdealModel g d n w := fun z =>
  (exists_congr fun i => and_congr_right fun hi => by rw [e i hi]).trans (h z)

theorem PrimeIdealModel.pow_mul_mem_of_span_mul_le {k : ℕ} {v : ℕ → Ω} (h : PrimeIdealModel g d k.unpair.1 v) :
    v (reindex_sigma_of_admissible d k) ∈ ArithmeticProjectorData g k.unpair.1 := (h _).1 ⟨_, by omega, rfl⟩

theorem reindex_sigma_pair_of_lt {n i : ℕ} (h : i < d n + 1) : reindex_sigma_of_admissible d (Nat.pair n i) = Nat.pair n i := by
  rw [reindex_sigma_of_admissible, Nat.unpair_pair, min_eq_left (Nat.le_of_lt_succ h)]

variable [CharZero Ω]

theorem exists_tensor_power_bound_of_monotone (hd : ∀ n, (g n).natDegree ≤ d n) : ∃ v : ℕ → Ω, ∀ n, PrimeIdealModel g d n v := by
  refine ⟨fun k => ((g k.unpair.1).map (Int.castRingHom Ω)).roots.toList.getD k.unpair.2 0,
    fun n z => ?_⟩
  have h1 : ((g n).map (Int.castRingHom Ω)).roots.toList.length ≤ d n := by
    rw [Multiset.length_toList]
    exact (card_roots' _).trans (natDegree_map_le.trans (hd n))
  have h2 : z ∈ ArithmeticProjectorData g n ↔ z = 0 ∨ z ∈ ((g n).map (Int.castRingHom Ω)).roots.toList := by
    rw [Multiset.mem_toList, mem_roots',
      Polynomial.map_ne_zero_iff (Int.castRingHom Ω).injective_int]
    rfl
  simp only [Nat.unpair_pair, h2]
  generalize ((g n).map (Int.castRingHom Ω)).roots.toList = l at h1
  constructor
  · rintro ⟨i, -, rfl⟩
    by_cases h : i < l.length
    · right; simp [h]
    · exact Or.inl (List.getD_eq_default _ _ (not_lt.1 h))
  · rintro (rfl | h)
    · exact ⟨d n, by omega, (List.getD_eq_default _ _ h1).symm⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨i, by omega, by simp [hi]⟩

omit [CharZero Ω] in
theorem frequently_dot_product_equiv (x : ℕ → {v : ℕ → Ω // ∀ n, PrimeIdealModel g d n v}) :
    ∃ y : {v : ℕ → Ω // ∀ n, PrimeIdealModel g d n v}, ∀ q, ∃ᶠ n in atTop, (exists_dot_product_eq_1 d q (x n).1 ↔ exists_dot_product_eq_1 d q y.1) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : ∀ k, ∃ c, ∀ᶠ m in U, (x m).1 (reindex_sigma_of_admissible d k) = c := by
    intro k
    have hf : (ArithmeticProjectorData g k.unpair.1 : Set Ω).Finite :=
      (Set.finite_range fun i : Fin (d k.unpair.1 + 1) => (x 0).1 (Nat.pair k.unpair.1 i)).subset
        fun z hz => by
          obtain ⟨i, hi, rfl⟩ := ((x 0).2 _ z).2 hz
          exact ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun c m => (x m).1 (reindex_sigma_of_admissible d k) = c) hf).1
      (Eventually.of_forall fun m => ⟨_, ((x m).2 _).pow_mul_mem_of_span_mul_le, rfl⟩)
    exact ⟨c, hc⟩
  choose y hy using this
  have hy' : ∀ k, ∀ᶠ m in U, (x m).1 (reindex_sigma_of_admissible d k) = y (reindex_sigma_of_admissible d k) := fun k => by
    have := hy (reindex_sigma_of_admissible d k)
    rwa [show reindex_sigma_of_admissible d (reindex_sigma_of_admissible d k) = reindex_sigma_of_admissible d k from reindex_sigma_pair_of_lt (by omega)] at this
  refine ⟨⟨y, fun n => ?_⟩, fun q => Frequently.filter_mono (Eventually.frequently ?_)
    (Ultrafilter.of_le atTop)⟩
  · obtain ⟨m, hm⟩ := (eventually_all.2 fun i : Fin (d n + 1) => hy (Nat.pair n i)).exists
    exact ((x m).2 n).congr fun i hi => by rw [← hm ⟨i, hi⟩, reindex_sigma_pair_of_lt hi]
  · filter_upwards [eventually_all.2 fun j => hy' (q j)] with m hm
    simp only [exists_dot_product_eq_1, hm]

end

theorem uniform_padic_prime_ideal_model {g : ℕ → ℤ[X]} {d : ℕ → ℕ} (h1 : Computable d)
    (h2 : Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) (hd : ∀ n, (g n).natDegree ≤ d n) :
    uniform_padic_predicate fun n _ _ v => PrimeIdealModel g d n v := by
  have a0 : ComputablePred fun n => g n ≠ 0 :=
    (computable_pred_forall_mem_list (r := fun n i => (g n).coeff i = 0) (computable_pred_eq h2 (const 0))
      (l := fun n => List.range (d n + 1)) (by fun_prop)).not.of_eq fun n => not_congr
      ⟨fun h => Polynomial.ext fun i => by
        by_cases hi : i < d n + 1
        · exact h i (List.mem_range.2 hi)
        · exact coeff_eq_zero_of_natDegree_lt (by have := hd n; omega), fun h => by simp [h]⟩
  have a1 := ((tensor_prime_condition.exists_complex_lattice_realization (A := ℕ × ℕ) (const 0)).eq (tensor_prime_condition.exists_complex_lattice_realization (i := fun x => 1 + Nat.pair x.1 x.2)
    (by fun_prop))).polynomial_pair_bounded_exists (n := fun n => d n + 1) (by fun_prop)
  have a2 := (tensor_prime_condition.compatible_transform_sum_range ((tensor_prime_condition.int h2).mul ((tensor_prime_condition.exists_complex_lattice_realization (const 0)).pow Computable.snd))
    (n := fun n => d n + 1) (by fun_prop)).eq tensor_prime_condition.exists_bounded_local_ideal_expansion
  refine ((a1.iff (((tensor_prime_condition.exists_complex_lattice_realization (const 0)).eq tensor_prime_condition.exists_bounded_local_ideal_expansion).lattice_spanning_witness_of_partition ((uniform_padic_predicate.const a0).eve_100 a2))).padic_list_evaluation
    (const 1)).finite_condition_congr fun n p _ v => ?_
  have e : ∀ z : PadicAlgCl p, ((g n).map (Int.castRingHom _)).IsRoot z ↔
      ∑ i ∈ Finset.range (d n + 1), ((g n).coeff i : PadicAlgCl p) * z ^ i = 0 := fun z => by
    rw [IsRoot, eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hd n))]
    rfl
  simp only [PrimeIdealModel, ArithmeticProjectorData, Set.mem_ofPred_eq, e]
  constructor
  · intro h z
    have := h [z] rfl
    simp only [iterated_transform_add (w := [z]) (n := 1) rfl] at this
    exact this
  · intro h w hw
    simpa only [iterated_transform_add hw] using h (cont_diff_at_complex_linear_apply w v 0)

theorem exists_computable_algebraic_arithmetic_1 (h : computable_saturated_formal_point_codes) : ∃ _ : Primcodable Alg_100, ComputableAlgebraicArithmetic := by
  classical
  obtain ⟨g, d, hg, h1, h2, hd⟩ := exists_computable_degree_bound
  have hix : Computable (reindex_sigma_of_admissible d) := by unfold reindex_sigma_of_admissible; fun_prop
  have wed_100 : ∀ j, tensor_prime_condition fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      v (reindex_sigma_of_admissible d (x.2.1 j)) := fun j => tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)
  have hb : ∀ j, uniform_padic_predicate fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      PrimeIdealModel g d (x.2.1 j).unpair.1 v := fun j => (uniform_padic_prime_ideal_model h1 h2 hd).index (by fun_prop)
  have h3 := exists_bounded_preimage_mod_kernel h (((uniform_padic_predicate.polynomial_pair_relation_forall_finite hb).eve_100 (((((wed_100 0).mul (wed_100 1)).add (wed_100 2)).eq (wed_100 3)).iff
    (uniform_padic_predicate.const (computable_pred_eq (snd Computable.snd) (const true))))).uniform_padic_forall_list id')
  obtain ⟨x, hx⟩ := computable_constraint_criterion (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => {v : ℕ → PadicAlgCl p // ∀ n, PrimeIdealModel g d n v}) (fun p _ q v => exists_dot_product_eq_1 d q v.1)
    (fun p _ => nonempty_subtype.2 (exists_tensor_power_bound_of_monotone hd))
    (h3.of_eq fun z => exists_congr fun hp => ⟨fun ⟨v, wed_100⟩ => by
      obtain ⟨u, hu⟩ := exists_tensor_power_bound_of_monotone (Ω := PadicAlgCl z.1) hd
      refine ⟨⟨fun k => if PrimeIdealModel g d k.unpair.1 v then v k else u k, fun n => ?_⟩, fun q hq => ?_⟩
      · by_cases hn : PrimeIdealModel g d n v
        · exact hn.congr fun i _ => by simp [hn]
        · exact (hu n).congr fun i _ => by simp [hn]
      · have shifted_commutator_sandwich_eq_zero : ∀ j, PrimeIdealModel g d (reindex_sigma_of_admissible d (q.1 j)).unpair.1 v := fun j => by
          rw [reindex_sigma_of_admissible, Nat.unpair_pair]; exact (wed_100 q hq).1 j
        simp only [exists_dot_product_eq_1, shifted_commutator_sandwich_eq_zero, if_true]
        exact (wed_100 q hq).2,
      fun ⟨v, wed_100⟩ => ⟨v.1, fun q hq => ⟨fun j => v.2 _, wed_100 q hq⟩⟩⟩)
    fun p _ => frequently_dot_product_equiv
  obtain ⟨v, wed_100, h4⟩ : ∃ v : ℕ → PadicAlgCl 2, (∀ n, PrimeIdealModel g d n v) ∧
      ComputablePred fun q => exists_dot_product_eq_1 d q v :=
    ⟨_, (x 2 inferInstance).2, (comp_pow_eq_pow_comp hx (g := fun q => (2, q)) (by fun_prop)).of_eq fun q =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩⟩
  have hm : ∀ P : ℤ[X], P.map (Int.castRingHom (PadicAlgCl 2)) =
      (P.map (Int.castRingHom Alg_100)).map (exists_map_of_aeval_eq_zero_iff 2) := fun P => by
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
  have : ∀ k, ∃ z, exists_map_of_aeval_eq_zero_iff 2 z = v (reindex_sigma_of_admissible d k) := by
    intro k
    rcases (wed_100 k.unpair.1).pow_mul_mem_of_span_mul_le with h5 | ⟨h5, abv_100⟩
    · exact ⟨0, by rw [h5, map_zero]⟩
    · rw [hm] at abv_100
      exact (IsAlgClosed.splits _).mem_range_of_isRoot
        ((Polynomial.map_ne_zero_iff (Int.castRingHom Alg_100).injective_int).2 h5) abv_100
  choose ν hν using this
  refine exists_computable_algebraic_arithmetic (ν := ν) (fun z => ?_) (h4.of_eq fun q => ?_)
  · obtain ⟨P, symmetric_shear_conjugation, hP⟩ : IsAlgebraic ℤ z :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ Alg_100).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
    obtain ⟨n, rfl⟩ := hg P
    rw [aeval_def, RingHom.ext_int (algebraMap ℤ Alg_100) (Int.castRingHom Alg_100), ← eval_map] at hP
    obtain ⟨i, hi, h5⟩ := (wed_100 n (exists_map_of_aeval_eq_zero_iff 2 z)).2 (Or.inr ⟨symmetric_shear_conjugation, by rw [hm]; exact IsRoot.map hP⟩)
    exact ⟨Nat.pair n i, (exists_map_of_aeval_eq_zero_iff 2).injective (by rw [hν, reindex_sigma_pair_of_lt hi, h5])⟩
  · simp only [exists_dot_product_eq_1, ← hν, ← map_mul, ← map_add, (exists_map_of_aeval_eq_zero_iff 2).injective.eq_iff]

end ind_102.ComputablePrimePolynomials

namespace ind_102

theorem exists_computable_algebraic_arithmetic_1 (h : computable_saturated_formal_point_codes) : ∃ _ : Primcodable Alg_100, val_166.ComputableAlgebraicArithmetic :=
  ComputablePrimePolynomials.exists_computable_algebraic_arithmetic_1 h

end ind_102
