module
public import Q.ExistsIterateCloseToConstant_M49307
public import Q.BasedComparisonFamily_M15940
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Q.PermutedRelationCompatibility_M01956

@[expose] public section

namespace FiniteModularCombinatorics
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X] [Fintype Y]
  {φ : HomogeneousDerivationPolynomial K V → ℝ}

lemma GermExpressionBound.product_relation_bound (h : GermExpressionBound φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (first_factor_relation_of_product F) ≤ 2 ^ a)
    (hb : φ (first_factor_relation_of_product G) ≤ 2 ^ b) : φ (first_factor_relation_of_product fun x => F x * G x) ≤ 2 ^ (a + b) := by
  refine (h.fg_adjoin_and_is_transcendence_basis (T := exists_bounded_integer_kernel_generators F G) (fun _ s => (s, s)) fun _ => rfl).trans ?_
  rw [h.mul', Real.rpow_add two_pos]; exact mul_le_mul ha hb (h.nonneg_of_invariant_approximation _) (by positivity)
lemma GermExpressionBound.scaled_log_sq_le_nat_sq (h : GermExpressionBound φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (first_factor_relation_of_product fun x => algebraic_independent_of_adjoin_eq_top (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa only [sum_indicator_unique] using h.finrank_add_one_of_cyclic_ker hr u v (fun s i => algebraic_independent_of_adjoin_eq_top (f s = i)) fun s i => algebraic_independent_of_adjoin_eq_top (i = g s)

open Classical in
lemma nonneg_of_nonneg_on_cuts (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) → (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn symmetric_shear_conjugation integral_and_residue_independent gt
  rcases ({p : V × V | g p.1 p.2 ≠ 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : ∀ u v, g u v = 0 := fun u v => by simpa using filter_eq_empty_iff.1 e (mem_univ (u, v))
    simp only [this, mul_zero, add_zero, sub_zero]; exact (map_zero L).ge
  obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p : V × V => g p.1 p.2) e
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  have exists_theta_ne_zero : 0 < g a b := (symmetric_shear_conjugation ..).lt_of_ne' h1
  have tr : ∀ {u v w}, 0 < g u v → 0 < g v w → 0 < g u w := fun p q => (lt_min p q).trans_le (gt ..)
  have ge : ∀ {u v}, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun p q =>
    h2 _ _ (tr (integral_and_residue_independent .. ▸ p) q).ne'
  have := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => by split_ifs with q; exacts [sub_nonneg.2 (ge q.1 q.2), by simp [symmetric_shear_conjugation]])
    (fun u v => by simp only [integral_and_residue_independent u v, and_comm]) fun u v w => by
      have := gt u v w; have := symmetric_shear_conjugation u v; have := symmetric_shear_conjugation v w; have := symmetric_shear_conjugation u w
      have := @tr a u v; have := @ge u w
      by_cases 0 < g a u <;> by_cases 0 < g a v <;> by_cases 0 < g a w <;> simp [*] <;> grind
  · refine (add_nonneg this (mul_nonneg exists_theta_ne_zero.le (hL fun u => 0 < g a u))).trans_eq ?_
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind
  · rw [← hn]
    refine card_lt_card ⟨fun p => ?_, fun q => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine fun q e => q ?_
      rw [e, if_neg fun q => (exists_theta_ne_zero.trans_le (ge q.1 q.2)).ne' e, sub_zero]
    · simpa [exists_theta_ne_zero, tr exists_theta_ne_zero (integral_and_residue_independent .. ▸ exists_theta_ne_zero)] using q (x := (a, b)) (by simpa using h1)

noncomputable def ν' (T : (V → Y) → K) (U : HomogeneousDerivationPolynomial K V) : ℝ :=
  (sInf {J | is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f} : ℕ)
lemma exists_term_sum_of_ne_zero {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : HomogeneousDerivationPolynomial K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f := by
  classical
  refine ⟨_, rfl, Nat.sInf_mem (s := {J | is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f})
    ⟨_, is_sum_of_terms.reindex_bounded_family (P := fun S => BasedComparisonFamily S T) (fun y x => if x = y then U.f y else 0) (fun y => ?_) rfl
      (by ext x; simp)⟩⟩
  convert based_comparison_of_nonzero_value U.f y T t ht
lemma comparison_measure_le_of_sum {T : (V → Y) → K} {J} {U : HomogeneousDerivationPolynomial K V} (h : is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f) :
    ν' T U ≤ J := Nat.cast_le.2 (Nat.sInf_le h)
lemma weighted_filtration_of_nonzero_entry {T : (V → Y) → K} {t} (ht : T t ≠ 0) : WeightedRingFiltration (ν' T) where
  mono S U := by
    rintro ⟨A, hA⟩
    obtain ⟨J, e, t, h, hT⟩ := exists_term_sum_of_ne_zero ht U
    rw [e]
    refine comparison_measure_le_of_sum ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * t i y,
      fun i => BasedComparisonFamily.trans ⟨A, fun _ => rfl⟩ (h i), funext fun x => ?_⟩
    simp only [hA, hT, Finset.sum_apply, mul_sum]; exact sum_comm
  add X _ F G := by
    obtain ⟨J, e, h⟩ := exists_term_sum_of_ne_zero ht (first_factor_relation_of_product F); obtain ⟨J', e', h'⟩ := exists_term_sum_of_ne_zero ht (first_factor_relation_of_product G)
    rw [e, e', ← Nat.cast_add]; exact comparison_measure_le_of_sum (h.add h')
  zero X _ := le_antisymm (by simpa using comparison_measure_le_of_sum (J := 0) ⟨default, fun i => i.elim0, by simp⟩)
    (Nat.cast_nonneg _)

theorem exists_dual_coordinate_expansion (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, GermExpressionBound φ → φ (first_factor_relation_of_product S) ≤ φ (first_factor_relation_of_product T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ is_sum_of_terms (fun R => BasedComparisonFamily R (exists_uniform_valuation_bound_of_is_algebraic m T)) J (exists_uniform_valuation_bound_of_is_algebraic m S) := by
  by_contra h
  have ne : ∀ m, exists_uniform_valuation_bound_of_is_algebraic m T (fun v _ => t v) ≠ 0 := fun m => by simp [exists_uniform_valuation_bound_of_is_algebraic, ht]
  let p : ℕ → HomogeneousDerivationPolynomial K V → ℝ := fun m => ((2:ℝ) ^ m)⁻¹ • fun W => ν' (exists_uniform_valuation_bound_of_is_algebraic m T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * W)
  have hp : ∀ m, p m ∈ {ψ | WeightedRingFiltration ψ} := fun m =>
    counting_filtration_cone.smul _ (counting_filtration_cone.tr _ (weighted_filtration_of_nonzero_entry (ne m)) _) _ (by positivity)
  have h1 : ∀ m, 1 ≤ p (m + 1) 1 := fun m => by
    obtain ⟨J, e, hW⟩ := exists_term_sum_of_ne_zero (ne (m + 1)) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic (m + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul]
    rw [counting_filtration_cone.one _ (weighted_filtration_of_nonzero_entry (ne _)), e, le_inv_mul_iff₀ (by positivity), mul_one]
    exact le_of_not_ge fun hc => h ⟨m + 1, J, by omega, by exact_mod_cast hc, hW⟩
  have step : ∀ m (W : HomogeneousDerivationPolynomial K V), ν' (exists_uniform_valuation_bound_of_is_algebraic (m + 1) T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic (m + 1) S) * (first_factor_relation_of_product T * W)) ≤
      ν' (exists_uniform_valuation_bound_of_is_algebraic m T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * (first_factor_relation_of_product S * W)) := fun m W => by
    refine ((weighted_filtration_of_nonzero_entry (ne _)).fg_adjoin_and_is_transcendence_basis (S := exists_bounded_integer_kernel_generators _ (exists_bounded_integer_kernel_generators T W.f)) (T := exists_bounded_integer_kernel_generators T (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic m S) (exists_bounded_integer_kernel_generators S W.f)))
      (fun _ s => (s.2.1, Fin.tail s.1, s.1 0, s.2.2)) fun x => by
        simp only [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_succ, Fin.tail]; ring).trans ?_
    obtain ⟨J, e, t, ht, hW⟩ := exists_term_sum_of_ne_zero (ne m) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * (first_factor_relation_of_product S * W))
    rw [e]
    refine comparison_measure_le_of_sum ⟨fun i => exists_bounded_integer_kernel_generators T (t i), fun i => ((BasedComparisonFamily.exists_root_reflection_matrix _).mul (ht i)).trans (BasedComparisonFamily.sub'
      (fun _ z => Fin.cons z.1 z.2) fun x => by simp [exists_uniform_valuation_bound_of_is_algebraic, exists_bounded_integer_kernel_generators, Fin.prod_univ_succ]),
      funext fun x => ?_⟩
    have := congrFun hW fun v => (x v).2
    simp only [Finset.sum_apply, exists_bounded_integer_kernel_generators, ← mul_sum] at this ⊢
    rw [← this]; rfl
  obtain ⟨f, hf, f1, hR⟩ := counting_filtration_cone.uniform_bound_of_projective_generators {r | ∃ W, r = (2, first_factor_relation_of_product T * W, 1, first_factor_relation_of_product S * W)}
      (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [(hp 0).nonneg_of_invariant_approximation 1]
    refine ⟨_, counting_filtration_cone.pol_100 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have a1 : ∀ m ∈ range N, 2 * p (m + 1) (first_factor_relation_of_product T * W) ≤ p m (first_factor_relation_of_product S * W) := fun m _ => by
      simp only [p, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show (2:ℝ) * (2 ^ (m + 1))⁻¹ = (2 ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (step m W) (by positivity)
    have a2 := sum_le_sum a1
    have a3 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN; nlinarith
    have le_one_sub_inv_mul := mul_le_mul_of_nonneg_left a3 ((hp 0).nonneg_of_invariant_approximation (first_factor_relation_of_product T * W))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [(hp N).nonneg_of_invariant_approximation (first_factor_relation_of_product S * W)]
  obtain ⟨φ, hφ, G⟩ := WeightedRingFiltration.map_aeval_eq_zero_of_ker_le hf f1 {(2, first_factor_relation_of_product T, 1, first_factor_relation_of_product S)} (by rintro _ rfl W; exact hR _ ⟨W, rfl⟩)
  have := G _ rfl
  simp only at this
  linarith [H φ hφ, hφ.one_le_log_norm_discr_sum T t ht]

omit [Fintype X] in
lemma BasedComparisonFamily.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, BasedComparisonFamily (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    BasedComparisonFamily (∑ t, S t) T := by
  choose A hA using h
  refine BasedComparisonFamily.trans ⟨fun v x z => A z.1 v x z.2, fun x => ?_⟩ (BasedComparisonFamily.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma' fun t (y : V → Z t) => (∏ v, A t v (x v) (y v)) * T fun v => g v ⟨t, y v⟩]
  refine Fintype.sum_of_injective (fun q v => ⟨q.1, q.2 v⟩) ?_ _ _
    (fun z hz => by_contra fun hc => hz ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl : t = t' := congrArg Sigma.fst (congrFun e default)
    exact congrArg _ (funext fun v => by simpa using congrFun e v)
  · have := H z (right_ne_zero_of_mul hc)
    exact ⟨⟨_, fun v => cast (congrArg Z (this v)) (z v).2⟩,
      funext fun v => Sigma.ext (this v).symm (cast_heq ..)⟩

end FiniteModularCombinatorics
