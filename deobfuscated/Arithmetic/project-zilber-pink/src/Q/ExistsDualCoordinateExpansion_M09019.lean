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

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X]
  [Fintype Y] {φ : HomogeneousDerivationPolynomial K V → ℝ}

lemma GermExpressionBound.product_relation_bound (h : GermExpressionBound φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (first_factor_relation_of_product F) ≤ 2 ^ a)
    (hb : φ (first_factor_relation_of_product G) ≤ 2 ^ b) : φ (first_factor_relation_of_product fun x => F x * G x) ≤ 2 ^ (a + b) := by
  rw [Real.rpow_add two_pos]
  exact (h.fg_adjoin_and_is_transcendence_basis (fun _ x => (x, x)) fun _ => rfl).trans
    ((h.mul' F G).trans_le (mul_le_mul ha hb (h.nonneg_of_invariant_approximation _) (by positivity)))
lemma GermExpressionBound.scaled_log_sq_le_nat_sq (h : GermExpressionBound φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (first_factor_relation_of_product fun x => algebraic_independent_of_adjoin_eq_top (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa using h.finrank_add_one_of_cyclic_ker hr u v (fun y i => algebraic_independent_of_adjoin_eq_top (f y = i)) fun y i => algebraic_independent_of_adjoin_eq_top (i = g y)

open Classical in
lemma nonneg_of_nonneg_on_cuts (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) →
    (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn h0 hs ht
  by_cases hE : (univ.filter fun p : V × V => g p.1 p.2 ≠ 0).Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hE
    rw [show (fun u v => g u u + g v v - 2 * g u v) = 0 by ext; simp [hE], map_zero]
  obtain ⟨⟨a, b⟩, hab, hm⟩ := Finset.exists_min_image _ (fun p => g p.1 p.2) hE
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hab hm
  have hθ : 0 < g a b := (h0 a b).lt_of_ne' hab
  have hC : ∀ u v, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun u v hu wed_100 =>
    (le_min (hm _ _ hu.ne') (hm _ _ wed_100.ne')).trans (by rw [hs a u]; exact ht u a v)
  have key := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => sub_nonneg.2 (by split_ifs with h; exacts [hC u v h.1 h.2, h0 u v]))
    (fun u v => by rw [hs u v, if_congr and_comm rfl rfl]) fun u v w => by
    by_cases huw : 0 < g a u ∧ 0 < g a w
    · by_cases wed_100 : 0 < g a v
      · rw [if_pos ⟨huw.1, wed_100⟩, if_pos ⟨wed_100, huw.2⟩, if_pos huw, min_sub_sub_right]
        linarith [ht u v w]
      · rw [if_pos huw, if_neg fun h => wed_100 h.2, le_antisymm (not_lt.1 fun hc =>
          wed_100 ((lt_min huw.1 hc).trans_le (ht a u v))) (h0 u v)]
        exact (min_le_left _ _).trans (by linarith [hC u w huw.1 huw.2])
    · rw [if_neg huw, sub_zero]
      refine (min_le_min ?_ ?_).trans (ht u v w) <;> split_ifs <;> linarith
  · convert add_nonneg key (smul_nonneg hθ.le (hL fun u => 0 < g a u)) using 1
    rw [← map_smul, ← map_add]
    congr 1
    ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : 0 < g a u <;> by_cases wed_100 : 0 < g a v <;> simp [hu, wed_100] <;> ring
  rw [← hn]
  refine card_lt_card ((ssubset_iff_of_subset fun p => ?_).2 ⟨(a, b), by simpa using hab, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and]
    exact fun hp h => hp (by rw [h, if_neg fun c => by linarith [hC _ _ c.1 c.2]]; simp)
  · have idempotent_1 : 0 < g a a := (lt_min hθ (hs a b ▸ hθ : 0 < g b a)).trans_le (ht a b a)
    simp [idempotent_1, hθ]

noncomputable def ν' (T : (V → Y) → K) (U : HomogeneousDerivationPolynomial K V) : ℝ :=
  (sInf {J | is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f} : ℕ)
lemma exists_term_sum_of_ne_zero {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : HomogeneousDerivationPolynomial K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f := by
  classical
  exact ⟨_, rfl, Nat.sInf_mem (s := {J | is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f}) ⟨_,
    is_sum_of_terms.reindex_bounded_family (P := (BasedComparisonFamily · T)) _ (fun y => based_comparison_of_nonzero_value U.f y T t ht) rfl
      (funext fun x => by simp [Finset.sum_apply])⟩⟩
lemma comparison_measure_le_of_sum {T : (V → Y) → K} {J} {U : HomogeneousDerivationPolynomial K V} (h : is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f) :
    ν' T U ≤ J := by
  unfold ν'
  exact_mod_cast Nat.sInf_le (s := {J | is_sum_of_terms (fun S => BasedComparisonFamily S T) J U.f}) h
lemma weighted_filtration_of_nonzero_entry {T : (V → Y) → K} {t} (ht : T t ≠ 0) : WeightedRingFiltration (ν' T) := by
  refine ⟨fun S U h => ?_, fun X _ F G => ?_, fun X _ => ?_⟩
  · obtain ⟨A, hA⟩ := h
    obtain ⟨J, e, s, hs, hU⟩ := exists_term_sum_of_ne_zero ht U
    rw [e]
    refine comparison_measure_le_of_sum ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * s i y,
      fun i => BasedComparisonFamily.trans ⟨A, fun _ => rfl⟩ (hs i), funext fun x => ?_⟩
    simp only [hA, hU, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  · obtain ⟨J, e, blo_104⟩ := exists_term_sum_of_ne_zero ht (first_factor_relation_of_product F)
    obtain ⟨J', e', hJ'⟩ := exists_term_sum_of_ne_zero ht (first_factor_relation_of_product G)
    rw [e, e']
    exact_mod_cast comparison_measure_le_of_sum (blo_104.add hJ')
  · simp only [ν', Nat.cast_eq_zero, Nat.sInf_eq_zero]
    exact .inl ⟨Fin.elim0, fun i => i.elim0, by simp⟩

theorem exists_dual_coordinate_expansion (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, GermExpressionBound φ → φ (first_factor_relation_of_product S) ≤ φ (first_factor_relation_of_product T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ is_sum_of_terms (fun R => BasedComparisonFamily R (exists_uniform_valuation_bound_of_is_algebraic m T)) J (exists_uniform_valuation_bound_of_is_algebraic m S) := by
  by_contra! eva_108
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ m, exists_uniform_valuation_bound_of_is_algebraic m T (fun v _ => t v) ≠ 0 := fun m => by simp [exists_uniform_valuation_bound_of_is_algebraic, ht]
  let p : ℕ → HomogeneousDerivationPolynomial K V → ℝ := fun m => ((2 : ℝ) ^ m)⁻¹ • fun W => ν' (exists_uniform_valuation_bound_of_is_algebraic m T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * W)
  have h_lt_457 : ∀ m, WeightedRingFiltration (p m) := fun m =>
    counting_filtration_cone.smul _ (counting_filtration_cone.tr _ (weighted_filtration_of_nonzero_entry (exists_ad_nilpotent_eigenvector_of_row_pairings m)) _) _ (by positivity)
  have hp1 : ∀ n, 1 ≤ p (n + 1) 1 := fun n => by
    obtain ⟨J, e, blo_104⟩ := exists_term_sum_of_ne_zero (exists_ad_nilpotent_eigenvector_of_row_pairings (n + 1)) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic (n + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul, counting_filtration_cone.one _ (weighted_filtration_of_nonzero_entry (exists_ad_nilpotent_eigenvector_of_row_pairings _)), e]
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact_mod_cast (not_le.1 fun h => eva_108 _ _ n.succ_pos h blo_104).le
  have hst : ∀ n W, 2 * p (n + 1) (first_factor_relation_of_product T * W) ≤ p n (first_factor_relation_of_product S * W) := fun n W => by
    obtain ⟨J, e, s, hs, hG⟩ := exists_term_sum_of_ne_zero (exists_ad_nilpotent_eigenvector_of_row_pairings n) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic n S) * (first_factor_relation_of_product S * W))
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ by ring]
    refine mul_le_mul_of_nonneg_left (((weighted_filtration_of_nonzero_entry (exists_ad_nilpotent_eigenvector_of_row_pairings (n + 1))).mono
      (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic (n + 1) S) * (first_factor_relation_of_product T * W)) (first_factor_relation_of_product (exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_bounded_integer_kernel_generators S W.f)) T))
      (BasedComparisonFamily.sub' (S := exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (n + 1) S) (exists_bounded_integer_kernel_generators T W.f))
        (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun z => by
        simp [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_succ, Fin.tail]; ring)).trans
      (e ▸ comparison_measure_le_of_sum ⟨fun i => exists_bounded_integer_kernel_generators (s i) T, fun i => (BasedComparisonFamily.mul (hs i) (BasedComparisonFamily.exists_root_reflection_matrix T)).trans
        (BasedComparisonFamily.sub' (fun _ q => Fin.cons q.2 q.1) fun z => by
          simp [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_succ, mul_comm]), funext fun z => ?_⟩)) (by positivity)
    have := congrFun hG fun v => (z v).1
    simp only [exists_bounded_integer_kernel_generators, Finset.sum_apply, ← Finset.sum_mul] at this ⊢
    rw [← this]
    rfl
  obtain ⟨f, hf, f1, hR⟩ := counting_filtration_cone.uniform_bound_of_projective_generators
    (Set.range fun W : HomogeneousDerivationPolynomial K V => ((2 : ℝ), first_factor_relation_of_product T * W, (1 : ℝ), first_factor_relation_of_product S * W))
    (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have e1 : 1 ≤ ε * ∑ n ∈ range (N + 1), p n 1 := by
      have := Finset.sum_le_sum fun n (_ : n ∈ range N) => hp1 n
      rw [sum_range_succ', ← mul_inv_cancel₀ hε.ne']
      simp at this
      gcongr
      linarith [(h_lt_457 0).nonneg_of_invariant_approximation 1]
    refine ⟨_, counting_filtration_cone.pol_100 p h_lt_457 (N + 1), ?_, ?_⟩
    · rw [Finset.sum_apply]
      exact pos_of_mul_pos_right (one_pos.trans_le e1) hε.le
    rintro _ ⟨W, rfl⟩
    have e2 := Finset.sum_le_sum fun n (_ : n ∈ range N) => hst n W
    have spe_100 := mul_le_mul_of_nonneg_left e1 ((h_lt_457 0).nonneg_of_invariant_approximation (first_factor_relation_of_product T * W))
    dsimp only
    simp only [Finset.sum_apply, ← Finset.mul_sum] at e2 ⊢
    rw [sum_range_succ' (fun n => p n (first_factor_relation_of_product T * W)), sum_range_succ (fun n => p n (first_factor_relation_of_product S * W))]
    linarith [(h_lt_457 N).nonneg_of_invariant_approximation (first_factor_relation_of_product S * W)]
  obtain ⟨φ, hφ, h_mem_219⟩ := WeightedRingFiltration.map_aeval_eq_zero_of_ker_le hf f1 {((2 : ℝ), first_factor_relation_of_product T, (1 : ℝ), first_factor_relation_of_product S)} (by
    rintro _ rfl U
    exact hR _ ⟨U, rfl⟩)
  have h1 : 2 * φ (first_factor_relation_of_product T) ≤ 1 * φ (first_factor_relation_of_product S) := h_mem_219 _ rfl
  linarith [H φ hφ, hφ.one_le_log_norm_discr_sum T t ht]

omit [Fintype X] in
lemma BasedComparisonFamily.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, BasedComparisonFamily (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    BasedComparisonFamily (∑ t, S t) T := by
  choose A hA using h
  refine .trans (T := fun z : V → Σ t, Z t => T fun v => g v (z v))
    ⟨fun v x s => A s.1 v x s.2, fun x => ?_⟩ (BasedComparisonFamily.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_of_injective (fun s v => ⟨s.1, s.2 v⟩) ?_ _ _ (fun z hz => ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl := congrArg Sigma.fst (congrFun e default)
    simp_all [funext_iff]
  · exact mul_eq_zero_of_right _ (Classical.byContradiction fun hT =>
      hz ⟨⟨_, fun v => cast (congrArg Z (H z hT v)) (z v).2⟩,
        funext fun v => Sigma.ext (H z hT v).symm (cast_heq _ _)⟩)

end FiniteModularCombinatorics
