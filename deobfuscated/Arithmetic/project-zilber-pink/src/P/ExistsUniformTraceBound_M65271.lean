import Mathlib
import P.WeightedIrreducibilityBounds_M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace LinearApproximation

open Filter Topology Finset MvPolynomial

namespace prime_transform_condition

theorem plane_curve_at_infinity_trans {A : Type} {K K' : ℝ} {P P' P'' : Finset A} (hK : 0 ≤ K) (h : PlaneCurveAtInfinity K P P')
    (h' : PlaneCurveAtInfinity K' P' P'') : PlaneCurveAtInfinity (K * K') P P'' :=
  ⟨h'.1.trans h.1, h.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h'.2 hK)⟩

theorem weighted_fiber_sum_mono {A : Type} {K K' : ℝ} {P P' : Finset A} (h : PlaneCurveAtInfinity K P P') (hK : K ≤ K') :
    PlaneCurveAtInfinity K' P P' := ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))⟩

theorem ten_variable_degree_induction {A B : Type} [DecidableEq B] {K : ℝ} (hK : 0 ≤ K) (f : B → ℕ) (G : Finset B)
    (P : Finset A) (r : B → Finset A → Prop) (hr : ∀ b P' P'', P'' ⊆ P' → r b P' → r b P'')
    (h : ∀ b ∈ G, ∀ P' ⊆ P, (∀ b' ∈ G, f b < f b' → r b' P') → ∃ P'', PlaneCurveAtInfinity K P' P'' ∧ r b P'')
    (s : Finset B) : s ⊆ G → ∀ P' ⊆ P, (∀ b ∈ G, b ∉ s → r b P') →
      ∃ P'', PlaneCurveAtInfinity (K ^ s.card) P' P'' ∧ ∀ b ∈ G, r b P'' := by
  induction s using Finset.induction_on_max_value f with
  | empty => exact fun _ P' _ h1 => ⟨P', ⟨Subset.rfl, by simp⟩, fun b hb => h1 b hb (by simp)⟩
  | insert a s ha hs ih =>
    intro h0 P' h1 h2
    obtain ⟨P₁, a1, a2⟩ := h a (h0 (mem_insert_self _ _)) P' h1 fun b hb hlt => h2 b hb fun h3 => by
      rcases mem_insert.1 h3 with rfl | h3
      exacts [lt_irrefl _ hlt, (hs b h3).not_gt hlt]
    obtain ⟨P₂, evr_100, blm_100⟩ := ih ((subset_insert _ _).trans h0) P₁ (a1.1.trans h1) fun b hb h3 => by
      by_cases h4 : b = a
      · exact h4 ▸ a2
      · exact hr _ _ _ a1.1 (h2 b hb (by simp [h3, h4]))
    exact ⟨P₂, by rw [card_insert_of_notMem ha, pow_succ']; exact plane_curve_at_infinity_trans hK a1 evr_100, blm_100⟩

variable {ι : Type}

theorem eval_congr_on_support {G : MvPolynomial ι ℝ} {x y : ι → ℝ} (h : ∀ i ∈ G.vars, x i = y i) :
    eval x G = eval y G := eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem eval_bind_2 {κ : Type} (x : κ → ℝ) (f : ι → MvPolynomial κ ℝ) (G : MvPolynomial ι ℝ) :
    eval x (bind₁ f G) = eval (fun i => eval x (f i)) G := eval₂Hom_bind₁ _ _ _ _

theorem exists_eval_ne_zero {G : MvPolynomial ι ℝ} (h : G ≠ 0) : ∃ y, eval y G ≠ 0 :=
  not_forall.1 fun h' => h (MvPolynomial.funext fun y => (h' y).trans (map_zero _).symm)

theorem ne_zero_of_eval_ne_zero_1 {G : MvPolynomial ι ℝ} (y : ι → ℝ) (h : eval y G ≠ 0) : G ≠ 0 :=
  fun h' => h (by rw [h', map_zero])

theorem total_degree_bind_linear_le_3 {f : ι → MvPolynomial ι ℝ} (hf : ∀ i, (f i).totalDegree ≤ 1)
    (G : MvPolynomial ι ℝ) : (bind₁ f G).totalDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => le_trans ?_ (le_totalDegree hd)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (hf i)).trans_eq (mul_one _)))

theorem total_degree_sum_sq_le {B : Type} (s : Finset B) {R : B → MvPolynomial ι ℝ} {D : ℕ}
    (h : ∀ b, (R b).totalDegree ≤ D) : (∑ b ∈ s, R b ^ 2).totalDegree ≤ 2 * D :=
  totalDegree_finsetSum_le fun b _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h b))

theorem sum_squares_zero_iff {B : Type} (s : Finset B) (R : B → MvPolynomial ι ℝ) (g : Mie_100 ι) (x : ι → ℝ) :
    0 ≤ (g * g + fun x => eval x (∑ b ∈ s, R b ^ 2) : Mie_100 ι) x ∧
    ((g * g + fun x => eval x (∑ b ∈ s, R b ^ 2) : Mie_100 ι) x = 0 ↔
      g x = 0 ∧ ∀ b ∈ s, eval x (R b) = 0) := by
  have h : 0 ≤ ∑ b ∈ s, eval x (R b) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Pi.add_apply, Pi.mul_apply, map_sum, map_pow]
  refine ⟨add_nonneg (mul_self_nonneg _) h, ?_⟩
  rw [add_eq_zero_iff_of_nonneg (mul_self_nonneg _) h, mul_self_eq_zero,
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp

variable [DecidableEq ι]

theorem exi_114 {D : ℕ} {Λ J : Finset ι} {P : Finset (ι → ℝ)}
    (h : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ∉ J → l' ∉ J → l ≠ l' → indexed_monomial_sum_vanishes_on D (insert l (insert l' J)) P)
    (b : ι × ι) : ∃ R c : MvPolynomial ι ℝ, R.totalDegree ≤ D ∧ (∀ p ∈ P, eval p R = 0) ∧ c ≠ 0 ∧
      c.totalDegree ≤ D ∧ (∀ i ∈ c.vars, i ∈ J) ∧ ∀ p, eval p c ≠ 0 →
        ∃ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 ∧ ∀ x : ι → ℝ, (∀ i ∈ J, x i = p i) → eval x R = 0 →
          b.1 ∈ Λ → b.2 ∈ Λ → eval ![x b.1, x b.2] H = 0 := by
  obtain ⟨l, l'⟩ := b
  by_cases h0 : l ∈ Λ ∧ l' ∈ Λ ∧ l ∉ J ∧ l' ∉ J ∧ l ≠ l'
  · obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h0
    obtain ⟨R, evr_100, blm_100, def_100, par_102⟩ := h l a1 l' a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack
    obtain ⟨y, hy⟩ := exists_eval_ne_zero evr_100
    refine ⟨R, bind₁ (fun i => if i ∈ J then X i else C (y i)) R, blm_100, par_102,
      ne_zero_of_eval_ne_zero_1 y (by simpa [eval_bind_2, apply_ite (eval y)] using hy),
      (total_degree_bind_linear_le_3 (fun i => by split_ifs <;> simp) R).trans blm_100, fun i hi => ?_,
      fun p hp => ?_⟩
    · obtain ⟨j, -, hj⟩ := mem_vars_bind₁ _ _ hi
      split_ifs at hj with h1
      · rwa [show i = j by simpa using hj]
      · simp at hj
    · have key : ∀ x : ι → ℝ, (∀ i ∈ J, x i = p i) → eval ![x l, x l'] (bind₁
          (fun i => if i = l then X 0 else if i = l' then X 1 else C (p i)) R) = eval x R :=
        fun x hx => by
          rw [eval_bind_2]
          refine eval_congr_on_support fun i hi => ?_
          split_ifs with h1 h2
          · simp [h1]
          · simp [h2]
          · rw [eval_C, hx i (by simpa [h1, h2] using def_100 i hi)]
      rw [eval_bind_2] at hp
      exact ⟨_, ne_zero_of_eval_ne_zero_1 _ ((key _ fun i hi => by simp [hi]).trans_ne hp),
        fun x hx h1 _ _ => (key x hx).trans h1⟩
  refine ⟨0, 1, by simp, by simp, one_ne_zero, by simp, by simp, fun p _ => ?_⟩
  refine ⟨(X 0 - C (p l)) * (X 1 - C (p l')) * (X 0 - X 1), mul_ne_zero (mul_ne_zero
    (ne_zero_of_eval_ne_zero_1 ![p l + 1, 0] (by simp)) (ne_zero_of_eval_ne_zero_1 ![0, p l' + 1] (by simp)))
    (ne_zero_of_eval_ne_zero_1 ![1, 0] (by simp)), fun x hx _ h1 h2 => ?_⟩
  by_cases a3 : l ∈ J
  · simp [hx l a3]
  by_cases le_one_sub_inv_mul : l' ∈ J
  · simp [hx l' le_one_sub_inv_mul]
  simp [show l = l' from by_contra fun iterate_two_pow_le_ack => h0 ⟨h1, h2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩]

theorem exists_small_coordinate_image {D : ℕ} {l : ι} {P : Finset (ι → ℝ)} (h : indexed_monomial_sum_vanishes_on D {l} P) :
    ∃ V : Finset ℝ, V.card ≤ D ∧ ∀ p ∈ P, p l ∈ V := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  have key : ∀ x : ι → ℝ, (aeval (fun _ => Polynomial.X) G : Polynomial ℝ).eval (x l) = eval x G :=
    fun x => by
      rw [← Polynomial.coe_evalRingHom, map_aeval]
      exact eval₂Hom_congr' (RingHom.ext fun _ => by simp)
        (fun i hi _ => by simp [mem_singleton.1 (h3 i hi)]) rfl
  obtain ⟨y, hy⟩ := exists_eval_ne_zero h1
  refine ⟨(aeval (fun _ => Polynomial.X) G : Polynomial ℝ).roots.toFinset,
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
      ((aeval_natDegree_le G h2 _ fun _ => Polynomial.natDegree_X_le).trans_eq (mul_one _)),
    fun p hp => Multiset.mem_toFinset.2 ((Polynomial.mem_roots fun h => hy ?_).2
      ((key p).trans (h4 p hp)))⟩
  rw [← key, h, Polynomial.eval_zero]

variable [Fintype ι] (alg : alg_of_size_of_invariant_siegel_quot) {L : List (Mie_100 ι)} {g : Mie_100 ι} {S c : ℕ}
include alg

theorem sum_squares_mem_pow (hg : g ∈ W L ^ S) {B : Type} (s : Finset B) {R : B → MvPolynomial ι ℝ} {D S' : ℕ}
    (h : ∀ b, (R b).totalDegree ≤ D) (h1 : S + S ≤ S') (h2 : 2 * D ≤ S') :
    (g * g + fun x => eval x (∑ b ∈ s, R b ^ 2)) ∈ W L ^ S' :=
  add_mem ((alg.1 ι L 0 _).1 _ h1 (pow_add (W L) S S ▸ Submodule.mul_mem_mul hg hg))
    ((alg.1 ι L 0 _).2.2.2.2.1 _ ((total_degree_sum_sq_le s h).trans h2))

theorem exists_nearby_value_with_bounded_finset (reg : independent_multiples_small_span_bound) (K : PolynomialListBounds c) (hK : K.ok S L) (hg : g ∈ W L ^ S) {Λ : Finset ι} (k : ι → ℝ)
    {P : Finset (ι → ℝ)} (h : ∀ p ∈ P, g p = 0 ∧ OrderedFamilyIso g Λ p ∧ ∀ l ∈ Λ, p l = k l) :
    P.card ≤ exists_ring_maps_with_nilpotent_images c (S + S + S) := by
  classical
  obtain ⟨a1, -, a2, a3, -⟩ := K.out hK
  obtain ⟨evr_100, blm_100⟩ := ((alg.1 ι L S _).2.2.2.2.2.2.2 a2).1 _ (sum_squares_mem_pow alg hg Λ
    (R := fun l => X l - C (k l)) (D := 1) (fun l => (totalDegree_sub _ _).trans (by simp)) le_rfl
    (by omega))
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ P.offDiag, δ < dist x.1 x.2 / 2 :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (((eventually_all_finset _).2 fun x hx => eventually_lt_nhds (half_pos (dist_pos.2
        (mem_offDiag.1 hx).2.2))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v, pt, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := reg ι _ ∅ P δ evr_100 (fun x => (sum_squares_zero_iff _ _ _ x).1) δ0 fun p hp =>
    ⟨(sum_squares_zero_iff _ _ _ p).2.2 ⟨(h p hp).1, fun l hl => by simp [(h p hp).2.2 l hl]⟩,
      ((h p hp).2.1 (fun l _ => X 0 - C (k l)) fun l _ =>
        ne_zero_of_eval_ne_zero_1 ![k l + 1, 0] (by simp)).mono fun x hx h1 _ => by
          obtain ⟨h2, h3⟩ := (sum_squares_zero_iff _ _ _ x).2.1 h1
          exact hx h2 fun l hl _ _ => by simpa using h3 l hl⟩
  rw [← card_image_of_injOn (f := pt) fun p hp q hq e => by_contra fun eva_108 => by
    have h1 := hδ (p, q) (mem_offDiag.2 ⟨hp, hq, eva_108⟩)
    have h2 := (exists_ad_nilpotent_eigenvector_of_row_pairings q hq).1
    rw [← e] at h2
    linarith [dist_triangle_left p q (pt p), (exists_ad_nilpotent_eigenvector_of_row_pairings p hp).1]]
  simp only [notMem_empty, if_false, not_false_eq_true, forall_const] at exists_ad_nilpotent_eigenvector_of_row_pairings
  refine (K.out (a3 _ (by omega))).2.2.2.2.2 _ _ (fun i => ?_) (forall_mem_image.2 fun p hp =>
    ⟨fun i => sub_eq_zero.2 ((exists_ad_nilpotent_eigenvector_of_row_pairings p hp).2.1 i), (exists_ad_nilpotent_eigenvector_of_row_pairings p hp).2.2⟩)
  have := (alg.1 ι L 0 (S + S + S)).2.2.2.2.1 (C (v i)) (by simp)
  simp only [eval_C] at this
  exact sub_mem (blm_100 i) this

theorem insert_coordinate_degree_bound (hyp : intermediate_field_valuation_condition) (K : PolynomialListBounds c) {S' e D : ℕ} (hK : K.ok S' L) (hg : g ∈ W L ^ S)
    {Λ J : Finset ι} {l : ι} (hl : l ∉ J) (blo_104 : insert l J ⊆ Λ) {T : ℝ} (hT : 1 ≤ T) (he : 1 ≤ e)
    (h1 : S + S ≤ S') (h2 : 2 * D ≤ S') (h3 : (2 * e) ^ (J.card + 1) ^ 2 ≤ S')
    (h4 : (2 * e) ^ (J.card + 1) ≤ D) {M : ℝ} (FreeGradedGenerators : 1 ≤ M)
    (hM : exists_ring_maps_with_nilpotent_images (J.card + c + 3) S' * T ^ (8 * (J.card + 1 : ℝ) ^ 2 / e) ≤ M) {P : Finset (ι → ℝ)}
    (hP : ∀ p ∈ P, g p = 0 ∧ OrderedFamilyIso g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k)
    (h : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ∉ J → l' ∉ J → l ≠ l' → indexed_monomial_sum_vanishes_on D (insert l (insert l' J)) P) :
    ∃ P', PlaneCurveAtInfinity (Fintype.card (Option (ι × ι)) * M) P P' ∧ indexed_monomial_sum_vanishes_on D (insert l J) P' := by
  rcases P.eq_empty_or_nonempty with rfl | eva_108
  · exact ⟨∅, ⟨Subset.rfl, by simp⟩, 1, one_ne_zero, by simp⟩
  choose R q a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack using exi_114 h
  obtain ⟨_ | b, -, P', evr_100, blm_100⟩ := alg.2.1 _ _ P (univ : Finset (Option (ι × ι)))
    (fun p o => o.elim (∀ b, eval p (q b) ≠ 0) fun b => eval p (q b) = 0) (fun p _ => by
      by_cases h5 : ∀ b, eval p (q b) ≠ 0
      · exact ⟨none, mem_univ _, h5⟩
      · exact (not_forall.1 h5).elim fun b hb => ⟨some b, mem_univ _, not_not.1 hb⟩) eva_108
  · obtain ⟨P'', c1, G, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := hyp c K ι S' e L _ J l T P' hK (sum_squares_mem_pow alg hg univ a1 h1 h2)
      (fun x => (sum_squares_zero_iff _ _ _ x).1) hT hl he h3 fun p hp => by
        obtain ⟨d1, d2, d3⟩ := hP p (evr_100.1 hp)
        choose H H0 H1 using fun b => iterate_ack_le_higher_ack b p (blm_100 p hp b)
        refine ⟨(sum_squares_zero_iff _ _ _ p).2.2 ⟨d1, fun b _ => a2 b p (evr_100.1 hp)⟩,
          (d2 (fun l l' => H (l, l')) fun _ _ => H0 _).mono fun x hx h5 abv_100 => ?_,
          fun i hi => d3 i (blo_104 hi)⟩
        obtain ⟨h7, h_loc_9582⟩ := (sum_squares_zero_iff _ _ _ x).2.1 h5
        exact hx h7 fun l hl l' hl' => H1 (l, l') x abv_100 (h_loc_9582 _ (mem_univ _)) hl hl'
    exact ⟨P'', plane_curve_at_infinity_trans (Nat.cast_nonneg _) evr_100 (weighted_fiber_sum_mono c1 hM), G, c2, curve_point_vanishing_of_fiber_hypotheses.trans h4, integer_ring_criterion_of_saturation⟩
  · exact ⟨P', weighted_fiber_sum_mono evr_100 (le_mul_of_one_le_right (Nat.cast_nonneg _) FreeGradedGenerators), q b, a3 b, le_one_sub_inv_mul b,
      fun i hi => mem_insert_of_mem (iterate_two_pow_le_ack b i hi), blm_100⟩

end prime_transform_condition

open prime_transform_condition in
theorem finite_bound_of_valuation_and_absolute_bounds : alg_of_size_of_invariant_siegel_quot → independent_multiples_small_span_bound → intermediate_field_valuation_condition → polynomial_evaluation_hypothesis_2 := by
  intro alg reg hyp c K ι _ _ S L g Λ T P hK hg hT hP
  obtain ⟨h_arg_14610, hι, -, a3, -⟩ := K.out hK
  have hn : Λ.card ≤ S := (card_le_univ Λ).trans hι
  have integral_base_of_positive_level : ∀ x, 16 ≤ x → x ^ 4 ≤ 2 ^ x := fun x => (alg.2.2 0 0 x 0).2.2
  have tm : ∀ a b x, a ≤ b → exists_ring_maps_with_nilpotent_images a x ≤ exists_ring_maps_with_nilpotent_images b x := fun a b x h => (alg.2.2 a b x x).2.1 h le_rfl
  have ta : ∀ a b x, exists_ring_maps_with_nilpotent_images a (exists_ring_maps_with_nilpotent_images b x) = exists_ring_maps_with_nilpotent_images (a + b) x := fun a b x => (alg.2.2 a b x x).1
  have s1 : 16 * S ^ 3 ≤ 2 ^ S := le_trans (by rw [pow_succ' S 3]; gcongr) (integral_base_of_positive_level S h_arg_14610)
  have s2 : S ≤ S ^ 2 ∧ S ^ 2 ≤ S ^ 3 :=
    ⟨Nat.le_self_pow two_ne_zero S, Nat.pow_le_pow_right (by omega) (by omega)⟩
  have mul_vec_eq_zero_of_det_ne_zero : 2 ^ S ≤ exists_ring_maps_with_nilpotent_images 2 S := tm 1 2 S one_le_two
  obtain ⟨e, he⟩ : ∃ e, e = 2 ^ S * 2 ^ S := ⟨_, rfl⟩
  have e1 : 1 ≤ e := he ▸ Nat.succ_le_of_lt (by positivity)
  have e2 : 2 * (2 * e) ^ S ^ 2 ≤ exists_ring_maps_with_nilpotent_images 2 S := by
    rw [he, ← pow_add, ← pow_succ', ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (le_trans (by nlinarith [s2.1, s2.2]) s1)
  have spe_100 : (2 * e) ^ S ≤ (2 * e) ^ S ^ 2 := Nat.pow_le_pow_right (by omega) s2.1
  obtain ⟨y, hy⟩ : ∃ y, y = exists_ring_maps_with_nilpotent_images (Λ.card + c + 4) S := ⟨_, rfl⟩
  have mixed_anticommutator_eq_scaled_delta : exists_ring_maps_with_nilpotent_images 2 S ≤ y := hy ▸ tm _ _ _ (by omega)
  have adjoint_relation_of_local_coordinates : (0 : ℝ) ≤ T := by linarith
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have y2 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ : ∃ t : ℝ, 1 ≤ t ∧ t ^ 2 ^ S = T ^ (1 / (S : ℝ)) ∧
      ∀ m : ℕ, m + 1 ≤ S → T ^ (8 * (m + 1 : ℝ) ^ 2 / e) ≤ t := by
    refine ⟨T ^ (1 / (S : ℝ) / (2 ^ S : ℕ)), Real.one_le_rpow hT (by positivity), ?_, fun m hm =>
      Real.rpow_le_rpow_of_exponent_le hT ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul adjoint_relation_of_local_coordinates, div_mul_cancel₀ _ (by positivity)]
    · rw [div_div, div_le_div_iff₀ (by exact_mod_cast e1) (by positivity), he, one_mul, ← mul_assoc]
      have := Nat.mul_le_mul_right S (Nat.pow_le_pow_left hm 2)
      exact_mod_cast Nat.mul_le_mul_right _ (show 8 * (m + 1) ^ 2 * S ≤ 2 ^ S by linarith)
  have FreeGradedGenerators : 1 ≤ y * t := one_le_mul_of_one_le_of_one_le y2 t1
  obtain ⟨P₁, evr_100, blm_100⟩ := ten_variable_degree_induction (K := y * (y * t)) (by positivity) card (Λ.powerset.erase ∅) P
    (indexed_monomial_sum_vanishes_on ((2 * e) ^ S)) (fun _ _ _ h ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun p hp => h4 p (h hp)⟩)
    (fun J blo_104 P' h1 h2 => by
      obtain ⟨l, h0⟩ := nonempty_iff_ne_empty.2 (mem_erase.1 blo_104).1
      obtain ⟨J, hl, rfl⟩ : ∃ J', l ∉ J' ∧ insert l J' = J := ⟨_, notMem_erase l J, insert_erase h0⟩
      have c1 := mem_powerset.1 (mem_erase.1 blo_104).2
      have c2 := card_insert_of_notMem hl ▸ card_le_card c1
      obtain ⟨P'', curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := insert_coordinate_degree_bound alg hyp K (a3 (exists_ring_maps_with_nilpotent_images 2 S) (by omega)) hg hl c1 hT e1 (by omega)
        (D := (2 * e) ^ S) (by omega) ((Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_left (c2.trans hn) 2)).trans (by omega))
        (Nat.pow_le_pow_right (by omega) (c2.trans hn)) FreeGradedGenerators (mul_le_mul
          (by rw [ta, hy]; exact_mod_cast tm _ _ _ (by omega)) (matrix_submodule_bound_combined _ (c2.trans hn)) (by positivity)
          (by positivity)) (fun p hp => hP p (h1 hp)) fun l₁ d1 l₂ d2 d3 analytic_complexity_bound valuation_bound_of_zero_free_polydisc => h2 _
            (mem_erase.2 ⟨insert_ne_empty _ _, mem_powerset.2 (insert_subset d1 (insert_subset d2
              ((subset_insert _ _).trans c1)))⟩) (by
            rw [card_insert_of_notMem hl, card_insert_of_notMem (by simp [d3, valuation_bound_of_zero_free_polydisc]),
              card_insert_of_notMem analytic_complexity_bound]; omega)
      refine ⟨P'', weighted_fiber_sum_mono curve_point_vanishing_of_fiber_hypotheses (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)), integer_ring_criterion_of_saturation⟩
      have := Nat.mul_le_mul hι hι
      rw [Fintype.card_option, Fintype.card_prod]
      rw [← sq S] at this
      omega) _ Subset.rfl P Subset.rfl fun _ h h' => absurd h h'
  rcases P₁.eq_empty_or_nonempty with rfl | eva_108
  · exact evr_100.2.trans (by simp only [card_empty, Nat.cast_zero, mul_zero]; positivity)
  choose V half_support_integral paired_coordinate_map_2 using fun l : Λ => exists_small_coordinate_image (blm_100 {l.1} (mem_erase.2 ⟨singleton_ne_empty _,
    mem_powerset.2 (singleton_subset_iff.2 l.2)⟩))
  obtain ⟨k, -, P₂, c1, c2⟩ := alg.2.1 _ _ P₁ (Fintype.piFinset V) (fun p k => ∀ l : Λ, p l = k l)
    (fun p hp => ⟨fun l => p l, Fintype.mem_piFinset.2 fun l => paired_coordinate_map_2 l p hp, fun _ => rfl⟩) eva_108
  have curve_point_vanishing_of_fiber_hypotheses : P₂.card ≤ y := (exists_nearby_value_with_bounded_finset alg reg K hK hg (fun l => if h : l ∈ Λ then k ⟨l, h⟩ else 0)
    fun p hp => ⟨(hP p (evr_100.1 (c1.1 hp))).1, (hP p (evr_100.1 (c1.1 hp))).2.1, fun l hl =>
      (c2 p hp ⟨l, hl⟩).trans (by simp [hl])⟩).trans (((alg.2.2 c c _ (exists_ring_maps_with_nilpotent_images 2 S)).2.1 le_rfl
        (by omega)).trans (by rw [ta, hy]; exact tm _ _ _ (by omega)))
  have integer_ring_criterion_of_saturation : (Fintype.piFinset V).card ≤ y ^ y := by
    rw [Fintype.card_piFinset]
    refine (prod_le_pow_card _ _ y fun l _ => (half_support_integral l).trans (by omega)).trans
      (Nat.pow_le_pow_right (by omega) ?_)
    rw [card_univ, Fintype.card_coe]; omega
  have curve_point_bound_of_auxiliary_bounds : (Λ.powerset.erase ∅).card ≤ 2 ^ S := card_erase_le.trans
    ((card_powerset Λ).trans_le (Nat.pow_le_pow_right two_pos hn))
  have valuation_extension_of_approximation : y ^ y * y ^ y * (y ^ y * y) ≤ exists_ring_maps_with_nilpotent_images (Λ.card + c + 9) S := by
    refine le_trans ?_ ((hy ▸ ta 2 (Λ.card + c + 4) S).trans_le (tm _ _ _ (by omega)))
    rw [← pow_succ, ← pow_add, ← pow_add]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
    rw [← pow_mul]
    have h_le_4472 : 16 ≤ y := by omega
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (integral_base_of_positive_level y h_le_4472))
    have := Nat.mul_le_mul_left (y * y) (Nat.mul_le_mul h_le_4472 h_le_4472)
    nlinarith
  have polynomial_reduction_of_finite_count : (y : ℝ) ^ (Λ.powerset.erase ∅).card ≤ y ^ y := pow_le_pow_right₀ y2 (by omega)
  refine evr_100.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 valuation_extension_of_approximation) (by positivity)))
  rw [← t2, mul_pow, mul_pow, ← mul_assoc, mul_right_comm]
  push_cast
  exact mul_le_mul (mul_le_mul (mul_le_mul polynomial_reduction_of_finite_count polynomial_reduction_of_finite_count (by positivity) (by positivity)) (c1.2.trans
    (by exact_mod_cast Nat.mul_le_mul integer_ring_criterion_of_saturation curve_point_vanishing_of_fiber_hypotheses)) (by positivity) (by positivity))
    (pow_le_pow_right₀ t1 curve_point_bound_of_auxiliary_bounds) (by positivity) (by positivity)

theorem finite_family_of_lower_bound : alg_of_size_of_invariant_siegel_quot → differential_valuation_family_bound → polynomial_evaluation_hypothesis_2 → intermediate_field_valuation_extension_property := by
  intro alg linear_approximation_filter h ι _ _ S L g Λ T P
  refine h 3 ⟨lie_word_list_condition_1, by omega, fun {ι} _ _ {S} {L} hL => ?_⟩ ι S L g Λ T P
  obtain ⟨a1, a2, a3⟩ := hL
  obtain ⟨evr_100, blm_100, -, def_100⟩ := (alg.1 ι L S 0).2.2.2.2.2.2.1 a3
  refine ⟨a1, by omega, evr_100, fun S' h => ⟨by omega, by omega, blm_100 _ h⟩, ⟨by omega, ?_,
    ((alg.1 _ _ S 0).2.2.2.2.2.2.1 (((alg.1 _ _ S 0).2.2.2.2.2.2.1 (def_100 _ _)).2.2.1 _
      (def_100 _ _))).2.1 _ (by omega)⟩, fun H P => linear_approximation_filter ι S L H P ⟨a1, a2, a3⟩⟩
  simp only [Fintype.card_option, Fintype.card_sum, List.length_append, List.length_map]
  omega

end LinearApproximation
