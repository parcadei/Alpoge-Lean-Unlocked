module
public import P.WeightedNormMulLe_M93639
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_extension_condition_2
open MvPolynomial

section h_arg_6098
variable {k : Type} [Field k] {r : ℕ}

private theorem sum_coordinate_weights_eq_degree (α : Fin (r + 1) ⊕ Fin (r + 1) →₀ ℕ) :
    Finsupp.weight two_block_coordinate_weight α + Finsupp.weight homogeneous_weight α = α.degree := by
  simp only [Finsupp.weight_apply, Finsupp.degree, ← Finsupp.sum_add]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i <;> simp [two_block_coordinate_weight, homogeneous_weight]

theorem bihomogeneous_component_is_bihomogeneous (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    is_bihomogeneous (height_condition_bihomogeneous_component d e p) d e := by
  refine ⟨?_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  intro α hα
  rw [height_condition_bihomogeneous_component, coeff_weightedHomogeneousComponent] at hα
  split_ifs at hα with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hα
  · exact absurd rfl hα

private theorem coeff_weight_component (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (α) :
    (height_condition_bihomogeneous_component d e p).coeff α =
      if Finsupp.weight homogeneous_weight α = e then (if Finsupp.weight two_block_coordinate_weight α = d then p.coeff α else 0)
      else 0 := by
  rw [height_condition_bihomogeneous_component, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]

theorem support_bihomogeneous_component_subset (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (height_condition_bihomogeneous_component d e p).support ⊆ p.support := by
  intro α hα
  rw [mem_support_iff, coeff_weight_component] at hα
  rw [mem_support_iff]
  split_ifs at hα <;> simp_all

theorem coeff_eq_of_mem_support {d e : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {α}
    (hα : α ∈ (height_condition_bihomogeneous_component d e p).support) : (height_condition_bihomogeneous_component d e p).coeff α = p.coeff α := by
  rw [mem_support_iff, coeff_weight_component] at hα
  rw [coeff_weight_component]
  split_ifs at hα ⊢ <;> simp_all

private theorem sum_bihomogeneous_components_eq_self {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {g : ℕ} (hp : p.totalDegree ≤ g) :
    ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), height_condition_bihomogeneous_component d e p = p := by
  ext α
  simp only [coeff_sum, coeff_weight_component]
  by_cases h : p.coeff α = 0
  · simp [h]
  · have exists_weighted_homogeneous_monic_relation : α.degree ≤ g := (le_totalDegree (mem_support_iff.mpr h)).trans hp
    have hw := sum_coordinate_weights_eq_degree α
    have h1 : Finsupp.weight two_block_coordinate_weight α < g + 1 := by omega
    have h2 : Finsupp.weight homogeneous_weight α < g + 1 := by omega
    simp only [Finset.sum_ite_eq, Finset.mem_range, h1, h2, if_true]

private theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem aeval_bihomogeneous_smul {q : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hq : is_bihomogeneous q d e) {L : Type} [CommRing L] [Algebra k L] (t s : L) (x y : Fin (r + 1) → L) :
    aeval (Sum.elim (t • x) (s • y)) q = t ^ d * s ^ e * aeval (Sum.elim x y) q := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have h1 : ∑ m, α (Sum.inl m) = d := by
    have := hq.1 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, two_block_coordinate_weight] using this
  have h2 : ∑ m, α (Sum.inr m) = e := by
    have := hq.2 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, homogeneous_weight] using this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, h2]
  ring

theorem aeval_diagonal_smul {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : is_bihomogeneous p d e)
    {L : Type} [Field L] [Algebra k L] (t : L) (x : Fin (r + 1) → L) :
    aeval (t • x) (exists_rational_shift_diagonal p) = t ^ (d + e) * aeval x (exists_rational_shift_diagonal p) := by
  rw [aeval_diagonal, aeval_diagonal, aeval_bihomogeneous_smul hp, pow_add]

private theorem pderiv_left_eq_zero_of_weight_zero {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (hp : p.IsWeightedHomogeneous two_block_coordinate_weight 0) (m : Fin (r + 1)) : pderiv (Sum.inl m) p = 0 := by
  ext α
  rw [coeff_pderiv]
  by_cases h : p.coeff (α + Finsupp.single (Sum.inl m) 1) = 0
  · simp [h]
  · exfalso
    have := hp h
    have key : Finsupp.weight two_block_coordinate_weight (Finsupp.single (Sum.inl m : Fin (r + 1) ⊕ Fin (r + 1)) 1) = 1 := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index, two_block_coordinate_weight]
    rw [map_add, key] at this
    omega

private theorem weighted_euler_identity_1 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hp : is_bihomogeneous p d e) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) :
    ∑ m, x m * aeval x (exists_rational_shift_diagonal (pderiv (Sum.inl m) p)) = d * aeval x (exists_rational_shift_diagonal p) := by
  have h := congrArg (aeval (Sum.elim x x)) hp.1.sum_weight_X_mul_pderiv
  simp only [Fintype.sum_sum_type, two_block_coordinate_weight, Sum.elim_inl, Sum.elim_inr, one_smul, zero_smul,
    Finset.sum_const_zero, add_zero, map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] at h
  simpa [aeval_diagonal] using h

theorem derivation_bihomogeneous_coordinates {lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (homogeneous_pred : ∀ i, is_bihomogeneous (lam i) d e) {R L : Type} [CommRing R] [Field L] [Algebra k L] [Algebra R L]
    (D : Derivation R L L) (o i : Fin (r + 1)) (t : L) (x : Fin (r + 1) → L) :
    coordinate_derivative lam o i (t • x) D = t ^ (2 * (d + e)) * coordinate_derivative lam o i x D := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ j m, pderiv (Sum.inl m) (lam j) = 0 := fun j m => pderiv_left_eq_zero_of_weight_zero (homogeneous_pred j).1 m
    simp [coordinate_derivative, specialized_coordinate_polynomial, h0, exists_rational_shift_diagonal]
  · have hP : ∀ j m, aeval (t • x) (exists_rational_shift_diagonal (pderiv (Sum.inl m) (lam j))) =
        t ^ (d - 1 + e) * aeval x (exists_rational_shift_diagonal (pderiv (Sum.inl m) (lam j))) := fun j m =>
      aeval_diagonal_smul ⟨(homogeneous_pred j).1.pderiv (by simp [two_block_coordinate_weight]; omega), (homogeneous_pred j).2.pderiv (by simp [homogeneous_weight])⟩ t x
    have hQ : ∀ j, aeval (t • x) (exists_rational_shift_diagonal (lam j)) = t ^ (d + e) * aeval x (exists_rational_shift_diagonal (lam j)) := fun j =>
      aeval_diagonal_smul (homogeneous_pred j) t x
    have hD : ∀ m, D ((t • x) m) = t * D (x m) + x m * D t := fun m => by
      rw [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      try ring
    have hsum : ∑ m, aeval x (specialized_coordinate_polynomial lam o i m) * x m = 0 := by
      simp only [specialized_coordinate_polynomial, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
      have e1 : ∑ m, aeval x (exists_rational_shift_diagonal (pderiv (Sum.inl m) (lam i))) * aeval x (exists_rational_shift_diagonal (lam o)) * x m =
          (∑ m, x m * aeval x (exists_rational_shift_diagonal (pderiv (Sum.inl m) (lam i)))) * aeval x (exists_rational_shift_diagonal (lam o)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      have e2 : ∑ m, aeval x (exists_rational_shift_diagonal (lam i)) * aeval x (exists_rational_shift_diagonal (pderiv (Sum.inl m) (lam o))) * x m =
          aeval x (exists_rational_shift_diagonal (lam i)) * ∑ m, x m * aeval x (exists_rational_shift_diagonal (pderiv (Sum.inl m) (lam o))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [e1, e2, weighted_euler_identity_1 (homogeneous_pred i), weighted_euler_identity_1 (homogeneous_pred o)]
      ring
    set u := t ^ (d - 1 + e)
    have ht : t ^ (2 * (d + e)) = u * t ^ (d + e) * t := by
      rw [show 2 * (d + e) = (d - 1 + e) + (d + e) + 1 by omega, pow_add, pow_add, pow_one]
    have h_loc_5629 : ∀ m, aeval (t • x) (specialized_coordinate_polynomial lam o i m) * D ((t • x) m) =
        t ^ (2 * (d + e)) * (aeval x (specialized_coordinate_polynomial lam o i m) * D (x m)) +
          u * t ^ (d + e) * D t * (aeval x (specialized_coordinate_polynomial lam o i m) * x m) := fun m => by
      simp only [specialized_coordinate_polynomial, map_sub, map_mul, hP, hQ, hD]
      rw [ht]
      ring
    have house_zero_2 : ∑ m, u * t ^ (d + e) * D t * (aeval x (specialized_coordinate_polynomial lam o i m) * x m) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    unfold coordinate_derivative
    rw [Finset.sum_congr rfl fun m _ => h_loc_5629 m, Finset.sum_add_distrib, house_zero_2, add_zero, Finset.mul_sum]

end h_arg_6098

private theorem coeff_eq_zero_of_sum_vanishes {E : Type} [Field E] [Infinite E] {g : ℕ} (a : ℕ → E)
    (h : ∀ t : E, t ≠ 0 → ∑ d ∈ Finset.range (g + 1), t ^ d * a d = 0) : ∀ d ≤ g, a d = 0 := by
  classical
  intro d hd
  let p : Polynomial E := ∑ d ∈ Finset.range (g + 1), Polynomial.C (a d) * Polynomial.X ^ d
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_univ.diff (Set.finite_singleton (0 : E)))
    intro t ht
    have exc_101 : t ≠ 0 := fun h0 => ht.2 h0
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, p, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h t exc_101]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hc := congrArg (fun q : Polynomial E => q.coeff d) hp
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simpa [Finset.mem_range, Nat.lt_succ_of_le hd] using hc

theorem homogeneous_law_compatibility (S : SmoothHomogeneousPresentation) {m n g : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : Homogeneous_1 σ) {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hL : polynomial_group_law_condition S σ law) (exists_weighted_homogeneous_monic_relation : ∀ j l, (law j l).totalDegree ≤ g) :
    polynomial_group_law_condition S σ fun (J : Fin n × Fin (g + 1) × Fin (g + 1)) l => height_condition_bihomogeneous_component J.2.1 J.2.2 (law J.1 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Infinite S.E := Infinite.of_injective (Nat.cast : ℕ → S.E) Nat.cast_injective
  intro P Q x y hP hQ hx hy
  obtain ⟨⟨eventually_eq_of_equal_invariants, analytic_at_of_local_condition, h0⟩, hs⟩ := hL P Q x y hP hQ hx hy
  have h_mem_1416 : ∀ j l, ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), height_condition_bihomogeneous_component d e (law j l) = law j l :=
    fun j l => sum_bihomogeneous_components_eq_self (exists_weighted_homogeneous_monic_relation j l)
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply h0
    rw [← h_mem_1416 eventually_eq_of_equal_invariants analytic_at_of_local_condition, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    simpa using hc (eventually_eq_of_equal_invariants, ⟨d, Finset.mem_range.mp hd⟩, ⟨e, Finset.mem_range.mp he⟩) analytic_at_of_local_condition
  · rintro ⟨j, d, e⟩ l blo_104
    simp only at blo_104 ⊢
    have hw : (P - Q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (law eventually_eq_of_equal_invariants l) := hs eventually_eq_of_equal_invariants analytic_at_of_local_condition h0
    set w : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (law eventually_eq_of_equal_invariants l) with h_arg_482
    set c : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (height_condition_bihomogeneous_component d e (law j l)) with h_arg_3144
    have stable_subspace_of_commuting_span : ∀ t s : S.E, t ≠ 0 → s ≠ 0 → ∀ a b, w a * aeval (Sum.elim (t • x) (s • y)) (law j b) =
        w b * aeval (Sum.elim (t • x) (s • y)) (law j a) := by
      intro t s ht hs0 a b
      obtain ⟨-, hs'⟩ := hL P Q (t • x) (s • y) hP hQ (hx.smul ht) (hy.smul hs0)
      by_cases hz : ∀ l, aeval (Sum.elim (t • x) (s • y)) (law j l) = 0
      · rw [hz a, hz b, mul_zero, mul_zero]
      · push Not at hz
        obtain ⟨l1, level_ne_one⟩ := hz
        obtain ⟨u, -, hu⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hw (hs' j l1 level_ne_one)
        have ha := congrFun hu a
        have hb := congrFun hu b
        simp only [Pi.smul_apply, smul_eq_mul] at ha hb
        rw [ha, hb]
        ring
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ t s : S.E, ∀ b, aeval (Sum.elim (t • x) (s • y)) (law j b) =
        ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1),
          s ^ e' * aeval (Sum.elim x y) (height_condition_bihomogeneous_component d' e' (law j b)) := by
      intro t s b
      conv_lhs => rw [← h_mem_1416 j b]
      simp only [map_sum, aeval_bihomogeneous_smul (bihomogeneous_component_is_bihomogeneous _ _ _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => by ring
    have h_loc_16179 : ∀ a b, w a * c b = w b * c a := by
      intro a b
      let F : ℕ → ℕ → S.E := fun d' e' => w a * aeval (Sum.elim x y) (height_condition_bihomogeneous_component d' e' (law j b)) -
        w b * aeval (Sum.elim x y) (height_condition_bihomogeneous_component d' e' (law j a))
      have hF : ∀ t s : S.E, t ≠ 0 → s ≠ 0 →
          ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 := by
        intro t s ht hs0
        have := stable_subspace_of_commuting_span t s ht hs0 a b
        rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, parabolic_lie_automorphism_exp_of_nilpotent_ad, ← sub_eq_zero] at this
        rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e' _ => by ring
      have hd : ∀ s : S.E, s ≠ 0 → ∀ d' ≤ g, ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 :=
        fun s hs0 => coeff_eq_zero_of_sum_vanishes _ fun t ht => hF t s ht hs0
      have := coeff_eq_zero_of_sum_vanishes (fun e' => F d e') (fun s hs0 => hd s hs0 d (by omega)) e (by omega)
      simp only [F, sub_eq_zero] at this
      exact this
    obtain ⟨a0, ha0⟩ : ∃ a0, w a0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.local_factor_congruence (funext h)
    have hc0 : c a0 ≠ 0 := by
      intro h
      apply blo_104
      have := h_loc_16179 a0 l
      rw [h, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ha0
    have h_loc_8932 : c = (c a0 / w a0) • w := funext fun b => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := h_loc_16179 a0 b
      field_simp
      linear_combination this
    change (P - Q).BaseChangeCompatibility c
    rw [h_loc_8932]
    exact hw.smul (div_ne_zero hc0 ha0)

end Corollaries_1.LogCotangent_1.number_field_extension_condition_2
