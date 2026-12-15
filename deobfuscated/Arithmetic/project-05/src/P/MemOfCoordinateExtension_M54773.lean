module

public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial

namespace valuation_level_of_normal_level_subgroup

def mem_of_coordinate_extension (c : ℚ) : ℚ[X] →+* ℚ[X] := (aeval (C c * X ^ 3)).toRingHom

theorem eval_map_cubic_substitution (c : ℚ) (q : ℚ[X]) (R : BinaryPolynomial_1) :
    (R.map (mem_of_coordinate_extension c)).eval q = aevalAeval (C c * X ^ 3) q R := by
  induction R using Polynomial.induction_on with
  | C r => rw [Polynomial.map_C, eval_C, aevalAeval_C]; rfl
  | add p r hp hr => simp only [Polynomial.map_add, eval_add, map_add, hp, hr]
  | monomial n r hr =>
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul, eval_pow, eval_X, map_mul, map_pow,
      aevalAeval_Y, Polynomial.map_C, eval_C, aevalAeval_C]
    rfl

theorem eval_cubic_substitution (c s : ℚ) (r : ℚ[X]) : (mem_of_coordinate_extension c r).eval s = r.eval (c * s ^ 3) := by
  change eval s (aeval (C c * X ^ 3) r) = _
  rw [← comp_eq_aeval]
  simp

theorem eval_eval_map_cubic_substitution (c s θ : ℚ) (R : BinaryPolynomial_1) :
    (R.map (mem_of_coordinate_extension c)).evalEval s θ = R.evalEval (c * s ^ 3) θ := by
  induction R using Polynomial.induction_on with
  | C r => rw [Polynomial.map_C, evalEval_C, evalEval_C, eval_cubic_substitution]
  | add p r hp hr => simp only [Polynomial.map_add, evalEval_add, hp, hr]
  | monomial n r hr =>
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, evalEval_mul, evalEval_mul, evalEval_pow,
      evalEval_pow, evalEval_X, evalEval_X, Polynomial.map_C, evalEval_C, evalEval_C, eval_cubic_substitution]

theorem eval_eval_eq_map_eval_1 (x y : ℚ) (G : BinaryPolynomial_1) : G.evalEval x y = (G.map (evalRingHom x)).eval y := by
  induction G using Polynomial.induction_on with
  | C r => simp [evalEval_C]
  | add p r hp hr => simp [Polynomial.map_add, hp, hr]
  | monomial n r _ => simp [evalEval_C]

theorem infinite_nonvanishing_locus_1 {G : BinaryPolynomial_1} (hG : G ≠ 0) : {z : ℚ × ℚ | ev G z ≠ 0}.Infinite := by
  obtain ⟨x, hx⟩ : ∃ x : ℚ, G.leadingCoeff.eval x ≠ 0 := by
    by_contra! h
    exact leadingCoeff_ne_zero.mpr hG (Polynomial.funext fun x => by simpa using h x)
  have hP : G.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply hx
    simpa [coeff_map] using congrArg (coeff · G.natDegree) h0
  refine ((finite_setOfPred_isRoot hP).infinite_compl.image
    (f := Prod.mk x) fun y _ y' _ h => (Prod.mk.inj h).2).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  simpa [ev, eval_eval_eq_map_eval_1] using hy

theorem not_cofinite_image_of_zero_locus {f G : BinaryPolynomial_1} (hG : G ≠ 0) (hf : Function.Injective (ev f))
    (h : (ev f '' {z | ev G z = 0})ᶜ.Finite) : False := by
  refine ((infinite_nonvanishing_locus_1 hG).image hf.injOn).mono ?_ h
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  exact hz (hf hwz ▸ hw)

theorem exists_upper_triangular_factor {H : BinaryPolynomial_1} (hH : H ≠ 0) {z : ℚ × ℚ} (hz : ev H z = 0) :
    ∃ G ∈ (UniqueFactorizationMonoid.factors H).toFinset, ev G z = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hH
  rw [← hu, ev, evalEval_mul, evalEval_multiset_prod, mul_eq_zero, Multiset.prod_eq_zero_iff] at hz
  rcases hz with hz | hz
  · obtain ⟨G, hG, h_loc_3456⟩ := Multiset.mem_map.mp hz
    exact ⟨G, Multiset.mem_toFinset.mpr hG, h_loc_3456⟩
  · exact absurd hz (u.isUnit.map (evalEvalRingHom z.1 z.2)).ne_zero

theorem primes_eq_of_ratio_cube {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) {r : ℚ}
    (h : (p : ℚ) = p' * r ^ 3) : p = p' := by
  by_contra eva_108
  have : Fact p.Prime := ⟨hp⟩
  have : Fact p'.Prime := ⟨hp'⟩
  have hr : r ≠ 0 := by
    rintro rfl
    simp [hp.ne_zero] at h
  have h' := congrArg (padicValRat p) h
  rw [padicValRat.self hp.one_lt,
    padicValRat.mul (by exact_mod_cast hp'.ne_zero) (pow_ne_zero 3 hr), padicValRat.pow,
    padicValRat.of_nat, padicValNat_primes eva_108] at h'
  omega

end valuation_level_of_normal_level_subgroup

open valuation_level_of_normal_level_subgroup in
theorem bivariate_eval_term : valuation_level_of_normal_level_subgroup := by
  intro h_loc_1282 h_loc_20957 h_arg_610 f H a b hab hH h_arg_12946 hbij
  classical
  set S := (UniqueFactorizationMonoid.factors H).toFinset
  have hirr : ∀ G ∈ S, Irreducible G := fun G hG =>
    UniqueFactorizationMonoid.irreducible_of_factor G (Multiset.mem_toFinset.mp hG)
  set T := S.filter fun G => ¬ (ev f '' {z | ev G z = 0}).Finite with h_arg_14208
  have hT : ∀ G ∈ T, ∃ R : BinaryPolynomial_1, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
      {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite := by
    intro G hG
    rw [Finset.mem_filter] at hG
    rcases h_loc_20957 f G a b (hirr G hG.1) hab with h | h | h
    · exact absurd h hG.2
    · exact (not_cofinite_image_of_zero_locus (hirr G hG.1).ne_zero hbij.1 h).elim
    · exact h
  choose! R h_le_8075 h_integrable_31 h_loc_13445 h_loc_22674 using hT
  obtain ⟨p, hp, h_loc_18163⟩ : ∃ p : ℕ, p.Prime ∧
      ∀ G ∈ T, ∀ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) ≠ 0 := by
    have hfin : {p : ℕ | p.Prime ∧
        ∃ G ∈ T, ∃ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) = 0}.Finite := by
      refine (T.finite_toSet.biUnion fun G hG => (Set.Subsingleton.finite ?_ :
        {p : ℕ | p.Prime ∧ ∃ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) = 0}.Finite)).subset
        ?_
      · rintro p ⟨hp, q, hq⟩ p' ⟨hp', q', hq'⟩
        obtain ⟨r, hr⟩ := h_arg_610 (R G) p p' q q' (h_le_8075 G hG) (h_integrable_31 G hG) (h_loc_13445 G hG)
          (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp'.ne_zero) hq hq'
        exact primes_eq_of_ratio_cube hp hp' hr
      · rintro p ⟨hp, G, hG, q, hq⟩
        exact Set.mem_biUnion (Finset.mem_coe.mpr hG) ⟨hp, q, hq⟩
    obtain ⟨p, hp, hpn⟩ := (Nat.infinite_setOfPred_prime.sdiff hfin).nonempty
    exact ⟨p, hp, fun G hG q hq => hpn ⟨hp, G, hG, q, hq⟩⟩
  set c : ℚ := (p : ℚ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set R' := ∏ G ∈ T, (R G).map (mem_of_coordinate_extension c) with h_arg_9986
  have h_monic_13 : R'.Monic := monic_prod_of_monic _ _ fun G hG => (h_le_8075 G hG).map _
  have h_loc_24097 : ∀ q : ℚ[X], R'.eval q ≠ 0 := by
    intro q
    rw [h_arg_9986, eval_prod, Finset.prod_ne_zero_iff]
    intro G hG
    rw [eval_map_cubic_substitution]
    exact h_loc_18163 G hG q
  have bounded_field_representation_one : {s : ℚ | c * s ^ 3 = 1}.Finite := by
    refine Set.Subsingleton.finite fun s hs s' hs' => (Odd.pow_injective ⟨1, rfl⟩ ?_ : s = s')
    exact mul_left_cancel₀ hc (hs.trans hs'.symm)
  set A := {s : ℚ | ∀ θ, R'.evalEval s θ ≠ 0} \ {s | c * s ^ 3 = 1}
  have hA : A.Infinite := (h_loc_1282 R' h_monic_13 h_loc_24097).sdiff bounded_field_representation_one
  let e := Equiv.ofBijective _ hbij
  let t : ℚ → ℚ := fun s => (a - b * (c * s ^ 3)) / (1 - c * s ^ 3)
  let Φ : ℚ → ℚ × ℚ := fun s => e.symm (t s)
  have hΦ : ∀ s, ev f (Φ s) = t s := fun s => e.apply_symm_apply _
  have hden : ∀ s ∈ A, 1 - c * s ^ 3 ≠ 0 := fun s hs => sub_ne_zero.mpr (Ne.symm hs.2)
  have ht : Set.InjOn t A := by
    intro s hs s' hs' h
    simp only [t] at h
    rw [div_eq_div_iff (hden s hs) (hden s' hs')] at h
    have h3 : (a - b) * (c * s ^ 3 - c * s' ^ 3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h3 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3) hab
    · exact Odd.pow_injective ⟨1, rfl⟩ (mul_left_cancel₀ hc (sub_eq_zero.mp h3))
  have h_inj_132 : Set.InjOn Φ A := fun s hs s' hs' h => ht hs hs' (by rw [← hΦ, ← hΦ, h])
  have hrel : ∀ s ∈ A, c * s ^ 3 * (ev f (Φ s) - b) = ev f (Φ s) - a := by
    intro s hs
    have := hden s hs
    rw [hΦ]
    simp only [t]
    field_simp
    ring
  have h_loc_12721 : ∀ s ∈ A, (ev f (Φ s) - a) / (ev f (Φ s) - b) = c * s ^ 3 := by
    intro s hs
    have hb : ev f (Φ s) - b ≠ 0 := by
      intro h0
      have := hrel s hs
      rw [h0, mul_zero] at this
      exact hab (by linarith [sub_eq_zero.mp h0])
    rw [div_eq_iff hb, hrel s hs]
  set F := {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}
  have hF : (A ∩ Φ ⁻¹' F).Finite :=
    Set.Finite.of_finite_image ((h_arg_12946 c hc).subset (Set.image_subset_iff.mpr fun _ h => h.2))
      (h_inj_132.mono Set.inter_subset_left)
  obtain ⟨G, h_le_6322, hG⟩ : ∃ G ∈ S, {s | s ∈ A \ Φ ⁻¹' F ∧ ev G (Φ s) = 0}.Infinite := by
    by_contra hcon
    simp only [not_exists, not_and, Set.not_infinite] at hcon
    refine hA ((hF.union (S.finite_toSet.biUnion hcon)).subset ?_)
    intro s hs
    by_cases hsF : Φ s ∈ F
    · exact Or.inl ⟨hs, hsF⟩
    · have h_ne_zero_173 : ev H (Φ s) = 0 := by
        by_contra h0
        exact hsF ⟨h0, s, hrel s hs⟩
      obtain ⟨G, hG, h_loc_3456⟩ := exists_upper_triangular_factor hH h_ne_zero_173
      exact Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hG) ⟨⟨hs, hsF⟩, h_loc_3456⟩)
  have hsub : {s | s ∈ A \ Φ ⁻¹' F ∧ ev G (Φ s) = 0} ⊆ A := fun s hs => hs.1.1
  by_cases h_loc_5913 : G ∈ T
  ·
    refine hG (Set.Finite.of_finite_image ((h_loc_22674 G h_loc_5913).subset ?_) (h_inj_132.mono hsub))
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hs.2, fun θ => ?_⟩
    rw [h_loc_12721 s hs.1.1, ← eval_eval_map_cubic_substitution]
    have := hs.1.1.1 θ
    rw [h_arg_9986, evalEval_prod, Finset.prod_ne_zero_iff] at this
    exact this G h_loc_5913
  ·
    rw [h_arg_14208, Finset.mem_filter, not_and, not_not] at h_loc_5913
    refine hG (Set.Finite.of_finite_image ((h_loc_5913 h_le_6322).subset ?_) (ht.mono hsub))
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨Φ s, hs.2, hΦ s⟩

end w_arith.Deduction_1.RationalValues_1
