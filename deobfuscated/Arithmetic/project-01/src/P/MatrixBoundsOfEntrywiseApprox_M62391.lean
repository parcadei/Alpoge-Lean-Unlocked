import P.FgAdjoinAndIsTranscendenceBasis_M94536
import P.PowMulMemOfSpanMulLe_M88735
import P.ExistsEndomorphismEventuallyCongruent_M21015

namespace ind_102

open Complex ind_102.val_166 ind_102.FieldCoordinates Polynomial Filter Topology

def algebraic_parameter_condition_1 (u : Alg_100) (ρ : ℂ) (n : ℕ) : Prop :=
  ∃ f : List ℤ, (∃ a ∈ f, a ≠ 0) ∧
    (∀ y : Alg_100, ev (f.map fun a : ℤ => (a : Alg_100)) y = 0 → ∃ g : RingAut Alg_100, g u = y) ∧
    ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ < ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖

theorem eval_list_polynomial_eq_sum (f : List ℤ) (ρ : ℂ) :
    aeval ρ (FieldCoordinates.cont_diff_and_polynomial_of_linear_generators f) = ∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i := by
  simp [FieldCoordinates.cont_diff_and_polynomial_of_linear_generators, aeval_monomial]

theorem embedding_aeval_int (e : Alg_100 →+* ℂ) (g : ℤ[X]) (z : Alg_100) : e (aeval z g) = aeval (e z) g := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)]

theorem exists_algebraic_lift_of_root (e : Alg_100 →+* ℂ) {g : ℤ[X]} (h0 : g ≠ 0) {w : ℂ} (h : aeval w g = 0) :
    ∃ z : Alg_100, aeval z g = 0 ∧ e z = w := by
  have h1 : g.map (algebraMap ℤ Alg_100) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ Alg_100).injective_int).2 h0
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (g.map (algebraMap ℤ Alg_100))).mem_range_of_isRoot h1
    (i := e) (x := w) (by
      rw [IsRoot, Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ), eval_map,
        ← aeval_def, h])
  exact ⟨z, e.injective (by rw [embedding_aeval_int, hz, h, map_zero]), hz⟩

theorem nonempty_algebraic_complex_embedding : Nonempty (Alg_100 →+* ℂ) :=
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  ⟨(IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom⟩

theorem complex_embeddings_conjugate (e e' : Alg_100 →+* ℂ) : ∃ σ : RingAut Alg_100, ∀ z, e' z = e (σ z) := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  let _ : Algebra Alg_100 ℂ := e.toAlgebra
  have : IsScalarTower ℚ Alg_100 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : Alg_100 →ₐ[ℚ] ℂ := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' Alg_100).toRingEquiv, fun z => (φ.restrictNormal_commutes Alg_100 z).symm⟩

theorem algebraic_parameter_condition_1.sound {u : Alg_100} {ρ : ℂ} {n : ℕ} (h : algebraic_parameter_condition_1 u ρ n) :
    ∃ e : Alg_100 →+* ℂ, ‖e u - ρ‖ < 1 / 2 ^ n := by
  obtain ⟨f, h0, h1, h2⟩ := h
  obtain ⟨e⟩ := nonempty_algebraic_complex_embedding
  by_contra hc
  push Not at hc
  have symmetric_shear_conjugation := ne_zero_of_norm_le_mul.2 h0
  have g1 : (FieldCoordinates.cont_diff_and_polynomial_of_linear_generators f).map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 symmetric_shear_conjugation
  rw [← eval_list_polynomial_eq_sum, ← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul,
    leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int] at h2
  have a1 : (1 : ℝ) ≤ ‖algebraMap ℤ ℂ (FieldCoordinates.cont_diff_and_polynomial_of_linear_generators f).leadingCoeff‖ := by
    rw [eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 symmetric_shear_conjugation)
  have a2 : ∀ s : Multiset ℂ, (∀ w ∈ s, 1 / 2 ^ n ≤ ‖ρ - w‖) →
      (1 / 2 ^ n : ℝ) ^ s.card ≤ ‖(s.map (ρ - ·)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs w (by simp)) (ih fun x hx => hs x (by simp [hx])) (by positivity)
        (norm_nonneg _)
  have a3 := a2 ((FieldCoordinates.cont_diff_and_polynomial_of_linear_generators f).map (algebraMap ℤ ℂ)).roots fun w hw => by
    have := (mem_roots g1).1 hw
    rw [IsRoot, eval_map_algebraMap] at this
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_algebraic_lift_of_root e symmetric_shear_conjugation this
    obtain ⟨σ, hσ⟩ := h1 y ((eval_bivariate_box_sum f y).symm.trans mixed_anticommutator_eq_scaled_delta)
    have := hc (e.comp (σ : Alg_100 →+* Alg_100))
    rw [norm_sub_rev, ← y2, ← hσ]
    exact this
  have le_one_sub_inv_mul : ((FieldCoordinates.cont_diff_and_polynomial_of_linear_generators f).map (algebraMap ℤ ℂ)).roots.card ≤ f.length :=
    (card_roots' _).trans (natDegree_map_le.trans ((list_polynomial_degree_bound f).trans (by omega)))
  have iterate_two_pow_le_ack : (1 / 2 ^ n : ℝ) ^ f.length ≤ (1 / 2 ^ n : ℝ) ^ _ :=
    pow_le_pow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) le_one_sub_inv_mul
  have iterate_ack_le_higher_ack : ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ = (1 / 2 ^ n : ℝ) ^ f.length := by simp
  rw [iterate_ack_le_higher_ack] at h2
  nlinarith [norm_nonneg (Multiset.map (ρ - ·) ((FieldCoordinates.cont_diff_and_polynomial_of_linear_generators f).map (algebraMap ℤ ℂ)).roots).prod]

theorem algebraic_parameter_condition_1.mab_100 (e : Alg_100 →+* ℂ) (u : Alg_100) (n : ℕ) : ∀ᶠ ρ in 𝓝 (e u), algebraic_parameter_condition_1 u ρ n := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  have hu : IsAlgebraic ℚ u := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic u
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ : ∃ g : ℤ[X], g ≠ 0 ∧ ∀ y : Alg_100, aeval y g = 0 ↔ aeval y (minpoly ℚ u) = 0 := by
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ u),
      fun h => minpoly.ne_zero hu.isIntegral (IsFractionRing.integerNormalization_eq_zero_iff.1 h),
      fun y => ?_⟩
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ u)
    rw [← aeval_map_algebraMap ℚ, h]
    have := nonZeroDivisors.ne_zero hb
    simp [this]
  obtain ⟨f, rfl⟩ : ∃ f, FieldCoordinates.cont_diff_and_polynomial_of_linear_generators f = g := by
    refine ⟨(List.range (g.natDegree + 1)).map g.coeff, ?_⟩
    ext i
    rw [coeff_truncated_bivariate]
    by_cases hi : i < g.natDegree + 1
    · simp [hi]
    · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hc : Continuous fun ρ : ℂ =>
      ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ := by fun_prop
  have h0 : ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * e u ^ i‖ <
      ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ := by
    rw [← eval_list_polynomial_eq_sum, ← embedding_aeval_int, (hg u).2 (minpoly.aeval ℚ u), map_zero, norm_zero]
    simp
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with ρ hρ
  refine ⟨f, ne_zero_of_norm_le_mul.1 symmetric_shear_conjugation, fun y hy => ?_, hρ⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hu ((hg y).1 ((eval_bivariate_box_sum f y).trans hy))
  exact ⟨σ.toRingEquiv, hσ⟩

theorem bounded_inverse_two_powers {A : Type} [Primcodable A] {n : A → ℕ} (hn : Computable n) :
    BoundedCoefficientFamily fun a => (2 : ℂ)⁻¹ ^ n a :=
  BoundedCoefficientFamily.pow (f := fun _ => (2 : ℂ)⁻¹)
    (((BoundedCoefficientFamily.linear_differential_operator_identity (Computable.const 2)).exi_104 fun _ => by norm_num).ideal_morphism_transport fun _ => by simp) hn

theorem algebraic_parameter_condition_1.chain_of_injective_reindexing [Primcodable Alg_100] [ComputableAlgebraicArithmetic] {A : Type} [Primcodable A] {u : A → Alg_100} {ρ : A → ℂ}
    {n : A → ℕ} (hu : Computable u) (hρ : BoundedCoefficientFamily ρ) (hn : Computable n) :
    REPred fun a => algebraic_parameter_condition_1 (u a) (ρ a) (n a) := by
  obtain ⟨R, r1, r2⟩ := computable_polynomial_roots
  have h1 : ComputablePred fun x : A × List ℤ => (∃ a ∈ x.2, a ≠ 0) ∧
      ∀ y ∈ R (x.2.map fun a : ℤ => (a : Alg_100)), ∃ g : RingAut Alg_100, [u x.1].map g = [y] :=
    eventually_mono (computable_pred_exists_mem_list (r := fun _ (a : ℤ) => a ≠ 0) (computable_pred_eq (by fun_prop) (by fun_prop)).not (by fun_prop))
      (computable_pred_forall_mem_list (r := fun (x : A × List ℤ) y => ∃ g : RingAut Alg_100, [u x.1].map g = [y])
        (PolynomialExtensions.computable_list_automorphism_orbit computable_ring_of_algebraic_arithmetic (by fun_prop) (by fun_prop)) (by fun_prop))
  have h2 : BoundedCoefficientFamily fun x : A × List ℤ =>
      ∑ i ∈ Finset.range x.2.length, ((x.2.getD i 0 : ℤ) : ℂ) * ρ x.1 ^ i :=
    BoundedCoefficientFamily.compatible_transform_sum_range (s := fun y : (A × List ℤ) × ℕ => ((y.1.2.getD y.2 0 : ℤ) : ℂ) * ρ y.1.1 ^ y.2)
      ((BoundedCoefficientFamily.int (by fun_prop)).mul ((hρ.comp (by fun_prop)).pow Computable.snd)) (by fun_prop)
  have h3 : BoundedCoefficientFamily fun x : A × List ℤ => ((2 : ℂ)⁻¹ ^ n x.1) ^ x.2.length :=
    (bounded_inverse_two_powers (by fun_prop)).pow (by fun_prop)
  refine (FieldCoordinates.re_pred_exists (FieldCoordinates.re_pred_and h1.to_re (h2.weight_lt_of_boundary_bound h3))).of_eq fun a => exists_congr fun f => ?_
  rw [and_assoc]
  refine and_congr_right fun ⟨c, hc, c0⟩ => and_congr_left' (forall_congr' fun y => ?_)
  rw [r2 _ ⟨c, List.mem_map.2 ⟨c, hc, rfl⟩, by simpa using c0⟩]
  simp

theorem exists_simultaneously_small_coordinates {k : ℕ} {T : Type} (L : List T) (v : T → Fin k → ℂ) {ε : ℝ}
    (h : ∀ l : Fin k → Fin (L.length + 1), ∃ t ∈ L, ‖∑ j, (l j : ℂ) * v t j‖ < ε / 2) :
    ∃ t ∈ L, ∀ j, ‖v t j‖ < ε := by
  classical
  by_contra hc
  push Not at hc
  let B : T → Finset (Fin k → Fin (L.length + 1)) := fun t =>
    Finset.univ.filter fun l => ‖∑ j, (l j : ℂ) * v t j‖ < ε / 2
  have h1 : ∀ t ∈ L.toFinset, (B t).card * (L.length + 1) ≤
      Fintype.card (Fin k → Fin (L.length + 1)) := by
    intro t ht
    obtain ⟨j, hj⟩ := hc t (List.mem_toFinset.1 ht)
    have : Function.Injective fun x : B t × Fin (L.length + 1) => Function.update x.1.1 j x.2 := by
      rintro ⟨⟨l, hl⟩, m⟩ ⟨⟨l', hl'⟩, m'⟩ hh
      have e1 : m = m' := by simpa using congrFun hh j
      have e2 : ∀ i, i ≠ j → l i = l' i := fun i hi => by simpa [hi] using congrFun hh i
      have spe_100 : l j = l' j := by
        by_contra spe_100
        have a1 := (Finset.mem_filter.1 hl).2
        have a2 := (Finset.mem_filter.1 hl').2
        have a3 : ∑ i, (l i : ℂ) * v t i - ∑ i, (l' i : ℂ) * v t i =
            (((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) * v t j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
            (fun i _ hi => by rw [e2 i hi, sub_self]) (by simp)]
          push_cast; ring
        have le_one_sub_inv_mul := norm_sub_le (∑ i, (l i : ℂ) * v t i) (∑ i, (l' i : ℂ) * v t i)
        rw [a3, norm_mul, Complex.norm_intCast] at le_one_sub_inv_mul
        have iterate_two_pow_le_ack : (1 : ℝ) ≤ |((((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) : ℝ)| := by
          have : ((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) ≠ 0 := fun h0 => spe_100 (Fin.ext (by omega))
          exact_mod_cast Int.one_le_abs this
        nlinarith [norm_nonneg (v t j)]
      have : l = l' := funext fun i => by
        by_cases hi : i = j
        · rw [hi, spe_100]
        · exact e2 i hi
      subst this e1
      rfl
    simpa using Fintype.card_le_of_injective _ this
  have h2 : (Finset.univ : Finset (Fin k → Fin (L.length + 1))) ⊆ L.toFinset.biUnion B :=
    fun l _ => by
      obtain ⟨t, ht, h3⟩ := h l
      exact Finset.mem_biUnion.2 ⟨t, List.mem_toFinset.2 ht, by simpa [B] using h3⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_biUnion_le
  have h4 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [← Finset.sum_mul, smul_eq_mul] at h4
  rw [Finset.card_univ] at h3
  have h5 := List.toFinset_card_le L
  have abv_100 : 0 < Fintype.card (Fin k → Fin (L.length + 1)) := Fintype.card_pos
  nlinarith

end ind_102
