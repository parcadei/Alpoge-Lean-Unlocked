module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial

namespace valuation_ring_coordinates
universe u

theorem binary_hom_eq_aeval_aeval {B : Type*} [CommRing B] [Algebra ℚ B] (φ : BinaryPolynomial_1 →+* B) (h : BinaryPolynomial_1) :
    φ h = aevalAeval (φ (C X)) (φ X) h := by
  have : φ.toRatAlgHom = aevalAeval (φ (C X)) (φ X) := by
    rw [← (aevalAevalEquiv ℚ B).apply_symm_apply φ.toRatAlgHom]
    rfl
  exact congrArg (fun g : BinaryPolynomial_1 →ₐ[ℚ] B => g h) this

theorem map_103 {B B' : Type*} [CommRing B] [CommRing B'] [Algebra ℚ B] [Algebra ℚ B']
    (φ : B →+* B') (v c : B) (Φ : BinaryPolynomial_1) : φ (aevalAeval v c Φ) = aevalAeval (φ v) (φ c) Φ := by
  have := binary_hom_eq_aeval_aeval (φ.comp (aevalAeval v c : BinaryPolynomial_1 →ₐ[ℚ] B).toRingHom) Φ
  simpa [aevalAeval_X] using this

theorem derivation_aeval_eq_sum {B B' : Type*} [CommRing B] [CommRing B'] [Algebra ℚ B] [Algebra ℚ B']
    (φ : B →+* B') (v : B) (p : ℚ[X]) : φ (aeval v p) = aeval (φ v) p := by
  simpa [aevalAeval_C] using map_103 φ v 0 (C p)

theorem eval_eq_quadratic_remainder (h : BinaryPolynomial_1) (z : ℚ × ℚ) : ev h z = aevalAeval z.1 z.2 h := by
  rw [coe_aevalAeval_eq_evalEval]; rfl

theorem transcendental_cross_ratio {L : Type*} [Field L] [Algebra ℚ L] {w : L} (hw : Transcendental ℚ w)
    {a b : ℚ} (hab : a ≠ b) : Transcendental ℚ ((w - a) / (w - b)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hq : ∀ q : ℚ, IsAlgebraic ℚ (q : L) := fun q => by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := L) q
  have hb : w - b ≠ 0 := fun h => hw (by rw [sub_eq_zero.1 h]; exact hq b)
  intro hu
  have hu1 : (w - a) / (w - b) - 1 ≠ 0 := by
    rw [div_sub_one hb, div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Rat.cast_inj]; exact hab.symm, hb⟩
  have key : w = (b * ((w - a) / (w - b)) - a) / ((w - a) / (w - b) - 1) := by
    rw [eq_div_iff hu1]; field_simp; ring
  rw [← mem_algebraicClosure_iff] at hu
  apply hw
  rw [key, ← mem_algebraicClosure_iff]
  have hqm : ∀ q : ℚ, (q : L) ∈ algebraicClosure ℚ L := fun q => mem_algebraicClosure_iff.2 (hq q)
  exact div_mem (sub_mem (mul_mem (hqm b) hu) (hqm a)) (sub_mem hu (one_mem _))

theorem localization_away_lift_formula {D F : Type*} [CommRing D] [Field F] (s : D) (g : D →+* F)
    (hg : IsUnit (g s)) :
    IsLocalization.Away.lift (S := Localization.Away s) s hg (IsLocalization.Away.invSelf s) =
      (g s)⁻¹ := by
  have := congrArg (IsLocalization.Away.lift (S := Localization.Away s) s hg)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away s) s)
  rw [map_mul, map_one, IsLocalization.Away.lift_eq] at this
  exact eq_inv_of_mul_eq_one_right this

theorem exists_rational_specialization_ring {D K : Type u} [CommRing D] [Algebra ℚ D] [Field K]
    (ι : D →+* K) (hι : Function.Injective ι) (e : D →+* ℚ) (s : D) (hs : e s ≠ 0) :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra ℚ O) (j : O →+* K) (ε : O →+* ℚ) (g : D →+* O)
      (σ : O), Function.Injective j ∧ (∀ r, j (g r) = ι r) ∧ (∀ r, ε (g r) = e r) ∧
      j σ = (ι s)⁻¹ ∧ ε σ = (e s)⁻¹ := by
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  have h_loc_21911 : IsUnit (ι s) := (map_ne_zero_iff ι hι |>.2 hs0).isUnit
  let j := IsLocalization.Away.lift (S := Localization.Away s) s h_loc_21911
  let ε := IsLocalization.Away.lift (S := Localization.Away s) s hs.isUnit
  refine ⟨Localization.Away s, inferInstance, inferInstance, j, ε, algebraMap D _,
    IsLocalization.Away.invSelf s, ?_, IsLocalization.Away.lift_eq s h_loc_21911,
    IsLocalization.Away.lift_eq s hs.isUnit, localization_away_lift_formula s ι h_loc_21911,
    localization_away_lift_formula s e hs.isUnit⟩
  refine (IsLocalization.lift_injective_iff _).2 fun r r' => ⟨fun h => ?_, fun h => ?_⟩
  · simpa [j, IsLocalization.Away.lift_eq] using congrArg j h
  · rw [hι h]

theorem exists_variable_power_factor (Φ : BinaryPolynomial_1) (hΦ : Φ ≠ 0) :
    ∃ (k : ℕ) (Ψ : BinaryPolynomial_1), Φ = C (X ^ k) * Ψ ∧ Ψ.map (evalRingHom 0) ≠ 0 := by
  obtain ⟨r, hr, hrX⟩ := Φ.content.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (by rwa [Ne, content_eq_zero_iff]) 0
  refine ⟨rootMultiplicity 0 Φ.content, C r * Φ.primPart, ?_, ?_⟩
  · conv_lhs => rw [Φ.eq_C_content_mul_primPart, hr]
    simp [mul_assoc]
  · intro h0
    have hr0 : r.eval 0 ≠ 0 := by
      rwa [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at hrX
    have h1 : Φ.primPart.map (evalRingHom 0) = 0 := by
      rw [Polynomial.map_mul, map_C, mul_eq_zero] at h0
      simpa [hr0] using h0
    have hdvd : C X ∣ Φ.primPart := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simpa using congrArg (coeff · i) h1
    exact not_isUnit_X (Φ.isPrimitive_primPart _ hdvd)

theorem residue_specialization_of_core {L : Type*} [Field L] [Algebra ℚ L] (u θ : L) (Φ : BinaryPolynomial_1) (hΦ : Φ ≠ 0)
    (h : aevalAeval u θ Φ = 0) : ∃ d : ℚ[X], d ≠ 0 ∧ ∃ R : BinaryPolynomial_1, R.Monic ∧ Irreducible R ∧
      1 ≤ R.natDegree ∧ aevalAeval u (θ * aeval u d) R = 0 ∧
      (R.natDegree = 1 → ∃ n : ℚ[X], θ * aeval u d = aeval u n) := by
  let _ : Algebra ℚ[X] L := (aeval u).toRingHom.toAlgebra
  have is_unit_of_matrix_base_change : ∀ p : ℚ[X], algebraMap ℚ[X] L p = aeval u p := fun _ => rfl
  have heval : ∀ (t : L) (Ψ : BinaryPolynomial_1), aevalAeval u t Ψ = Polynomial.aeval t Ψ := by
    intro t Ψ
    induction Ψ using Polynomial.induction_on with
    | C p => simp [is_unit_of_matrix_base_change]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n p ih => simp [is_unit_of_matrix_base_change, pow_succ]
  have halg : IsAlgebraic ℚ[X] θ := ⟨Φ, hΦ, (heval θ Φ) ▸ h⟩
  obtain ⟨d, hd, hint⟩ := halg.exists_integral_multiple
  have hθ : d • θ = θ * aeval u d := by rw [Algebra.smul_def, is_unit_of_matrix_base_change, mul_comm]
  rw [hθ] at hint
  refine ⟨d, hd, minpoly ℚ[X] _, minpoly.monic hint, minpoly.irreducible hint,
    minpoly.natDegree_pos hint, by rw [heval]; exact minpoly.aeval _ _, fun h1 => ?_⟩
  have := minpoly.aeval ℚ[X] (θ * aeval u d)
  rw [(minpoly.monic hint).eq_X_add_C h1] at this
  refine ⟨-(minpoly ℚ[X] (θ * aeval u d)).coeff 0, ?_⟩
  simp only [map_add, aeval_X, aeval_C, is_unit_of_matrix_base_change, map_neg] at this ⊢
  linear_combination this

theorem aeval_aeval_equiv_symm {L : Type*} [CommRing L] [Algebra ℚ L] (v c : L)
    (M : MvPolynomial (Fin 2) ℚ) :
    aevalAeval v c ((Bivariate.equivMvPolynomial ℚ).symm M) = MvPolynomial.aeval ![v, c] M := by
  have : (aevalAeval v c).comp
      ((Bivariate.equivMvPolynomial ℚ).symm : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] BinaryPolynomial_1)
      = MvPolynomial.aeval ![v, c] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact congrArg (fun g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L => g M) this

theorem not_independent_of_mem_rational_subalgebra {L : Type*} [CommRing L] [Algebra ℚ L] (v c : L) (Φ : BinaryPolynomial_1)
    (hΦ : Φ ≠ 0) (h : aevalAeval v c Φ = 0) : ¬ AlgebraicIndependent ℚ ![v, c] := by
  intro hind
  rw [algebraicIndependent_iff] at hind
  have := hind (Bivariate.equivMvPolynomial ℚ Φ)
    (by rw [← aeval_aeval_equiv_symm, AlgEquiv.symm_apply_apply, h])
  exact hΦ (by simpa using this)

theorem exists_integral_polynomial_relation {L : Type*} [Field L] [Algebra ℚ L] (x y : L) (G : BinaryPolynomial_1) (hG : G ≠ 0)
    (hxy : aevalAeval x y G = 0)
    (hgen : ∀ k : L, ∃ p q : BinaryPolynomial_1, aevalAeval x y q ≠ 0 ∧ k * aevalAeval x y q = aevalAeval x y p)
    (v c : L) : ∃ Φ : BinaryPolynomial_1, Φ ≠ 0 ∧ aevalAeval v c Φ = 0 := by
  classical
  set S := Algebra.adjoin ℚ ({x, y} : Set L)
  have hmem : ∀ q : BinaryPolynomial_1, aevalAeval x y q ∈ S := fun q => by
    have hx : x ∈ S := Algebra.subset_adjoin (by simp)
    have hy : y ∈ S := Algebra.subset_adjoin (by simp)
    have : aevalAeval x y q = (S.val : S →+* L) (aevalAeval ⟨x, hx⟩ ⟨y, hy⟩ q) :=
      (map_103 (S.val : S →+* L) ⟨x, hx⟩ ⟨y, hy⟩ q).symm
    rw [this]
    exact Subtype.prop _
  have : Algebra.IsAlgebraic S L := ⟨fun k => by
    obtain ⟨p, q, hq, hk⟩ := hgen k
    refine ⟨C ⟨_, hmem q⟩ * X - C ⟨_, hmem p⟩, fun h0 => hq ?_, ?_⟩
    · have := congrArg (coeff · 1) h0
      simpa using congrArg Subtype.val this
    · rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X]
      change aevalAeval x y q * k - aevalAeval x y p = 0
      rw [← hk, mul_comm, sub_self]⟩
  have : FaithfulSMul ℚ L :=
    (faithfulSMul_iff_algebraMap_injective ℚ L).mpr (algebraMap ℚ L).injective
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) ({x, y} : Set L)
  by_contra eva_108
  push Not at eva_108
  have hind : AlgebraicIndependent ℚ ![v, c] := by
    rw [algebraicIndependent_iff]
    intro M hM
    by_contra first_period_eq
    exact eva_108 _ (fun h => first_period_eq ((Bivariate.equivMvPolynomial ℚ).symm.injective
      (h.trans (map_zero _).symm))) (by rw [aeval_aeval_equiv_symm, hM])
  have h2 : (2 : Cardinal) ≤ Cardinal.mk t := by
    have := hind.lift_cardinalMk_le_trdeg
    rw [ht.cardinalMk_eq_trdeg]
    simpa using this
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.1 h2
  have h_loc_23180 : AlgebraicIndependent ℚ ![a.1, b.1] := by
    have := ht.1.comp ![a, b] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have ha := polynomial_criterion_of_level_bounds a.2
  have hb := polynomial_criterion_of_level_bounds b.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hab (Subtype.ext (ha.trans hb.symm))
  · rw [ha, hb] at h_loc_23180
    exact not_independent_of_mem_rational_subalgebra x y G hG hxy h_loc_23180
  · rw [ha, hb] at h_loc_23180
    refine not_independent_of_mem_rational_subalgebra y x (Bivariate.swap G) (by simpa using hG) ?_ h_loc_23180
    rw [Bivariate.aevalAeval_swap, hxy]
  · exact hab (Subtype.ext (ha.trans hb.symm))

theorem eval_sub_constant (h : BinaryPolynomial_1) (q : ℚ) (z : ℚ × ℚ) : ev (h - C (C q)) z = ev h z - q := by
  simp [ev]

theorem eval_eval_eq_map_eval_2 (x t : ℚ) (Ψ : BinaryPolynomial_1) :
    Ψ.evalEval x t = (Ψ.map (evalRingHom x)).eval t := by
  induction Ψ using Polynomial.induction_on with
  | C p => simp [evalEval_C]
  | add p q hp hq => simp [hp, hq]
  | monomial n p ih => simp [evalEval_C, pow_succ]

end valuation_ring_coordinates

open valuation_ring_coordinates in
theorem exists_relation_nonzero_mod_residue : valuation_ring_coordinates := by
  intro f G a b hG hab
  classical
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hG.prime
  let A := AdjoinRoot G
  let K := FractionRing A
  let ι : BinaryPolynomial_1 →+* K := (algebraMap A K).comp (AdjoinRoot.mk G)
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  set x : K := ι (C X) with hx
  set y : K := ι X with hy
  set w : K := ι f with hw
  have hι : ∀ h, ι h = aevalAeval x y h := fun h => binary_hom_eq_aeval_aeval ι h
  have h_loc_7646 : ∀ q : ℚ, ι (C (C q)) = q := fun q => by
    rw [hι]; simp
  have hT : ∀ v c : K, ∃ Φ : BinaryPolynomial_1, Φ ≠ 0 ∧ aevalAeval v c Φ = 0 := by
    refine exists_integral_polynomial_relation x y G hG.ne_zero ?_ ?_
    · rw [← hι]
      change algebraMap A K (AdjoinRoot.mk G G) = 0
      rw [AdjoinRoot.mk_self, map_zero]
    · intro k
      obtain ⟨⟨a', s', hs'⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a'
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective s'
      refine ⟨p, q, ?_, ?_⟩
      · rw [← hι]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs'
      · rw [← hι, ← hι]; exact IsLocalization.mk'_spec K _ _
  by_cases hwa : IsAlgebraic ℚ w
  · left
    obtain ⟨p, hp, hlo_148⟩ := hwa
    refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 : aeval (AdjoinRoot.mk G f) p = 0 :=
      hAK (by rw [map_zero, derivation_aeval_eq_sum]; exact hlo_148)
    have h2 := congrArg (AdjoinRoot.evalEval (show G.evalEval z.1 z.2 = 0 from hz)) h1
    rw [derivation_aeval_eq_sum, AdjoinRoot.evalEval_mk, map_zero] at h2
    simpa [ev] using h2
  have h_mem_1890 : Transcendental ℚ w := hwa
  set u : K := (w - a) / (w - b) with hu
  have h_loc_1774 : Transcendental ℚ u := transcendental_cross_ratio h_mem_1890 hab
  have transfer : ∀ z : ℚ × ℚ, ev G z = 0 → ∀ (p s g : BinaryPolynomial_1) (d : ℚ[X]) (R : BinaryPolynomial_1), ev s z ≠ 0 →
      aevalAeval (ι p / ι s) (ι g * aeval (ι p / ι s) d) R = 0 →
      aevalAeval (ev p z / ev s z) (ev g z * aeval (ev p z / ev s z) d) R = 0 := by
    intro z hz p s g d R hs h
    let e := AdjoinRoot.evalEval (show G.evalEval z.1 z.2 = 0 from hz)
    have he : ∀ h, e (AdjoinRoot.mk G h) = ev h z := fun h => AdjoinRoot.evalEval_mk _ h
    obtain ⟨O, _, _, j, ε, g', σ, hj, h_le_8357, h_le_2735, h_arg_4996, h_le_8027⟩ :=
      exists_rational_specialization_ring (algebraMap A K) hAK e (AdjoinRoot.mk G s) (by rwa [he])
    have h_loc_1105 : j (g' (AdjoinRoot.mk G p)) * j σ = ι p / ι s := by
      simp [h_le_8357, h_arg_4996, div_eq_mul_inv, ι]
    have h_loc_9311 : ε (g' (AdjoinRoot.mk G p)) * ε σ = ev p z / ev s z := by
      simp [h_le_2735, h_le_8027, he, div_eq_mul_inv]
    have h0 : aevalAeval (g' (AdjoinRoot.mk G p) * σ)
        (g' (AdjoinRoot.mk G g) * aeval (g' (AdjoinRoot.mk G p) * σ) d) R = 0 :=
      hj (by simp only [map_103, map_zero, map_mul, derivation_aeval_eq_sum]; rw [h_loc_1105, h_le_8357]; exact h)
    have := congrArg ε h0
    simp only [map_103, map_zero, map_mul, derivation_aeval_eq_sum] at this
    rwa [h_loc_9311, h_le_2735, he] at this
  have case3 : ∀ (g : BinaryPolynomial_1) (d : ℚ[X]) (R : BinaryPolynomial_1), aevalAeval u (ι g * aeval u d) R = 0 →
      {z : ℚ × ℚ | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0} ⊆
        {z | ev G z = 0 ∧ ev f z = b} := by
    rintro g d R hR z ⟨hz, hθ⟩
    refine ⟨hz, by_contra fun hb => ?_⟩
    have := transfer z hz (f - C (C a)) (f - C (C b)) g d R
      (by rw [eval_sub_constant]; exact sub_ne_zero.2 hb) (by rw [map_sub, map_sub, h_loc_7646, h_loc_7646]; exact hR)
    rw [eval_sub_constant, eval_sub_constant, coe_aevalAeval_eq_evalEval] at this
    exact hθ _ this
  have hfin : {z : ℚ × ℚ | ev G z = 0 ∧ ev f z = b}.Finite := by
    have h_loc_17048 : Transcendental ℚ ((w - b) / (w - a)) := transcendental_cross_ratio h_mem_1890 hab.symm
    have height_cons_one_le_sum : (w - b) / (w - a) ≠ 0 := fun h => h_loc_17048 (by rw [h]; exact isAlgebraic_zero)
    have key : ∀ g : BinaryPolynomial_1, ∃ S : Set ℚ, S.Finite ∧ ∀ z, ev G z = 0 → ev f z = b → ev g z ∈ S := by
      intro g
      obtain ⟨Φ, hΦ, h_loc_2963⟩ := hT ((w - b) / (w - a)) (ι g)
      obtain ⟨k, Ψ, rfl, hΨ⟩ := exists_variable_power_factor Φ hΦ
      refine ⟨{t | IsRoot (Ψ.map (evalRingHom 0)) t}, finite_setOfPred_isRoot hΨ,
        fun z hz hfz => ?_⟩
      rw [map_mul, aevalAeval_C, map_pow, aeval_X, mul_eq_zero] at h_loc_2963
      have h_loc_17583 := h_loc_2963.resolve_left (pow_ne_zero _ height_cons_one_le_sum)
      have := transfer z hz (f - C (C b)) (f - C (C a)) g 1 Ψ
        (by rw [eval_sub_constant, hfz]; exact sub_ne_zero.2 hab.symm)
        (by rw [map_sub, map_sub, h_loc_7646, h_loc_7646, map_one, mul_one]; exact h_loc_17583)
      rw [eval_sub_constant, eval_sub_constant, hfz, sub_self, zero_div, map_one, mul_one,
        coe_aevalAeval_eq_evalEval, eval_eval_eq_map_eval_2] at this
      exact this
    obtain ⟨S₁, hS₁, h₁⟩ := key (C X)
    obtain ⟨S₂, hS₂, h₂⟩ := key X
    refine (hS₁.prod hS₂).subset fun z ⟨hz, hfz⟩ => ⟨?_, ?_⟩
    · simpa [ev, evalEval_C] using h₁ z hz hfz
    · simpa [ev] using h₂ z hz hfz
  obtain ⟨h_arg_5026, h_diff_47, h_arg_10238⟩ := hT u x
  obtain ⟨has_deriv_at_linear_exp_action, hdx, Rx, h_arg_3600, h_arg_14540, h_loc_9363, h_loc_15028, h_arg_425⟩ := residue_specialization_of_core u x h_arg_5026 h_diff_47 h_arg_10238
  obtain ⟨h_arg_6342, h_loc_10489, h_arg_12207⟩ := hT u y
  obtain ⟨exists_gl_of_dyadic_inverse, hdy, derivation_place_bound_1, h_arg_10817, h_arg_5482, h_arg_256, h_le_1430, h_arg_7278⟩ := residue_specialization_of_core u y h_arg_6342 h_loc_10489 h_arg_12207
  by_cases h_le_8449 : 2 ≤ Rx.natDegree
  · exact Or.inr (Or.inr ⟨Rx, h_arg_3600, h_arg_14540, h_le_8449, hfin.subset (case3 (C X) has_deriv_at_linear_exp_action Rx h_loc_15028)⟩)
  by_cases h_loc_21959 : 2 ≤ derivation_place_bound_1.natDegree
  · exact Or.inr (Or.inr ⟨derivation_place_bound_1, h_arg_10817, h_arg_5482, h_loc_21959, hfin.subset (case3 X exists_gl_of_dyadic_inverse derivation_place_bound_1 h_le_1430)⟩)
  obtain ⟨mem_succ_of_bounded_iteration, hnx⟩ := h_arg_425 (by omega)
  obtain ⟨ny, hny⟩ := h_arg_7278 (by omega)
  right; left
  have hinj : Function.Injective (aeval u : ℚ[X] →ₐ[ℚ] K) := transcendental_iff_injective.1 h_loc_1774
  have eva_108 : ∀ p : ℚ[X], p ≠ 0 → aeval u p ≠ 0 :=
    fun p hp h => hp (hinj (h.trans (map_zero _).symm))
  have hwb : w - b ≠ 0 := fun h => h_mem_1890 (by
    rw [sub_eq_zero.1 h]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) b)
  have hu1 : u - 1 ≠ 0 := by
    rw [hu, div_sub_one hwb, div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Rat.cast_inj]; exact hab.symm, hwb⟩
  have hwu : w * (u - 1) = u * b - a := by
    have key : u * (w - b) = w - a := div_mul_cancel₀ _ hwb
    linear_combination key
  have to_homogeneous_elimination_data : ∀ t : ℚ, has_deriv_at_linear_exp_action.eval t ≠ 0 → exists_gl_of_dyadic_inverse.eval t ≠ 0 → t ≠ 1 →
      ∃ z : ℚ × ℚ, ev G z = 0 ∧ ev f z * (t - 1) = t * b - a := by
    intro t hxt field_condition_of_dehomogenization_1 mem_base_of_mem_dvr_localizations
    obtain ⟨O, _, _, j, ε, g', σ, hj, h_le_8357, h_le_2735, h_arg_4996, h_le_8027⟩ :=
      exists_rational_specialization_ring (aeval u : ℚ[X] →ₐ[ℚ] K).toRingHom
      hinj (evalRingHom t) (has_deriv_at_linear_exp_action * exists_gl_of_dyadic_inverse * (X - 1)) (by simp [hxt, field_condition_of_dehomogenization_1, sub_ne_zero.2 mem_base_of_mem_dvr_localizations])
    have h_loc_13677 : j (g' (mem_succ_of_bounded_iteration * exists_gl_of_dyadic_inverse * (X - 1)) * σ) = x := by
      rw [map_mul, h_arg_4996, h_le_8357]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, aeval_X, map_one,
        ← hnx]
      rw [show x * aeval u has_deriv_at_linear_exp_action * aeval u exists_gl_of_dyadic_inverse * (u - 1) = x * (aeval u has_deriv_at_linear_exp_action * aeval u exists_gl_of_dyadic_inverse * (u - 1))
        by ring]
      exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero (eva_108 has_deriv_at_linear_exp_action hdx) (eva_108 exists_gl_of_dyadic_inverse hdy)) hu1) x
    have h_loc_10244 : j (g' (ny * has_deriv_at_linear_exp_action * (X - 1)) * σ) = y := by
      rw [map_mul, h_arg_4996, h_le_8357]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, aeval_X, map_one,
        ← hny]
      rw [show y * aeval u exists_gl_of_dyadic_inverse * aeval u has_deriv_at_linear_exp_action * (u - 1) = y * (aeval u has_deriv_at_linear_exp_action * aeval u exists_gl_of_dyadic_inverse * (u - 1))
        by ring]
      exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero (eva_108 has_deriv_at_linear_exp_action hdx) (eva_108 exists_gl_of_dyadic_inverse hdy)) hu1) y
    have hne_106 : aevalAeval (g' (mem_succ_of_bounded_iteration * exists_gl_of_dyadic_inverse * (X - 1)) * σ) (g' (ny * has_deriv_at_linear_exp_action * (X - 1)) * σ) G = 0 := hj (by
      rw [map_103, h_loc_13677, h_loc_10244, map_zero, ← hι]
      change algebraMap A K (AdjoinRoot.mk G G) = 0
      rw [AdjoinRoot.mk_self, map_zero])
    have eq_zero_of_rat_mul_integral : aevalAeval (g' (mem_succ_of_bounded_iteration * exists_gl_of_dyadic_inverse * (X - 1)) * σ) (g' (ny * has_deriv_at_linear_exp_action * (X - 1)) * σ) f * (g' X - 1) =
        g' (X * C b - C a) := hj (by
      rw [map_mul, map_103, h_loc_13677, h_loc_10244, ← hι, map_sub, map_one, h_le_8357, h_le_8357]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, aeval_X, aeval_C,
        eq_ratCast]
      linear_combination hwu)
    refine ⟨(ε (g' (mem_succ_of_bounded_iteration * exists_gl_of_dyadic_inverse * (X - 1)) * σ), ε (g' (ny * has_deriv_at_linear_exp_action * (X - 1)) * σ)), ?_, ?_⟩
    · have := congrArg ε hne_106
      rw [map_103, map_zero] at this
      rw [eval_eq_quadratic_remainder]; exact this
    · have := congrArg ε eq_zero_of_rat_mul_integral
      rw [map_mul, map_103, map_sub, map_one, h_le_2735, h_le_2735] at this
      rw [eval_eq_quadratic_remainder, mul_comm t]; simpa using this
  have h_loc_9509 : ∀ v : ℚ, v ≠ b → (v - a) / (v - b) - 1 ≠ 0 := fun v wed_100 => by
    rw [div_sub_one (sub_ne_zero.2 wed_100), div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero]; exact hab.symm, sub_ne_zero.2 wed_100⟩
  refine ((Set.finite_singleton b).union (((finite_setOfPred_isRoot hdx).union
    (finite_setOfPred_isRoot hdy)).image fun t => (t * b - a) / (t - 1))).subset ?_
  intro v wed_100
  by_cases hvb : v = b
  · exact Or.inl hvb
  have mem_base_of_mem_dvr_localizations : (v - a) / (v - b) ≠ 1 := fun h => h_loc_9509 v hvb (by rw [h, sub_self])
  have hinv : ((v - a) / (v - b) * b - a) / ((v - a) / (v - b) - 1) = v := by
    rw [div_eq_iff (h_loc_9509 v hvb)]
    field_simp [sub_ne_zero.2 hvb]
    ring
  refine Or.inr ⟨(v - a) / (v - b), ?_, hinv⟩
  by_contra hE
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsRoot.def, not_or] at hE
  obtain ⟨z, hz, hfz⟩ := to_homogeneous_elimination_data _ hE.1 hE.2 mem_base_of_mem_dvr_localizations
  refine wed_100 ⟨z, hz, ?_⟩
  rw [← hinv, eq_div_iff (sub_ne_zero.2 mem_base_of_mem_dvr_localizations), hfz]

end w_arith.Deduction_1.RationalValues_1
