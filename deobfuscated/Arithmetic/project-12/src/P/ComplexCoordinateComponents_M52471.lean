import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace number_field_height_condition_holds_1

open Polynomial

attribute [local simp] _root_.map_ofNat

variable {K : Type} [Field K]

lemma map_four_term_expression {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (u : Fin 4 → R) : φ (four_term_expression u) = four_term_expression (fun i => φ (u i)) := by
  simp [four_term_expression, theta_quartic_addition_formula, _root_.map_ofNat]

variable (K) in
def option_equiv_left_rename_some : MvPolynomial (Fin 3) K :=
  four_term_expression ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)]

lemma four_term_expression_zero_sum {R : Type} [CommRing R] [Algebra K R] (v : Fin 3 → R) :
    MvPolynomial.aeval v (option_equiv_left_rename_some K) = four_term_expression ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)] := by
  rw [option_equiv_left_rename_some, map_four_term_expression]
  congr 1
  ext i
  fin_cases i <;> simp

lemma four_term_expression_substitution (v : Fin 3 → K) :
    MvPolynomial.eval v (option_equiv_left_rename_some K) = four_term_expression ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)] := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact four_term_expression_zero_sum v

lemma theta_quartic_homogeneous {m p t : MvPolynomial (Fin 3) K} (hm : m.IsHomogeneous 2)
    (hp : p.IsHomogeneous 2) (ht : t.IsHomogeneous 2) : (theta_quartic_addition_formula m p t).IsHomogeneous 8 := by
  have hc : ∀ c : K, (MvPolynomial.C c : MvPolynomial (Fin 3) K).IsHomogeneous 0 :=
    fun c => MvPolynomial.isHomogeneous_C _ _
  have e : theta_quartic_addition_formula m p t = m ^ 4 - p * t * (MvPolynomial.C 5248 * m ^ 2 +
      MvPolynomial.C 81920 * m * (p + t) + MvPolynomial.C 262144 * (p ^ 2 + t ^ 2) +
      MvPolynomial.C 192512 * p * t) := by
    simp only [theta_quartic_addition_formula, _root_.map_ofNat]
  rw [e]
  exact (hm.pow 4).sub ((hp.mul ht).mul (((((hc _).mul (hm.pow 2)).add
    (((hc _).mul hm).mul (hp.add ht))).add ((hc _).mul ((hp.pow 2).add (ht.pow 2)))).add
    (((hc _).mul hp).mul ht)))

lemma renamed_polynomial_homogeneous : (option_equiv_left_rename_some K).IsHomogeneous 8 := by
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X _ _
  have hs : (-(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) :
      MvPolynomial (Fin 3) K).IsHomogeneous 1 := (((hX 0).add (hX 1)).add (hX 2)).neg
  have h4 : (MvPolynomial.C 4 : MvPolynomial (Fin 3) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have e : (4 : MvPolynomial (Fin 3) K) = MvPolynomial.C 4 :=
    (_root_.map_ofNat MvPolynomial.C 4).symm
  unfold option_equiv_left_rename_some four_term_expression
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, e]
  exact theta_quartic_homogeneous ((((hX 0).sub (hX 1)).pow 2).sub (h4.mul ((hX 2).mul hs)))
    ((hX 0).mul (hX 1)) ((hX 2).mul hs)

lemma nat_degree_aeval_mul_x_le (f : MvPolynomial (Fin 3) K) (w : Fin 3 → K[X])
    (hw : ∀ i, (w i).natDegree ≤ 1) : (MvPolynomial.aeval w f).natDegree ≤ f.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_eq, natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (w i ^ d i).natDegree ≤ ∑ i, d i :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans
          ((Nat.mul_le_mul_left _ (hw i)).trans (by simp))
    _ = d.sum (fun _ e => e) := (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hd

lemma map_aeval_of_commutes {A R : Type} [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    (ψ : A →+* R) (hψ : ∀ c, ψ (algebraMap K A c) = algebraMap K R c) (w : Fin 3 → A)
    (f : MvPolynomial (Fin 3) K) :
    ψ (MvPolynomial.aeval w f) = MvPolynomial.aeval (fun i => ψ (w i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma is_coprime_of_linear_combination_unit {p q a b : K[X]} {n : K} (hn : n ≠ 0) (h : a * p + b * q = C n) :
    IsCoprime p q :=
  ⟨C n⁻¹ * a, C n⁻¹ * b, by
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hn, C_1]⟩

lemma weierstrass_pole_criterion [CharZero K] : Squarefree (X ^ 3 + X + 2 : K[X]) := by
  apply Polynomial.Separable.squarefree
  have hd : derivative (X ^ 3 + X + 2 : K[X]) = 3 * X ^ 2 + 1 := by
    simp [_root_.map_ofNat]
    norm_num
  show IsCoprime _ _
  rw [hd]
  exact is_coprime_of_linear_combination_unit (a := 27 - 9 * X) (b := 3 * X ^ 2 - 9 * X + 2) (n := 56) (by norm_num)
    (by simp only [map_ofNat]; ring)

def complex_coordinate_components {R : Type} [CommRing R] (x y : R) : Fin 3 → R :=
  ![(x ^ 2 + 3 - 2 * y) ^ 2, (x ^ 2 + 3 + 2 * y) ^ 2, -2 * (x + 1) ^ 4]

lemma map_complex_coordinate_components {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x y : R) (i : Fin 3) :
    φ (complex_coordinate_components x y i) = complex_coordinate_components (φ x) (φ y) i := by
  fin_cases i <;> simp [complex_coordinate_components, _root_.map_ofNat]

def ev {R : Type} [CommRing R] [Algebra K R] (x y : R) : K[X][X] →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K R) x) y

lemma ev_const {R : Type} [CommRing R] [Algebra K R] (x y : R) (c : K) :
    ev x y (algebraMap K K[X][X] c) = algebraMap K R c := by
  simp [ev, Polynomial.algebraMap_apply]

variable (K) in
def bivariate_polynomial : K[X][X] := X ^ 2 - C (X ^ 3 + X + 2)

lemma quadratic_nat_degree_2 : (bivariate_polynomial K).natDegree = 2 := natDegree_X_pow_sub_C

lemma eval_eq_quadratic_remainder (F : K[X][X]) {R : Type} [CommRing R] [Algebra K R] (x y : R)
    (hxy : y ^ 2 = x ^ 3 + x + 2) :
    ev x y F = ((F %ₘ bivariate_polynomial K).coeff 1).eval₂ (algebraMap K R) x * y +
      ((F %ₘ bivariate_polynomial K).coeff 0).eval₂ (algebraMap K R) x := by
  have hD : (bivariate_polynomial K).Monic := monic_X_pow_sub_C _ two_ne_zero
  have exists_weighted_homogeneous_monic_relation : (F %ₘ bivariate_polynomial K).natDegree ≤ 1 := by
    have h1 : bivariate_polynomial K ≠ 1 := by
      intro h
      have := congrArg natDegree h
      rw [quadratic_nat_degree_2, natDegree_one] at this
      exact two_ne_zero this
    have := natDegree_modByMonic_lt F hD h1
    rw [quadratic_nat_degree_2] at this
    omega
  have hz : ev x y (bivariate_polynomial K) = 0 := by
    have h1 : ev x y (C (X ^ 3 + X + 2 : K[X])) = x ^ 3 + x + 2 := by
      rw [ev, coe_eval₂RingHom, eval₂_C]
      simp
    have h2 : ev x y (X : K[X][X]) = y := by simp [ev]
    rw [bivariate_polynomial, map_sub, map_pow, h1, h2, hxy, sub_self]
  conv_lhs => rw [← modByMonic_add_div F (bivariate_polynomial K)]
  rw [map_add, map_mul, hz, zero_mul, add_zero]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one exists_weighted_homogeneous_monic_relation]
  simp [ev]

lemma quadratic_extension_eval_relation {L : Type} [Field L] [Algebra K L] {t y : L} (ht : Transcendental K t)
    (hadj : IntermediateField.adjoin K {t, y} = ⊤)
    (hfin : Module.finrank (IntermediateField.adjoin K {t}) L = 2) (a b : K[X])
    (h : b.eval₂ (algebraMap K L) t * y + a.eval₂ (algebraMap K L) t = 0) :
    a = 0 ∧ b = 0 := by
  have hmem : ∀ p : K[X], p.eval₂ (algebraMap K L) t ∈ IntermediateField.adjoin K {t} := by
    intro p
    rw [← aeval_def]
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K t)
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    by_contra ha
    simp only [eval₂_zero, zero_mul, zero_add] at h
    exact ht ⟨a, ha, by rw [aeval_def]; exact h⟩
  · exfalso
    have hbt : b.eval₂ (algebraMap K L) t ≠ 0 :=
      fun h0 => ht ⟨b, hb, by rw [aeval_def]; exact h0⟩
    have hy : y = -(a.eval₂ (algebraMap K L) t) / b.eval₂ (algebraMap K L) t := by
      field_simp
      linear_combination h
    have h_loc_1342 : y ∈ IntermediateField.adjoin K {t} := by
      rw [hy]
      exact div_mem (neg_mem (hmem a)) (hmem b)
    have htop : IntermediateField.adjoin K {t} = ⊤ := by
      rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact IntermediateField.mem_adjoin_simple_self K z
      · exact h_loc_1342
    rw [IntermediateField.finrank_eq_one_iff_eq_top.2 htop] at hfin
    norm_num at hfin

lemma four_term_expression_vanishes (h_loc_2915 : matrix_row_condition) {L : Type} [Field L] [CharZero L] (P : L × L)
    (hP : P ∈ cubic_coeff_nonneg L) : four_term_expression (exists_bounded_integral_realization P) = 0 := by
  let φ := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap φ.injective
  have hm : (φ P.1, φ P.2) ∈ cubic_coeff_nonneg (AlgebraicClosure L) := by
    have h : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
    show φ P.2 ^ 2 = φ P.1 ^ 3 + φ P.1 + 2
    rw [← map_pow, h]
    simp
  have h := ((h_loc_2915 (AlgebraicClosure L) (exists_bounded_integral_realization (φ P.1, φ P.2))).2
    ⟨1, Or.inr ⟨_, hm, (one_smul _ _).symm⟩⟩).2
  have e : exists_bounded_integral_realization (φ P.1, φ P.2) = fun i => φ (exists_bounded_integral_realization P i) := by
    ext i
    fin_cases i <;> simp [exists_bounded_integral_realization]
  rw [e, ← map_four_term_expression] at h
  exact (map_eq_zero_iff φ φ.injective).1 h

lemma coordinate_vanishing_dichotomy (h_loc_2915 : matrix_row_condition) (h_loc_16887 : SeparatingFormFamily) [CharZero K] [IsAlgClosed K]
    {f g : MvPolynomial (Fin 3) K} (hfg : option_equiv_left_rename_some K = f * g) :
    (∀ P ∈ cubic_coeff_nonneg K, MvPolynomial.eval (complex_coordinate_components P.1 P.2) f = 0) ∨
      (∀ P ∈ cubic_coeff_nonneg K, MvPolynomial.eval (complex_coordinate_components P.1 P.2) g = 0) := by
  have exists_weighted_homogeneous_monic_relation : 0 < (X ^ 3 + X + 2 : K[X]).natDegree := by
    have : (X ^ 3 + X + 2 : K[X]).natDegree = 3 := by compute_degree!
    omega
  obtain ⟨L, _, _, t, y, -, hd⟩ := h_loc_16887 K (X ^ 3 + X + 2) weierstrass_pole_criterion exists_weighted_homogeneous_monic_relation
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hy : y ^ 2 = t ^ 3 + t + 2 := by
    rw [hd.2.2.1]
    simp
  have h_loc_20787 : MvPolynomial.aeval (complex_coordinate_components t y) (option_equiv_left_rename_some K) = 0 := by
    rw [four_term_expression_zero_sum]
    have h := four_term_expression_vanishes h_loc_2915 (t, y) hy
    convert h using 2
    ext i
    fin_cases i
    · simp [complex_coordinate_components, exists_bounded_integral_realization]
    · simp [complex_coordinate_components, exists_bounded_integral_realization]
    · simp [complex_coordinate_components, exists_bounded_integral_realization]
    · simp only [complex_coordinate_components, exists_bounded_integral_realization]
      simp
      linear_combination (-8) * hy
  rw [hfg, map_mul, mul_eq_zero] at h_loc_20787
  have key : ∀ h : MvPolynomial (Fin 3) K, MvPolynomial.aeval (complex_coordinate_components t y) h = 0 →
      ∀ P ∈ cubic_coeff_nonneg K, MvPolynomial.eval (complex_coordinate_components P.1 P.2) h = 0 := by
    intro h hh P hP
    have e1 : ∀ {R : Type} [CommRing R] [Algebra K R] (x z : R),
        ev x z (MvPolynomial.aeval (complex_coordinate_components (C X : K[X][X]) X) h) = MvPolynomial.aeval (complex_coordinate_components x z) h := by
      intro R _ _ x z
      rw [map_aeval_of_commutes (ev x z) (ev_const x z)]
      have e2 : (fun i => ev x z (complex_coordinate_components (C X : K[X][X]) X i)) = complex_coordinate_components x z := by
        funext i
        rw [map_complex_coordinate_components]
        simp [ev]
      rw [e2]
    have hg := eval_eq_quadratic_remainder (MvPolynomial.aeval (complex_coordinate_components (C X : K[X][X]) X) h) t y hy
    rw [e1, hh] at hg
    obtain ⟨ha, hb⟩ := quadratic_extension_eval_relation hd.1 hd.2.1 hd.2.2.2 _ _ hg.symm
    have hP' : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
    have := eval_eq_quadratic_remainder (MvPolynomial.aeval (complex_coordinate_components (C X : K[X][X]) X) h) P.1 P.2 hP'
    rw [e1, ha, hb] at this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  rcases h_loc_20787 with h | h
  exacts [Or.inl (key f h), Or.inr (key g h)]

variable (K) in
def coordinate_auxiliary_polynomial : K[X] := (X ^ 4 - 80 * X ^ 3 + 2144 * X ^ 2 - 21760 * X + 1679616) *
  (X ^ 4 - 80 * X ^ 3 + 20064 * X ^ 2 - 738560 * X + 256)

lemma four_term_specialization (s : K) : four_term_expression ![s, 40 - s, -8, -32] = 256 * (coordinate_auxiliary_polynomial K).eval s := by
  simp [four_term_expression, theta_quartic_addition_formula, coordinate_auxiliary_polynomial]
  ring

lemma octic_nat_degree : (coordinate_auxiliary_polynomial K).natDegree = 8 := by
  unfold coordinate_auxiliary_polynomial
  compute_degree!

lemma defining_polynomial_separable [CharZero K] : (coordinate_auxiliary_polynomial K).Separable := by
  have hd : derivative (coordinate_auxiliary_polynomial K) = 8 * X ^ 7 - 1120 * X ^ 6 + 171648 * X ^ 5 -
      12684800 * X ^ 4 + 422090752 * X ^ 3 - 6463365120 * X ^ 2 + 99542859776 * X -
      1240502763520 := by
    simp [coordinate_auxiliary_polynomial]
    ring
  show IsCoprime _ _
  rw [hd]
  exact is_coprime_of_linear_combination_unit (n := 59119635105892898007574118400) (by norm_num)
    (a := -568648 * X ^ 6 + 68237760 * X ^ 5 - 11193608064 * X ^ 4 + 713521285120 * X ^ 3 -
      22030436775936 * X ^ 2 + 339515220541440 * X - 7121789538304000)
    (b := 71081 * X ^ 7 - 9951340 * X ^ 6 + 1879139920 * X ^ 5 - 148108632000 * X ^ 4 +
      5609580972800 * X ^ 3 - 112338762368000 * X ^ 2 + 3297458159251456 * X -
      47660270564229120)
    (by simp only [coordinate_auxiliary_polynomial, map_ofNat]; ring)

lemma total_degree_ge_eight (h_loc_2915 : matrix_row_condition) [CharZero K] [IsAlgClosed K] {f g : MvPolynomial (Fin 3) K}
    (hfg : option_equiv_left_rename_some K = f * g) (hf : ∀ P ∈ cubic_coeff_nonneg K, MvPolynomial.eval (complex_coordinate_components P.1 P.2) f = 0) :
    8 ≤ f.totalDegree := by
  let w : Fin 3 → K[X] := ![X, 40 - X, -8]
  have hw : ∀ i, (w i).natDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [w]
    · show (40 - X : K[X]).natDegree ≤ 1
      compute_degree!
    · simp [w]
  have exi_115 : ∀ (s : K) (p : MvPolynomial (Fin 3) K),
      (MvPolynomial.aeval w p).eval s = MvPolynomial.eval ![s, 40 - s, -8] p := by
    intro s p
    have := map_aeval_of_commutes (Polynomial.evalRingHom s) (by simp) w p
    rw [coe_evalRingHom] at this
    rw [this, ← MvPolynomial.coe_aeval_eq_eval]
    have e2 : (fun i => (w i).eval s) = ![s, 40 - s, -8] := by
      funext i
      fin_cases i <;> simp [w]
    rw [e2]
    rfl
  have hO : ∀ s : K, MvPolynomial.eval ![s, 40 - s, -8] (option_equiv_left_rename_some K) = 256 * (coordinate_auxiliary_polynomial K).eval s := by
    intro s
    rw [four_term_expression_substitution, ← four_term_specialization]
    congr 1
    ext i
    fin_cases i <;> simp
    ring
  have eva_108 : coordinate_auxiliary_polynomial K ≠ 0 := by
    intro h
    have := octic_nat_degree (K := K)
    rw [h, natDegree_zero] at this
    exact absurd this (by norm_num)
  have hcard : (coordinate_auxiliary_polynomial K).roots.card = 8 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, octic_nat_degree]
  by_contra hlt
  push Not at hlt
  have height_matrix_bound_of_local_estimates : (MvPolynomial.aeval w f).natDegree ≤ 7 :=
    (nat_degree_aeval_mul_x_le f w hw).trans (by omega)
  by_cases h0 : MvPolynomial.aeval w f = 0
  · have := hO 0
    rw [← exi_115, hfg, map_mul, h0, zero_mul, eval_zero] at this
    norm_num [coordinate_auxiliary_polynomial] at this
  · have hsub : (coordinate_auxiliary_polynomial K).roots ≤ (MvPolynomial.aeval w f).roots := by
      rw [Multiset.le_iff_subset (nodup_roots defining_polynomial_separable)]
      intro s hs
      rw [mem_roots eva_108, IsRoot.def] at hs
      rw [mem_roots h0, IsRoot.def, exi_115]
      have hu : ∑ i, (![s, 40 - s, -8, -32] : Fin 4 → K) i = 0 ∧
          four_term_expression (![s, 40 - s, -8, -32] : Fin 4 → K) = 0 := by
        refine ⟨?_, ?_⟩
        · simp [Fin.sum_univ_four]
          ring
        · rw [four_term_specialization, hs, mul_zero]
      obtain ⟨c, hc | ⟨P, hP, hc⟩⟩ := (h_loc_2915 K _).1 hu
      · have := congrFun hc 3
        simp at this
      · have h3 := congrFun hc 3
        simp [exists_bounded_integral_realization] at h3
        have hc1 : c = 1 := h3
        subst hc1
        have wed_100 : (![s, 40 - s, -8] : Fin 3 → K) = complex_coordinate_components P.1 P.2 := by
          funext i
          fin_cases i
          · simpa [complex_coordinate_components, exists_bounded_integral_realization] using congrFun hc 0
          · simpa [complex_coordinate_components, exists_bounded_integral_realization] using congrFun hc 1
          · simpa [complex_coordinate_components, exists_bounded_integral_realization] using congrFun hc 2
        rw [wed_100]
        exact hf P hP
    have := (Multiset.card_le_card hsub).trans (card_roots' _)
    omega

lemma renamed_polynomial_irreducible (h_loc_2915 : matrix_row_condition) (h_loc_16887 : SeparatingFormFamily) [CharZero K] [IsAlgClosed K] :
    Irreducible (option_equiv_left_rename_some K) := by
  have eva_108 : option_equiv_left_rename_some K ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![0, 40, -8]) h
    rw [four_term_expression_substitution] at this
    norm_num [four_term_expression, theta_quartic_addition_formula] at this
  refine irreducible_iff.2 ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · have := hu.map (MvPolynomial.eval (0 : Fin 3 → K))
    rw [four_term_expression_substitution] at this
    simp [four_term_expression, theta_quartic_addition_formula] at this
  · have eq_zero_of_rat_mul_integral : f ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hfg
      exact eva_108 hfg
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hfg
      exact eva_108 hfg
    have h_le_3987 : f.totalDegree + g.totalDegree ≤ 8 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain eq_zero_of_rat_mul_integral hg0, ← hfg]
      exact renamed_polynomial_homogeneous.totalDegree_le
    have abs_val_eq_one_of_valuation_eq_one : ∀ h : MvPolynomial (Fin 3) K, h ≠ 0 → h.totalDegree = 0 → IsUnit h := by
      intro h h0 hd
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd
      rw [hd] at h0 ⊢
      refine (isUnit_iff_ne_zero.2 fun hc => h0 ?_).map MvPolynomial.C
      rw [hc, map_zero]
    rcases coordinate_vanishing_dichotomy h_loc_2915 h_loc_16887 hfg with h | h
    · have := total_degree_ge_eight h_loc_2915 hfg h
      exact Or.inr (abs_val_eq_one_of_valuation_eq_one g hg0 (by omega))
    · have := total_degree_ge_eight h_loc_2915 (hfg.trans (mul_comm f g)) h
      exact Or.inl (abs_val_eq_one_of_valuation_eq_one f eq_zero_of_rat_mul_integral (by omega))

lemma four_term_locus_eq [CharZero K] : Function.Injective fun j : Fin 3 =>
    {u : Fin 4 → K | ∑ i, u i = 0 ∧ four_term_expression (u ∘ conjugate_dual_list_criterion j) = 0} := by
  intro j j' h
  have hmem : (![1, 1, -2, 0] ∘ conjugate_dual_list_criterion j : Fin 4 → K) ∈
      {u : Fin 4 → K | ∑ i, u i = 0 ∧ four_term_expression (u ∘ conjugate_dual_list_criterion j) = 0} := by
    fin_cases j <;>
      simp [conjugate_dual_list_criterion, four_term_expression, theta_quartic_addition_formula, Fin.sum_univ_four, Function.comp_def,
        Equiv.swap_apply_def] <;> norm_num
  simp only at h
  rw [h] at hmem
  fin_cases j <;> fin_cases j' <;> first
    | rfl
    | (simp [conjugate_dual_list_criterion, four_term_expression, theta_quartic_addition_formula, Fin.sum_univ_four, Function.comp_def,
        Equiv.swap_apply_def] at hmem; norm_num at hmem)

end number_field_height_condition_holds_1

theorem number_field_height_condition_holds_1 : number_field_height_condition_3 := by
  intro h_loc_2915 h_loc_16887 K _ _ _
  exact ⟨number_field_height_condition_holds_1.renamed_polynomial_irreducible h_loc_2915 h_loc_16887, number_field_height_condition_holds_1.four_term_locus_eq⟩

end w_arith.PlaneOctic_1
