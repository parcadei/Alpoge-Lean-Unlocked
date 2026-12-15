module
public import P.IsEtalePolynomialPresentation_M20256

public section

namespace Corollaries_1

open AbcStatement_1 WeierstrassCurve Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {E : WeierstrassCurve (ZMod p)}

section Degrees

variable {k L : Type} [Field k] [Field L] [Algebra k L] {V : WeierstrassCurve k}

private lemma x_rep_ne_zero (Q : (V.baseChange L).toAffine.Point) :
    Q.xRep 0 ≠ 0 ∨ Q.xRep 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  exact Q.xRep_ne_zero (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])

private lemma max_degree_independent_of_representation (h_mem_2232 : curve_polynomial_condition) {ξ : L} (hξ : Transcendental k ξ)
    {Q : (V.baseChange L).toAffine.Point} {N D N' D' : Polynomial k}
    (h : point_specialization_condition_1 ξ Q N D) (h' : point_specialization_condition_1 ξ Q N' D') :
    max N.natDegree D.natDegree = max N'.natDegree D'.natDegree := by
  have := h_mem_2232 k L ξ ξ (Q.xRep 0) (Q.xRep 1) Polynomial.X 1 N' D' N D hξ isCoprime_one_right
    h'.1 h.1 (x_rep_ne_zero Q) (by simp) h'.2 h.2
  simpa using this

private lemma curve_coordinate_relation_at_zero (ξ : L) : point_specialization_condition_1 ξ (0 : (V.baseChange L).toAffine.Point) 1 0 :=
  ⟨isCoprime_one_left, by simp⟩

private lemma exists_affine_coordinates_of_ne_zero {Q : (V.baseChange L).toAffine.Point} (hQ : Q ≠ 0) :
    ∃ x y h, Q = Affine.Point.some x y h := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => exact ⟨x, y, h, rfl⟩

private lemma exists_affine_point_of_degree_pos (h_mem_2232 : curve_polynomial_condition) {ξ : L} (hξ : Transcendental k ξ)
    {Q : (V.baseChange L).toAffine.Point} {N D : Polynomial k} (h : point_specialization_condition_1 ξ Q N D)
    (hpos : 0 < max N.natDegree D.natDegree) :
    ∃ η y hh, Q = Affine.Point.some η y hh ∧ Transcendental k η := by
  by_cases hQ : Q = 0
  · subst hQ
    have := max_degree_independent_of_representation h_mem_2232 hξ h (curve_coordinate_relation_at_zero ξ)
    simp at this
    omega
  obtain ⟨η, y, hh, rfl⟩ := exists_affine_coordinates_of_ne_zero hQ
  refine ⟨η, y, hh, rfl, ?_⟩
  rintro ⟨m, hm0, hm⟩
  have h2 : η * Polynomial.aeval ξ D = Polynomial.aeval ξ N := by simpa using h.2
  have := h_mem_2232 k L ξ η 0 1 N D m 1 0 1 hξ h.1 isCoprime_one_right isCoprime_one_right
    (Or.inr one_ne_zero) h2 (by simp [hm]) (by simp)
  have hz : m.natDegree * max N.natDegree D.natDegree = 0 := by simpa [eq_comm] using this
  have hm' : m.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hz with h | h
    · exact h
    · omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hm'] at hm hm0
  simp at hm hm0
  exact hm0 hm

end Degrees

private lemma is_algebraic_y_of_is_algebraic_x {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hx : IsAlgebraic (ZMod p) x) : IsAlgebraic (ZMod p) y := by
  set L := algebraicClosure (ZMod p) K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  have hm : ∀ a : ZMod p, algebraMap (ZMod p) K a ∈ L := fun a => L.algebraMap_mem a
  let b : L := ⟨algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃,
    add_mem (mul_mem (hm _) hxL) (hm _)⟩
  let c : L := ⟨x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
    algebraMap (ZMod p) K E.a₆, add_mem (add_mem (add_mem (pow_mem hxL 3)
      (mul_mem (hm _) (pow_mem hxL 2))) (mul_mem (hm _) hxL)) (hm _)⟩
  have hq : (X ^ 2 + C b * X - C c : L[X]).Monic := by monicity!
  have hint : IsIntegral L y := by
    refine ⟨_, hq, ?_⟩
    have he := (Affine.equation_iff _ _).mp h.1
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, b, c]
    change y ^ 2 + (algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃) * y -
      (x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
        algebraMap (ZMod p) K E.a₆) = 0
    linear_combination he
  have : IsIntegral (ZMod p) y := isIntegral_trans y hint
  exact this.isAlgebraic

private lemma mem_range_of_is_algebraic {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hx : IsAlgebraic (ZMod p) x) :
    Affine.Point.some x y h ∈ (Affine.Point.map (W' := E)
      (algebraicClosure (ZMod p) K).val).range := by
  set L := algebraicClosure (ZMod p) K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  have hyL : y ∈ L := mem_algebraicClosure_iff.mpr (is_algebraic_y_of_is_algebraic_x h hx)
  have h' : (E.baseChange L).toAffine.Nonsingular ⟨x, hxL⟩ ⟨y, hyL⟩ :=
    (Affine.baseChange_nonsingular E L.val.injective _ _).mp h
  exact ⟨Affine.Point.some _ _ h', by rw [Affine.Point.map_some]; rfl⟩

private lemma algebraic_coordinates_of_mem_point_map {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hm : Affine.Point.some x y h ∈ (Affine.Point.map (W' := E)
      (algebraicClosure (ZMod p) K).val).range) : IsAlgebraic (ZMod p) x := by
  obtain ⟨Q, hQ⟩ := hm
  cases Q with
  | zero => exact absurd hQ (fun h' => by cases h')
  | some x' y' h' =>
    rw [Affine.Point.map_some, Affine.Point.some.injEq] at hQ
    rw [← hQ.1]
    exact mem_algebraicClosure_iff.mp x'.2

private lemma is_algebraic_x_of_endomorphism_eq_zero (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p)
    (s : ℤˣ)
    {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hT : endomorphism_combination E φ s 1 0 (.some x y h) = 0) : IsAlgebraic (ZMod p) x := by
  have hF : Affine.Point.map (W' := E) φ (.some x y h) =
      -((s : ℤ) • Affine.Point.some x y h) := by
    simp only [endomorphism_combination, one_smul, zero_smul, add_zero] at hT
    exact eq_neg_of_add_eq_zero_right hT
  have hx : x ^ p = x := by
    have := congrFun (congrArg Affine.Point.xRep hF) 0
    rw [Affine.Point.map_some, Affine.Point.xRep_some, hφ, Affine.Point.xRep_neg] at this
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using this
    · simpa using this
  refine ⟨X ^ p - X, FiniteField.X_pow_card_sub_X_ne_zero _ (Fact.out : p.Prime).one_lt, ?_⟩
  simp [hx]

private lemma weierstrass_operator_add (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (Q R : (E.baseChange K).toAffine.Point) :
    endomorphism_combination E φ i j l (Q + R) =
      endomorphism_combination E φ i j l Q + endomorphism_combination E φ i j l R := by
  simp only [endomorphism_combination, map_add, smul_add]
  abel

private lemma endomorphism_combination_neg (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    endomorphism_combination E φ i j l (-Q) = -endomorphism_combination E φ i j l Q := by
  simp only [endomorphism_combination, map_neg, smul_neg]
  abel

private lemma fiber_character_sum_identity (φ : K →ₐ[ZMod p] K) (s : ℤ) (Q : (E.baseChange K).toAffine.Point) :
    endomorphism_combination E φ (2 * s) 2 0 Q =
      endomorphism_combination E φ s 1 0 Q + endomorphism_combination E φ s 1 0 Q := by
  simp only [endomorphism_combination, zero_smul, add_zero, one_smul, two_mul, add_smul, two_zsmul]
  abel

private theorem frobenius_combination_rational_formula [IsAlgClosed K] (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p)
    (s : ℤˣ)
    (N D : Polynomial (ZMod p)) (h_loc_9999 : ∀ x y h, Transcendental (ZMod p) x →
      point_specialization_condition_1 x (endomorphism_combination E φ s 1 0 (.some x y h)) N D)
    {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x)
    (hr : Transcendental (ZMod p) ((endomorphism_combination E φ s 1 0 (.some x y h)).xRep 0))
    (eva_108 : endomorphism_combination E φ s 1 0 (.some x y h) ≠ 0)
    (h2 : endomorphism_combination E φ (2 * s) 2 0 (.some x y h) ≠ 0) :
    Nat.card {T // endomorphism_combination E φ s 1 0 T = 0} ≤ max N.natDegree D.natDegree := by
  have hcop : IsCoprime N D := (h_loc_9999 x y h hx).1
  obtain ⟨r, r', hr', h_loc_13337⟩ := exists_affine_coordinates_of_ne_zero eva_108
  have exists_log_height_bound_of_monic : Transcendental (ZMod p) r := by simpa [h_loc_13337] using hr
  have key : ∀ T : {T // endomorphism_combination E φ s 1 0 T = 0}, ∃ ξ η hh,
      Affine.Point.some x y h + T.1 = Affine.Point.some ξ η hh ∧
        Transcendental (ZMod p) ξ := by
    intro T
    have h_ne_zero_207 : Affine.Point.some x y h + T.1 ≠ 0 := by
      intro h0
      apply eva_108
      have hT : T.1 = -Affine.Point.some x y h := eq_neg_of_add_eq_zero_right h0
      have h1 := T.2
      rw [hT, endomorphism_combination_neg] at h1
      exact neg_eq_zero.mp h1
    obtain ⟨ξ, η, hh, hq⟩ := exists_affine_coordinates_of_ne_zero h_ne_zero_207
    refine ⟨ξ, η, hh, hq, fun halg => hx ?_⟩
    have hS1 : Affine.Point.some x y h + T.1 ∈ (Affine.Point.map (W' := E)
        (algebraicClosure (ZMod p) K).val).range := by
      rw [hq]; exact mem_range_of_is_algebraic hh halg
    have hS2 : T.1 ∈ (Affine.Point.map (W' := E) (algebraicClosure (ZMod p) K).val).range := by
      obtain ⟨T', hT'⟩ := T
      cases T' with
      | zero => exact zero_mem _
      | some u v wed_100 => exact mem_range_of_is_algebraic wed_100 (is_algebraic_x_of_endomorphism_eq_zero φ hφ s wed_100 hT')
    have hS := sub_mem hS1 hS2
    rw [add_sub_cancel_right] at hS
    exact algebraic_coordinates_of_mem_point_map h hS
  choose ξ η hh h_le_7061 hξ using key
  set f : K[X] := N.map (algebraMap (ZMod p) K) - C r * D.map (algebraMap (ZMod p) K) with h_arg_5757
  have scaled_root_bound : ∀ T, f.eval (ξ T) = 0 := by
    intro T
    have h1 := (h_loc_9999 _ _ (hh T) (hξ T)).2
    rw [← h_le_7061 T, weierstrass_operator_add, T.2, add_zero, h_loc_13337, Affine.Point.xRep_some] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
    simp only [h_arg_5757, eval_sub, eval_mul, eval_C, eval_map_algebraMap]
    rw [← h1, sub_self]
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro hf
    have h_loc_4948 : N.map (algebraMap (ZMod p) K) = C r * D.map (algebraMap (ZMod p) K) :=
      sub_eq_zero.mp hf
    by_cases hD : D = 0
    · have hu : IsUnit N := isCoprime_zero_right.mp (hD ▸ hcop)
      rw [hD, Polynomial.map_zero, mul_zero] at h_loc_4948
      exact hu.ne_zero ((Polynomial.map_eq_zero_iff (algebraMap (ZMod p) K).injective).mp h_loc_4948)
    · have hc := congrArg (fun q => q.coeff D.natDegree) h_loc_4948
      simp only [coeff_map, coeff_C_mul] at hc
      have hlc : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hD
      apply exists_log_height_bound_of_monic
      have rea_104 : r = algebraMap (ZMod p) K (N.coeff D.natDegree / D.coeff D.natDegree) := by
        rw [map_div₀, hc, mul_div_assoc, div_self ((_root_.map_ne_zero _).mpr hlc), mul_one]
      rw [rea_104]
      exact isAlgebraic_algebraMap _
  have hinj : Function.Injective ξ := by
    intro T T' hT
    have hx2 : (Affine.Point.some x y h + T.1).xRep = (Affine.Point.some x y h + T'.1).xRep := by
      rw [h_le_7061, h_le_7061, Affine.Point.xRep_some, Affine.Point.xRep_some, hT]
    rcases Affine.Point.xRep_eq_xRep_iff.mp hx2 with h1 | h1
    · exact Subtype.ext (add_left_cancel h1)
    · exfalso
      apply h2
      have h0 : Affine.Point.some x y h + T.1 + (Affine.Point.some x y h + T'.1) = 0 := by
        rw [h1]; exact neg_add_cancel _
      have h3 : Affine.Point.some x y h + Affine.Point.some x y h = -(T.1 + T'.1) :=
        eq_neg_of_add_eq_zero_left (by
          calc _ = Affine.Point.some x y h + T.1 + (Affine.Point.some x y h + T'.1) := by abel
            _ = 0 := h0)
      rw [fiber_character_sum_identity, ← weierstrass_operator_add, h3, endomorphism_combination_neg, weierstrass_operator_add, T.2, T'.2, add_zero, neg_zero]
  have hmem : ∀ T, ξ T ∈ f.roots.toFinset := fun T =>
    Multiset.mem_toFinset.mpr ((mem_roots eq_zero_of_rat_mul_integral).mpr (scaled_root_bound T))
  have hfin : Nat.card {T // endomorphism_combination E φ s 1 0 T = 0} ≤ f.natDegree :=
    calc Nat.card {T // endomorphism_combination E φ s 1 0 T = 0} ≤ Nat.card f.roots.toFinset :=
          Nat.card_le_card_of_injective (fun T => ⟨ξ T, hmem T⟩)
            (fun T T' hT => hinj (congrArg Subtype.val hT))
      _ = f.roots.toFinset.card := Nat.card_eq_finsetCard _
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := card_roots' f
  have exists_weighted_homogeneous_monic_relation : f.natDegree ≤ max N.natDegree D.natDegree :=
    (natDegree_sub_le _ _).trans (max_le_max natDegree_map_le
      ((natDegree_C_mul_le _ _).trans natDegree_map_le))
  omega

section h_arg_13728

variable {G : Type} [AddCommGroup G] {f : G → ℤ}

private lemma vanishes_iff_of_homogeneous_elimination (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : f 0 = 0 := by
  have := hf 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma elimination_data_of_supported_on (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : G) :
    f (-x) = f x := by
  have := hf 0 x
  simp only [zero_add, zero_sub] at this
  rw [vanishes_iff_of_homogeneous_elimination hf] at this
  linarith

private lemma symmetric_difference_add_left (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y)
    (x x' y : G) : f (x + x' + y) - f (x + x' - y) =
      (f (x + y) - f (x - y)) + (f (x' + y) - f (x' - y)) := by
  have j : ∀ a b : G, (f (a + b + y) - f (a + b - y)) + (f (a - b + y) - f (a - b - y)) =
      2 * (f (a + y) - f (a - y)) := by
    intro a b
    have h1 := hf (a + y) b
    have h2 := hf (a - y) b
    rw [show a + y + b = a + b + y by abel, show a + y - b = a - b + y by abel] at h1
    rw [show a - y + b = a + b - y by abel, show a - y - b = a - b - y by abel] at h2
    linarith
  have h1 := j x x'
  have h2 := j x' x
  have h3 : f (-(x - x') + y) - f (-(x - x') - y) = -(f (x - x' + y) - f (x - x' - y)) := by
    rw [show -(x - x') + y = -(x - x' - y) by abel, show -(x - x') - y = -(x - x' + y) by abel,
      elimination_data_of_supported_on hf, elimination_data_of_supported_on hf]
    ring
  rw [show x' - x = -(x - x') by abel, show x' + x = x + x' by abel] at h2
  linarith

private def regular_away_from_pole_criterion (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : G) :
    G →+ ℤ :=
  AddMonoidHom.mk' (fun x => f (x + y) - f (x - y)) (fun x x' => symmetric_difference_add_left hf x x' y)

private lemma quadratic_form_three_variables {F : ℤ × ℤ × ℤ → ℤ}
    (hf : ∀ x y, F (x + y) + F (x - y) = 2 * F x + 2 * F y) (i j l : ℤ) :
    4 * F (i, j, l) = 4 * i ^ 2 * F (1, 0, 0) + 4 * j ^ 2 * F (0, 1, 0) + 4 * l ^ 2 * F (0, 0, 1) +
      2 * i * j * (F (1, 1, 0) - F (1, -1, 0)) + 2 * i * l * (F (1, 0, 1) - F (1, 0, -1)) +
      2 * j * l * (F (0, 1, 1) - F (0, 1, -1)) := by
  set e₁ : ℤ × ℤ × ℤ := (1, 0, 0)
  set e₂ : ℤ × ℤ × ℤ := (0, 1, 0)
  set e₃ : ℤ × ℤ × ℤ := (0, 0, 1)
  set v : ℤ × ℤ × ℤ := (i, j, l)
  have wed_100 : v = i • e₁ + j • e₂ + l • e₃ := by simp [v, e₁, e₂, e₃]
  have val : ∀ x y, regular_away_from_pole_criterion hf y x = F (x + y) - F (x - y) := fun _ _ => rfl
  have lin : ∀ y, regular_away_from_pole_criterion hf y v =
      i * regular_away_from_pole_criterion hf y e₁ + j * regular_away_from_pole_criterion hf y e₂ + l * regular_away_from_pole_criterion hf y e₃ := by
    intro y
    rw [wed_100, map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
    simp
  have sym : ∀ x y, regular_away_from_pole_criterion hf y x = regular_away_from_pole_criterion hf x y := by
    intro x y
    rw [val, val, show y - x = -(x - y) by abel, elimination_data_of_supported_on hf, add_comm]
  have bracket_eq_zero_of_fixed_by_pow : ∀ x, regular_away_from_pole_criterion hf x x = 4 * F x := by
    intro x
    have := hf x x
    rw [val, sub_self, vanishes_iff_of_homogeneous_elimination hf]
    rw [sub_self, vanishes_iff_of_homogeneous_elimination hf] at this
    linarith
  have n₁ : F (-1, 1, 0) = F (1, -1, 0) := by rw [← elimination_data_of_supported_on hf (1, -1, 0)]; simp
  have n₂ : F (-1, 0, 1) = F (1, 0, -1) := by rw [← elimination_data_of_supported_on hf (1, 0, -1)]; simp
  have n₃ : F (0, -1, 1) = F (0, 1, -1) := by rw [← elimination_data_of_supported_on hf (0, 1, -1)]; simp
  have cross_difference_mem : regular_away_from_pole_criterion hf e₁ e₂ = F (1, 1, 0) - F (1, -1, 0) := by rw [val]; simp [e₁, e₂, n₁]
  have h_loc_19261 : regular_away_from_pole_criterion hf e₂ e₁ = F (1, 1, 0) - F (1, -1, 0) := by rw [val]; simp [e₁, e₂]
  have exists_galois_compatible_level : regular_away_from_pole_criterion hf e₁ e₃ = F (1, 0, 1) - F (1, 0, -1) := by rw [val]; simp [e₁, e₃, n₂]
  have h_loc_12628 : regular_away_from_pole_criterion hf e₃ e₁ = F (1, 0, 1) - F (1, 0, -1) := by rw [val]; simp [e₁, e₃]
  have determinant_symmetry : regular_away_from_pole_criterion hf e₂ e₃ = F (0, 1, 1) - F (0, 1, -1) := by rw [val]; simp [e₂, e₃, n₃]
  have h_loc_22329 : regular_away_from_pole_criterion hf e₃ e₂ = F (0, 1, 1) - F (0, 1, -1) := by rw [val]; simp [e₂, e₃]
  rw [← bracket_eq_zero_of_fixed_by_pow v, lin v, sym e₁ v, sym e₂ v, sym e₃ v, lin e₁, lin e₂, lin e₃, bracket_eq_zero_of_fixed_by_pow, bracket_eq_zero_of_fixed_by_pow, bracket_eq_zero_of_fixed_by_pow, cross_difference_mem, h_loc_19261, exists_galois_compatible_level, h_loc_12628, determinant_symmetry, h_loc_22329]
  ring

end h_arg_13728


private lemma endomorphism_combination_add (φ : K →ₐ[ZMod p] K) (i j l i' j' l' : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    endomorphism_combination E φ (i + i') (j + j') (l + l') Q =
      endomorphism_combination E φ i j l Q + endomorphism_combination E φ i' j' l' Q := by
  simp only [endomorphism_combination, add_smul]
  abel

private lemma endomorphism_combination_sub (φ : K →ₐ[ZMod p] K) (i j l i' j' l' : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    endomorphism_combination E φ (i - i') (j - j') (l - l') Q =
      endomorphism_combination E φ i j l Q - endomorphism_combination E φ i' j' l' Q := by
  simp only [endomorphism_combination, sub_smul]
  abel

private lemma map_mem_valuation_witness (φ : K →ₐ[ZMod p] K) (i j : ℤ) (Q : (E.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := E) φ (endomorphism_combination E φ i j 0 Q) =
      endomorphism_combination E φ 0 i j Q := by
  simp only [endomorphism_combination, map_add, map_zsmul, zero_smul, add_zero, zero_add]

private lemma endomorphism_combination_comp (φ : K →ₐ[ZMod p] K) (Q : (E.baseChange K).toAffine.Point) :
    endomorphism_combination E φ (-1) 1 0 (endomorphism_combination E φ 1 1 0 Q) =
      endomorphism_combination E φ (-1) 0 1 Q := by
  simp only [endomorphism_combination, map_add, zero_smul, add_zero, one_smul, neg_smul, smul_add]
  abel

private lemma exists_nonsingular_point_of_x [IsAlgClosed K] (hE : E.Δ ≠ 0) (x : K) :
    ∃ y, (E.baseChange K).toAffine.Nonsingular x y := by
  set b := algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃
  set c := x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
    algebraMap (ZMod p) K E.a₆
  have exists_weighted_homogeneous_monic_relation : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : K[X]).degree
      = 2 := by compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : K[X])
    (by rw [exists_weighted_homogeneous_monic_relation]; norm_num)
  refine ⟨y, (Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp ?_⟩
  · simpa [baseChange, map_Δ] using hE
  · rw [Affine.equation_iff]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, b, c] at hy
    change y ^ 2 + algebraMap (ZMod p) K E.a₁ * x * y + algebraMap (ZMod p) K E.a₃ * y =
      x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
        algebraMap (ZMod p) K E.a₆
    linear_combination hy

theorem integral_weierstrass_polynomial : elliptic_polynomial_relation := by
  intro h_loc_19178 h_mem_2232 h_loc_24413 hKC W p _ hp
  set E := W.map (Int.castRingHom (ZMod p)) with h_loc_18443
  have hE : E.Δ ≠ 0 := by rw [h_loc_18443, map_Δ]; simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hp
  choose Nf HasBoundedRelationComplexity h_loc_9999 using h_loc_24413 p E hE
  obtain ⟨exists_continuous_polynomial_divided_difference, h_diff_20⟩ : ∃ exists_continuous_polynomial_divided_difference : ℤ → ℤ → ℤ → ℕ, ∀ i j l,
      exists_continuous_polynomial_divided_difference i j l = max (Nf i j l).natDegree (HasBoundedRelationComplexity i j l).natDegree := ⟨_, fun _ _ _ => rfl⟩
  set a := frobenius_trace W p with ha
  let K₀ := AlgebraicClosure (RatFunc (ZMod p))
  let φ₀ : K₀ →ₐ[ZMod p] K₀ := FiniteField.frobeniusAlgHom (ZMod p) K₀
  have hφ₀ : ∀ z, φ₀ z = z ^ p := fun z => by simp [φ₀, ZMod.card]
  set h_loc_13854 : K₀ := algebraMap (RatFunc (ZMod p)) K₀ RatFunc.X
  have h_loc_7967 : Transcendental (ZMod p) h_loc_13854 :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) K₀).injective).mpr
      RatFunc.transcendental_X
  obtain ⟨y₀, hy₀⟩ := exists_nonsingular_point_of_x hE h_loc_13854
  set P₀ := Affine.Point.some h_loc_13854 y₀ hy₀
  have rat : ∀ i j l,
      point_specialization_condition_1 h_loc_13854 (endomorphism_combination E φ₀ i j l P₀) (Nf i j l) (HasBoundedRelationComplexity i j l) :=
    fun i j l => h_loc_9999 i j l K₀ φ₀ hφ₀ h_loc_13854 y₀ hy₀ h_loc_7967
  have hz : ∀ i j l, endomorphism_combination E φ₀ i j l P₀ = 0 → exists_continuous_polynomial_divided_difference i j l = 0 := by
    intro i j l h0
    have := max_degree_independent_of_representation h_mem_2232 h_loc_7967 (rat i j l) (by rw [h0]; exact curve_coordinate_relation_at_zero h_loc_13854)
    rw [h_diff_20, this]
    simp
  have h_loc_18083 : exists_continuous_polynomial_divided_difference 1 0 0 = 1 := by
    have h1 : endomorphism_combination E φ₀ 1 0 0 P₀ = P₀ := by simp [endomorphism_combination]
    have h2 : point_specialization_condition_1 h_loc_13854 P₀ Polynomial.X 1 := ⟨isCoprime_one_right, by simp [P₀]⟩
    rw [h_diff_20, max_degree_independent_of_representation h_mem_2232 h_loc_7967 (rat 1 0 0) (h1 ▸ h2)]
    simp
  have h_loc_15541 : ∀ i j : ℤ, exists_continuous_polynomial_divided_difference 0 i j = p * exists_continuous_polynomial_divided_difference i j 0 := by
    intro i j
    have h2 := rat 0 i j
    rw [← map_mem_valuation_witness] at h2
    have h1 := rat i j 0
    by_cases hq : endomorphism_combination E φ₀ i j 0 P₀ = 0
    · rw [hq, map_zero] at h2
      rw [hz i j 0 hq, h_diff_20, max_degree_independent_of_representation h_mem_2232 h_loc_7967 h2 (curve_coordinate_relation_at_zero h_loc_13854)]
      simp
    obtain ⟨x, y, h, hxy⟩ := exists_affine_coordinates_of_ne_zero hq
    rw [hxy, Affine.Point.map_some] at h2
    rw [hxy] at h1
    have := h_mem_2232 (ZMod p) K₀ h_loc_13854 x (x ^ p) 1 (Nf i j 0) (HasBoundedRelationComplexity i j 0) (Polynomial.X ^ p) 1
      (Nf 0 i j) (HasBoundedRelationComplexity 0 i j) h_loc_7967 h1.1 isCoprime_one_right h2.1 (Or.inr one_ne_zero)
      (by simpa using h1.2) (by simp) (by simpa [hφ₀] using h2.2)
    rw [h_diff_20, h_diff_20, this]
    simp
  have h_loc_5534 : ∀ i j l i' j' l' : ℤ,
      exists_continuous_polynomial_divided_difference (i + i') (j + j') (l + l') + exists_continuous_polynomial_divided_difference (i - i') (j - j') (l - l') =
        2 * exists_continuous_polynomial_divided_difference i j l + 2 * exists_continuous_polynomial_divided_difference i' j' l' := by
    intro i j l i' j' l'
    have h1 := rat (i + i') (j + j') (l + l')
    have h2 := rat (i - i') (j - j') (l - l')
    rw [endomorphism_combination_add] at h1
    rw [endomorphism_combination_sub] at h2
    have := h_loc_19178 (ZMod p) K₀ E hE h_loc_13854 h_loc_7967 _ _
      ![Nf i j l, Nf i' j' l', Nf (i + i') (j + j') (l + l'), Nf (i - i') (j - j') (l - l')]
      ![HasBoundedRelationComplexity i j l, HasBoundedRelationComplexity i' j' l', HasBoundedRelationComplexity (i + i') (j + j') (l + l'), HasBoundedRelationComplexity (i - i') (j - j') (l - l')]
      (rat i j l) (rat i' j' l') h1 h2
    simp only [h_diff_20]
    simpa using this
  obtain ⟨F, hF⟩ : ∃ F : ℤ × ℤ × ℤ → ℤ, ∀ i j l, F (i, j, l) = exists_continuous_polynomial_divided_difference i j l :=
    ⟨fun v => exists_continuous_polynomial_divided_difference v.1 v.2.1 v.2.2, fun _ _ _ => rfl⟩
  have to_homogeneous_elimination_data : ∀ x y, F (x + y) + F (x - y) = 2 * F x + 2 * F y := by
    rintro ⟨i, j, l⟩ ⟨i', j', l'⟩
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, hF]
    exact_mod_cast h_loc_5534 i j l i' j' l'
  have hneg : ∀ i j l, F (-i, -j, -l) = F (i, j, l) := fun i j l => elimination_data_of_supported_on to_homogeneous_elimination_data (i, j, l)
  have hnn : ∀ i j l, 0 ≤ F (i, j, l) := fun i j l => by rw [hF]; positivity
  have h_loc_1487 : F (1, 0, 0) = 1 := by rw [hF, h_loc_18083]; rfl
  have h_loc_7501 : F (0, 1, 0) = p := by rw [hF, h_loc_15541, h_loc_18083]; simp
  have h_loc_22202 : F (0, 0, 1) = p ^ 2 := by rw [hF, h_loc_15541, h_loc_15541, h_loc_18083]; push_cast; ring
  have h_loc_4373 : F (0, 1, 1) = p * F (1, 1, 0) := by rw [hF, hF, h_loc_15541]; push_cast; ring
  have h_loc_4016 : F (0, 1, -1) = p * F (1, -1, 0) := by rw [hF, hF, h_loc_15541]; push_cast; ring
  have h_loc_22251 : F (1, 1, 0) + F (1, -1, 0) = 2 + 2 * p := by
    have := to_homogeneous_elimination_data (1, 0, 0) (0, 1, 0)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at this
    norm_num [h_loc_1487, h_loc_7501] at this
    linarith
  have h_loc_17847 : F (1, 0, 1) + F (1, 0, -1) = 2 + 2 * p ^ 2 := by
    have := to_homogeneous_elimination_data (1, 0, 0) (0, 0, 1)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at this
    norm_num [h_loc_1487, h_loc_22202] at this
    linarith
  set s := F (1, 1, 0) - 1 - p with hs
  have det_eq_weight_two_minor : s ^ 2 ≤ 4 * p := by
    have := quadratic_form_three_variables to_homogeneous_elimination_data (-s) 2 0
    have h0 := hnn (-s) 2 0
    rw [h_loc_1487, h_loc_7501, h_loc_22202] at this
    have hd : F (1, 1, 0) - F (1, -1, 0) = 2 * s := by linarith
    rw [hd] at this
    nlinarith
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_lt_1342 : 0 < F (1, 1, 0) := by nlinarith
  have h_lt_64 : 0 < F (1, -1, 0) := by nlinarith
  have h_loc_18314 : ∀ σ : ℤˣ, 0 < F (σ, 1, 0) → (p : ℤ) + 1 + σ * a ≤ F (σ, 1, 0) := by
    intro σ hσ
    rw [hF] at hσ ⊢
    have hσ' : 0 < exists_continuous_polynomial_divided_difference σ 1 0 := by exact_mod_cast hσ
    obtain ⟨η, h_arg_1272, hη, hQ, h_lt_556⟩ :=
      exists_affine_point_of_degree_pos h_mem_2232 h_loc_7967 (rat σ 1 0) (h_diff_20 σ 1 0 ▸ hσ')
    have eva_108 : endomorphism_combination E φ₀ σ 1 0 P₀ ≠ 0 := fun h0 => by
      have := hz _ _ _ h0; omega
    have h2 : endomorphism_combination E φ₀ (2 * σ) 2 0 P₀ ≠ 0 := by
      intro h0
      have h4 := hz _ _ _ h0
      have := h_loc_5534 σ 1 0 σ 1 0
      simp only [sub_self] at this
      have h_loc_8439 : exists_continuous_polynomial_divided_difference 0 0 0 = 0 := by have := h_loc_5534 0 0 0 0 0 0; simp at this; omega
      rw [h_loc_8439, show (σ : ℤ) + σ = 2 * σ by ring, show (1 : ℤ) + 1 = 2 by norm_num,
        show (0 : ℤ) + 0 = 0 by norm_num, h4] at this
      omega
    have hle := frobenius_combination_rational_formula φ₀ hφ₀ σ (Nf σ 1 0) (HasBoundedRelationComplexity σ 1 0)
      (fun x y h hx => h_loc_9999 σ 1 0 K₀ φ₀ hφ₀ x y h hx) hy₀ h_loc_7967
      (by rw [hQ]; simpa using h_lt_556) eva_108 h2
    rw [← h_diff_20] at hle
    have hk := hKC W p hp K₀ φ₀ hφ₀ σ
    have : ((Nat.card {T // endomorphism_combination E φ₀ σ 1 0 T = 0} : ℕ) : ℤ) ≤
        exists_continuous_polynomial_divided_difference σ 1 0 := by
      exact_mod_cast hle
    rw [← h_loc_18443] at hk
    linarith
  have c1 := h_loc_18314 1 (by simpa using h_lt_1342)
  have c2 := h_loc_18314 (-1) (by
    have := hneg 1 (-1) 0
    simp at this
    simpa [this] using h_lt_64)
  have hmid : F (-1, 1, 0) = F (1, -1, 0) := by have := hneg 1 (-1) 0; simpa using this
  simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at c1 c2
  rw [hmid] at c2
  have is_unit_of_invertible_change : a = s := by linarith
  have hcomp : F (-1, 0, 1) = F (-1, 1, 0) * F (1, 1, 0) := by
    rw [hF, hF, hF]
    have hpos : 0 < exists_continuous_polynomial_divided_difference 1 1 0 := by have h' := h_lt_1342; rw [hF] at h'; exact_mod_cast h'
    obtain ⟨η, h_arg_1272, hη, hQ, h_lt_556⟩ :=
      exists_affine_point_of_degree_pos h_mem_2232 h_loc_7967 (rat 1 1 0) (h_diff_20 1 1 0 ▸ hpos)
    have hr := h_loc_9999 (-1) 1 0 K₀ φ₀ hφ₀ η h_arg_1272 hη h_lt_556
    rw [← hQ, endomorphism_combination_comp] at hr
    have h1 := rat 1 1 0
    rw [hQ] at h1
    have := h_mem_2232 (ZMod p) K₀ h_loc_13854 η _ _ (Nf 1 1 0) (HasBoundedRelationComplexity 1 1 0) (Nf (-1) 1 0) (HasBoundedRelationComplexity (-1) 1 0)
      (Nf (-1) 0 1) (HasBoundedRelationComplexity (-1) 0 1) h_loc_7967 h1.1 hr.1 (rat (-1) 0 1).1 (x_rep_ne_zero _)
      (by simpa using h1.2) hr.2 (rat (-1) 0 1).2
    rw [h_diff_20, h_diff_20, h_diff_20, this]
    push_cast
    ring
  have h_loc_24230 : F (1, 0, -1) = F (-1, 0, 1) := by have := hneg 1 0 (-1); simpa using this.symm
  have h_le_4222 := quadratic_form_three_variables to_homogeneous_elimination_data p (-a) 1
  rw [h_loc_1487, h_loc_7501, h_loc_22202, h_loc_4373, h_loc_4016] at h_le_4222
  have house_zero_2 : F (p, -a, 1) = 0 := by
    rw [hmid] at hcomp
    have h_loc_9129 : F (1, 1, 0) = 1 + a + p := by rw [is_unit_of_invertible_change]; linarith
    have h_loc_831 : F (1, -1, 0) = 1 - a + p := by linarith
    rw [h_loc_9129, h_loc_831] at h_le_4222 hcomp
    have h_loc_15372 : F (1, 0, 1) = 2 + 2 * p ^ 2 - (1 - a + p) * (1 + a + p) := by
      rw [← hcomp, ← h_loc_24230]; linarith
    rw [h_loc_15372, h_loc_24230, hcomp] at h_le_4222
    nlinarith
  have has_matrix_derivative_at_ratio : max (Nf p (-a) 1).natDegree (HasBoundedRelationComplexity p (-a) 1).natDegree = 0 := by
    rw [← h_diff_20]
    have := hF p (-a) 1
    rw [house_zero_2] at this
    exact_mod_cast this.symm
  refine ⟨by rw [is_unit_of_invertible_change]; exact det_eq_weight_two_minor, ?_⟩
  intro K _ _ φ hφ x y h hx
  have hr := h_loc_9999 p (-a) 1 K φ hφ x y h hx
  have hN : (Nf p (-a) 1).natDegree = 0 := by omega
  have hD : (HasBoundedRelationComplexity p (-a) 1).natDegree = 0 := by omega
  obtain ⟨hcop, heq⟩ := hr
  rw [Polynomial.eq_C_of_natDegree_eq_zero hN, Polynomial.eq_C_of_natDegree_eq_zero hD] at heq hcop
  simp only [Polynomial.aeval_C] at heq
  set Q := endomorphism_combination E φ p (-a) 1 (Affine.Point.some x y h)
  by_cases hQ : Q = 0
  · rw [hQ]
    simpa using isAlgebraic_one
  obtain ⟨x', y', h', hxy⟩ := exists_affine_coordinates_of_ne_zero hQ
  rw [hxy] at heq ⊢
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at heq ⊢
  by_cases he : (HasBoundedRelationComplexity p (-a) 1).coeff 0 = 0
  · rw [he] at hcop heq
    simp only [map_zero, mul_zero] at heq
    rw [eq_comm, map_eq_zero_iff _ (algebraMap (ZMod p) K).injective] at heq
    rw [heq] at hcop
    simp only [map_zero] at hcop
    exact (not_isUnit_zero (isCoprime_zero_left.mp hcop)).elim
  · have : x' = algebraMap (ZMod p) K ((Nf p (-a) 1).coeff 0 / (HasBoundedRelationComplexity p (-a) 1).coeff 0) := by
      have hne' : algebraMap (ZMod p) K ((HasBoundedRelationComplexity p (-a) 1).coeff 0) ≠ 0 :=
        (_root_.map_ne_zero _).mpr he
      rw [map_div₀, ← heq, mul_div_assoc, div_self hne', mul_one]
    rw [this]
    exact isAlgebraic_algebraMap _

end Corollaries_1
