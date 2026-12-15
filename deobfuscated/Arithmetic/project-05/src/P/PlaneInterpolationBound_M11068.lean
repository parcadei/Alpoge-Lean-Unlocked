import P.FaltingsBoundOfGoodReduction_M77699
import P.PresentationSupportRestriction_M14432
import P.PeriodMatrixMulVecInt_M16882
import P.PowMulMemOfSpanMulLe_M69269
import P.ComplexUniformization_M29780

namespace NumberFieldEmbeddings_1

open Matrix LinearIndependenceBounds Module RealInnerProductSpace MatrixOrder

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {a : Matrix κ' κ ℤ} {d k t : ℕ}

def integral_intertwiners (j : Matrix κ κ ℝ) (j' : Matrix κ' κ' ℝ) : AddSubgroup (Matrix κ' κ ℤ) where
  carrier := {a | a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mul, Matrix.mul_neg, ha]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem mul_mem_intertwiners {h_arg_14523 : Type} [Fintype h_arg_14523] {j'' : Matrix h_arg_14523 h_arg_14523 ℝ} {b : Matrix h_arg_14523 κ' ℤ}
    (hb : b ∈ integral_intertwiners j' j'') (ha : a ∈ integral_intertwiners j j') : b * a ∈ integral_intertwiners j j'' :=
  show Matrix.map _ _ * j = j'' * Matrix.map _ _ by
    rw [map_int_cast_mul_2, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

theorem mem_self_intertwiners_iff {a : Matrix κ κ ℤ} : a ∈ integral_intertwiners j j ↔ a ∈ integral_matrix_subring j :=
  ⟨fun h _ e => e ▸ h.symm, fun h => (h j rfl).symm⟩

omit [DecidableEq κ'] in
theorem IsInvariantCoveringOn.adjoint_matrix_identity (h : IsInvariantCoveringOn j E) (ha : a ∈ integral_intertwiners j j')
    (E' : Matrix κ' κ' ℤ) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * (E⁻¹ * aᵀ * E').map ((↑) : ℤ → ℝ) =
      (a.map ((↑) : ℤ → ℝ))ᵀ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) := by
  rw [Matrix.mul_assoc, ← map_int_cast_mul_2, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h.matrix_sum_identity,
    map_int_cast_mul_2, transpose_map, ← Matrix.mul_assoc, ← transpose_mul, ha, transpose_mul,
      Matrix.mul_assoc]

theorem IsInvariantCoveringOn.transpose_mul_form_mul_eq (h : IsInvariantCoveringOn j E) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * j = E.map (↑) := by
  rw [← h.positive.isHermitian.eq, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_transpose,
    ← transpose_map, h.alternating, Matrix.map_neg _ Int.cast_neg, mul_assoc, h.square, neg_mul_neg,
      mul_one]

theorem IsInvariantCoveringOn.polarization_adjoint_integral (h : IsInvariantCoveringOn j E) (h' : IsInvariantCoveringOn j' E')
    (ha : a ∈ integral_intertwiners j j') :
    E⁻¹ * aᵀ * E' ∈ integral_intertwiners j' j := by
  have u := (isUnit_iff_isUnit_det _).1 h.positive.isUnit
  change Matrix.map _ _ * j' = j * Matrix.map _ _
  rw [← nonsing_inv_mul_cancel_left _ (_ * j') u, ← nonsing_inv_mul_cancel_left _ (j * _) u,
    ← Matrix.mul_assoc _ _ j',
    h.adjoint_matrix_identity ha, ← Matrix.mul_assoc _ j, h.transpose_mul_form_mul_eq, Matrix.mul_assoc _ _ j',
      h'.transpose_mul_form_mul_eq,
    ← map_int_cast_mul_2, Matrix.mul_assoc E⁻¹, mul_nonsing_inv_cancel_left _ _ h.matrix_sum_identity,
      map_int_cast_mul_2,
    transpose_map]

theorem IsInvariantCoveringOn.adjoint_adjoint_eq_self (h : IsInvariantCoveringOn j E) (h' : IsInvariantCoveringOn j' E')
    (a : Matrix κ' κ ℤ) :
    E'⁻¹ * (E⁻¹ * aᵀ * E')ᵀ * E = a := by
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, h.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h.matrix_sum_identity])
  rw [transpose_mul, transpose_mul, transpose_transpose, inv, h'.alternating, Matrix.mul_neg,
    Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, nonsing_inv_mul_cancel_left _ _ h'.matrix_sum_identity,
    nonsing_inv_mul_cancel_right _ _ h.matrix_sum_identity]

theorem IsInvariantCoveringOn.algebraic_coordinate_bound (h : IsInvariantCoveringOn j E) (h' : IsInvariantCoveringOn j' E') :
    ∃ ι : integral_intertwiners j j' →+ EuclideanSpace ℝ (κ × κ'), Function.Injective ι ∧
      ∀ a b, ⟪ι a, ι b⟫ = (E⁻¹ * b.1ᵀ * E' * a.1).trace := by
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive
  obtain ⟨W, h_loc_10316, hW⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h'.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU hW
  let f (a : integral_intertwiners j j') := W * a.1.map ((↑) : ℤ → ℝ) * (U⁻¹).val
  refine ⟨.mk' (fun a => WithLp.toLp 2 fun x => f a x.2 x.1) fun a b => ?_, fun a b e => ?_,
    fun a b => ?_⟩
  · ext x
    simp [f, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add]
  · have e' : f a = f b := Matrix.ext fun x y => congrFun (congrArg WithLp.ofLp e) (y, x)
    have := congrArg (W⁻¹ * · * U.val) e'
    simp only [f, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 h_loc_10316)] at this
    exact Subtype.ext (map_injective Int.cast_injective this)
  · have e := h.adjoint_matrix_identity b.2 E'
    rw [hU, hW] at e
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ℝ) = (X.map (↑)).trace := by simp [trace]
    have : (f b)ᵀ * f a = U.val * (E⁻¹ * b.1ᵀ * E' * a.1).map ((↑) : ℤ → ℝ) * (U⁻¹).val := by
      rw [map_int_cast_mul_2, ← Matrix.one_mul U.val, ← transpose_one, ← U.mul_inv,
        transpose_mul U.val,
        mul_assoc _ _ U.val, Matrix.mul_assoc _ (_ * U.val), ← Matrix.mul_assoc (_ * U.val), e]
      simp only [f, transpose_mul, Matrix.mul_assoc]
    replace this := congrArg trace this
    rw [trace_mul_cycle U.val, Units.inv_mul, one_mul] at this
    rw [t, ← this]
    simp [PiLp.inner_apply, Fintype.sum_prod_type, trace, mul_apply]

theorem IsInvariantCoveringOn.exi_117 (h : IsInvariantCoveringOn j E) (h' : IsInvariantCoveringOn j' E')
    (dual : complex_structure_condition j' d) (d₀ : d ≠ 0)
    (k₀ : k ≠ 0) (ht : Fintype.card κ * Fintype.card κ' ≤ t) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (hA : A ∈ integral_intertwiners j' j) (hB : B ∈ integral_intertwiners j j') (AB : A * B = k • 1) :
    ∃ r ≤ t, ∃ a : Fin r → Matrix κ' κ ℤ, (∀ i, a i ∈ integral_intertwiners j j') ∧
      (∀ i, (E⁻¹ * (a i)ᵀ * E' * a i).trace ≤ (d * k * matrix_norm_scale t) ^ 2) ∧
        ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0 := by
  obtain ⟨ι, inj, inner⟩ := h.algebraic_coordinate_bound h'
  obtain ⟨n, n₀, hn⟩ := exi_139 (t := t) (ι := ι) (d := d * k) (by simpa using ht)
    (fun m m₀ => by
      have pos := real_inner_self_pos.2 ((map_ne_zero_iff ι inj).2 m₀)
      rw [← one_le_sq_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq]
      rw [inner] at pos ⊢
      exact_mod_cast pos) (mul_ne_zero d₀ k₀) (fun φ => by
      obtain ⟨b, hb⟩ :=
        dual (φ.comp (.mk' (fun x => ⟨_, mul_mem_intertwiners (mem_self_intertwiners_iff.2 x.2) hB⟩) fun x y =>
        Subtype.ext (Matrix.add_mul ..)))
      refine ⟨⟨_, h'.polarization_adjoint_integral h (mul_mem_intertwiners hA (mem_self_intertwiners_iff.2 b.2))⟩, fun m => ?_⟩
      have e := hb ⟨_, mem_self_intertwiners_iff.1 (mul_mem_intertwiners m.2 hA)⟩
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
        show (⟨_, _⟩ : integral_intertwiners j j') = k • m from Subtype.ext (by
        simp only [Matrix.mul_assoc, AB, Matrix.mul_smul, Matrix.mul_one,
          AddSubgroupClass.coe_nsmul]),
        map_nsmul, Matrix.mul_assoc, trace_mul_comm] at e
      rw [inner, h'.adjoint_adjoint_eq_self h, e]
      simp [mul_assoc]) ⟨B, hB⟩
  let c : integral_intertwiners j j' →+ Matrix κ' κ ℝ :=
    (Int.castAddHom ℝ).mapMatrix.comp (integral_intertwiners j j').subtype
  obtain ⟨f, mem, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (c '' {b | ‖ι b‖ ≤ (d * k * matrix_norm_scale t : ℕ)})
  choose a short ha using mem
  refine ⟨_, (Submodule.finrank_le _).trans (by simpa [finrank_matrix, mul_comm] using ht), fun i =>
    a i,
    fun i => (a i).2, fun i => ?_, fun x hx => ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (short i) 2
    rw [← real_inner_self_eq_norm_sq, inner] at this
    exact_mod_cast this
  · have all : ∀ X ∈ Submodule.span ℝ (Set.range f), X *ᵥ x = 0 := fun X hX =>
      (Submodule.span_le (p := LinearMap.ker ((mulVecBilin ℝ ℝ).flip x))).2
        (Set.range_subset_iff.2 fun i => ha i ▸ hx i) hX
    have zero := all (c (n • ⟨B, hB⟩))
      ((AddSubgroup.closure_le ((Submodule.span ℝ _).toAddSubgroup.comap c)).2
      (fun b hb => span.ge (Submodule.subset_span ⟨b, hb, rfl⟩)) hn)
    rw [map_nsmul, smul_mulVec, smul_eq_zero_iff_right n₀] at zero
    have e := congrArg (A.map ((↑) : ℤ → ℝ) *ᵥ ·) (show B.map ((↑) : ℤ → ℝ) *ᵥ x = 0 from zero)
    have one : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
      (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
    simpa only [mulVec_mulVec, ← map_int_cast_mul_2, AB, one, smul_mulVec, one_mulVec, mulVec_zero,
      smul_eq_zero_iff_right k₀] using e

end NumberFieldEmbeddings_1

namespace NumberFieldEmbeddings_1

open Matrix LinearIndependenceBounds Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem FlatGradedFrame.exists_period_intertwiner {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}
    (p : FlatGradedFrame P j)
    (p' : FlatGradedFrame P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ integral_intertwiners j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun
      (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ →
    ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ →
        ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, of_real_matrix_mul, of_real_matrix_mul,
      of_real_matrix_mul,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul,
        ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.presentation_support_restriction (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,
      Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← map_int_cast_real_complex, Matrix.mul_assoc, ← of_real_matrix_mul, ha, of_real_matrix_mul,
    ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem IsInvariantCoveringOn.weighted_gram_sum_pos_def (hE : IsInvariantCoveringOn j E) (hle_121 : IsInvariantCoveringOn j' E') {r : ℕ} {a : Fin r →
    Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ integral_intertwiners j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.adjoint_matrix_identity (ha i),
      Matrix.mul_assoc _ _ ((a i).map _),
      ← map_int_cast_mul_2]
    rfl
  rw [e]
  have map_aeval_eq_aeval_map_of_compatible (i) := hle_121.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ =>
    map_aeval_eq_aeval_map_of_compatible i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (map_aeval_eq_aeval_map_of_compatible i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec,
    vecMul_vecMul] using hle_121.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem IsInvariantCoveringOn.sum_transpose_aeval_mul (hE : IsInvariantCoveringOn j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r →
    Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hE.matrix_sum_identity]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc,
        mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

theorem computable_polynomial_matrix : Computable factorial_square_matrix_bound := by
  have := computable_matrix_norm_scale
  have : Computable matrix_growth_bound_2 := by
    unfold matrix_growth_bound_2
    fun_prop
  unfold factorial_square_matrix_bound
  fun_prop

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.arithmetic_error_bound ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open NumberField Module Height
open scoped IntermediateField

variable {n : ℕ} {K : faltings_data} [NumberField K] {G : Type} [Monoid G] [Fintype G]
    {ρ : faltings_field_data K →* G}

theorem exists_bounded_degree_extension (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset base_field, ∀ s : faltings_field_data K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : faltings_data) (_ : NumberField L), finrank ℚ L ≤ factorial_two_pow_mul_self n ∧ ∀ s : faltings_field_data K,
      (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : faltings_field_data K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by
        simp [mul_assoc]) }
  have one (s : faltings_field_data K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, int_109⟩ := h
  obtain ⟨L, _, -, d, k⟩ :=
    IdealMatrices.torsion_action_of_finite_stabilizer (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (int_109 s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem eventual_tagged_matrix_preservation (hK : finrank ℚ K ≤ n ∧
    (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset base_field, ∀ s : faltings_field_data K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w) (s : faltings_field_data K), n < E.p →
      padic_galois_compatibility E.e 1 s.1 → ρ s = 1) :
    ∃ (L : faltings_data) (_ : NumberField L) (a : L), finrank ℚ L ≤ hom_family_extension_degree_bound n ∧
      mulHeight₁ a ≤ hom_family_extension_degree_bound n ∧
      ∀ s t : faltings_field_data K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := exists_bounded_degree_extension hK.1 hG h
  have D := IdealMatrices.discriminant_le_prime_product_pow d n.factorial_ne_zero fun p hp m =>
    hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine not_dvd_discr_of_trivial_inertia_1 (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ =>
      (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : base_field) = p by
        simp, map_natCast, ProjectiveCoordinateCover.padic_norm_nat_cast_lt_one] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := exists_bounded_integral_primitive_element d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (arithmetic_error_bound.mul_height_le_pow_finrank i (by exact_mod_cast Nat.succ_pos _) c).trans ?_,
      fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L base_field)).toRatAlgHom =
    (algebraMap L base_field).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩,
    mul_one]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem exists_bounded_cover_list {X T : Type} [Nonempty X] (S : Finset T) {R : X → X →
    Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x,
      hx⟩)⟩⟩

open Module Height in
theorem uniform_algebraic_period_height_bound (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) (level : differential_dimension_bound g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ number_field_matrix_bound g M H ∧
      ∀ (L : Type) [Field L] [NumberField L]
      (z : AlgebraicPeriodData g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * period_matrix_1 z.Ω = period_matrix_1 Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ :=
    exists_bounded_cover_list (Fintype.piFinset fun _ : paired_residue_indices (Fin g) M × paired_residue_indices (Fin g) M =>
    Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => is_period_matrix Ω' ∧ ∃ c : ℂ,
      theta_coefficient M Ω = c • theta_coefficient M Ω')
    (code := fun Ω t => is_period_matrix Ω ∧ t = fun b => theta_coefficient M Ω b.1 / theta_coefficient M Ω b.2) fun Ω Ω' t
      ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (normalized_point_ne_zero s (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) M₀ 0)
      replace hb : theta_coefficient M Ω b ≠ 0 := fun q => hb (by
        rw [period_coordinate_eval_eq s, stable_of_integral_pairing, zero_add, show theta_value_1 _ _ = 0 from q,
          mul_zero, Pi.zero_apply])
      refine ⟨s', theta_coefficient M Ω b / theta_coefficient M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm,
        show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [number_field_matrix_bound] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, infinite_place_bounds_1, e⟩ := z.torsion_subgroup_reduction
    obtain ⟨l, a, o, r⟩ := exists_bounded_integer_relation_1 z.i hd ((mul_height_div_le z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_bounds_1,
      Function.comp_apply] using r)
    ⟨z.exi_130, rfl⟩
  exact ⟨Ω, mem, exists_matrix_of_proportional_theta z M₀ level s q⟩

omit [DecidableEq κ] in
theorem FlatGradedFrame.matrix_correspondence_of_period_eq {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : FlatGradedFrame P j)
    (h' : FlatGradedFrame P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) :
      matrix_correspondence j j' U := by
  have m (X Y : Matrix κ κ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i =>
    congrFun (congrFun e i) b)) a

theorem matrix_mul_scalar_comm {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) :
    C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def modular_matrix_solution_set (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) :=
  Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem exists_matrix_factor_of_equal_reduction {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : modular_matrix_solution_set k C = modular_matrix_solution_set k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def period_residue_condition (k : ℕ) (x : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ × Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (polynomial_map_family_condition g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ), IsUnit N.det ∧
    FlatGradedFrame (N * (period_matrix_1 t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧
      D * C = k • 1 ∧
      modular_matrix_solution_set k C = t.2

theorem period_residue_condition.plane_interpolation_bound (k₀ : k ≠ 0) {x y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ × Matrix (polynomial_map_family_condition g)
    (polynomial_map_family_condition g) ℤ} {t}
    (hx : period_residue_condition k x t) (hy : period_residue_condition k y t) :
      ∃ a, IsUnit a ∧ matrix_correspondence x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := exists_matrix_factor_of_equal_reduction (matrix_mul_scalar_comm k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := exists_matrix_factor_of_equal_reduction (matrix_mul_scalar_comm k₀ d) (r'.trans r.symm)
  have norm_bound_operator_action : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b norm_bound_operator_action, p.matrix_correspondence_of_period_eq p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc,
      Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem period_matrix_compatibility_2 {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (polynomial_map_family_condition g)
    (polynomial_map_family_condition g) ℤ} {j}
    (d : N.det ≠ 0) (p : FlatGradedFrame (N * (period_matrix_1 Ω * C.map ((↑) : ℤ → ℂ))) j)
      (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * period_matrix_1 Ω = period_matrix_1 Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) :
      period_residue_condition k (j, E) (Ω', modular_matrix_solution_set k (U * C)) := by
  have m (X Y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := period_matrix_1 Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (polynomial_map_family_condition g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (period_matrix_1 Ω'), ← m,
      mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module in
theorem lattice_matrix_condition.exists_common_field_of_definition {K : faltings_data} [NumberField K] {A : AbelianVariety_2 K}
    {σ : K →+* ℂ} {U}
    {t : Fin (faltings_bound A) → _} {u : _ →+ integral_realization_type A σ} {b n : ℕ} {Ω}
      (h : lattice_matrix_condition u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : faltings_bound A ≤ b)
    (good : ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), n < E.p → padic_embedding_condition A w)
    (x : SurjectiveSectionParametrization (U := U) t u) :
      ∃ (L : faltings_data) (_ : NumberField L) (z : AlgebraicPeriodData _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ number_field_degree_bound_5 (b + M + k) := by
  obtain ⟨h_mem_2487, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := approximate_translation_weight_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    dedekind_domain_field_condition_2.abelian_exponential_periods (A := dedekind_domain_field_condition_2.proper_model A) (g := faltings_bound A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    faltings_bound_of_good_reduction (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by
      omega) h_loc_9582 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.period_compatibility_of_lattice k₀ r)
    (by omega) k₀ le_add_self fun _ => B.compatibility_of_fixes_torsion k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem computable_differential_dimension_bound : Computable differential_dimension_bound := by
  have h : Computable fun g => genus_level_degree_bound g 2 := computable_genus_degree_bound.comp .id (.const 2)
  unfold differential_dimension_bound
  exact IntegerArithmetic_1.computable_mul_3 (.const 2) (IntegerArithmetic_1.computable_factorial_2
    (IntegerArithmetic_1.computable_mul_3 (by fun_prop) h))

end NumberFieldEmbeddings_1

end
