import P.WittCoordinateEval_M50277
import P.ExistsBoundedCounterexampleCondition_M57367

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.EffectiveForm_1
open NumberFieldPolynomials_7.FiltrationBreakpoints.polynomial_substitution_condition_2

section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

private def witt_lift_relation_polynomial (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : WittCoordinateLift p ι Ω)
    (v : RelationTerm fun _ : ι => m + 1) : MvPolynomial (RelationTerm fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (eval_relation_term (m := m) x v)
  else witt_coordinate_eval_2 T x (theta_function_transform (m := m) ρ v.1.1 v.1.2)

omit [Fact p.Prime] in
private theorem eval_witt_coordinate_2 (T : Finset ι) (x : WittCoordinateLift p ι Ω) (q : IntegralPolynomialModel.polynomial_coordinate_index K
    (m + 1) ι) :
    eval (eval_relation_term x) (witt_coordinate_eval_2 T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [witt_coordinate_eval_2, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [witt_coordinate_eval_2, ev, aeval_X]
    split_ifs <;> simp [eval_relation_term]

omit [Fact p.Prime] in
private theorem witt_coordinate_eval_restriction (T : Finset ι) (x : WittCoordinateLift p ι Ω) (u : RelationTerm fun _ : ι => m + 1) :
    witt_coordinate_eval_2 (K := K) T x (X u) = if u.1.1 ∈ T then C (eval_relation_term x u) else X u :=
  aeval_X _ _

omit [Fact p.Prime] in
private theorem pderiv_witt_eval_of_mem (T : Finset ι) (x : WittCoordinateLift p ι Ω)
    (q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) {w : RelationTerm fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (witt_coordinate_eval_2 T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [witt_coordinate_eval_2, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, witt_coordinate_eval_restriction]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]

omit [Fact p.Prime] in
private theorem pderiv_witt_eval_of_not_mem (T : Finset ι) (x : WittCoordinateLift p ι Ω)
    (q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) {w : RelationTerm fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (witt_coordinate_eval_2 T x q) = witt_coordinate_eval_2 T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [witt_coordinate_eval_2, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, witt_coordinate_eval_restriction]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]

omit [DecidableEq ι] in
private theorem witt_eval_coeff_congr {S : Type} [CommRing S] [Algebra K S] {y y' : WittCoordinateLift p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K y F).coeff j = (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K y F) =
      WittVector.truncate (j + 1) (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K y' F) := by
    simp only [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

omit [DecidableEq ι] in
private theorem pderiv_theta_transform_of_lt (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : RelationTerm fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (theta_function_transform (m := m) ρ i j) = 0 := by
  classical
  set ψ : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι →ₐ[K] IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι := aeval
      fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (theta_function_transform (m := m) ρ i j) = theta_function_transform (m := m) ρ i j := by
    have e1 : ψ (theta_function_transform (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p
        (fun _ : ι => m + 1) K) (ρ i)) =
        IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K
            (fun l => WittVector.map ψ.toRingHom (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, theta_function_transform]
    refine witt_eval_coeff_congr (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : RelationTerm (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]

private theorem witt_polynomial_eval_condition [CharP K p] [Fintype ι] [Fintype (RelationTerm fun _ : ι => m + 1)]
    [DecidableEq (RelationTerm fun _ : ι => m + 1)] (h_loc_1631 : polynomial_system_condition_3)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : WittCoordinateLift p ι Ω)
    (h_mem_1411 : polynomial_coordinate_family_condition T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : RelationTerm (fun _ : ι => m + 1) =>
      eval (eval_relation_term x) (pderiv w (witt_lift_relation_polynomial T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (RelationTerm fun _ : ι => m + 1) =>
    eval (eval_relation_term x) (pderiv w (witt_lift_relation_polynomial T ρ x v)) with hM
  have h_le_3895 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (RelationTerm fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w wed_100
    simp [hM, witt_lift_relation_polynomial, wed_100, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (RelationTerm fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (theta_function_transform (m := m) ρ v.1.1 v.1.2)) := by
    intro v w wed_100
    simp only [hM, Matrix.of_apply, witt_lift_relation_polynomial, ite_eq_right wed_100]
    split_ifs with hw
    · rw [pderiv_witt_eval_of_mem T x _ hw, map_zero]
    · rw [pderiv_witt_eval_of_not_mem T x _ hw, eval_witt_coordinate_2]
  let b : (RelationTerm fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have h_loc_9611 : ∀ v : (RelationTerm fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases wed_100 : v.1.1 ∈ T
    · rw [hT v w wed_100, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w wed_100]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right wed_100, ite_eq_right hw] at hvw
          have := h_loc_9611 v; have := h_loc_9611 w
          omega
        rw [pderiv_theta_transform_of_lt ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let elimination_value : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have h_exists_166 : elimination_value.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := h_mem_1411.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, elimination_value, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v wed_100
    have h1 := h_loc_9611 v
    have h2 := h_loc_9611 v₀
    simp only [b] at wed_100
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at wed_100 ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have wed_100 : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (wed_100 v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (wed_100 v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (elimination_value.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (wed_100 v).1, ite_eq_right (wed_100 w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (wed_100 ⟨_, hvb⟩).2
      obtain rfl : j' = L := (wed_100 ⟨_, hwb⟩).2
      exact h_loc_1631 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show elimination_value.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix elimination_value from rfl,
      ← RingHom.map_det]
    exact fun h => h_exists_166 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
private theorem witt_coordinate_reduction [CharP K p] [Fintype ι] (h_loc_1631 : polynomial_system_condition_3)
    (h_loc_3740 : exists_multiplier_mem_span_of_witt_eval) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : WittCoordinateLift p ι Ω)
    (h_loc_5482 : ∀ i ∉ T, IntegralPolynomialModel.witt_congruent (m + 1) (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (ρ i)) 0)
    (h_mem_1411 : polynomial_coordinate_family_condition T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := RelationTerm fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := exists_local_multiplier_of_jacobian_ne_zero (witt_lift_relation_polynomial (m := m) T ρ x) (eval_relation_term x)
    (fun v => by
      unfold witt_lift_relation_polynomial
      split_ifs with h
      · simp
      · rw [eval_witt_coordinate_2, theta_function_transform, eval_witt_polynomial_coeff x (ρ v.1.1) v.2]
        simpa using h_loc_5482 v.1.1 h v.1.2 v.2)
    (witt_polynomial_eval_condition h_loc_1631 T ρ x h_mem_1411)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (eval_relation_term (m := m) x v) else X v
  have h_loc_5656 : ∀ q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι, σ (witt_coordinate_eval_2 T x q) =
      witt_coordinate_eval_2 T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [witt_coordinate_eval_2, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [witt_coordinate_eval_2, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have h_loc_10668 : ∀ q, eval (eval_relation_term x) (σ q) = eval (eval_relation_term x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine h_loc_3740 p m K Ω ι T x hInj G f (σ s₀) (by rwa [h_loc_10668]) ?_
  have h1 := hmul (witt_coordinate_eval_2 T x f) (by rw [eval_witt_coordinate_2, hf])
  have h2 : σ (s₀ * witt_coordinate_eval_2 T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (witt_lift_relation_polynomial (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, h_loc_5656, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold witt_lift_relation_polynomial
  split_ifs with h
  · simp [σ, h]
  · rw [h_loc_5656]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩

end Key

theorem witt_coordinate_condition_holds_1 : multivariate_condition_of_system_and_relation := by
  intro h_loc_1631 h_loc_3740 h_arg_1447 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J h_loc_5482 h_mem_1411 hInj h_loc_17045 t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with h_loc_17569
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, IntegralPolynomialModel.witt_congruent (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', IntegralPolynomialModel.witt_vector_mv_polynomial_eval, MvPolynomial.eval_map] using h_loc_5482 i hi
  have h2 : polynomial_coordinate_family_condition T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v wed_100 exists_det_difference_representation => h_mem_1411.2 v wed_100 fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact h_mem_1411.1 i hi
    · have := exists_det_difference_representation i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, IntegralPolynomialModel.witt_vector_mv_polynomial_eval] using h_loc_17045 i hi k
  obtain ⟨x', h_loc_3778, h_loc_23078⟩ := h_arg_1447 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', h_loc_3778, fun f hf => ?_⟩
  obtain ⟨s, hs, finite_place_sum_of_projective_image⟩ := witt_coordinate_reduction h_loc_1631 h_loc_3740 T ρ x h_loc_5482 h_mem_1411 hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (weighted_polynomial_ideal (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change UniformSectionFrameBounds p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [eval_witt_polynomial_coeff x' (ρ i) hj]
    have := h_loc_23078 i hi j (by omega)
    convert this using 2
    simp only [ρ', IntegralPolynomialModel.witt_vector_mv_polynomial_eval, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : UniformSectionFrameBounds p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle finite_place_sum_of_projective_image
  rw [map_mul] at hmem
  refine UniformSectionFrameBounds.cancel_nonzero_differentiable_factor ?_ hmem
  rw [constant_coeff_analytic_eval h_loc_3778]
  exact hs

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
