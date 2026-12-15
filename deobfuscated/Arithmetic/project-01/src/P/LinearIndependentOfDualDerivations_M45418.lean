import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.ExistsLipschitzRemainder_M09200
import P.IndependentEvaluationCriterion_M37953
import P.MatrixRelationOfMemSpan_M16895
import P.ExistsSpanningFamily_M14221

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace w_arith.Hyperbolic_1.Log_1

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.SmoothMap_1 w_arith.Hyperbolic_1.MonomialExpansion_1 ComplexMatrixSpan IndependentColumns_1

variable {N n : ℕ}

private lemma evaluated_vector_mem_row_span (C : Pair N n) (y : Space_1 N) (c : Space_1 C.R) :
    coordinate_representation_binop C.value y c ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, by ext l; simp [coordinate_representation_binop]⟩

private lemma euler_eval_mem_span (C : Pair N n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    (fun a => MvPolynomial.eval y (C.euler a)) ∈
      Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) := by
  obtain ⟨c, -, hc⟩ := (C.fibre y hy).2.2.2.1
  rw [← hc]
  exact evaluated_vector_mem_row_span C y c

private lemma euler_eval_ne_zero (C : Pair N n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    (fun a => MvPolynomial.eval y (C.euler a)) ≠ 0 := by
  intro h0
  obtain ⟨c, hf, hc⟩ := (C.fibre y hy).2.2.2.1
  have := (C.fibre y hy).2.2.1 c (hc.trans h0)
  exact hy.1 (hf.symm.trans this)

private lemma meromorphic_unit_at_cusp_prod {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, IsMeromorphicUnitAtCusp (f i)) :
    IsMeromorphicUnitAtCusp (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using meromorphic_unit_at_cusp_const (1 : ℂ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact meromorphic_unit_at_cusp_mul (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma meromorphic_unit_at_cusp_det {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (hM : ∀ i j, IsMeromorphicUnitAtCusp fun z => M z i j) :
    IsMeromorphicUnitAtCusp fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact meromorphic_at_cusp_sum _ fun σ _ => meromorphic_unit_at_cusp_mul (meromorphic_unit_at_cusp_const _) (meromorphic_unit_at_cusp_prod _ fun i _ => hM _ _)

private lemma evaluation_span_dimension (C : Pair N n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l))) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma eval_linear_combination_2 (C : Pair N n) (y : Space_1 N) (c : Space_1 C.R) :
    coordinate_representation_binop C.value y c = ∑ i, c i • fun l => MvPolynomial.eval y (C.value i l) := by
  ext l; simp [coordinate_representation_binop]

private lemma exists_meromorphic_spanning_section (h_arg_6830 : analytic_derivative_condition_93) (C : Pair N n) {X : ℂ → Space_1 N} (hX : IsMeromorphicUnitAtCusp X)
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) :
    ∃ S : ℂ → Fin C.R → Fin C.P → ℂ, IsMeromorphicUnitAtCusp S ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ∀ w ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)),
        coordinate_representation_binop C.value (X z) (Matrix.of (S z) *ᵥ w) = w := by
  classical
  set V : ℂ → Fin C.R → Space_1 C.P := fun z i l => MvPolynomial.eval (X z) (C.value i l) with h_arg_13208
  have h_ne_131 : ∀ i l, IsMeromorphicUnitAtCusp fun z => V z i l := fun i l => meromorphic_unit_at_cusp_eval hX _
  set norm_sq_mul_pow_le_sum_of_squares : (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ → Fin (n + 1) → Space_1 C.P → ℂ :=
    fun p z a w => (augmented_minor_matrix (fun a' => V z (p.1 (a.succAbove a'))) p.2 w).det with noe_100
  have h_loc_1770 : ∀ p a w, IsMeromorphicUnitAtCusp fun z => norm_sq_mul_pow_le_sum_of_squares p z a w := by
    intro p a w
    refine meromorphic_unit_at_cusp_det fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [augmented_minor_matrix] using meromorphic_unit_at_cusp_const (w (p.2 j))
    · simpa [augmented_minor_matrix] using h_ne_131 (p.1 (a.succAbove i)) (p.2 j)
  set m : ℂ → (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ :=
    fun z p => (Matrix.of fun a b => V z (p.1 a) (p.2 b)).det with hm
  have hmt : IsMeromorphicUnitAtCusp m := meromorphic_unit_at_cusp_pi fun p => meromorphic_unit_at_cusp_det fun a b => h_ne_131 _ _
  obtain ⟨g, hg, hg1⟩ := h_arg_6830 _ m hmt fun z hz h => by
    obtain ⟨p, hp⟩ := exists_nonzero_minor_1 (V z) (evaluation_span_dimension C (hXC z hz))
    exact hp (congrFun h p)
  refine ⟨fun z i k => ∑ p, g z p * ∑ a : Fin (n + 1), (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) *
    norm_sq_mul_pow_le_sum_of_squares p z a (Pi.single k 1), ?_, ?_⟩
  · exact meromorphic_unit_at_cusp_pi fun i => meromorphic_unit_at_cusp_pi fun k => meromorphic_at_cusp_sum _ fun p _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply hg p)
      (meromorphic_at_cusp_sum _ fun a _ => meromorphic_unit_at_cusp_mul (meromorphic_unit_at_cusp_const _) (h_loc_1770 p a _))
  intro z hz w hw
  obtain ⟨s, hs⟩ := exists_spanning_family _ (evaluation_span_dimension C (hXC z hz))
  have key : ∀ p, m z p • w = ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * norm_sq_mul_pow_le_sum_of_squares p z a w) • V z (p.1 a) := fun p =>
    matrix_relation_of_mem_span (fun a => V z (p.1 a)) p.2 s w
      (fun a => hs ▸ Submodule.subset_span ⟨p.1 a, rfl⟩) (hs ▸ hw)
  have coefficient_linear_map_3 : ∀ p a, norm_sq_mul_pow_le_sum_of_squares p z a w = ∑ k, w k * norm_sq_mul_pow_le_sum_of_squares p z a (Pi.single k 1) := fun p a => by
    simp only [noe_100]
    rw [det_augmented_minor_eq_dot_product]
    rfl
  have hS : coordinate_representation_binop C.value (X z) (Matrix.of (fun i k => ∑ p, g z p * ∑ a : Fin (n + 1),
      (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) * norm_sq_mul_pow_le_sum_of_squares p z a (Pi.single k 1)) *ᵥ w) =
      ∑ p, g z p • ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * norm_sq_mul_pow_le_sum_of_squares p z a w) • V z (p.1 a) := by
    rw [eval_linear_combination_2]
    ext l
    simp only [coefficient_linear_map_3, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [h_arg_13208]
    ring
  rw [hS]
  simp_rw [← key, smul_smul, ← Finset.sum_smul]
  have := hg1 z hz
  simp only [dotProduct] at this
  rw [this, one_smul]

private lemma linear_independent_of_dual_derivations_1 {m P : ℕ} {F L : Fin m → Space_1 P}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma matrix_eq_of_mul_vec_eq {P : ℕ} {A B : Matrix (Fin P) (Fin P) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma meromorphic_unit_matrix_mul {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → Space_1 k} (hM : IsMeromorphicUnitAtCusp M)
    (wed_100 : IsMeromorphicUnitAtCusp v) : IsMeromorphicUnitAtCusp (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine meromorphic_unit_at_cusp_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact meromorphic_at_cusp_sum _ fun l _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hM i) l) (meromorphic_at_cusp_apply wed_100 l)

private lemma meromorphic_unit_at_cusp_vec_mul {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → Space_1 m} (hM : IsMeromorphicUnitAtCusp M)
    (wed_100 : IsMeromorphicUnitAtCusp v) : IsMeromorphicUnitAtCusp (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine meromorphic_unit_at_cusp_pi fun i => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact meromorphic_at_cusp_sum _ fun l _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply wed_100 l) (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hM l) i)

private lemma meromorphic_unit_at_cusp_mul_entry {P : ℕ} {M M' : ℂ → Fin P → Fin P → ℂ} (hM : IsMeromorphicUnitAtCusp M) (hM' : IsMeromorphicUnitAtCusp M') :
    IsMeromorphicUnitAtCusp (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine meromorphic_unit_at_cusp_pi fun k => meromorphic_unit_at_cusp_pi fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact meromorphic_at_cusp_sum _ fun j _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hM k) j) (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hM' j) l)

theorem core_bound_condition_holds : disc_family_control_of_analytic_extension := by
  intro h_arg_6830 h_arg_12106 N n C X hX hXC
  set vanishing_order_transform : ℂ → Submodule ℂ (Space_1 C.P) := fun z =>
    Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)) with h_loc_14994
  obtain ⟨S, hS, h_mem_603⟩ := exists_meromorphic_spanning_section h_arg_6830 C hX hXC
  set e : ℂ → Space_1 C.P := fun z l => MvPolynomial.eval (X z) (C.euler l) with h_arg_11472
  have he : IsMeromorphicUnitAtCusp e := meromorphic_unit_at_cusp_pi fun l => meromorphic_unit_at_cusp_eval hX _
  have h_le_6316 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ vanishing_order_transform z := fun z hz => euler_eval_mem_span C (hXC z hz)
  obtain ⟨a, ha, harnack_imaginary_part⟩ := h_arg_6830 (Fin C.P) e he fun z hz => euler_eval_ne_zero C (hXC z hz)
  set R : ℂ → Fin C.P → Fin C.P → ℂ := fun z l k => ∑ i, MvPolynomial.eval (X z) (C.value i l) * S z i k
    with h_loc_18331
  have h_loc_16840 : ∀ z w, Matrix.of (R z) *ᵥ w = coordinate_representation_binop C.value (X z) (Matrix.of (S z) *ᵥ w) := by
    intro z w
    ext l
    simp only [h_loc_18331, coordinate_representation_binop, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_loc_15821 : IsMeromorphicUnitAtCusp R := meromorphic_unit_at_cusp_pi fun l => meromorphic_unit_at_cusp_pi fun k =>
    meromorphic_at_cusp_sum _ fun i _ => meromorphic_unit_at_cusp_mul (meromorphic_unit_at_cusp_eval hX _) (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hS i) k)
  have hRT : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w, Matrix.of (R z) *ᵥ w ∈ vanishing_order_transform z) ∧
      ∀ w ∈ vanishing_order_transform z, Matrix.of (R z) *ᵥ w = w := fun z hz =>
    ⟨fun w => by rw [h_loc_16840]; exact evaluated_vector_mem_row_span C _ _, fun w hw => by rw [h_loc_16840]; exact h_mem_603 z hz w hw⟩
  set P : ℂ → Fin C.P → Fin C.P → ℂ := fun z k l => R z k l - e z k * ∑ j, a z j * R z j l with h_loc_20177
  have h_mem_1051 : ∀ z w, Matrix.of (P z) *ᵥ w = Matrix.of (R z) *ᵥ w - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ w)) • e z := by
    intro z w
    ext k
    simp only [h_loc_20177, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_le_7061 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, Matrix.of (P z) *ᵥ w ∈ vanishing_order_transform z := fun z hz w => by
    rw [h_mem_1051]; exact Submodule.sub_mem _ ((hRT z hz).1 w) (Submodule.smul_mem _ _ (h_le_6316 z hz))
  have h_loc_18871 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, a z ⬝ᵥ (Matrix.of (P z) *ᵥ w) = 0 := fun z hz w => by
    rw [h_mem_1051, dotProduct_sub, dotProduct_smul, harnack_imaginary_part z hz, smul_eq_mul, mul_one, sub_self]
  have hPe : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ e z = 0 := fun z hz => by
    rw [h_mem_1051, (hRT z hz).2 _ (h_le_6316 z hz), harnack_imaginary_part z hz, one_smul, sub_self]
  have h_loc_18133 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ w) = Matrix.of (P z) *ᵥ w := fun z hz w => by
    rw [h_mem_1051 (z := z) (w := Matrix.of (P z) *ᵥ w), (hRT z hz).2 _ (h_le_7061 z hz w), h_loc_18871 z hz w, zero_smul, sub_zero]
  have h_loc_2649 : IsMeromorphicUnitAtCusp P := meromorphic_unit_at_cusp_pi fun k => meromorphic_unit_at_cusp_pi fun l => meromorphic_unit_at_cusp_sub (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply h_loc_15821 k) l)
    (meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply he k) (meromorphic_at_cusp_sum _ fun j _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply ha j)
      (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply h_loc_15821 j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := h_arg_12106 C.P P h_loc_2649 fun z hz =>
    matrix_eq_of_mul_vec_eq fun w => by rw [← Matrix.mulVec_mulVec, h_loc_18133 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨f, h_linIndep_32, h_mem_1994⟩ := exists_independent_orthogonal_family (vanishing_order_transform 0) (evaluation_span_dimension C (hXC 0 h0)) (a 0) (e 0)
    (h_le_6316 0 h0) (harnack_imaginary_part 0 h0)
  obtain ⟨ℓ, hℓ⟩ := exists_dual_family_of_linear_independent f h_linIndep_32
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => by
    rw [h_mem_1051, (hRT 0 h0).2 _ (h_mem_1994 j).1, (h_mem_1994 j).2, zero_smul, sub_zero]
  set B : ℂ → Fin n → Space_1 C.P := fun z j => Matrix.of (U z) *ᵥ f j with h_arg_4920
  set L : ℂ → Fin (n + 1) → Space_1 C.P := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with h_loc_21268
  set c : ℂ → Fin n → Space_1 C.R := fun z j => Matrix.of (S z) *ᵥ B z j with h_arg_12545
  have h_le_5717 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [h_arg_4920]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have h_mem_1894 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j ∈ vanishing_order_transform z := fun z hz j => by
    rw [h_le_5717 z hz j]; exact h_le_7061 z hz _
  have h_loc_7336 : ∀ z ∈ closedBall (0 : ℂ) 1, C.specialization_at_marked_point (X z) (c z) = Fin.cons (e z) (B z) := by
    intro z hz
    refine funext fun b => Fin.cases ?_ (fun j => ?_) b
    · rfl
    · simp only [Pair.specialization_at_marked_point, Fin.cons_succ, h_arg_12545]
      rw [h_mem_603 z hz _ (h_mem_1894 z hz j)]
  have h_loc_16134 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ b d,
      L z b ⬝ᵥ C.specialization_at_marked_point (X z) (c z) d = if b = d then 1 else 0 := by
    intro z hz b d
    rw [h_loc_7336 z hz]
    refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) d
    · simp only [h_loc_21268, Fin.cons_zero, ite_true]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_le_6316 z hz), harnack_imaginary_part z hz]
    · simp only [h_loc_21268, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_mem_1894 z hz k), h_le_5717 z hz k, h_loc_18871 z hz]
    · simp only [h_loc_21268, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPe z hz, Matrix.mulVec_zero, dotProduct_zero]
    · simp only [h_loc_21268, Fin.cons_succ, Fin.succ_inj]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← h_le_5717 z hz k, h_arg_4920]
      simp only
      rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hℓ]
  have h_loc_13058 : IsMeromorphicUnitAtCusp B := meromorphic_unit_at_cusp_pi fun j => meromorphic_unit_matrix_mul hU (meromorphic_unit_at_cusp_const (f j))
  have h_loc_3668 : IsMeromorphicUnitAtCusp c := meromorphic_unit_at_cusp_pi fun j => meromorphic_unit_matrix_mul hS (meromorphic_at_cusp_apply h_loc_13058 j)
  have h_loc_14344 : IsMeromorphicUnitAtCusp L := by
    refine meromorphic_unit_at_cusp_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [h_loc_21268] using meromorphic_unit_at_cusp_vec_mul h_loc_15821 ha
    · have h := meromorphic_unit_at_cusp_vec_mul (meromorphic_unit_at_cusp_mul_entry hW h_loc_2649) (meromorphic_unit_at_cusp_const (E := Space_1 C.P) (ℓ j))
      simp only [h_loc_21268, Fin.cons_succ]
      exact h
  obtain ⟨T1, pol_110⟩ := exists_uniform_radial_growth_bound hX
  obtain ⟨adjoint_translation_formula, polynomial_relation_iff⟩ := exists_uniform_radial_growth_bound h_loc_3668
  obtain ⟨AdjointGeneratingTriple, combined_bound_eq⟩ := exists_uniform_radial_growth_bound h_loc_14344
  refine ⟨max (max T1 adjoint_translation_formula) AdjointGeneratingTriple, fun r hr => ⟨fun z => c (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h_ne_zero_640 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact ⟨hXC _ h_ne_zero_640, h_loc_16134 _ h_ne_zero_640⟩
  · exact growth_bound_mono (pol_110 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact growth_bound_mono (polynomial_relation_iff r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact growth_bound_mono (combined_bound_eq r hr) (le_max_right _ _)

end w_arith.Hyperbolic_1.Log_1
