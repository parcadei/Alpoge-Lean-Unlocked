import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsLipschitzRemainder_M09200
import P.IndependentEvaluationCriterion_M37953

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace w_arith.Hyperbolic_1

open SmoothMap_1 MonomialExpansion_1

variable {N n : ℕ}

private lemma tangent_add (C : Cone N n) {y V W : Space_1 N} (hV : C.HomogeneousOppositeMap y V) (hW : C.HomogeneousOppositeMap y W) :
    C.HomogeneousOppositeMap y (V + W) := fun j => by rw [dotProduct_add, hV j, hW j, add_zero]

private lemma homogeneous_opposite_map_smul_1 (C : Cone N n) {y V : Space_1 N} (c : ℂ) (hV : C.HomogeneousOppositeMap y V) :
    C.HomogeneousOppositeMap y (c • V) := fun j => by rw [dotProduct_smul, hV j, smul_zero]

private lemma tangent_sub (C : Cone N n) {y V W : Space_1 N} (hV : C.HomogeneousOppositeMap y V) (hW : C.HomogeneousOppositeMap y W) :
    C.HomogeneousOppositeMap y (V - W) := fun j => by rw [dotProduct_sub, hV j, hW j, sub_zero]

private lemma homogeneous_linear_combination_1 (C : Cone N n) {y : Space_1 N} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (V : ι → Space_1 N) (hV : ∀ i, C.HomogeneousOppositeMap y (V i)) : C.HomogeneousOppositeMap y (∑ i ∈ s, c i • V i) :=
  Finset.sum_induction _ (C.HomogeneousOppositeMap y) (fun _ _ => tangent_add C) (fun j => by simp)
    fun i _ => homogeneous_opposite_map_smul_1 C (c i) (hV i)

private lemma matrix_eq_of_mul_vec_eq {A B : Matrix (Fin N) (Fin N) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma linear_independent_of_dual_derivations_1 {m : ℕ} {F L : Fin m → Space_1 N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma meromorphic_unit_matrix_mul {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → Space_1 N} (hM : IsMeromorphicUnitAtCusp M) (wed_100 : IsMeromorphicUnitAtCusp v) :
    IsMeromorphicUnitAtCusp (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine meromorphic_unit_at_cusp_pi fun k => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact meromorphic_at_cusp_sum _ fun l _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hM k) l) (meromorphic_at_cusp_apply wed_100 l)

private lemma meromorphic_unit_at_cusp_vec_mul {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → Space_1 N} (hM : IsMeromorphicUnitAtCusp M) (wed_100 : IsMeromorphicUnitAtCusp v) :
    IsMeromorphicUnitAtCusp (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine meromorphic_unit_at_cusp_pi fun k => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact meromorphic_at_cusp_sum _ fun l _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply wed_100 l) (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hM l) k)

private lemma meromorphic_unit_at_cusp_mul_entry {M M' : ℂ → Fin N → Fin N → ℂ} (hM : IsMeromorphicUnitAtCusp M) (hM' : IsMeromorphicUnitAtCusp M') :
    IsMeromorphicUnitAtCusp (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine meromorphic_unit_at_cusp_pi fun k => meromorphic_unit_at_cusp_pi fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact meromorphic_at_cusp_sum _ fun j _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hM k) j) (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hM' j) l)

private lemma exists_meromorphic_tangent_projection (h_arg_6830 : analytic_derivative_condition_93) (C : Cone N n) {X : ℂ → Space_1 N}
    (hX : IsMeromorphicUnitAtCusp X) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) :
    ∃ R : ℂ → Fin N → Fin N → ℂ, IsMeromorphicUnitAtCusp R ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ V, C.HomogeneousOppositeMap (X z) (Matrix.of (R z) *ᵥ V)) ∧
      ∀ V, C.HomogeneousOppositeMap (X z) V → Matrix.of (R z) *ᵥ V = V := by
  obtain ⟨ι, _, m, Q, hQ⟩ := exists_nonvanishing_minor_family C
  obtain ⟨g, hg, hg1⟩ := h_arg_6830 ι (fun z i => MvPolynomial.eval (X z) (m i))
    (meromorphic_unit_at_cusp_pi fun i => meromorphic_unit_at_cusp_eval hX (m i)) (by
      intro z hz h
      obtain ⟨i, hi⟩ := (hQ _ (hXC z hz)).1
      exact hi (congrFun h i))
  refine ⟨fun z k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l), ?_, ?_⟩
  · exact meromorphic_unit_at_cusp_pi fun k => meromorphic_unit_at_cusp_pi fun l =>
      meromorphic_at_cusp_sum _ fun i _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply hg i) (meromorphic_unit_at_cusp_eval hX _)
  intro z hz
  have key : ∀ V, Matrix.of (fun k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l)) *ᵥ V =
      ∑ i, g z i • (Matrix.of (fun k l => MvPolynomial.eval (X z) (Q i k l)) *ᵥ V) := by
    intro V
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨-, hT, hF⟩ := hQ _ (hXC z hz)
  refine ⟨fun V => ?_, fun V hV => ?_⟩
  · rw [key]
    exact homogeneous_linear_combination_1 C _ _ _ fun i => hT i V
  · rw [key]
    simp_rw [hF _ V hV, smul_smul, ← Finset.sum_smul]
    have h1 := hg1 z hz
    simp only [dotProduct] at h1
    rw [h1, one_smul]

theorem polynomial_measure_estimate : finiteness_hypothesis := by
  intro h_loc_18719 h_arg_6830 h_arg_12106 N n C X hX hXC
  obtain ⟨R, hR, hRT⟩ := exists_meromorphic_tangent_projection h_arg_6830 C hX hXC
  obtain ⟨a, ha, harnack_imaginary_part⟩ := h_arg_6830 (Fin N) X hX fun z hz => (hXC z hz).1
  have h_loc_732 : ∀ z ∈ closedBall (0 : ℂ) 1, C.HomogeneousOppositeMap (X z) (X z) := by
    intro z hz
    obtain ⟨V, hV⟩ := ((h_loc_18719 N n C).2.2 (X z) (hXC z hz)).2.1
    simpa using hV.2.1 0
  set P : ℂ → Fin N → Fin N → ℂ := fun z k l => R z k l - X z k * ∑ j, a z j * R z j l with h_loc_20177
  have h_mem_1051 : ∀ z V, Matrix.of (P z) *ᵥ V = Matrix.of (R z) *ᵥ V - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ V)) • X z := by
    intro z V
    ext k
    simp only [h_loc_20177, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_le_7061 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, C.HomogeneousOppositeMap (X z) (Matrix.of (P z) *ᵥ V) := fun z hz V => by
    rw [h_mem_1051]; exact tangent_sub C ((hRT z hz).1 V) (homogeneous_opposite_map_smul_1 C _ (h_loc_732 z hz))
  have h_loc_18871 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, a z ⬝ᵥ (Matrix.of (P z) *ᵥ V) = 0 := fun z hz V => by
    rw [h_mem_1051, dotProduct_sub, dotProduct_smul, harnack_imaginary_part z hz, smul_eq_mul, mul_one, sub_self]
  have h_loc_19477 : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ X z = 0 := fun z hz => by
    rw [h_mem_1051, (hRT z hz).2 _ (h_loc_732 z hz), harnack_imaginary_part z hz, one_smul, sub_self]
  have h_loc_18133 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ V) = Matrix.of (P z) *ᵥ V := fun z hz V => by
    rw [h_mem_1051 (z := z) (V := Matrix.of (P z) *ᵥ V), (hRT z hz).2 _ (h_le_7061 z hz V), h_loc_18871 z hz V, zero_smul, sub_zero]
  have h_loc_2649 : IsMeromorphicUnitAtCusp P := meromorphic_unit_at_cusp_pi fun k => meromorphic_unit_at_cusp_pi fun l => meromorphic_unit_at_cusp_sub (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hR k) l)
    (meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply hX k) (meromorphic_at_cusp_sum _ fun j _ => meromorphic_unit_at_cusp_mul (meromorphic_at_cusp_apply ha j)
      (meromorphic_at_cusp_apply (meromorphic_at_cusp_apply hR j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := h_arg_12106 N P h_loc_2649 fun z hz =>
    matrix_eq_of_mul_vec_eq fun V => by rw [← Matrix.mulVec_mulVec, h_loc_18133 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, hV⟩ := ((h_loc_18719 N n C).2.2 (X 0) (hXC 0 h0)).2.1
  obtain ⟨ℓ, hℓ⟩ := exists_dual_family_of_linear_independent _ hV.2.2
  set f : Fin n → Space_1 N := fun j => Matrix.of (P 0) *ᵥ V j with h_arg_5757
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => h_loc_18133 0 h0 (V j)
  have h_loc_2659 : ∀ j k, ℓ j.succ ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have h_loc_19596 : C.HomogeneousOppositeMap (X 0) (V k) := by simpa using hV.2.1 k.succ
    have e1 := hℓ j.succ k.succ
    have e0 := hℓ j.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_inj, Fin.succ_ne_zero, ite_false] at e1 e0
    rw [h_arg_5757]
    simp only
    rw [h_mem_1051, (hRT 0 h0).2 _ h_loc_19596, dotProduct_sub, dotProduct_smul, e0, e1, smul_zero, sub_zero]
  set B : ℂ → Fin n → Space_1 N := fun z j => Matrix.of (U z) *ᵥ f j with h_arg_4920
  set L : ℂ → Fin (n + 1) → Space_1 N := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j.succ ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with h_loc_21268
  have h_le_5717 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [h_arg_4920]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have h_loc_19247 : ∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (Fin.cons (X z) (B z)) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space_1 N) b = if a = b then 1 else 0 := by
    intro z hz
    have h_le_5528 : ∀ j, C.HomogeneousOppositeMap (X z) (B z j) := fun j => by rw [h_le_5717 z hz j]; exact h_le_7061 z hz _
    have h_loc_16134 : ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space_1 N) b = if a = b then 1 else 0 := by
      intro b c
      refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) c
      · simp only [h_loc_21268, Fin.cons_zero, ite_true]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_loc_732 z hz), harnack_imaginary_part z hz]
      · simp only [h_loc_21268, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_le_5528 k), h_le_5717 z hz k, h_loc_18871 z hz]
      · simp only [h_loc_21268, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, h_loc_19477 z hz, Matrix.mulVec_zero, dotProduct_zero]
      · simp only [h_loc_21268, Fin.cons_succ, Fin.succ_inj]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← h_le_5717 z hz k, h_arg_4920]
        simp only
        rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, h_loc_2659]
    refine ⟨⟨hXC z hz, fun b => ?_, linear_independent_of_dual_derivations_1 h_loc_16134⟩, h_loc_16134⟩
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa using h_loc_732 z hz
    · simpa using h_le_5528 j
  have h_loc_13058 : IsMeromorphicUnitAtCusp B := meromorphic_unit_at_cusp_pi fun j => meromorphic_unit_matrix_mul hU (meromorphic_unit_at_cusp_const (f j))
  have h_loc_14344 : IsMeromorphicUnitAtCusp L := by
    refine meromorphic_unit_at_cusp_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [h_loc_21268] using meromorphic_unit_at_cusp_vec_mul hR ha
    · have h := meromorphic_unit_at_cusp_vec_mul (meromorphic_unit_at_cusp_mul_entry hW h_loc_2649) (meromorphic_unit_at_cusp_const (E := Space_1 N) (ℓ j.succ))
      simp only [h_loc_21268, Fin.cons_succ]
      exact h
  obtain ⟨T1, pol_110⟩ := exists_uniform_radial_growth_bound hX
  obtain ⟨adjoint_translation_formula, polynomial_relation_iff⟩ := exists_uniform_radial_growth_bound h_loc_13058
  obtain ⟨AdjointGeneratingTriple, combined_bound_eq⟩ := exists_uniform_radial_growth_bound h_loc_14344
  refine ⟨max (max T1 adjoint_translation_formula) AdjointGeneratingTriple, fun r hr => ⟨fun z => B (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h_ne_zero_640 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact h_loc_19247 _ h_ne_zero_640
  · exact growth_bound_mono (pol_110 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact growth_bound_mono (polynomial_relation_iff r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact growth_bound_mono (combined_bound_eq r hr) (le_max_right _ _)

end w_arith.Hyperbolic_1
