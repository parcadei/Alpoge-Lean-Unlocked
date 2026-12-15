import P.EquivariantDomainMap_M94474
import P.EventuallyBoundedFamilyRelationOfMemAd_M53712
import P.ExistsUniformResidueBound_M58449
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open holds_after_finite_extension.NaturalScalarFamilyCondition (wei_121 local_polynomial mem_of_coordinate_extension shift complex_structure_negative_projection complex_structure_mul_projection negative_eigenvector_fixed_by_projection mem_homogeneous_system_of_mem_domain pm_mul_vec_apply projection_mul_vec_formula)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n n' : ℕ} (c : WeightedAutomorphyFactor μ n) {y : complex_coordinate_condition D.n ℝ} {x : complex_coordinate_condition D.n ℂ}

theorem bracket_neg_imaginary_eigenvectors_eq_zero (h : y ∈ D.X) {u z : complex_coordinate_condition D.n ℂ} (a : D.complex_structure_intertwine y *ᵥ u = -I • u) (b : D.complex_structure_intertwine y *ᵥ z = -I • z) : ad D.L ℂ u *ᵥ z = 0 :=
  wei_121 (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) local_polynomial (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain h)) (shift a) b
theorem period_column_neg_imaginary_eigenvector (p : Fin K.N) : D.complex_structure_intertwine D.y₀ *ᵥ K.Bᵀ p = -I • K.Bᵀ p := by
  have := holds_after_finite_extension.AnalyticContinuation_1.complex_structure_basis_mul_vec K.toHomogeneousConePresentation (Pi.single p 1)
  rwa [mulVec_single_one] at this
theorem exists_simultaneous_valuation_witness (s : Fin K.N → μ.M) (a : μ.M) :
    ∑ p, s p * μ.ξ (K.Bᵀ p) a = ∑ i, (∑ p, s p * μ.ξ (K.Bᵀ p) (c.t i)) * c.δ i a := by
  simp only [c.ch _ a, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
theorem coordinate_change_expansion (c' : WeightedAutomorphyFactor μ n') (j : Fin n') (a : μ.M) : c'.δ j a = ∑ i, c'.δ j (c.t i) * c.δ i a := by
  rw [c'.sp j a, exists_simultaneous_valuation_witness c]
  simp only [← c'.sp]
theorem coordinate_derivations_commute_3 (i j : Fin n) (a : μ.M) : c.δ i (c.δ j a) = c.δ j (c.δ i a) := by
  have e : ∀ i j a, c.δ i (c.δ j a) = ∑ p, c.δ i (c.δ j (μ.v p)) * μ.ξ (K.Bᵀ p) a +
      ∑ p, ∑ q, c.δ j (μ.v p) * c.δ i (μ.v q) * μ.ξ (K.Bᵀ q) (μ.ξ (K.Bᵀ p) a) := fun i j a => by
    rw [c.sp j a, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, c.sp i (μ.ξ _ _), smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm]
    simp only [mul_assoc]
  have k : ∀ a, c.δ i (c.δ j a) - c.δ j (c.δ i a) =
      ∑ p, (c.δ i (c.δ j (μ.v p)) - c.δ j (c.δ i (μ.v p))) * μ.ξ (K.Bᵀ p) a := fun a => by
    rw [e i j a, e j i a, sum_comm]
    simp only [sub_mul, sum_sub_distrib]
    refine (congrArg (_ + · - _) (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_)).trans (add_sub_add_right_eq_sub _ _ _)
    have := μ.exists_integral_commutator_expansion (K.Bᵀ p) (K.Bᵀ q) a
    rw [bracket_neg_imaginary_eigenvectors_eq_zero analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (period_column_neg_imaginary_eigenvector p) (period_column_neg_imaginary_eigenvector q), map_zero, Derivation.zero_apply, neg_zero, sub_eq_zero] at this
    rw [this, mul_comm (c.δ j _)]
  rw [← sub_eq_zero, k, exists_simultaneous_valuation_witness c]
  simp [← k, c.dt, apply_ite (c.δ _)]

theorem differential_span_of_derivation_stability : absolute_value_bound_statement := fun D K μ n c => ⟨coordinate_derivations_commute_3 c, fun n' c' B h k => by
  have cont_diff_at_smul_fderiv_apply : ∀ {k} {b r}, b ∈ B → r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} →
      b • r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} := fun p q => Submodule.smul_mem _ (⟨_, p⟩ : B) q
  have mem_span_bounded_kernel_vectors : ∀ i (b : μ.M) (r : complex_coordinate_condition D.n μ.M), c.δ i ∘ (b • r) = b • c.δ i ∘ r + c.δ i b • r := fun i b r =>
    funext fun l => by simp [mul_comm]
  have up : ∀ k i, ∀ r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a},
      c.δ i ∘ r ∈ Submodule.span B {r | ∃ u a, u.length < k + 1 ∧ r = c.row u a} := fun k i r m => by
    induction m using Submodule.span_induction with
    | mem r a => obtain ⟨u, a, p, rfl⟩ := a; exact Submodule.subset_span ⟨i :: u, a, Nat.succ_lt_succ p, rfl⟩
    | zero => exact (congrArg (· ∈ _) (funext fun l => map_zero (c.δ i))).mpr (zero_mem _)
    | add r r' _ _ a b => exact (congrArg (· ∈ _) (funext fun l => map_add (c.δ i) _ _)).mpr (add_mem a b)
    | smul b r m a => exact (congrArg (· ∈ _) (mem_span_bounded_kernel_vectors i b r)).mpr (add_mem (cont_diff_at_smul_fderiv_apply b.2 a) (cont_diff_at_smul_fderiv_apply ((h i).1 _ b.2)
        (Submodule.span_mono (by rintro _ ⟨u, a, p, e⟩; exact ⟨u, a, p.trans k.lt_succ_self, e⟩) m)))
  induction k with
  | zero => exact fun w b => (congrArg (· ∈ _) (funext fun l => by simp [WeightedAutomorphyFactor.row, c.ch _ (c'.t b), mul_comm])).mpr (zero_mem _)
  | succ k ih =>
    intro w b
    refine (congrArg (· ∈ _) (funext fun l => ?_)).mpr (sum_mem (t := univ) fun i _ => cont_diff_at_smul_fderiv_apply ((h i).2 (w 0)).2 (add_mem
      (up k i _ (ih (fun j => w j.succ) b)) (sum_mem (t := univ) fun u : Fin k → Fin n => fun _ => sum_mem (t := univ) fun a _ =>
        cont_diff_at_smul_fderiv_apply ((h i).1 _ (B.mul_mem (B.prod_mem (t := univ) fun j _ => ((h (u j)).2 (w j.succ)).2) ((h a).2 b).1))
          (Submodule.subset_span ⟨List.ofFn u, a, by simp, rfl⟩))))
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, List.ofFn_succ, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply, show c'.row (_ :: _) b l = c'.δ (w 0) (c'.row _ b l) from rfl, coordinate_change_expansion c c', ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_sub, map_sum, smul_eq_mul,
      show ∀ u a, c.row (i :: u) a l = c.δ i (c.row u a l) from fun _ _ => rfl, fun x u a => (c.δ i).leibniz x (c.row u a l)]
    rw [sub_add, mul_sub, ← sum_sub_distrib, mul_sum]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a _ => by ring⟩

variable (μ y) in
def IntegralMatrixHypotheses (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
section
variable (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem IntegralMatrixHypotheses.add (h : IntegralMatrixHypotheses μ y a z) (h' : IntegralMatrixHypotheses μ y a' z') : IntegralMatrixHypotheses μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem IntegralMatrixHypotheses.mul (h : IntegralMatrixHypotheses μ y a z) (h' : IntegralMatrixHypotheses μ y a' z') : IntegralMatrixHypotheses μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem IntegralMatrixHypotheses.const (z : ℂ) : IntegralMatrixHypotheses μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion : IntegralMatrixHypotheses μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ IntegralMatrixHypotheses.const hy 0
theorem IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer : IntegralMatrixHypotheses μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ IntegralMatrixHypotheses.const hy 1
theorem IntegralMatrixHypotheses.smul (s : ℂ) (h : IntegralMatrixHypotheses μ y a z) : IntegralMatrixHypotheses μ y (s • a) (s * z) := Algebra.smul_def s a ▸ (IntegralMatrixHypotheses.const hy s).mul hy h
theorem IntegralMatrixHypotheses.exi_106 (h : IntegralMatrixHypotheses μ y a z) : IntegralMatrixHypotheses μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem IntegralMatrixHypotheses.pol_100 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, IntegralMatrixHypotheses μ y (a i) (z i)) (s : Finset ι) :
    IntegralMatrixHypotheses μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy
  | cons i s m ih => rw [sum_cons, sum_cons]; exact (h i).add hy ih
theorem IntegralMatrixHypotheses.witt_filtration_finset_prod {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, IntegralMatrixHypotheses μ y (a i) (z i)) (s : Finset ι) :
    IntegralMatrixHypotheses μ y (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer hy
  | cons i s m ih => rw [prod_cons, prod_cons]; exact (h i).mul hy ih
theorem IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero {ι : Type} [Fintype ι] {a b : ι → μ.M} (h : ∀ i, a i ∈ μ.O y ∧ IntegralMatrixHypotheses μ y (b i) 0) : IntegralMatrixHypotheses μ y (∑ i, a i * b i) 0 := by
  simpa using IntegralMatrixHypotheses.pol_100 hy (fun i => IntegralMatrixHypotheses.mul hy ⟨(h i).1, rfl⟩ (h i).2) univ
theorem orbit_stable_under_action (h : a ∈ μ.O y) (x : complex_coordinate_condition D.n ℂ) : μ.ξ x a ∈ μ.O y := ((μ.hom y hy).2.2.2 a h).2.1 x
theorem transformed_coordinate_hypotheses (x : complex_coordinate_condition D.n ℂ) (p : Fin K.N) : IntegralMatrixHypotheses μ y (μ.ξ x (μ.v p)) ((K.A *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x) p) := by
  have mv : ∀ {ι κ : Type} [Fintype κ] {S : Matrix ι κ μ.M} {S' : Matrix ι κ ℂ} {u u'}, (∀ i j, IntegralMatrixHypotheses μ y (S i j) (S' i j)) →
      (∀ j, IntegralMatrixHypotheses μ y (u j) (u' j)) → ∀ i, IntegralMatrixHypotheses μ y ((S *ᵥ u) i) ((S' *ᵥ u') i) := fun h h' i =>
    IntegralMatrixHypotheses.pol_100 hy (fun j => (h i j).mul hy (h' j)) univ
  have Z : ∀ i j, IntegralMatrixHypotheses μ y (ad D.L μ.M (K.B.map (algebraMap ℂ μ.M) *ᵥ μ.v) i j) (ad D.L ℂ (D.co D.y₀ y) i j) := fun i j => by
    rw [← (K.bij.2 y hy).2.2, ad, ad, Matrix.sum_apply, Matrix.sum_apply]
    exact IntegralMatrixHypotheses.pol_100 hy (fun k => (mv (fun i j => IntegralMatrixHypotheses.const hy (K.B i j)) (μ.hom y hy).2.1 k).mul hy
      ((congrArg (IntegralMatrixHypotheses μ y · _) (map_intCast (algebraMap ℂ μ.M) (D.L.c k i j))).mp (IntegralMatrixHypotheses.const hy _))) univ
  have complex_of_rooted_direction_system := fun j => IntegralMatrixHypotheses.const (μ := μ) hy (x j)
  rw [congrFun (μ.definable_exists_coordinates x) p, IsHypersurfacePresentation.e2, ad_neg_2, neg_sq, sub_eq_add_neg]
  simp only [add_mulVec, one_mulVec, neg_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  exact mv (fun i j => IntegralMatrixHypotheses.const hy (K.A i j)) (fun j => ((complex_of_rooted_direction_system j).add hy ((mv Z complex_of_rooted_direction_system j).exi_106 hy)).add hy
    (IntegralMatrixHypotheses.mul hy (by simpa only [map_inv₀, map_ofNat] using IntegralMatrixHypotheses.const (μ := μ) hy 2⁻¹) (mv Z (mv Z complex_of_rooted_direction_system) j))) p
end

theorem coefficient_linear_combination (w : List (Fin n)) (b : Fin n) (x : complex_coordinate_condition D.n ℂ) :
    c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = w.foldr (c.δ · ·) (μ.ξ x (c.t b)) := by
  induction w with
  | nil =>
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    exact (sum_congr rfl fun k _ => by rw [map_smul, Derivation.smul_apply, Algebra.smul_def, mul_comm]; rfl).trans
      (deriv_eq_sum_of_weighted_sum _ _ _).symm
  | cons i w ih =>
    rw [List.foldr_cons, ← ih, dotProduct, dotProduct, map_sum]
    exact sum_congr rfl fun k _ => by simp [WeightedAutomorphyFactor.row, mul_comm]
variable {c}
theorem iterated_derivation_mem_local_ring (r : c.EquivariantDomainMap y) (w : List (Fin n)) {a : μ.M} (h : a ∈ μ.O y) : w.foldr (c.δ · ·) a ∈ μ.O y := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (r.2 i).2 _ ih
theorem matrix_action_apply_mem (r : c.EquivariantDomainMap y) (w : List (Fin n)) (b : Fin n) (k : Fin D.n) : c.row w b k ∈ μ.O y :=
  iterated_derivation_mem_local_ring r w (orbit_stable_under_action r.1 (r.2 b).1 _)
theorem integral_matrix_fold (r : c.EquivariantDomainMap y) (w : List (Fin n)) (b : Fin n) (x : complex_coordinate_condition D.n ℂ) :
    IntegralMatrixHypotheses μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) ((μ.val y ∘ c.row w b) ⬝ᵥ x) :=
  coefficient_linear_combination c w b x ▸ IntegralMatrixHypotheses.pol_100 r.1 (fun k => IntegralMatrixHypotheses.mul r.1 ⟨matrix_action_apply_mem r w b k, rfl⟩ (IntegralMatrixHypotheses.const r.1 (x k))) univ
theorem jet_relation_iff_iterated_derivatives (r : c.EquivariantDomainMap y) {k : ℕ} : c.complex_coordinate_relation_1 y k x ↔ ∀ (w : List (Fin n)) b, w.length ≤ k →
    IntegralMatrixHypotheses μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) 0 :=
  forall₃_congr fun w b _ => ⟨fun e => e ▸ integral_matrix_fold r w b x, fun e => (integral_matrix_fold r w b x).2.symm.trans e.2⟩

variable (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13)
include ch weighted_projectors_mul_inverse
theorem coordinate_transform_identity (hy : y ∈ D.X) : D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := by
  have m := analytic_on_complex_ball.P.annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy
  have i := mul_nonsing_inv _ m.u
  have p := (((ch D).1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).2 y hy).1
  rw [← inv_eq_left_inv (holds_after_finite_extension.NaturalScalarFamilyCondition.e_neg_mul_of_eigenvector D.mem (p ▸ complex_structure_negative_projection D.mem _))]
  have k : ∀ u z, holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ne_zero D (analytic_on_complex_ball.P.E D y *ᵥ u) z = holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ne_zero D u ((analytic_on_complex_ball.P.E D y)⁻¹ *ᵥ z) := fun u z => by
    conv_lhs => rw [← one_mulVec z, ← i, ← mulVec_mulVec, holds_after_finite_extension.AnalyticContinuation_1.pairing_matrix_transform, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).1.2 i]
    exact (toBilin'_apply' _ _ _).symm
  have nd : ∀ z, (∀ u, holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ne_zero D u z = 0) → z = 0 := fun z h => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (funext fun j =>
    (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (h _)))
  refine ⟨fun h => nd _ fun u => ?_, fun h => nd _ fun u => ?_⟩
  · rw [holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, ← mul_nonsing_inv_cancel_left _ (D.exi_101 y) m.u, ← m.b, ← mulVec_mulVec, k, ← mulVec_mulVec,
      ← holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, h, map_zero]
  · rw [holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, ← k, mulVec_mulVec, ← m.a, ← mulVec_mulVec, ← holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, h, map_zero]
theorem exists_computable_phase_bound (hy : y ∈ D.X) : (∀ a ∈ μ.O y, IntegralMatrixHypotheses μ y (μ.ξ x a) 0) ↔ D.pm y *ᵥ x = 0 := by
  rw [← coordinate_transform_identity ch weighted_projectors_mul_inverse hy, ← K.norm_bound_operator_action.2, ← mulVec_mulVec]
  refine ⟨fun h => by rw [funext fun p => (transformed_coordinate_hypotheses hy x p).2.symm.trans (h _ ((μ.hom y hy).2.1 p).1).2]; exact mulVec_zero _,
    fun h a m => ?_⟩
  have := K.op.2.2.2.1 (h.trans (mulVec_zero _).symm)
  rw [μ.ch]
  simpa only [mul_comm] using IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun p => ⟨orbit_stable_under_action hy m (K.Bᵀ p), (congrArg (IntegralMatrixHypotheses μ y _) (congrFun this p)).mp (transformed_coordinate_hypotheses hy x p)⟩
theorem admissible_vector_of_annihilation (sp : polynomial_relation_condition_16) (hy : y ∈ D.X) (h : ∀ z, D.complex_structure_intertwine y *ᵥ z = -I • z → D.pm y *ᵥ D.e2 z *ᵥ x = 0) : is_admissible_complex_vector D x :=
  sp D x (.inl fun y' m => (coordinate_transform_identity (D := analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy) ch weighted_projectors_mul_inverse ((analytic_on_complex_ball.P.rebase_carrier hy).ge m)).1 (h _ (by
    change D.complex_structure_intertwine y *ᵥ -D.co y y' = -I • -D.co y y'
    rw [← (((ch D).1 _ hy).2 y' m).1, mulVec_neg, smul_neg]; exact congrArg _ (complex_structure_negative_projection (mem_homogeneous_system_of_mem_domain hy) _))))

theorem exists_glued_residue_data (sp : polynomial_relation_condition_16) : dedekind_ideal_property := fun D K μ n c => by
  have exists_integral_regular_representation : ∀ x y, D.complex_structure_intertwine y *ᵥ x = 0 → D.pm y *ᵥ x = 0 := fun x y h => by simp [pm_mul_vec_apply, h]
  have z : ∀ x, is_admissible_complex_vector D x → ∀ (w : List (Fin n)) a, w.foldr (c.δ · ·) (μ.ξ x a) = 0 := fun x h w a => by
    rw [μ.ch, sum_eq_zero fun p _ => mul_eq_zero_of_left (((μ.hom _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).2.2.2 _ (transformed_coordinate_hypotheses analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients x p).1).2.2.2.2.1
      (eventually_mem_nhdsWithin.mono fun y hy => ((exists_computable_phase_bound ch weighted_projectors_mul_inverse hy).2 (exists_integral_regular_representation x y (h y hy)) _ ((μ.hom y hy).2.1 p).1).2)) _]
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih, map_zero]
  refine ⟨fun x h w b => (coefficient_linear_combination c w b x).trans (z x h w _), fun y r => ?_⟩
  have hy := r.1
  have t := fun x b => orbit_stable_under_action hy (r.2 b).1 x
  have d := fun i => (r.2 i).2
  have ex : ∀ x, (∀ b, IntegralMatrixHypotheses μ y (μ.ξ x (c.t b)) 0) → D.pm y *ᵥ x = 0 := fun x h => (exists_computable_phase_bound ch weighted_projectors_mul_inverse hy).1 fun a m => by
    rw [c.ch]; simpa only [mul_comm] using IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun b => ⟨d b a m, h b⟩
  have exists_integral_commutator_expansion : ∀ x z b, μ.ξ (ad D.L ℂ z *ᵥ x) (c.t b) = ∑ i, c.δ i (μ.ξ z (c.t b)) * μ.ξ x (c.t i) +
      -∑ i, μ.ξ z (c.t i) * c.δ i (μ.ξ x (c.t b)) := fun x z b => by
    simp only [mul_comm (c.δ _ _), ← c.ch]
    linear_combination μ.exists_integral_commutator_expansion z x (c.t b)
  have s0 : ∀ x, c.complex_coordinate_relation_1 y 1 x → D.pm y *ᵥ x = 0 ∧ ∀ z, D.pm y *ᵥ ad D.L ℂ z *ᵥ x = 0 := fun x h =>
    have h := (jet_relation_iff_iterated_derivatives r).1 h
    ⟨ex x fun b => h [] b zero_le_one, fun z => ex _ fun b => by
      simpa only [exists_integral_commutator_expansion, neg_zero, add_zero, List.foldr] using (IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun i => ⟨d i _ (t z b), h [] i zero_le_one⟩).add hy
        ((IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun i => ⟨t z i, h [i] b le_rfl⟩).exi_106 hy)⟩
  have shifted_commutator_sandwich_eq_zero : ∀ x, (∀ b, IntegralMatrixHypotheses μ y (μ.ξ x (c.t b)) 0 ∧ ∀ i, IntegralMatrixHypotheses μ y (c.δ i (μ.ξ x (c.t b))) 0) → c.complex_coordinate_relation_1 y 1 x := fun x h =>
    (jet_relation_iff_iterated_derivatives r).2 fun w b l => match w, l with
      | [], _ => (h b).1
      | [i], _ => (h b).2 i
  have one : ∀ x (s : ℂ), D.pm y *ᵥ x = 0 → (∀ z, D.pm y *ᵥ (ad D.L ℂ z *ᵥ x + s • z) = 0) → ∀ i b,
      IntegralMatrixHypotheses μ y (c.δ i (μ.ξ x (c.t b)) + -(s • c.δ i (c.t b))) 0 := fun x s h h' i b => by
    rw [c.sp i (μ.ξ _ _), c.sp i (c.t b), smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    simp only [← mul_smul_comm, ← mul_neg, ← mul_add]
    refine IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun p => ⟨d i _ ((μ.hom y hy).2.1 p).1, ?_⟩
    have := ((exists_computable_phase_bound ch weighted_projectors_mul_inverse hy).2 h _ (t (K.Bᵀ p) b)).add hy (((exists_computable_phase_bound ch weighted_projectors_mul_inverse hy).2 (h' (K.Bᵀ p)) _ (r.2 b).1).exi_106 hy)
    rw [neg_zero, add_zero, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply] at this
    exact (congrArg (IntegralMatrixHypotheses μ y · 0) (by linear_combination μ.exists_integral_commutator_expansion (K.Bᵀ p) x (c.t b))).mpr this
  have valuation_det_le_of_span := mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain hy)
  have mp : ∀ x, D.pm y *ᵥ D.exi_101 y *ᵥ x = 0 := fun x => by
    rw [pm_mul_vec_apply, complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain hy), sub_eq_zero.2 (by rw [mulVec_smul, complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain hy)]), smul_zero]
  have h_loc_17328 : ∀ x z, D.pm y *ᵥ ad D.L ℂ z *ᵥ D.exi_101 y *ᵥ x = 0 := fun x z => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ne_zero D _ _ = 0
      rw [holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, ad_mul_vec_eq_neg_swap, map_neg, holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ad_skew, mulVec_mulVec, analytic_on_complex_ball.P.norm_bound_operator_action hy (complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain hy) x), zero_mulVec]
      simp)))
  refine ⟨fun x => ⟨⟨fun h => ex x fun b => (jet_relation_iff_iterated_derivatives r).1 h [] b le_rfl, fun h => (jet_relation_iff_iterated_derivatives r).2 fun w b l =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 l) ▸ (exists_computable_phase_bound ch weighted_projectors_mul_inverse hy).2 h _ (r.2 b).1⟩, ⟨fun h => admissible_vector_of_annihilation ch weighted_projectors_mul_inverse sp hy fun u e => ?_,
      fun h w b l => ?_⟩, fun h => admissible_vector_of_annihilation ch weighted_projectors_mul_inverse sp hy fun u _ => ?_, fun h => (jet_relation_iff_iterated_derivatives r).2 fun w b _ =>
        (z x h w _).symm ▸ IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy⟩, fun i b => ?_⟩
  · obtain ⟨h0, h1⟩ := s0 x h
    have a0 : D.complex_structure_intertwine y *ᵥ (x - D.exi_101 y *ᵥ x) = 0 := by
      rw [pm_mul_vec_apply, smul_eq_zero_iff_right (by simp), sub_eq_zero] at h0
      rw [mulVec_sub, complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain hy), projection_mul_vec_formula, ← h0, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, smul_neg, smul_smul, I_mul_I]
      simp
    have a1 : ad D.L ℂ u *ᵥ (x - D.exi_101 y *ᵥ x) = 0 := by
      rw [← negative_eigenvector_fixed_by_projection ((shift e _).trans (by rw [show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ _ = 0 from a0, mulVec_zero, zero_add])), mulVec_sub,
        mulVec_sub, h1, h_loc_17328, sub_zero]
    simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, exists_integral_regular_representation _ _ a0]
  · rw [← sub_add_cancel x (D.exi_101 y *ᵥ x), dotProduct_add, ← (integral_matrix_fold r w b _).2, z _ h, (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy).2, zero_add]
    exact shifted_commutator_sandwich_eq_zero _ (fun b => ⟨(exists_computable_phase_bound ch weighted_projectors_mul_inverse hy).2 (mp x) _ (r.2 b).1, fun i => by
      simpa using one _ 0 (mp x) (fun z => by rw [zero_smul, add_zero, h_loc_17328]) i b⟩) w b l
  · obtain ⟨h0, h1⟩ := s0 x fun w b l => h w b (l.trans one_le_two)
    have h := (jet_relation_iff_iterated_derivatives r).1 h
    have h2 := (s0 _ (shifted_commutator_sandwich_eq_zero (ad D.L ℂ u *ᵥ x) fun b => ⟨(exists_computable_phase_bound ch weighted_projectors_mul_inverse hy).2 (h1 u) _ (r.2 b).1, fun j => by
      simp only [exists_integral_commutator_expansion, map_add, map_neg, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib,
        fun i => mul_comm (μ.ξ x (c.t i)), fun i => mul_comm (c.δ i (μ.ξ x (c.t b)))]
      simpa only [neg_zero, add_zero, List.foldr] using ((IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun i => ⟨d i _ (t u b), h [j] i one_le_two⟩).add hy
          (IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun i => ⟨d j _ (d i _ (t u b)), h [] i zero_le_two⟩)).add hy (((IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun i =>
            ⟨t u i, h [j, i] b le_rfl⟩).add hy (IntegralMatrixHypotheses.sum_nontrivial_character_eq_zero hy fun i => ⟨d j _ (t u i), h [i] b one_le_two⟩)).exi_106 hy)⟩)).2 u
    simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, h0, h1, h2, smul_zero,
      add_zero]
  · have := (one (block_mem_lie_algebra_iff y) (-I) (exists_integral_regular_representation _ _ (funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_eq_neg_swap (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y)) k))) (fun z => by
      rw [ad_mul_vec_eq_neg_swap, pm_mul_vec_apply]
      simp only [IsHypersurfacePresentation.complex_structure_intertwine, mulVec_add, mulVec_neg, mulVec_smul, valuation_det_le_of_span]
      match_scalars <;> ring_nf <;> simp) i b).add hy (IntegralMatrixHypotheses.smul hy (-I) (a := c.δ i (c.t b)) (z := if i = b then 1 else 0) (by
        rw [c.dt]; split_ifs; exacts [IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer hy, IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy]))
    rw [neg_add_cancel_right] at this
    exact (integral_matrix_fold r [i] b _).2.symm.trans (this.2.trans (by split_ifs <;> simp))

end finite_scale_index.valuation_matrix_subring.P
