import P.ContDiffAtSmulFderivApply_M41664

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : coefficient_family_condition_1 r} {s : Finset (coefficient_family_condition_1 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem map_mem_up_iff {π : ℤ} {p : s} : p ∈ bounded_lattice_pairs_of_mem s I π ↔ Even (sum_109 I p.1 + π) := by simp [bounded_lattice_pairs_of_mem]
theorem restriction_eq_signed_diagonal (π : ℤ) : valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s I π) = diagonal fun p : s => -(-1 : ℂ) ^ (sum_109 I p.1 + π) := congrArg _ (funext fun p => by
  simp only [map_mem_up_iff]
  split_ifs with h
  exacts [by rw [h.neg_one_zpow], by rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_neg]])
theorem weighted_family_product_bound (π : ℤ) : valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s I π) * complex_vector_action A ϖ s col v = (-1 : ℂ) ^ sum_109 I v • (complex_vector_action A ϖ s col v * valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s I π)) := by
  rw [restriction_eq_signed_diagonal, ← Matrix.mul_smul, ← diagonal_smul]
  refine deriv_coordinate_ratio fun p q e => ?_
  rw [Pi.smul_apply, e, sum_compl_coordinates_add, smul_eq_mul, mul_neg, ← zpow_add₀ (by norm_num)]
  exact congrArg _ (pow_le_pow_of_exponent_bound ⟨-sum_109 I v, by ring⟩)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι)
theorem weight_involution_sq : valuation_bound_weighted_family U * valuation_bound_weighted_family U = 1 := by
  rw [valuation_bound_weighted_family, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun p => by split_ifs <;> simp)
theorem weighted_matrix_conj_transpose : (valuation_bound_weighted_family U)ᴴ = valuation_bound_weighted_family U := by
  rw [valuation_bound_weighted_family, diagonal_conjTranspose]
  exact congrArg _ (funext fun p => by simp [apply_ite star])
theorem mem_iff_of_nonzero_entry {C : InvolutionPreservingRepresentation ι} (h : weighted_derivative_sequence U * C = C * weighted_derivative_sequence U) {p q : ι} (n : C p q ≠ 0) : p ∈ U ↔ q ∈ U := by
  have := congrFun₂ h p q
  simp only [weighted_derivative_sequence, diagonal_mul, mul_diagonal] at this
  grind
end
theorem filtered_local_coefficients {C : InvolutionPreservingRepresentation s} (a : ∀ v, ArithmeticProjectorData A I v → C * complex_vector_action A ϖ s col v = complex_vector_action A ϖ s col v * C)
    (b : ∀ i ∈ I, C * invariant_form_coordinates A ϖ s (Pi.single i 1) = invariant_form_coordinates A ϖ s (Pi.single i 1) * C) : FilteredCoefficientConditions (local_number_field_estimate A ϖ s col I) C := fun _ m =>
  sub_eq_zero.1 (commutator_invariant_form_expansion (W := ⊥) m (fun v h => sub_eq_zero.2 (a v h)) fun v h => sub_eq_zero.2 (b v h))
theorem filtered_conditions_weighted_derivatives (π : ℤ) : FilteredCoefficientConditions (local_number_field_estimate A ϖ s col I) (weighted_derivative_sequence (bounded_lattice_pairs_of_mem s I π)) :=
  filtered_local_coefficients (fun _ h => deriv_coordinate_ratio fun p q e => by simp only [map_mem_up_iff, e, sum_compl_coordinates_add, h.sum_109, add_zero]) fun _ _ => exists_continuous_polynomial_divided_difference _ _
theorem coordinate_action_field_condition (E : IntermediateField ℚ ℂ) : complex_matrix_condition_9 E (complex_vector_action A ϖ s col v) := fun p q => by
  rw [complex_vector_action, of_apply]
  split_ifs
  exacts [zpow_mem (neg_mem (one_mem _)) _, zero_mem _]
theorem coordinate_action_adjoint_eq_transpose : (complex_vector_action A ϖ s col v)ᴴ = (complex_vector_action A ϖ s col v)ᵀ := Matrix.ext fun p q => by simp [complex_vector_action, exists_combined_theta_data, apply_ite star]
theorem transpose_action_diagonal {η : Fin r → ℂ} (n : ∀ i, η i ≠ 0) : (diagonal fun p : s => ∏ i, η i ^ p.1 i) * (complex_vector_action A ϖ s col v)ᵀ =
    (∏ i, η i ^ v i) • ((complex_vector_action A ϖ s col v)ᵀ * diagonal fun p : s => ∏ i, η i ^ p.1 i) := by
  refine transpose_injective ?_
  rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.smul_mul, ← diagonal_smul]
  exact (deriv_coordinate_ratio fun p q e => by simp [e, zpow_add₀ (n _), prod_mul_distrib, mul_comm]).symm
theorem action_eigenvector (μ : coefficient_family_condition_1 r) : complex_vector_action A ϖ s col v * coefficient_bound_of_algebraic_independence (fun p : s => p.1 ⬝ᵥ μ) - coefficient_bound_of_algebraic_independence (fun p : s => p.1 ⬝ᵥ μ) * complex_vector_action A ϖ s col v =
    (v ⬝ᵥ μ) • complex_vector_action A ϖ s col v := by
  rw [← neg_sub, diagonal_commutator_eq_smul (c := -(v ⬝ᵥ μ)) fun p q e => by simp [e]]
  simp [← Int.cast_smul_eq_zsmul ℂ]
theorem complex_action_polynomial_relation {μ : coefficient_family_condition_1 r} (a : |v ⬝ᵥ μ| ≤ 1) (b : v ⬝ᵥ μ ≠ 0) : subset_polynomial (fun p : s => p.1 ⬝ᵥ μ) (complex_vector_action A ϖ s col v) := fun p q n => by
  simp only [(ite_ne_right_iff.1 n).1, add_dotProduct, add_sub_cancel_left]
  rw [← sq_abs, le_antisymm a (Int.one_le_abs b), one_pow]
theorem exists_separating_difference {μ : coefficient_family_condition_1 r} {Z : InvolutionPreservingRepresentation s} (m : Z ∈ local_number_field_estimate A ϖ s col I) (h : subset_polynomial (fun p : s => p.1 ⬝ᵥ μ) Z) {p q : s} (n : Z p q ≠ 0) :
    (q.1 - p.1) ⬝ᵥ μ ≠ 0 ∧ q.1 - p.1 ≠ 0 ∧ ArithmeticProjectorData A I (q.1 - p.1) := by
  have a : (q.1 - p.1) ⬝ᵥ μ ≠ 0 := fun z => by simpa [← sub_dotProduct, z] using h p q n
  have b : q.1 - p.1 ≠ 0 := fun z => a (by rw [z, zero_dotProduct])
  exact ⟨a, b, ((rep m).1 p q n).resolve_left b⟩

namespace PositiveCartanMatrix
variable (w : PositiveCartanMatrix A ϖ s col)
include w
theorem weight_eq_of_entry_ne_zero {C : InvolutionPreservingRepresentation s} (h : C * invariant_form_coordinates A ϖ s (Pi.single i 1) = invariant_form_coordinates A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) :
    wt A ϖ p i = wt A ϖ q i ∧ (A *ᵥ (q.1 - p.1)) i = 0 := by
  have := diagonal_eq_of_commute h n
  exact ⟨by simpa using this, by simpa using (w.det_scaled_evaluations_eq_smul p q).symm.trans (sub_eq_zero.2 this)⟩
theorem eq_of_nonzero_commuting_entry {C : InvolutionPreservingRepresentation s} (h : ∀ i, C * invariant_form_coordinates A ϖ s (Pi.single i 1) = invariant_form_coordinates A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) : q = p :=
  Subtype.ext (sub_eq_zero.1 (w.eval_eq_zero_iff_of_equiv (I := univ) (by simp) fun i _ => (w.weight_eq_of_entry_ne_zero (h i) n).2))
theorem frobenius_semilinear_generation (c : weighted_complex_coordinate_condition A I) {μ x : coefficient_family_condition_1 r} (a : ∃ j ∈ I, μ j ≠ 0) (h : ∀ v, ArithmeticProjectorData A I v → v ⬝ᵥ μ ≠ 0 → v ⬝ᵥ x = 0) : ∀ j ∈ I, x j = 0 := by
  classical
  have cusp_norm_bounds : ∀ i ∈ I, ∀ v, ArithmeticProjectorData A I v → ArithmeticProjectorData A I (v + Pi.single i (-(A *ᵥ v) i)) := fun i m v b => w.projector_data_add_single m b.2 (by rw [b.1]; ring)
  have k := (c.2 {i ∈ I | ∃ v, ArithmeticProjectorData A I v ∧ v ⬝ᵥ μ ≠ 0 ∧ (A *ᵥ v) i ≠ 0} (filter_subset _ _) (a.imp fun j b => mem_filter.2
    ⟨b.1, _, w.projector_single_of_mem b.1, by simpa using b.2, by simp [w.two]⟩) fun i b j m z => by
      obtain ⟨b, v, evr_100, blm_100, def_100⟩ := mem_filter.1 b
      rw [← congrFun₂ w.sym i j, transpose_apply] at z
      refine mem_filter.2 ⟨m, ?_⟩
      by_cases e : μ i = 0
      · by_cases q : (A *ᵥ v) j = 0
        exacts [⟨_, cusp_norm_bounds i b v evr_100, by simpa [e] using blm_100, by simp [mulVec_add, q, z, def_100]⟩, ⟨v, evr_100, blm_100, q⟩]
      · exact ⟨_, w.projector_single_of_mem b, by simpa using e, by simpa using z⟩).ge
  intro j m
  obtain ⟨-, v, evr_100, blm_100, def_100⟩ := mem_filter.1 (k m)
  by_cases e : μ j = 0
  · simpa [h v evr_100 blm_100, def_100] using h _ (cusp_norm_bounds j m v evr_100) (by simpa [e] using blm_100)
  · simpa using h _ (w.projector_single_of_mem m) (by simpa using e)
theorem proportional_of_torsion (c : weighted_complex_coordinate_condition A I) {d : s → ℂ} (h : FilteredCoefficientConditions (local_number_field_estimate A ϖ s col I) (diagonal d)) (a : i ∈ I)
    (z : ∑ p : s, (if wt A ϖ p i = 1 then d p else 0) = 0) : ∀ X ∈ local_number_field_estimate A ϖ s col I, (X * X * diagonal d).trace = 0 := by
  let W := local_number_field_estimate A ϖ s col I ⊓ ⨅ Z ∈ local_number_field_estimate A ϖ s col I, LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (Z * diagonal d))
  have mem_sup_multiples_iff : ∀ X, X ∈ W ↔ X ∈ local_number_field_estimate A ϖ s col I ∧ ∀ Z ∈ local_number_field_estimate A ϖ s col I, (X * (Z * diagonal d)).trace = 0 := by simp [W, mul_assoc]
  refine fun X m => mul_assoc X X _ ▸ ((mem_sup_multiples_iff X).1 ((((w.cont_diff_at_smul_fderiv_apply c).min W inf_le_left fun Y b X m => ?_).resolve_left
    fun e => w.single_coordinate_action_ne_zero i (transpose_eq_zero.1 (e.le ((mem_sup_multiples_iff _).2 ⟨w.transpose_action_mem_lattice (w.projector_single_of_mem a), fun Z m => ?_⟩)))).ge m)).2 X m
  · refine (mem_sup_multiples_iff _).2 ⟨w.exists_simple_lie_retract Y b X m.1, fun Z k => ?_⟩
    have := ((mem_sup_multiples_iff X).1 m).2 _ (w.exists_simple_lie_retract Z k Y b)
    simp only [sub_mul, mul_sub, trace_sub, mul_assoc, trace_mul_comm Y, h Y b] at this ⊢
    exact this
  obtain ⟨t, e⟩ := (rep m).2.2 (Pi.single i 1) (by simp)
  have : ((complex_vector_action A ϖ s col (Pi.single i 1))ᵀ * (Z * diagonal d)).trace =
      ((complex_vector_action A ϖ s col (Pi.single i 1))ᵀ * (t • complex_vector_action A ϖ s col (Pi.single i 1) * diagonal d)).trace := by
    simp only [← e, trace, Matrix.diag, mul_apply (M := _ᵀ), mul_diagonal, transpose_apply, w.coordinate_action_single_entry, of_apply, sub_eq_iff_eq_add']
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [this, Matrix.smul_mul, Matrix.mul_smul, ← h _ (variable_mem_neg_weight (w.projector_single_of_mem a)), trace_smul, trace_mul_comm, mul_assoc,
    (w.action_transpose_projectors (w.projector_single_of_mem a)).1]
  simp [weighted_derivative_sequence, z, -univ_eq_attach]
end PositiveCartanMatrix

theorem arithmetic_function_family_of_intertwining : CanonicalHeights_1 := by
  intro r A ϖ s col E η μ w hη norm_sq_mul_pow_le_sum_of_squares
  have SurjectiveParabolicLieEndomorphism := fun I i (a : i ∈ I) => coordinates_mem_of_support (A := A) (ϖ := ϖ) (s := s) (col := col) (w.projector_single_of_mem a).2
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  refine ⟨w.cont_diff_at_smul_fderiv_apply w.con, fun C h => ⟨C ⟨0, w.z.1⟩ ⟨0, w.z.1⟩, ?_⟩, fun U C h => exists_field_containing_roots fun p q n => by
    rw [w.eq_of_nonzero_commuting_entry (fun i => h _ (SurjectiveParabolicLieEndomorphism _ i (mem_univ i)) (exists_continuous_polynomial_divided_difference _ _)) n], fun I I' β t i π => ⟨?_, fun o a X m => ?_⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, C = diagonal d := ⟨_, (IsDiag.diagonal_diag fun p q n => by_contra fun z =>
      n (w.eq_of_nonzero_commuting_entry (fun i => h _ (SurjectiveParabolicLieEndomorphism _ i (mem_univ i))) z).symm).symm⟩
    rw [smul_one_eq_diagonal, diagonal_apply_eq]
    refine congrArg _ (funext fun p => w.algebraic_independent_of_adjoin_eq_top (P := fun m => ∀ a, d ⟨m, a⟩ = d ⟨0, w.z.1⟩) (fun _ => rfl) (fun m a i _ k b => ?_) _ p.2 _)
    have := congrFun₂ (h _ (variable_mem_neg_weight (w.projector_single_of_mem (mem_univ i)))) ⟨m, a⟩ ⟨_, b⟩
    rw [diagonal_mul, mul_diagonal, w.coordinate_action_single_entry, if_pos rfl, mul_one, one_mul] at this
    exact this ▸ k a
  swap
  · have c : ∀ (P : coefficient_family_condition_1 r → Prop) [DecidablePred P], (#{m ∈ s | P m} : ℂ) = ∑ p : s, if P p then 1 else 0 := fun P _ => by
      rw [sum_coe_sort s fun m => if P m then (1 : ℂ) else 0, sum_boole]
    generalize e : (#{m ∈ s | wt A ϖ m o = 1} : ℂ) = N
    generalize e' : (#{m ∈ s | Even (sum_109 (I' i) m + π) ∧ wt A ϖ m o = 1} : ℂ) = N'
    have k : diagonal (fun p => N * (if p ∈ bounded_lattice_pairs_of_mem s (I' i) π then 1 else 0) - N') = N • weighted_derivative_sequence (bounded_lattice_pairs_of_mem s (I' i) π) - N' • 1 := by
      rw [weighted_derivative_sequence, ← diagonal_smul, smul_one_eq_diagonal, diagonal_sub]; rfl
    have := w.proportional_of_torsion (d := fun p => N * (if p ∈ bounded_lattice_pairs_of_mem s (I' i) π then 1 else 0) - N') (t.sub i).2
      (fun X m => by rw [k]; simp [sub_mul, mul_sub, filtered_conditions_weighted_derivatives π X m]) a (by
      refine Eq.trans ?_ (sub_eq_zero.2 (mul_comm N N'))
      nth_rw 2 [← e']
      nth_rw 3 [← e]
      rw [c, c, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [map_mem_up_iff]; grind) X m
    rw [k] at this
    simpa [mul_sub, sub_eq_zero, mul_comm] using this
  obtain ⟨le, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, nd⟩ := t.nd i
  have eigenspace_inf_finrank_bound : complex_matrix_condition_9 E (valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π)) := fun p q => by
    rw [valuation_bound_weighted_family, diagonal_apply]
    split_ifs
    exacts [neg_mem (one_mem _), one_mem _, zero_mem _]
  have total_degree_aeval_le_sq : ∀ d, valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) * diagonal d * valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) = diagonal d := fun d => by
    rw [show valuation_bound_weighted_family _ * diagonal d = _ from exists_continuous_polynomial_divided_difference _ _, mul_assoc]
    exact (congrArg _ (weight_involution_sq _)).trans (mul_one _)
  refine ⟨⟨⟨weight_involution_sq _, eigenspace_inf_finrank_bound, eigenspace_inf_finrank_bound, by rw [weighted_matrix_conj_transpose, total_degree_aeval_le_sq]⟩, fun _ => exists_continuous_polynomial_divided_difference _ _, fun X m => and_self_iff.2 (coordinate_span_le (P := .comap
    (LinearMap.mulRight ℂ (valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π)) ∘ₗ LinearMap.mulLeft ℂ (valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π))) (local_number_field_estimate A ϖ s col I)) (fun v a => ?_)
      (fun j a => (congrArg (· ∈ local_number_field_estimate A ϖ s col I) (total_degree_aeval_le_sq _)).mpr (SurjectiveParabolicLieEndomorphism _ j a)) m)⟩,
    ⟨w.cont_diff_at_smul_fderiv_apply cn, coordinate_span_le (fun v a => variable_mem_neg_weight (a.mono le)) fun j a => SurjectiveParabolicLieEndomorphism _ j (le a), filtered_conditions_weighted_derivatives π⟩, fun τ X m pp c => eventually_det_norm_controls_sum m fun p q n => ?_,
    ⟨σ, fun W lw h Z m => ?_⟩, ?_⟩
  · show valuation_bound_weighted_family _ * complex_vector_action A ϖ s col v * valuation_bound_weighted_family _ ∈ local_number_field_estimate A ϖ s col I
    rw [weighted_family_product_bound, Matrix.smul_mul, mul_assoc, weight_involution_sq, mul_one]
    exact Submodule.smul_mem _ _ (variable_mem_neg_weight a)
  · obtain ⟨a1, a2, a3⟩ := exists_separating_difference m pp n
    have := mem_iff_of_nonzero_entry _ c n
    rw [map_mem_up_iff, map_mem_up_iff, ← sub_add_cancel q.1 p.1, sum_compl_coordinates_add] at this
    exact ⟨a2, variable_mem_neg_weight (t.norm_kronecker_eq_mul i _ _ ⟨τ, rfl⟩ a3 a1 (by grind))⟩
  · convert comp (𝒟 := (fun v (p : s) => v ⬝ᵥ wt A ϖ p.1) '' {v | ArithmeticProjectorData A (I' i) v ∧ v ⬝ᵥ μ σ ≠ 0}) (Set.forall_mem_image.2 fun v a => ?_) m
      (fun p q => -((q.1 - p.1) ⬝ᵥ μ σ : ℤ)) fun p q p' q' n n' k => ?_ using 1
    · ext p q
      simp [coefficient_bound_of_algebraic_independence]; ring
    · have b := complex_action_polynomial_relation (A := A) (ϖ := ϖ) (s := s) (col := col) (norm_sq_mul_pow_le_sum_of_squares σ v (a.1.mono (subset_univ _))) a.2
      exact (congrArg (RationalBoxApproximation · W) (w.action_gram_eq_invariant a.1)).mp ((h _ (variable_mem_neg_weight a.1) b).exists_integral_commutator_expansion (h _ (w.transpose_action_mem_lattice a.1) fun p q n => by rw [← b q p n]; ring))
    · rw [nd _ _ ((rep (lw m)).1 p q n) ((rep (lw m)).1 p' q' n') fun j a => sub_eq_zero.1 (w.frobenius_semilinear_generation cn m0 (x := A *ᵥ _ - A *ᵥ _)
        (fun v b c => by rw [dotProduct_sub, ← w.det_scaled_evaluations_eq_smul, ← w.det_scaled_evaluations_eq_smul]; exact sub_eq_zero.2 (k _ ⟨v, ⟨b, c⟩, rfl⟩)) j a)]
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.projector_single_of_mem (g1 a)
  refine ⟨_, A.submatrix g g, fun a => complex_vector_action A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.single_coordinate_action_ne_zero _, coordinate_action_field_condition E, ?_, fun τ => by rw [action_eigenvector, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.exists_simple_lie_retract, fun a => w.exists_local_analytic_factorization.1.2 _ (g1 a)⟩,
    fun W h => w.exists_local_analytic_factorization.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [coordinate_action_adjoint_eq_transpose, transpose_action_diagonal eta_pos, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [eta_pos]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.exists_integral_commutator_expansion (re a) (re b).exi_106 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.IntegralMatrixLift, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.action_gram_eq_invariant (re b), w.commutator_eq_pairing_smul, w.differential_anticommutes_with_action, Int.cast_smul_eq_zsmul]
    simp

end finite_scale_index.bounded_affine_hypersurface_realization
