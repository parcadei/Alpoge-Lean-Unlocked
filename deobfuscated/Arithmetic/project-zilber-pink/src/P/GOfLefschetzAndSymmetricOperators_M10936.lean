import P.WeightedIrreducibilityBounds_M79516
import P.ExistsRightInverseMinorBound_M98117
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix Complex finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.L
variable {D : IsHypersurfacePresentation} {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q q' : transform_compatible s.s.N ℂ} {x y : complex_coordinate_condition D.n ℝ}
  {c z : complex_coordinate_condition s.s.N ℂ}

variable (s) in
theorem g_of_lefschetz_and_symmetric_operators : PairedRepresentationBounds s.H s.μ ℂ := (⟨s.hH.1.scaled_mul_mem_filtration.isUnit, by norm_num, fun i => by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ : PairedRepresentationBounds s.H s.μ ℚ).map (Rat.castHom ℂ)
variable (s) in
def annihilate_creation_prod_of_vanish : complex_coordinate_condition s.s.N ℂ := I • (g_of_lefschetz_and_symmetric_operators s).h
theorem lie_transform_eq : valuation_two_family_condition s.H.L (annihilate_creation_prod_of_vanish s) ∧ algebra_transform_2 (corrected_block_apply s.H.L (annihilate_creation_prod_of_vanish s)) = lie_coordinate_transform s.H (-s.μ) ℂ ∧ algebra_transform_1 (corrected_block_apply s.H.L (annihilate_creation_prod_of_vanish s)) = lie_coordinate_transform s.H s.μ ℂ := by
  have t : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1 := fun i => by
    have := abs_le.1 ((g_of_lefschetz_and_symmetric_operators s).w i); omega
  rw [valuation_two_family_condition, corrected_block_apply, annihilate_creation_prod_of_vanish, ad_smul_of_comm_ring, PairedRepresentationBounds.adjoint_eq_canonical_transform, smul_smul, I_mul_I, neg_one_smul]
  simp only [algebra_transform_2, algebra_transform_1, canonical_transform, lie_coordinate_transform, diagonal_neg, diagonal_mul_diagonal, diagonal_sub, diagonal_add, ← diagonal_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg diagonal (funext fun i => ?_) <;> rcases t i with h | h | h <;>
    norm_num [h, dotProduct_neg]
theorem exists_spanning_families_of_power_bound {n : ℕ} (L : IntegralLieBracket n) (c : complex_coordinate_condition n ℂ) : (algebra_transform_2 (corrected_block_apply L c))ᵀ * scaled_mul_mem_filtration L ℂ = scaled_mul_mem_filtration L ℂ * algebra_transform_1 (corrected_block_apply L c) := by
  have a : (corrected_block_apply L c)ᵀ * scaled_mul_mem_filtration L ℂ = -(scaled_mul_mem_filtration L ℂ * corrected_block_apply L c) := by
    rw [corrected_block_apply, transpose_smul, smul_mul_assoc, transpose_ad_mul_eq_neg_mul_ad, mul_smul_comm, smul_neg]
  rw [algebra_transform_2, algebra_transform_1, transpose_smul, smul_mul_assoc, mul_smul_comm, transpose_sub, transpose_mul]
  exact congrArg _ (by linear_combination (norm := noncomm_ring) (corrected_block_apply L c)ᵀ * a - a * corrected_block_apply L c - a)
theorem exists_alg_hom_of_relations : bounded_lattice_pairs_of_mem s.H.L (annihilate_creation_prod_of_vanish s) z ↔ lie_coordinate_transform s.H (-s.μ) ℂ *ᵥ z = z := by rw [bounded_lattice_pairs_of_mem, lie_transform_eq.2.1]
theorem corrected_block_transform_eq {c' : complex_coordinate_condition s.s.N ℂ} : algebra_transform_2 (corrected_block_apply s.H.L c') * algebra_transform_2 (corrected_block_apply s.H.L c) = algebra_transform_2 (corrected_block_apply s.H.L c) ↔
    algebra_transform_1 (corrected_block_apply s.H.L c) * algebra_transform_1 (corrected_block_apply s.H.L c') = algebra_transform_1 (corrected_block_apply s.H.L c) := by
  simpa only [one_mul, mul_one] using exists_dual_coordinate_expansion (g := 1) (g' := 1) (g_of_lefschetz_and_symmetric_operators s).k (exists_spanning_families_of_power_bound _ c) (exists_spanning_families_of_power_bound _ c') (by simp)
theorem padic_subfield_iff_matrix_identities (valuation_det_le_of_span : valuation_two_family_condition s.H.L c) : bounded_lattice_pairs_of_mem s.H.L (annihilate_creation_prod_of_vanish s) (annihilate_creation_prod_of_vanish s - c) ↔ lie_coordinate_transform s.H (-s.μ) ℂ * algebra_transform_2 (corrected_block_apply s.H.L c) = algebra_transform_2 (corrected_block_apply s.H.L c) ∧
    lie_coordinate_transform s.H s.μ ℂ * algebra_transform_1 (corrected_block_apply s.H.L c) = lie_coordinate_transform s.H s.μ ℂ := by
  have pp : ∀ {c}, valuation_two_family_condition s.H.L c → ∀ v, bounded_lattice_pairs_of_mem s.H.L c (algebra_transform_2 (corrected_block_apply s.H.L c) *ᵥ v) := fun {c} h v => by
    rw [bounded_lattice_pairs_of_mem, mulVec_mulVec]
    refine congrArg (· *ᵥ v) ?_
    unfold valuation_two_family_condition at h
    simp only [algebra_transform_2, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, h]
    module
  rw [← lie_transform_eq.2.1, ← lie_transform_eq.2.2]
  refine ⟨fun u => ⟨ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.sta_101 lie_transform_eq.1 valuation_det_le_of_span _).2 (pp valuation_det_le_of_span v)),
    corrected_block_transform_eq.1 (ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.sta_101 lie_transform_eq.1 valuation_det_le_of_span _).1 (pp lie_transform_eq.1 v)))⟩,
    fun ⟨a, b⟩ => ?_⟩
  have a' := corrected_block_transform_eq.1 a
  have b' := corrected_block_transform_eq.2 b
  have e : ad s.H.L ℂ (I • (annihilate_creation_prod_of_vanish s - c)) = algebra_transform_1 (corrected_block_apply s.H.L (annihilate_creation_prod_of_vanish s)) - algebra_transform_1 (corrected_block_apply s.H.L c) + (algebra_transform_2 (corrected_block_apply s.H.L c) - algebra_transform_2 (corrected_block_apply s.H.L (annihilate_creation_prod_of_vanish s))) := by
    rw [ad_smul_of_comm_ring, ad_sub_1, smul_sub, ← corrected_block_apply, ← corrected_block_apply]
    simp only [algebra_transform_2, algebra_transform_1]
    module
  rw [lie_transform_eq.2.1] at a b' e
  rw [lie_transform_eq.2.2] at a' b e
  have w := fun i => abs_le.1 ((g_of_lefschetz_and_symmetric_operators s).w i)
  suffices k : GermExpressionBound s.H {v | 1 ≤ v ⬝ᵥ s.μ} (ad s.H.L ℂ (I • (annihilate_creation_prod_of_vanish s - c))) from exists_alg_hom_of_relations.2 (lie_transform_fixes (Λ := ⊤) fun i n => ⟨by
    have : 1 ≤ s.H.wt i ⬝ᵥ s.μ := (g_of_lefschetz_and_symmetric_operators s).sum_mul_map_sub_sum k i (mul_ne_zero I_ne_zero n)
    have := w i
    rw [dotProduct_neg]; omega, trivial⟩)
  rw [e]
  refine GermExpressionBound.add (fun i j n => ?_) fun i j n => ?_
  · have h1 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans (congrArg₂ (· - ·) int_102 a')) i j
    have h2 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans ((congrArg₂ (· - ·) int_102 b).trans (sub_self _))) i j
    generalize lie_coordinate_transform s.H s.μ ℂ - algebra_transform_1 (corrected_block_apply s.H.L c) = X at n h1 h2
    simp only [lie_coordinate_transform, mul_diagonal, diagonal_mul, Matrix.zero_apply] at h1 h2
    have := w i
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
  · have h1 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans (congrArg₂ (· - ·) a int_102)) i j
    have h2 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans ((congrArg₂ (· - ·) b' int_102).trans (sub_self _))) i j
    generalize algebra_transform_2 (corrected_block_apply s.H.L c) - lie_coordinate_transform s.H (-s.μ) ℂ = X at n h1 h2
    simp only [lie_coordinate_transform, mul_diagonal, diagonal_mul, Matrix.zero_apply, dotProduct_neg] at h1 h2
    have := w j
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
theorem bifiltration_iff_displacement_condition (a : SurjectiveParabolicLieEndomorphism s.H.L q) (e : q * q' = 1) : RingBifiltration s.H s.μ q ↔ bounded_lattice_pairs_of_mem s.H.L (annihilate_creation_prod_of_vanish s) (annihilate_creation_prod_of_vanish s - q *ᵥ annihilate_creation_prod_of_vanish s) := by
  have e' := mul_eq_one_comm.1 e
  rw [padic_subfield_iff_matrix_identities (a.valuation_det_le_of_span e lie_transform_eq.1), a.corrected_block_apply e, algebra_transform_conjugate_1 e', algebra_transform_conjugate e', lie_transform_eq.2.1, lie_transform_eq.2.2, (g_of_lefschetz_and_symmetric_operators s).lie_transform_mul_absorb]
  exact ⟨fun ⟨h, k⟩ => ⟨by rw [← mul_assoc, k], by rw [← mul_assoc, ← mul_assoc, h, mul_assoc, e, mul_one]⟩, fun ⟨h, k⟩ =>
    ⟨by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) k,
      by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) h⟩⟩

variable (E S) in
structure FilteredRationalSection : Prop where
  eval_sum_smul_basis : ∀ z, E *ᵥ S *ᵥ z = z
  complex_linear_part_basis : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v
  as : ∀ a z, ad D.L ℂ a *ᵥ S *ᵥ z = S *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z
  ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ v = 0
theorem eq_zero_of_pairing_zero {v : complex_coordinate_condition D.n ℂ} (k : ∀ z, z ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem)
  (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
theorem exists_filtered_section (u : Function.Surjective E.mulVec) (complex_linear_part_basis : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v)
    (ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ v = 0) : ∃ S, FilteredRationalSection E S := by
  obtain ⟨T, t⟩ : ∃ T : Matrix (Fin D.n) (Fin s.s.N) ℂ, ∀ v z, v ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ T *ᵥ z = (E *ᵥ v) ⬝ᵥ scaled_mul_mem_filtration s.H.L ℂ *ᵥ z :=
    ⟨(scaled_mul_mem_filtration D.L ℂ)⁻¹ * (Eᵀ * scaled_mul_mem_filtration s.H.L ℂ), fun v z => by
      rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero D.mem).isUnit, ← mulVec_mulVec, dotProduct_mulVec v,
        vecMul_transpose]⟩
  have as : ∀ a z, ad D.L ℂ a *ᵥ T *ᵥ z = T *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z := fun a z => sub_eq_zero.1 (eq_zero_of_pairing_zero fun v => by
    rw [mulVec_sub, dotProduct_sub, t, ← neg_neg (v ⬝ᵥ _), ← ad_skew_adjoint, t, complex_linear_part_basis, ad_skew_adjoint, neg_neg, sub_self])
  obtain ⟨R, r⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (E * T).mulVecLin).2 fun z e =>
    (g_of_lefschetz_and_symmetric_operators s).coordinate_eq_zero_of_single_mem_span fun y => by
      obtain ⟨v, rfl⟩ := u y
      rw [mulVecLin_apply, ← mulVec_mulVec] at e
      refine (t v z).symm.trans ((dot_killing_mul_vec_eq_trace_2 _ _).trans (isNilpotent_trace_of_isNilpotent
        ⟨2, ext_iff_mulVec.2 fun w => ?_⟩).eq_zero)
      rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap _ w, as, mulVec_neg, as, mulVec_neg, as, e, ad_zero_2]
      simp)).exists_right_inv
  have l : ∀ z, R *ᵥ E *ᵥ T *ᵥ z = z := fun z => by
    rw [mulVec_mulVec z, mulVec_mulVec, mul_eq_one_comm.1 r, one_mulVec]
  have r' : ∀ z, E *ᵥ T *ᵥ R *ᵥ z = z := fun z => by rw [mulVec_mulVec _ E, mulVec_mulVec, r, one_mulVec]
  exact ⟨T * R, fun z => by rw [← mulVec_mulVec, r'], complex_linear_part_basis, fun a z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, as, ← l (_ *ᵥ R *ᵥ z), ← as, complex_linear_part_basis, r'], ker⟩
namespace FilteredRationalSection
variable (h : FilteredRationalSection E S)
include h
theorem uniform_bound_self_adjoint_integral_matrix (z : complex_coordinate_condition s.s.N ℂ) (v : complex_coordinate_condition D.n ℂ) : ad D.L ℂ (S *ᵥ z) *ᵥ v = S *ᵥ ad s.H.L ℂ z *ᵥ E *ᵥ v := by
  rw [ad_mul_vec_eq_neg_swap, h.as, ad_mul_vec_eq_neg_swap, mulVec_neg, neg_neg]
theorem matrix_transform_bound_mono_1 (m : y ∈ D.X) : S *ᵥ E *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y := sub_eq_zero.1 (eq_zero_of_pairing_zero fun z => by
  rw [dot_killing_mul_vec_eq_trace_2, ad_sub_1, (ext_iff_mulVec.2 fun v => by
    rw [h.uniform_bound_self_adjoint_integral_matrix, ← h.as, eq_comm, ← sub_eq_zero, ← mulVec_sub]
    exact (h.ker _).1 (by rw [mulVec_sub, h.eval_sum_smul_basis, sub_self]) y m : ad D.L ℂ (S *ᵥ E *ᵥ block_mem_lie_algebra_iff y) = ad D.L ℂ (block_mem_lie_algebra_iff y)), sub_self,
    mul_zero, trace_zero])
theorem corrected_block_intertwines_1 (a v : complex_coordinate_condition D.n ℂ) : E *ᵥ algebra_transform_2 (corrected_block_apply D.L a) *ᵥ v = algebra_transform_2 (corrected_block_apply s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v ∧
    E *ᵥ algebra_transform_1 (corrected_block_apply D.L a) *ᵥ v = algebra_transform_1 (corrected_block_apply s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v := by
  simp only [algebra_transform_2, algebra_transform_1, corrected_block_apply, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.complex_linear_part_basis, and_self]
theorem corrected_block_intertwines (y : complex_coordinate_condition D.n ℝ) : algebra_transform_2 (corrected_block_apply s.H.L (E *ᵥ block_mem_lie_algebra_iff y)) * E = E * D.exi_101 y ∧ algebra_transform_1 (corrected_block_apply s.H.L (E *ᵥ block_mem_lie_algebra_iff y)) * E = E * D.pm y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, hypersurface_evaluation_eq, pm_eq_coordinate_eval, h.corrected_block_intertwines_1, implies_true, and_self]
theorem transform_intertwines_block (a : complex_coordinate_condition D.n ℂ) (z : complex_coordinate_condition s.s.N ℂ) : algebra_transform_2 (corrected_block_apply D.L a) *ᵥ S *ᵥ z = S *ᵥ algebra_transform_2 (corrected_block_apply s.H.L (E *ᵥ a)) *ᵥ z ∧
    algebra_transform_1 (corrected_block_apply D.L a) *ᵥ S *ᵥ z = S *ᵥ algebra_transform_1 (corrected_block_apply s.H.L (E *ᵥ a)) *ᵥ z := by
  simp only [algebra_transform_2, algebra_transform_1, corrected_block_apply, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.as, and_self]
theorem valuation_det_le_of_span (m : y ∈ D.X) : valuation_two_family_condition s.H.L (E *ᵥ block_mem_lie_algebra_iff y) := ext_iff_mulVec.2 fun z => by
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (coordinate_condition_of_mem (connectedComponentIn_subset _ _ m) : valuation_two_family_condition D.L (block_mem_lie_algebra_iff y))
  simpa only [corrected_block_apply, smul_mulVec, ← mulVec_mulVec, mulVec_smul, h.complex_linear_part_basis, h.eval_sum_smul_basis] using this
theorem algebraic_adjoin_of_dimension_gap (a : SurjectiveParabolicLieEndomorphism s.H.L q) (e : q * q' = 1) : FilteredRationalSection (q * E) (S * q') := by
  refine ⟨fun z => ?_, fun b v => ?_, fun b z => ?_, fun v => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h.eval_sum_smul_basis, mulVec_mulVec, e, one_mulVec]
  · simp only [← mulVec_mulVec, h.complex_linear_part_basis, a.exists_integral_commutator_expansion]
  · simp only [← mulVec_mulVec, h.as, (a.exi_104 e).exists_integral_commutator_expansion]
    rw [mulVec_mulVec _ q', mul_eq_one_comm.1 e, one_mulVec]
  · rw [← h.ker, ← mulVec_mulVec]
    exact map_eq_zero_iff q.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
end FilteredRationalSection
theorem pairing_condition_iff_profile (m : y ∈ D.X) : integral_matrix_polynomial_bound.Frame s.s y E ↔ (∃ S, FilteredRationalSection E S) ∧ bounded_lattice_pairs_of_mem s.H.L (annihilate_creation_prod_of_vanish s) (annihilate_creation_prod_of_vanish s - E *ᵥ block_mem_lie_algebra_iff y) := by
  have twm_100 : ∀ a, s.H.wt a ⬝ᵥ -s.μ = -1 ↔ s.s.w a = 2 := fun a => by
    have := s.hH.2.2 a; rw [dotProduct_neg, Fin.ext_iff, Fin.val_two]; omega
  have wei_121 : ∀ a, s.H.wt a ⬝ᵥ s.μ = -1 ↔ s.s.w a = 0 := fun a => by
    have := s.hH.2.2 a; rw [Fin.ext_iff, Fin.val_zero]; omega
  have k : ∀ S, FilteredRationalSection E S → (bounded_lattice_pairs_of_mem s.H.L (annihilate_creation_prod_of_vanish s) (annihilate_creation_prod_of_vanish s - E *ᵥ block_mem_lie_algebra_iff y) ↔
      ∀ a, (s.s.w a ≠ 2 → E a ᵥ* D.exi_101 y = 0) ∧ (s.s.w a = 0 → E a ᵥ* D.pm y = E a)) := fun S h => by
    have c : ∀ P Q : transform_compatible s.s.N ℂ, P * E = Q * E ↔ P = Q := fun P Q => ⟨fun e => ext_iff_mulVec.2 fun z => by
      rw [← h.eval_sum_smul_basis z, mulVec_mulVec (S *ᵥ z), e, mulVec_mulVec (S *ᵥ z)], fun e => by rw [e]⟩
    rw [padic_subfield_iff_matrix_identities (h.valuation_det_le_of_span m), ← c (_ * algebra_transform_2 _), ← c (_ * algebra_transform_1 _), Matrix.mul_assoc, Matrix.mul_assoc, (h.corrected_block_intertwines y).1, (h.corrected_block_intertwines y).2,
      forall_and]
    refine and_congr ?_ ?_ <;> simp only [← Matrix.ext_iff, lie_coordinate_transform, diagonal_mul, twm_100, wei_121] <;>
      refine forall_congr' fun a => ?_ <;> split_ifs with b <;> simp [b, funext_iff, mul_apply', vecMul, eq_comm]
  rw [integral_matrix_polynomial_bound.Frame, ← s.hH.2.1]
  refine ⟨fun ⟨a, b, c, _, d⟩ => ?_, fun ⟨⟨S, h⟩, u⟩ => ?_⟩
  · obtain ⟨S, h⟩ := exists_filtered_section (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin)
      (a.trans (Module.finrank_fin_fun ℂ).symm))) (fun a v => by rw [mulVec_mulVec, b, mulVec_mulVec]) c
    exact ⟨⟨S, h⟩, (k S h).2 d⟩
  have r : ∀ P : transform_compatible s.s.N ℂ, (P * E).rank = P.rank := fun P => (rank_mul_le_left _ _).antisymm ((congrArg rank
    (ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, h.eval_sum_smul_basis])).trans_le (rank_mul_le_left _ S))
  refine ⟨by rw [← Matrix.one_mul E, r, rank_one, Fintype.card_fin], fun a => ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, h.complex_linear_part_basis, mulVec_mulVec], h.ker, ?_, (k S h).1 u⟩
  obtain ⟨a, b⟩ := (padic_subfield_iff_matrix_identities (h.valuation_det_le_of_span m)).1 u
  rw [← lie_transform_eq.2.2, ← corrected_block_transform_eq, lie_transform_eq.2.1] at b
  rw [← (h.corrected_block_intertwines y).1, r, ((congrArg rank a.symm).trans_le (rank_mul_le_left _ _)).antisymm
      ((congrArg rank b.symm).trans_le (rank_mul_le_left _ _)), ← rank_transpose,
    ← rank_mul_eq_left_of_isUnit_det _ _ (g_of_lefschetz_and_symmetric_operators s).k, lie_transform_transpose_intertwines, rank_mul_eq_right_of_isUnit_det _ _ (g_of_lefschetz_and_symmetric_operators s).k, lie_coordinate_transform, rank_diagonal]
  exact (Fintype.card_congr (s.s.low.trans (Equiv.subtypeEquivRight fun a => by simp [wei_121])).symm).trans (Fintype.card_fin _)

variable (E S) in
def lift (q : transform_compatible s.s.N ℂ) : transform_compatible D.n ℂ := S * q * E + (1 - S * E)
theorem exists_polynomial_lift_of_coeff_mem (v : complex_coordinate_condition D.n ℂ) : lift E S q *ᵥ v = S *ᵥ q *ᵥ E *ᵥ v + (v - S *ᵥ E *ᵥ v) := by
  simp only [lift, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
theorem lift_one_1 : lift E S 1 = 1 := by rw [lift, Matrix.mul_one, add_sub_cancel]
theorem FilteredRationalSection.exists_polynomial_over_subfield (h : FilteredRationalSection E S) (v : complex_coordinate_condition D.n ℂ) : E *ᵥ lift E S q *ᵥ v = q *ᵥ E *ᵥ v := by
  simp only [exists_polynomial_lift_of_coeff_mem, mulVec_add, mulVec_sub, h.eval_sum_smul_basis, sub_self, add_zero]
theorem FilteredRationalSection.lift_mul_1 (h : FilteredRationalSection E S) : lift E S q * lift E S q' = lift E S (q * q') := ext_iff_mulVec.2 fun v => by
  rw [← mulVec_mulVec, exists_polynomial_lift_of_coeff_mem, h.exists_polynomial_over_subfield, exists_polynomial_lift_of_coeff_mem, exists_polynomial_lift_of_coeff_mem, ← mulVec_mulVec, add_sub_cancel_left]
theorem FilteredRationalSection.lift_preserves_lie_automorphisms (h : FilteredRationalSection E S) (a : SurjectiveParabolicLieEndomorphism s.H.L q) : SurjectiveParabolicLieEndomorphism D.L (lift E S q) := fun b => ext_iff_mulVec.2 fun v => by
  simp only [← mulVec_mulVec, exists_polynomial_lift_of_coeff_mem, ad_add_3, ad_sub_1, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, h.as, h.uniform_bound_self_adjoint_integral_matrix, h.complex_linear_part_basis,
    h.eval_sum_smul_basis, a.exists_integral_commutator_expansion]
  abel
theorem FilteredRationalSection.real_pair_transform_of_vanishing (h : FilteredRationalSection E S) (f : bounded_lattice_pairs_of_mem s.H.L (annihilate_creation_prod_of_vanish s) (annihilate_creation_prod_of_vanish s - E *ᵥ block_mem_lie_algebra_iff y)) (m : y ∈ D.X) (a : SurjectiveParabolicLieEndomorphism s.H.L q) (e : q * q' = 1) :
    x ∈ D.X ∧ integral_matrix_polynomial_bound.Frame s.s x (q' * E) ↔ N.real_pair_transform_condition D (lift E S q) y x := and_congr_right fun k => by
  have e' := mul_eq_one_comm.1 e
  have h' := h.algebraic_adjoin_of_dimension_gap (a.exi_104 e) e'
  have c : ∀ z, q *ᵥ q' *ᵥ z = z := fun z => by rw [mulVec_mulVec, e, one_mulVec]
  rw [pairing_condition_iff_profile k, and_iff_right ⟨_, h'⟩, hypersurface_evaluation_eq]
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := congrArg (S *ᵥ ·) (a.up e ((u.sta_101 lie_transform_eq.1 (h'.valuation_det_le_of_span k) _).1 (f.fg_adjoin_and_is_transcendence_basis u)))
    simp only [← mulVec_mulVec, c, ← (h.transform_intertwines_block _ _).1, sub_sub_sub_cancel_left] at this
    rwa [mulVec_sub q, c, mulVec_sub S, h.matrix_transform_bound_mono_1 k, ← add_zero (S *ᵥ _), ← sub_self (block_mem_lie_algebra_iff y), ← congrArg (block_mem_lie_algebra_iff y - ·) (h.matrix_transform_bound_mono_1 m),
      ← exists_polynomial_lift_of_coeff_mem] at this
  · have := (a.exi_104 e).up e' ((h.corrected_block_intertwines_1 _ _).1.symm.trans (congrArg (E *ᵥ ·) u))
    rw [mulVec_sub, h.exists_polynomial_over_subfield, mulVec_sub, mulVec_mulVec _ q' q, e', one_mulVec, mulVec_mulVec] at this
    simpa only [sub_sub_sub_eq, add_sub_add_right_eq_sub, sub_add_cancel, sub_sub, add_sub_cancel] using
      f.fg_adjoin_and_is_transcendence_basis ((f.sta_101 lie_transform_eq.1 (h.valuation_det_le_of_span m) _).2 ((this.sta_101 (h'.valuation_det_le_of_span k) (h.valuation_det_le_of_span m) _).1 this))

end finite_scale_index.PadicLieComparison.Q
