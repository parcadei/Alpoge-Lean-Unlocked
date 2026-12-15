import P.FaithfulKillingRepresentation_M93877
import P.PolynomialExpressionBoundMapOfMonomial_M98433
import P.DerivationFinsetProd_M31363
import P.PadicComplexValuation_M14512
import P.IsIntegralOfPrimeLocalTests_M04683

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixPolynomialMethods
open finite_scale_index finite_scale_index.L Matrix
variable {K : Type} [Field K] [CharZero K]
section
variable {n : ℕ} {A E F H H' : transform_compatible n K} {u v : complex_coordinate_condition n K} {l : ℤ}

def exists_embedding_of_dvd_discr (H : transform_compatible n K) (v : complex_coordinate_condition n K) : Prop := H *ᵥ H *ᵥ H *ᵥ H *ᵥ H *ᵥ v = (5 : K) • H *ᵥ H *ᵥ H *ᵥ v - (4 : K) • H *ᵥ v
def power_series_lift_of_generators (H : transform_compatible n K) (c : ℤ) (v w : complex_coordinate_condition n K) : complex_coordinate_condition n K := H *ᵥ w + (c : K) • v
def weighted_derivative_sequence (H : transform_compatible n K) (l : ℤ) (v : complex_coordinate_condition n K) : complex_coordinate_condition n K :=
  (24 : K)⁻¹ • power_series_lift_of_generators H (l ^ 4 - 5 * l ^ 2 + 4) v (power_series_lift_of_generators H (l ^ 3 - 5 * l) v (power_series_lift_of_generators H (l ^ 2 - 5) v (power_series_lift_of_generators H l v v)))
theorem spectral_projector_mul_vec (p : exists_embedding_of_dvd_discr H v) (b : |l| ≤ 2) : H *ᵥ weighted_derivative_sequence H l v = (l : K) • weighted_derivative_sequence H l v := by
  simp only [weighted_derivative_sequence, power_series_lift_of_generators, mulVec_add, mulVec_smul]
  rw [p]
  obtain ⟨b, c⟩ := abs_le.1 b
  interval_cases l <;> (push_cast; module)
theorem mem_of_weight_components_mem (H : transform_compatible n K) {W : Submodule K (complex_coordinate_condition n K)} (h : ∀ l : ℤ, |l| ≤ 2 → weighted_derivative_sequence H l v ∈ W) : v ∈ W := by
  have : v = weighted_derivative_sequence H (-2) v + (-4 : K) • weighted_derivative_sequence H (-1) v + (6 : K) • weighted_derivative_sequence H 0 v + (-4 : K) • weighted_derivative_sequence H 1 v + weighted_derivative_sequence H 2 v := by
    simp only [weighted_derivative_sequence, power_series_lift_of_generators, mulVec_add, mulVec_smul]; push_cast; module
  rw [this]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (h _ (by decide)) (W.smul_mem _ (h _ (by decide))))
    (W.smul_mem _ (h _ (by decide)))) (W.smul_mem _ (h _ (by decide)))) (h _ (by decide))
theorem weighted_derivative_eigenvector {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v) (w : A *ᵥ v = μ • v) : A *ᵥ weighted_derivative_sequence H l v = μ • weighted_derivative_sequence H l v := by
  simp only [weighted_derivative_sequence, power_series_lift_of_generators, mulVec_add, mulVec_smul, c, w]; module
theorem mul_vec_weight_neg_two_eq {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v - μ • A *ᵥ v) (w : A *ᵥ v = u) (q : H *ᵥ u = (μ - 2) • u) :
    A *ᵥ weighted_derivative_sequence H (-2) v = u := by
  simp only [weighted_derivative_sequence, power_series_lift_of_generators, mulVec_add, mulVec_sub, mulVec_smul, c, w, q]; push_cast; module
theorem differential_elimination_bound (p : exists_embedding_of_dvd_discr H v) (w : H *ᵥ v = (l : K) • v) (b : 2 < |l|) : v = 0 := by
  have z : (((l + 2) * (l + 1) * l * (l - 1) * (l - 2) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by
    simp only [ne_eq, mul_eq_zero, not_or]; rcases lt_abs.1 b with b | b <;> omega)
  simp only [exists_embedding_of_dvd_discr, w, mulVec_smul] at p
  refine (smul_eq_zero.1 ?_).resolve_left z
  push_cast
  linear_combination (norm := module) p

variable (spe_100 : ∀ v, E *ᵥ E *ᵥ E *ᵥ v = 0) (lie_generators_eq_smul : ∀ v, E *ᵥ F *ᵥ v = F *ᵥ E *ᵥ v + H *ᵥ v)
  (he : ∀ v, H *ᵥ E *ᵥ v = E *ᵥ H *ᵥ v + (2 : K) • E *ᵥ v)
include spe_100 lie_generators_eq_smul he
theorem exists_adjoin_generator_smul_sq (v) : E *ᵥ E *ᵥ H *ᵥ v = (-2 : K) • E *ᵥ E *ᵥ v := by
  have := spe_100 (F *ᵥ v)
  simp only [lie_generators_eq_smul, he, mulVec_add, mulVec_smul] at this
  rw [spe_100, mulVec_zero] at this
  linear_combination (norm := module) (3 : K)⁻¹ • this
theorem adjoint_square_on_raised_vector (z : E *ᵥ E *ᵥ v = 0) : H *ᵥ H *ᵥ E *ᵥ v = (3 : K) • H *ᵥ E *ᵥ v - (2 : K) • E *ᵥ v := by
  have : H *ᵥ E *ᵥ E *ᵥ F *ᵥ v = (2 : K) • E *ᵥ E *ᵥ F *ᵥ v := by
    generalize F *ᵥ v = w
    simp only [he, mulVec_add, mulVec_smul, exists_adjoin_generator_smul_sq spe_100 lie_generators_eq_smul he]; module
  simp only [lie_generators_eq_smul, he, mulVec_add, mulVec_smul, z, mulVec_zero] at this ⊢
  linear_combination (norm := module) (2 : K)⁻¹ • this
theorem derivation_constraint_of_nonsingular_jacobian (z : E *ᵥ v = 0) : H *ᵥ H *ᵥ H *ᵥ v = (3 : K) • H *ᵥ H *ᵥ v - (2 : K) • H *ᵥ v := by
  have e : E *ᵥ F *ᵥ v = H *ᵥ v := by rw [lie_generators_eq_smul, z, mulVec_zero, zero_add]
  refine e ▸ adjoint_square_on_raised_vector spe_100 lie_generators_eq_smul he ?_
  simpa only [e, z, mulVec_zero, smul_zero, add_zero] using (he v).symm
theorem embedding_of_shifted_kernel (z : E *ᵥ (H *ᵥ v + (2 : K) • v) = 0) : exists_embedding_of_dvd_discr H v := by
  have k := derivation_constraint_of_nonsingular_jacobian spe_100 lie_generators_eq_smul he z
  have k' := congrArg (H *ᵥ ·) k
  simp only [exists_embedding_of_dvd_discr, mulVec_add, mulVec_sub, mulVec_smul] at k k' ⊢
  linear_combination (norm := module) k + k'
theorem determinant_equations_of_local_bounds (v) : E *ᵥ (H *ᵥ H *ᵥ H *ᵥ v + (3 : K) • H *ᵥ H *ᵥ v + (2 : K) • H *ᵥ v) = 0 := by
  have := adjoint_square_on_raised_vector spe_100 lie_generators_eq_smul he (v := H *ᵥ v + (2 : K) • v) (by simp only [mulVec_add, mulVec_smul, exists_adjoin_generator_smul_sq spe_100 lie_generators_eq_smul he]; module)
  simp only [he, mulVec_add, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
theorem mul_vec_mem (v) : exists_embedding_of_dvd_discr H (H *ᵥ v) := by
  have k := derivation_constraint_of_nonsingular_jacobian spe_100 lie_generators_eq_smul he (determinant_equations_of_local_bounds spe_100 lie_generators_eq_smul he v)
  simp only [exists_embedding_of_dvd_discr, mulVec_add, mulVec_smul] at k ⊢
  linear_combination (norm := module) k
variable (hf : ∀ v, H *ᵥ F *ᵥ v = F *ᵥ H *ᵥ v - (2 : K) • F *ᵥ v)
include hf
theorem sq_le_sum_coeff_mul_sum_norm (z : H *ᵥ H *ᵥ v = 0) : H *ᵥ v = 0 := by
  have h1 : E *ᵥ H *ᵥ v = 0 := by
    have := determinant_equations_of_local_bounds spe_100 lie_generators_eq_smul he v
    simp only [z, mulVec_add, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h2 : E *ᵥ E *ᵥ v = 0 := by
    have := exists_adjoin_generator_smul_sq spe_100 lie_generators_eq_smul he v
    rw [h1, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h3 : F *ᵥ H *ᵥ v = 0 := by
    have := mul_vec_mem spe_100 lie_generators_eq_smul he (F *ᵥ v)
    simp only [exists_embedding_of_dvd_discr, hf, z, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (-48 : K)⁻¹ • this
  have h4 : F *ᵥ F *ᵥ v = 0 := by
    have := mul_vec_mem spe_100 lie_generators_eq_smul he (F *ᵥ F *ᵥ v)
    simp only [exists_embedding_of_dvd_discr, hf, h3, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2880 : K)⁻¹ • this
  have h5 : E *ᵥ E *ᵥ F *ᵥ F *ᵥ v = 0 := by rw [h4, mulVec_zero, mulVec_zero]
  simp only [lie_generators_eq_smul, he, hf, h1, h2, h3, mulVec_add, mulVec_sub, mulVec_smul, mulVec_zero] at h5
  linear_combination (norm := module) (-2 : K)⁻¹ • h5
theorem closed_pair_orbit_bound (v) : exists_embedding_of_dvd_discr H v := by
  have k := mul_vec_mem spe_100 lie_generators_eq_smul he v
  have := sq_le_sum_coeff_mul_sum_norm spe_100 lie_generators_eq_smul he hf (v := H *ᵥ H *ᵥ H *ᵥ H *ᵥ v - (5 : K) • H *ᵥ H *ᵥ v + (4 : K) • v) (by
    simp only [exists_embedding_of_dvd_discr, mulVec_add, mulVec_sub, mulVec_smul] at k ⊢; linear_combination (norm := module) k)
  simp only [exists_embedding_of_dvd_discr, mulVec_add, mulVec_sub, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
end

variable {D : IsHypersurfacePresentation}
section
variable {e h f x v : complex_coordinate_condition D.n K} {μ ν : K}
def AdjointGeneratingTriple (e h f : complex_coordinate_condition D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
omit [CharZero K] in
theorem curve_point_vanishing_of_fiber_hypotheses (t : ad D.L K e ^ 3 = 0) (v) : ad D.L K e *ᵥ ad D.L K e *ᵥ ad D.L K e *ᵥ v = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', t, zero_mulVec]
omit [CharZero K] in
theorem valuation_det_le_of_span (t : ad D.L K e *ᵥ f = h) (v) : ad D.L K e *ᵥ ad D.L K f *ᵥ v = ad D.L K f *ᵥ ad D.L K e *ᵥ v + ad D.L K h *ᵥ v := by
  rw [exists_section_derivative_matrix, t, add_comm]
omit [CharZero K] in
theorem bounded_weighted_family_estimate (t : ad D.L K h *ᵥ e = μ • e) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v + μ • ad D.L K e *ᵥ v := by
  rw [valuation_det_le_of_span t, ad_smul_of_comm_ring, smul_mulVec]
omit [CharZero K] in
theorem ad_eigenvalue_add (t : ad D.L K h *ᵥ e = μ • e) (s : ad D.L K h *ᵥ v = ν • v) :
    ad D.L K h *ᵥ ad D.L K e *ᵥ v = (ν + μ) • ad D.L K e *ᵥ v := by rw [bounded_weighted_family_estimate t, s, mulVec_smul, add_smul]
omit [CharZero K] in
theorem smooth_mollifier_commutator_deriv_bound (t : ad D.L K h *ᵥ e = 0) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v := by
  rw [valuation_det_le_of_span t, ad_zero_2, zero_mulVec, add_zero]
theorem ad_property_of_generating_triple (t : AdjointGeneratingTriple e h f) (v) : exists_embedding_of_dvd_discr (ad D.L K h) v := closed_pair_orbit_bound (curve_point_vanishing_of_fiber_hypotheses t.1) (valuation_det_le_of_span t.2.1) (bounded_weighted_family_estimate t.2.2.1) (fun v => by
  rw [valuation_det_le_of_span t.2.2.2, ad_neg_2, ad_smul_of_comm_ring, neg_mulVec, smul_mulVec, sub_eq_add_neg]) v
theorem generating_triple_of_weighted_derivative (t : ad D.L K e ^ 3 = 0) (s : (ad D.L K e * ad D.L K e) *ᵥ f = (-2 : K) • e) :
    AdjointGeneratingTriple e (ad D.L K e *ᵥ f) (weighted_derivative_sequence (ad D.L K (ad D.L K e *ᵥ f)) (-2) f) := by
  have w : ad D.L K (ad D.L K e *ᵥ f) *ᵥ e = (2 : K) • e := by rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, s, neg_smul, neg_neg]
  refine ⟨t, mul_vec_weight_neg_two_eq (fun v => eq_sub_of_add_eq (bounded_weighted_family_estimate w v).symm) rfl (by rw [ad_mul_vec_self_1, sub_self, zero_smul]), w, ?_⟩
  rw [spectral_projector_mul_vec (embedding_of_shifted_kernel (curve_point_vanishing_of_fiber_hypotheses t) (valuation_det_le_of_span rfl) (bounded_weighted_family_estimate w) (by rw [mulVec_add, mulVec_smul, ← bounded_weighted_family_estimate w, ad_mul_vec_self_1])) (by decide)]
  push_cast; module
theorem differential_height_of_unit_implication (t : AdjointGeneratingTriple e h f) (o : ∀ l : ℤ, -1 ≤ l → ∀ w, ad D.L K h *ᵥ w = (l : K) • w → w ⬝ᵥ scaled_mul_mem_filtration D.L K *ᵥ x = 0) :
    ad D.L K h *ᵥ x = (2 : K) • x := by
  refine sub_eq_zero.1 (growth_subalgebra.coordinate_relation_set.faithful_killing_representation (killing_det_ne_zero D.mem) fun v => ?_)
  refine mem_of_weight_components_mem (ad D.L K h) (W := LinearMap.ker ((dotProductBilin K K).flip _)) fun l b => ?_
  have g := spectral_projector_mul_vec (ad_property_of_generating_triple t v) b
  show weighted_derivative_sequence _ l v ⬝ᵥ _ = 0
  generalize weighted_derivative_sequence _ l v = w at g
  have k := ad_skew_adjoint (L := D.L) h w x
  rw [g, smul_dotProduct] at k
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← neg_eq_iff_eq_neg.2 k]
  rcases (abs_le.1 b).1.eq_or_lt with rfl | c
  · push_cast; module
  · rw [o l c w g]; module
theorem prime_quotient_substitution_relations {h₁ h₂ : complex_coordinate_condition D.n K} {l₁ l₂ : ℤ} (t : ad D.L K e *ᵥ f = h) (p₁ : ∀ v, exists_embedding_of_dvd_discr (ad D.L K h₁) v) (p₂ : ∀ v, exists_embedding_of_dvd_discr (ad D.L K h₂) v)
    (w₁ : ad D.L K h₁ *ᵥ e = (2 : K) • e) (w₂ : ad D.L K h₂ *ᵥ f = (-2 : K) • f) (v₁ : ad D.L K h₁ *ᵥ v = (l₁ : K) • v)
    (v₂ : ad D.L K h₂ *ᵥ v = (l₂ : K) • v) (b₁ : 0 < l₁) (b₂ : l₂ < 0) : ad D.L K h *ᵥ v = 0 := by
  have := valuation_det_le_of_span t v
  rw [differential_elimination_bound (l := l₁ + 2) (p₁ (ad D.L K e *ᵥ v)) (by push_cast; exact ad_eigenvalue_add w₁ v₁) (lt_abs.2 (.inl (by omega))),
    differential_elimination_bound (l := l₂ + -2) (p₂ (ad D.L K f *ᵥ v)) (by push_cast; exact ad_eigenvalue_add w₂ v₂) (lt_abs.2 (.inr (by omega))), mulVec_zero, mulVec_zero, zero_add] at this
  exact this.symm
end

open PolynomialMethods.B PolynomialMethods.B.FieldMatrixSubspaces Finset
open PolynomialMatrix_4 (E)
variable {R Q j k a : ℕ} {e x v w : complex_coordinate_condition D.n ℚ} {q : ℚ}
theorem height_axioms_of_dependence_1 (h : is_dependent_over_set R q) : HeightAxioms R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, K.ValuedSubfields_1.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := K.ValuedSubfields_1.exi_104 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ K.ValuedSubfields_1.den p1 c' e']
open Polynomial in
theorem dependent_of_height_axioms (h : HeightAxioms R q) : is_dependent_over_set R q := by
  have a0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  refine ⟨C (q.den : ℤ) * X + C (-q.num), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)),
    natDegree_linear_le.trans (q.den_pos.trans_le h.2), fun i => ?_, by simp⟩
  have := h.1
  have := h.2
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, Int.abs_eq_natAbs]
  split_ifs <;> omega
theorem lie_preservation_equations (g : ContainsSpecialLinear_1 R) (l : k ≤ 9 * (R * R)) : E k R ≤ A 1 R := by
  have t : ∀ x j, PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [PolynomialMatrix_4.refinement_succ_eq_mul, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  have u : ∀ k, E k R ≤ ack 5 (R + 2 * k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 5 R).le
    | succ k i =>
      rw [PolynomialMatrix_4.growth_succ_1, show R + 2 * (k + 1) = R + 2 * k + 1 + 1 from rfl, ack_succ_succ 4, ack_succ_succ 4]
      exact (t _ _).trans (ack_mono_right 4 ((show _ ≤ ack 2 (ack 5 (R + 2 * k)) by rw [ack_two]; omega).trans
        (ack_mono_left _ (show 2 ≤ 4 by omega))))
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by unfold ContainsSpecialLinear_1 at g; omega⟩
  refine (u k).trans (le_of_le_of_eq (ack_mono_right 5 (le_trans ?_ ((N.con_101 r).trans (N.exi_138 r)))) (ack_succ_succ 5 r).symm)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 ≤ r + 3 by omega))
  have : 20 * (r + 3) ^ 2 ≤ (r + 3) * (r + 3) ^ 2 := Nat.mul_le_mul_right _ (by unfold ContainsSpecialLinear_1 at g; omega)
  nlinarith
theorem is_transcendence_basis_sum_elim {n : ℕ} {T : Set (complex_coordinate_condition n ℤ)} (h : ⊤ ≤ Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' T)) : ∃ P : transform_compatible n ℤ, P.det ≠ 0 ∧ ∀ i, Pᵀ i ∈ T := by
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' ℚ fun w : T => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w.1
  rw [Set.image_eq_range, ← s] at h
  let σ := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk l h)
  refine ⟨(of fun i => (f (σ i)).1)ᵀ, fun z => ?_, fun i => (f (σ i)).2⟩
  have : IsUnit (of fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (f (σ i)).1) := linearIndependent_rows_iff_isUnit.1 (l.comp σ σ.injective)
  rw [det_transpose] at z
  exact ((isUnit_iff_isUnit_det _).1 this).ne_zero ((Int.cast_det (R := ℚ) _).symm.trans ((congrArg _ z).trans Int.cast_zero))

def valuation_tuple_equivalent (R j : ℕ) (v : complex_coordinate_condition D.n ℚ) : Prop := ∀ i, HeightAxioms (E j R) (v i)
theorem valuation_tuple_equivalent.mono (h : valuation_tuple_equivalent R j v) (l : j ≤ k) : valuation_tuple_equivalent R k v := fun i => log_height_monomials_le_1 (h i) (PolynomialMatrix_4.exp_bound_mono l R)
theorem valuation_tuple_equivalent.height_bound_of_local_estimates (h : valuation_tuple_equivalent R j v) (k i) : residue_subgroup k (E j R) (v i) := .measure_singleton_eq_zero (h i) le_rfl
theorem exists_homogenization {c : ℤ} (b : |c| ≤ 99) : residue_subgroup j Q c := ⟨99, height_le_of_embedding_bounds b (by decide), .exists_exponential_counting_parameters⟩
theorem wed_100 (g : ContainsSpecialLinear_1 Q) (l : D.n ≤ Q) {M : transform_compatible D.n ℚ} (m : rational_matrix_bound j Q M) (b : ∀ i, residue_subgroup j Q (v i)) (i) : residue_subgroup (j + 4) Q ((M *ᵥ v) i) :=
  residue_subgroup.pol_100 g (.measure_singleton_eq_zero ((Fintype.card_fin _).trans_le l)) fun i' => (m i i').mul (b i')
theorem transfer_derivation_bounds (g : ContainsSpecialLinear_1 Q) (l : D.n ≤ Q) {M : transform_compatible D.n ℚ} (m : rational_matrix_bound 4 Q M) (b : ∀ i, residue_subgroup 0 Q (v i)) {c : ℤ} (d : |c| ≤ 99)
    (p : ∀ i, residue_subgroup j Q (w i)) (i) : residue_subgroup (j + 10) Q (power_series_lift_of_generators M c v w i) :=
  (wed_100 (j := j + 4) g l m.mono (fun i => (p i).mono) i).add ((exists_homogenization d).mul (b i)).mono
variable (g : ContainsSpecialLinear_1 R) (s : projective_point_field_condition D.L R)
include g
theorem exists_bounded_integral_lift (h : valuation_tuple_equivalent R j v) : ∃ (d : ℚ) (w : complex_coordinate_condition D.n ℤ), d ≠ 0 ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w = d • v ∧ ∀ i, |w i| ≤ E (j + 1) R := by
  have p := (E j R).factorial_pos
  refine ⟨(E j R).factorial, fun i => (((E j R).factorial : ℚ) * v i).num, Nat.cast_ne_zero.2 p.ne', funext fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, e⟩ := Nat.dvd_factorial (v i).den_pos (h i).2
    refine Rat.coe_int_num_of_den_eq_one ?_
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  · rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 ((residue_subgroup.mul ⟨_, ⟨by simp, p⟩, (PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := 0) le_rfl).norm_group_error_le⟩ (h.height_bound_of_local_estimates 2 i)).con_101 g).1
include s
theorem intertwine_adjoint_embedding (h : valuation_tuple_equivalent R j x) : rational_matrix_bound 4 (E j R) (ad D.L ℚ x) := rational_matrix_bound_ad s (PolynomialMatrix_4.ContainsSpecialLinear_1.E g j) (PolynomialMatrix_4.le_expansion j R) (h.height_bound_of_local_estimates 0)
theorem central_component_lie_bracket (h : valuation_tuple_equivalent R j x) (b : valuation_tuple_equivalent R j v) : valuation_tuple_equivalent R (j + 1) (ad D.L ℚ x *ᵥ v) := fun i =>
  (wed_100 (PolynomialMatrix_4.ContainsSpecialLinear_1.E g j) (PolynomialMatrix_4.exists_alg_hom_of_relations j s.1) (intertwine_adjoint_embedding g s h) (b.height_bound_of_local_estimates 4) i).con_101 g
theorem weighted_derivative_tuple_bound (h : valuation_tuple_equivalent R j x) (b : valuation_tuple_equivalent R j v) {l : ℤ} (c : |l| ≤ 2) : valuation_tuple_equivalent R (j + 1) (weighted_derivative_sequence (ad D.L ℚ x) l v) := fun i => by
  have t := fun j' w => @transfer_derivation_bounds D _ j' v w (PolynomialMatrix_4.ContainsSpecialLinear_1.E g j) (PolynomialMatrix_4.exists_alg_hom_of_relations j s.1) _ (intertwine_adjoint_embedding g s h) (b.height_bound_of_local_estimates 0)
  obtain ⟨c, d⟩ := abs_le.1 c
  refine (residue_subgroup.mul ((exists_homogenization (c := 24) (by decide)).imp fun _ a => ⟨height_axioms_inv a.1, a.2⟩)
    (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (b.height_bound_of_local_estimates 0)))) i)).con_101 g <;> interval_cases l <;> decide
theorem exists_double_ad_preimage (h : valuation_tuple_equivalent R j e) (c : ad D.L ℚ e ^ 3 = 0) : ∃ z, valuation_tuple_equivalent R (j + 3) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e := by
  obtain ⟨z, hz'⟩ := growth_subalgebra.coordinate_relation_set.exists_ad_sq_mul_vec_eq (killing_det_ne_zero D.mem) ⟨3, c⟩
  have n := fun j => (Fintype.card_fin _).trans_le (PolynomialMatrix_4.exists_alg_hom_of_relations j s.1)
  obtain ⟨G, p, b⟩ := polynomial_expression_bound_map_of_monomials _ _ _ _ (PolynomialMatrix_4.ContainsSpecialLinear_1.E g (j + 1)) (n _) (n _) fun x y =>
    (rational_matrix_bound.mul (PolynomialMatrix_4.ContainsSpecialLinear_1.E g j) (n j) (intertwine_adjoint_embedding g s h) (intertwine_adjoint_embedding g s h) x y).con_101 g
  refine ⟨G *ᵥ ((-2 : ℚ) • e), fun i => (wed_100 (j := 1) (PolynomialMatrix_4.ContainsSpecialLinear_1.E g (j + 2)) (PolynomialMatrix_4.exists_alg_hom_of_relations _ s.1) (fun x y => .measure_singleton_eq_zero (b x y) le_rfl)
    (fun i => (exists_homogenization (c := -2) (by decide)).mul ((h.mono (by omega)).height_bound_of_local_estimates 0 i)) i).con_101 g, ?_⟩
  generalize ad D.L ℚ e * ad D.L ℚ e = M at *
  rw [← hz', mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, p]
theorem parabolic_conjugation_integrality {h : Fin a → complex_coordinate_condition D.n ℚ} (b : valuation_tuple_equivalent R j e) (c : ad D.L ℚ e ^ 3 = 0) (t : Finset (Fin a))
    (H : ∀ l ∈ t, valuation_tuple_equivalent R j (h l) ∧ (∀ v, exists_embedding_of_dvd_discr (ad D.L ℚ (h l)) v) ∧ ad D.L ℚ (h l) *ᵥ e = (2 : ℚ) • e ∧ ∀ k ∈ t, ad D.L ℚ (h k) *ᵥ h l = 0) :
    ∃ z, valuation_tuple_equivalent R (j + 3 + #t) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e ∧ ∀ l ∈ t, ad D.L ℚ (h l) *ᵥ z = (-2 : ℚ) • z := by
  induction t using Finset.cons_induction with
  | empty => exact (exists_double_ad_preimage g s b c).imp fun z a => ⟨a.1, a.2, by simp⟩
  | cons k t m ih =>
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := ih fun l p => let ⟨a, b, c, d⟩ := H l (mem_cons_of_mem p); ⟨a, b, c, fun k q => d k (mem_cons_of_mem q)⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := H k (mem_cons_self _ _)
    refine ⟨weighted_derivative_sequence (ad D.L ℚ (h k)) (-2) z, card_cons m ▸ weighted_derivative_tuple_bound g s (shifted_commutator_sandwich_eq_zero.mono (by omega)) map_zeta_ratio_inv_action (by decide), mul_vec_weight_neg_two_eq (μ := 4) (fun v => ?_) determinant_product_equations_of_fintype ?_,
      (forall_mem_cons _ _).2 ⟨spectral_projector_mul_vec (mul_106 z) (by decide), fun l p => weighted_derivative_eigenvector (smooth_mollifier_commutator_deriv_bound (scaled_product_le_scaled_sq l (mem_cons_of_mem p))) (unit_equation_ratio_height_le l p)⟩⟩
    · simp only [← mulVec_mulVec, bounded_weighted_family_estimate ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mulVec_add, mulVec_smul]; module
    · rw [mulVec_smul, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]; module
theorem exists_rational_coordinate_family {e : Fin a → complex_coordinate_condition D.n ℚ} (b : ∀ k, valuation_tuple_equivalent R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, AdjointGeneratingTriple (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) (t : Finset (Fin a)) :
    ∃ p : Fin a → complex_coordinate_condition D.n ℚ × complex_coordinate_condition D.n ℚ, ∀ k ∈ t, valuation_tuple_equivalent R (#t * (a + 5) + 1) (p k).1 ∧ valuation_tuple_equivalent R (#t * (a + 5) + 1) (p k).2 ∧
      AdjointGeneratingTriple (e k) (p k).1 (p k).2 ∧ ∀ l ∈ t, (k ≤ l → ad D.L ℚ (p l).1 *ᵥ (p k).2 = (-2 : ℚ) • (p k).2) ∧ ad D.L ℚ (p l).1 *ᵥ (p k).1 = 0 := by
  induction t using Finset.induction_on_min with
  | empty => exact ⟨0, by simp⟩
  | insert k t m ih =>
    obtain ⟨p, H⟩ := ih
    have w := fun l o => key l _ _ (H l o).2.2.1 k (m l o).le
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := parabolic_conjugation_integrality g s ((b k).mono le_add_self) (c k) t fun l o =>
      ⟨(H l o).1, ad_property_of_generating_triple (H l o).2.2.1, w l o, fun i r => ((H l o).2.2.2 i r).2⟩
    have T := generating_triple_of_weighted_derivative (c k) determinant_product_equations_of_fintype
    have h0 : ∀ l ∈ t, ad D.L ℚ (p l).1 *ᵥ ad D.L ℚ (e k) *ᵥ z = 0 := fun l o => by rw [ad_eigenvalue_add (w l o) (unit_equation_ratio_height_le l o)]; module
    have h1 := central_component_lie_bracket g s ((b k).mono (by omega)) map_zeta_ratio_inv_action
    have h2 := weighted_derivative_tuple_bound g s h1 (map_zeta_ratio_inv_action.mono (by omega)) (l := -2) (by decide)
    have coeff_add_2 : #t ≤ a := (card_le_univ t).trans_eq (Fintype.card_fin a)
    have u : ∀ x, ∀ l ∈ t, Function.update p k x l = p l := fun x l o => Function.update_of_ne (m l o).ne' _ _
    rw [card_insert_of_notMem fun o => (m k o).false, add_one_mul]
    generalize ad D.L ℚ (e k) *ᵥ z = y at *
    use Function.update p k (y, weighted_derivative_sequence (ad D.L ℚ y) (-2) z)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩
    · rw [Function.update_self]
      refine ⟨h1.mono (by omega), h2.mono (by omega), T, (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩⟩
      · rw [Function.update_self]; exact ⟨fun _ => T.2.2.2.trans (neg_smul _ _).symm, ad_mul_vec_self_1 _⟩
      · rw [u _ l o]; exact ⟨fun _ => weighted_derivative_eigenvector (smooth_mollifier_commutator_deriv_bound (h0 l o)) (unit_equation_ratio_height_le l o), h0 l o⟩
    obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := H l o
    rw [u _ l o]
    refine ⟨l1.mono (by omega), exists_square_decomposition_of_quartic.mono (by omega), exi_119, (forall_mem_insert _ _ _).2 ⟨?_, fun i r => ?_⟩⟩
    · rw [Function.update_self]; exact ⟨fun x => absurd (m l o) x.not_gt, by rw [ad_mul_vec_eq_neg_swap, h0 l o, neg_zero]⟩
    · rw [u _ i r]; exact exists_affine_fourth_power_repr i r
theorem isolate_weight_component {h : Fin a → complex_coordinate_condition D.n ℚ} (b : ∀ k, valuation_tuple_equivalent R j (h k)) (p : ∀ k v, exists_embedding_of_dvd_discr (ad D.L ℚ (h k)) v) (c : ∀ k l, ad D.L ℚ (h k) *ᵥ h l = 0)
    (t : Finset (Fin a)) : ⊤ ≤ Submodule.span ℚ {v | valuation_tuple_equivalent R (j + 1 + #t) v ∧ ∀ k ∈ t, ∃ l : ℤ, ad D.L ℚ (h k) *ᵥ v = (l : ℚ) • v} := by
  induction t using Finset.cons_induction with
  | empty =>
    refine (Pi.basisFun ℚ _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨fun x => ?_, by simp⟩))
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact (residue_subgroup.computable_ite _ (residue_subgroup.tendsto_of_flat_valuation_transfer (j := 0))).con_101 g
  | cons k t m ih =>
    exact ih.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => mem_of_weight_components_mem (ad D.L ℚ (h k)) fun l d => Submodule.subset_span
      ⟨card_cons m ▸ weighted_derivative_tuple_bound g s ((b k).mono (by omega)) v1 d, (forall_mem_cons _ _).2 ⟨⟨l, spectral_projector_mul_vec (p k v) d⟩,
        fun i r => (v2 i r).imp fun _ => weighted_derivative_eigenvector (smooth_mollifier_commutator_deriv_bound (c i k))⟩⟩)
theorem hypersurface_bound_of_jacobian (la : a ≤ R) {e : Fin a → complex_coordinate_condition D.n ℚ} (b : ∀ k, valuation_tuple_equivalent R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, AdjointGeneratingTriple (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) :
    ∃ (h f : Fin a → complex_coordinate_condition D.n ℚ) (P : transform_compatible D.n ℤ) (l : Fin a → Fin D.n → ℤ), (∀ k i, is_dependent_over_set (A 1 R) (h k i)) ∧ (∀ k i, is_dependent_over_set (A 1 R) (f k i)) ∧
      P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, AdjointGeneratingTriple (e k) (h k) (f k) ∧ (∀ j, ad D.L ℚ (h k) *ᵥ h j = 0) ∧
        ∀ i, ad D.L ℚ (h k) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pᵀ i) = (l k i : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pᵀ i) ∧ ∀ j, 0 < l k i → 0 ≤ l j i := by
  obtain ⟨p, H⟩ := exists_rational_coordinate_family g s b c key univ
  simp only [mem_univ, forall_true_left, card_fin] at H
  choose H1 H2 binary_cubic_covariant valuation_absolute_value_bound_2 polynomial_descent_property using H
  have e1 := isolate_weight_component g s H1 (fun k => ad_property_of_generating_triple (binary_cubic_covariant k)) (fun k l => polynomial_descent_property l k) univ
  simp only [mem_univ, forall_true_left, card_fin] at e1
  have y : E (a * (a + 5) + 1 + 1 + a + 1) R ≤ A 1 R := lie_preservation_equations g (by unfold ContainsSpecialLinear_1 at g; nlinarith)
  obtain ⟨P, d, o⟩ := is_transcendence_basis_sum_elim (T := {w | (∀ i, |w i| ≤ A 1 R) ∧ ∀ k, ∃ l : ℤ, ad D.L ℚ (p k).1 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w = (l : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w})
    (e1.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => by
      obtain ⟨d, w, d0, d1, d2⟩ := exists_bounded_integral_lift g v1
      exact (Submodule.smul_mem_iff _ d0).1 (Submodule.subset_span ⟨w, ⟨fun i => (d2 i).trans (Int.ofNat_le.2 y), fun k =>
        (v2 k).imp fun l z => by rw [d1, mulVec_smul, z, smul_comm]⟩, d1⟩)))
  choose def_101 l ist_100 using o
  refine ⟨_, _, P, fun k i => l i k, fun k i => dependent_of_height_axioms (log_height_monomials_le_1 ((H1 k).mono (by omega) i) y), fun k i =>
    dependent_of_height_axioms (log_height_monomials_le_1 ((H2 k).mono (by omega) i) y), d, fun i j => def_101 j i, fun k => ⟨binary_cubic_covariant k, fun j => polynomial_descent_property j k, fun i => ⟨ist_100 i k, fun j (z : 0 < l i k) => ?_⟩⟩⟩
  by_contra! z'
  have := prime_quotient_substitution_relations (binary_cubic_covariant (min j k)).2.1 (ad_property_of_generating_triple (binary_cubic_covariant k)) (ad_property_of_generating_triple (binary_cubic_covariant j)) (key k _ _ (binary_cubic_covariant k) _ (min_le_right _ _)) (valuation_absolute_value_bound_2 _ j (min_le_left _ _))
    (ist_100 i k) (ist_100 i j) z z'
  rw [ist_100, smul_eq_zero, Int.cast_eq_zero] at this
  rcases this with t | t
  · rcases min_choice j k with r | r <;> rw [r] at t <;> omega
  · exact d (det_eq_zero_of_column_eq_zero i fun x => Int.cast_eq_zero.1 (congrFun t x))

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixPolynomialMethods
