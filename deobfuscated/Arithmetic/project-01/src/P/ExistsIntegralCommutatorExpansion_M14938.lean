import P.ExistsBoundedRadicalCertificate_M02337
set_option autoImplicit false

noncomputable section
open MvPolynomial
namespace SmoothHypersurfaces_1.centralizes_rational_vector
namespace intermediate_field_analyticity_2
variable {R ι : Type} [Ring R] [Fintype ι] {s f : ι → R} {t x : R}
theorem sq_le_sum_coeff_mul_sum_norm [Algebra ℂ R] (a : ∀ i j, s i * s j + s j * s i = 0) (c : ∀ i j, Commute (s i) (f j)) (k : ∀ i j, Commute (f i) (f j)) :
    (∑ i, s i * f i) * ∑ i, s i * f i = 0 := by
  refine smul_right_injective R (two_ne_zero (α := ℂ)) (((two_smul ℂ _).trans ?_).trans (smul_zero _).symm)
  rw [Finset.sum_mul_sum]
  nth_rw 2 [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [(c j i).symm.mul_mul_mul_comm, (c i j).symm.mul_mul_mul_comm, (k j i).eq, ← add_mul, a, zero_mul]
theorem smooth_mollifier_commutator_deriv_bound (a : ∀ i, Commute (s i) x) (b : ∀ i, Commute (f i) x) : Commute (∑ i, s i * f i) x := .sum_left _ _ _ fun i _ => (a i).mul_left (b i)
theorem exists_integral_commutator_expansion (a : ∀ i, Commute (s i) x) : (∑ i, s i * f i) * x - x * ∑ i, s i * f i = ∑ i, s i * (f i * x - x * f i) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_sub, mul_assoc, ← mul_assoc x, ← (a i).eq, mul_assoc]
theorem ana_103 (a : ∀ i, Commute t (f i)) : (∑ i, s i * f i) * t + t * ∑ i, s i * f i = ∑ i, (s i * t + t * s i) * f i := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_mul, mul_assoc, mul_assoc, mul_assoc, (a i).eq]
end intermediate_field_analyticity_2
open intermediate_field_analyticity_2

theorem analytic_measure_of_radial_contraction_2 : EquivariantRadialContraction → analytic_measure_condition_3 := by
  intro h n S _ _ M F ζ
  have L := h n S M
  refine ⟨⟨M.map_mem_of_mem_adjoin_1 ζ, (L.mm ζ ζ).2.1, fun u v => ?_, (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).1) fun _ => (L.mm _ ζ).1).sub_left (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).1) fun i => (L.pm i ζ).2.1),
    (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).2.2.2) fun _ => (L.mm _ ζ).2.2).sub_left (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).2.2.2) fun i => (L.pm i ζ).2.2.1),
    (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).2.2.1) fun i => (L.pm i ζ).2.1).add_left (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).2.2.1) fun _ => (L.mm _ ζ).1),
    (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).2.1) fun i => (L.pm i ζ).2.2.1).add_left (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).2.1) fun _ => (L.mm _ ζ).2.2), ?_, ?_,
    sq_le_sum_coeff_mul_sum_norm (fun _ _ => M.operator_relations_of_anticommutation.anti _ _) (fun _ _ => (L.em _ _).1) fun _ _ => (L.mm _ _).1,
    sq_le_sum_coeff_mul_sum_norm (fun _ _ => M.operator_relations_of_anticommutation.anticommute _ _) (fun _ _ => (L.em _ _).2.2.2) fun _ _ => (L.mm _ _).2.2⟩, ?_, ?_, fun i => ?_, fun u => ?_⟩
  · rw [ProjectiveImageCriterion.A, ProjectiveImageCriterion.A', LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.em _ _).1.eq]; exact (M.map_mem_of_mem_adjoin_1 _ _ _).trans (M.operator_relations_of_anticommutation.adj _ _ _)
  · rw [ProjectiveImageCriterion.P, add_mul, mul_add, (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).1) fun _ => (L.mm ζ _).2.1.symm).eq, add_sub_add_right_eq_sub, exists_integral_commutator_expansion fun _ => (L.em _ ζ).1]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.pm i ζ).1]
  · rw [ProjectiveImageCriterion.P', add_mul, mul_add, (smooth_mollifier_commutator_deriv_bound (fun _ => (L.em _ ζ).2.2.2) fun _ => (L.mm _ ζ).2.1).eq, add_sub_add_right_eq_sub, ← neg_sub, exists_integral_commutator_expansion fun _ => (L.em _ ζ).2.2.2,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← (L.pm i ζ).2.2.2, ← mul_neg, neg_sub]
  · simp only [ProjectiveImageCriterion.D, ProjectiveImageCriterion.A, map_add, mul_add, Finset.sum_add_distrib, add_sub_right_comm]
  · simp only [ProjectiveImageCriterion.D', ProjectiveImageCriterion.A', map_add, L.add', mul_add, Finset.sum_add_distrib, add_sub_right_comm]
  · rw [ProjectiveImageCriterion.D, ProjectiveImageCriterion.A, sub_mul, mul_sub, ← add_sub_add_comm, ana_103 fun _ => (L.em _ _).2.2.1, ana_103 fun _ => (L.f670928 _ _).2.2.2]
    simp [M.operator_relations_of_anticommutation.operator_relations_of_anticommutation]
  · rw [ProjectiveImageCriterion.D, ProjectiveImageCriterion.A, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sub, map_sum, map_sum]
    refine sub_eq_zero.2 ((Finset.sum_eq_zero fun i _ => M.vanishes_on_left i _).trans (Finset.sum_eq_zero fun i _ => ?_).symm)
    rw [(L.f670928 _ _).2.1.eq]
    simp [ProjectiveImageCriterion.p', M.right_eq_left]

end SmoothHypersurfaces_1.centralizes_rational_vector
