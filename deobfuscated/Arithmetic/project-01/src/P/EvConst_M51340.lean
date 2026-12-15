import P.ExistsRightInverseMinorBound_M73061
import P.LinearIndependentEvaluatedFamily_M11122
import P.AnalyticBoundOfArithmeticData_M93385
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
open E291425 (finrank_adjoin_le_card_of_galois_labels Place_1)
variable {δ : ℕ} (S : UltrafilterSpecialization δ)
def ev (j : ℤ) (A : GeneratedDegreeBound S.extended_coordinate_values 2) (n : ℕ) : Φ := aeval hom_200 (bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n A))
theorem ev_const (j : ℤ) (c : S.extended_coordinate_values) : exists_congruent_lift_of_small_coordinates Φ (ev S j (C c)) = exists_congruent_lift_of_small_coordinates Φ fun n => algebraMap base_field Φ (exists_finite_level_representatives (c : Q) n) :=
  Germ.coe_eq.2 ((S.eventually_specialize_constant (τ := Fin 3) c).mono fun n h => by rw [ev, h, bind₁_C_right, aeval_C])
def germ_hom (j : ℤ) : GeneratedDegreeBound S.extended_coordinate_values 2 →+* Germ root_coroot_span Φ := RingHom.mk' ⟨⟨fun A => exists_congruent_lift_of_small_coordinates Φ (ev S j A), (ev_const S j 1).trans (Germ.coe_eq.2
    ((germ_one_eventually_eq_one (K := base_field)).mono fun _ h => (congrArg _ h).trans (map_one _)))⟩, fun A B => Germ.coe_eq.2
      ((S.bordered_matrix_mul A B).mono fun n h => by rw [ev, h, map_mul, map_mul]; rfl)⟩
  fun A B => Germ.coe_eq.2 ((S.commutator_derivative_bound_add A B).mono fun n h => by rw [ev, h, map_add, map_add]; rfl)
theorem hypersurface_adjoint_relation (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) {f} (hf : S.differential_comparison_condition f) (u : S.field_extension_condition_6) (j : ℤ) (d : ℕ) : ∀ᶠ n in root_coroot_span, ∀ G : GeneratedDegreeBound base_field 2, G.IsHomogeneous d →
    aeval hom_200 (bind₁ (S.ι n j) G) = 0 → G = 0 := (exi_138 S hf u j (d + 1)).mono fun n l G h z => by_contra fun n0 => by
  have := totalDegree_le_of_dvd_of_isDomain (((homogeneous_descent_of_ratio_generation base_field _ _ _ (S.thi_100 n j)).1 G (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous h n0).1).1
    (homogeneous_eq_zero_of_aeval_eq_zero (h.aeval _ (S.thi_100 n j).hom.1) z)) n0
  rw [h.totalDegree n0, (S.thi_100 n j).hom.2.totalDegree (S.thi_100 n j).prime.ne_zero] at this
  omega
theorem exists_independent_polynomial_family {r : ℕ} {A : Fin r → GeneratedDegreeBound S.extended_coordinate_values 2} (h : LinearIndependent S.extended_coordinate_values A) :
    ∀ᶠ n in root_coroot_span, ∀ c : Fin r → base_field, ∑ i, C (c i) * S.smooth_mollifier_commutator_deriv_bound n (A i) = 0 → c = 0 := map_eval_two_eq_projection fun c => by
  by_cases z : ∀ᶠ n in root_coroot_span, ∑ i, C (c n i) * S.smooth_mollifier_commutator_deriv_bound n (A i) = 0
  swap
  · exact (eventually_not_of_not_eventually z).mono fun _ a b => (a b).elim
  suffices ∀ i, exists_congruent_lift_of_small_coordinates base_field (fun n => c n i) = 0 from
    (eventually_all.2 fun i => Germ.coe_eq.1 (this i)).mono fun n a _ => funext a
  refine fun i => by_contra fun n0 => ?_
  obtain ⟨φ, -, f1, f2, -⟩ := exists_homogeneous_polynomial_transfer (σ := Fin 3) (algebraMap S.extended_coordinate_values Q) n0
  refine f1 (Fintype.linearIndependent_iff.1 h (fun i => φ (exists_congruent_lift_of_small_coordinates base_field fun n => c n i)) (MvPolynomial.ext _ _ fun α => ?_) i)
  have : exists_congruent_lift_of_small_coordinates base_field (∑ i, (fun n => c n i) * exists_finite_level_representatives (algebraMap S.extended_coordinate_values Q ((A i).coeff α))) = exists_congruent_lift_of_small_coordinates base_field 0 :=
    Germ.coe_eq.2 ((z.and (eventually_coeff_eq_representative_1 (τ := Fin 3) (K := base_field))).mono fun n a => by
      simpa [coeff_sum, UltrafilterSpecialization.smooth_mollifier_commutator_deriv_bound, a.2, coeff_map] using congrArg (·.coeff α) a.1)
  simp only [map_sum, map_mul, map_zero, show ∀ a, exists_congruent_lift_of_small_coordinates base_field (exists_finite_level_representatives a) = a from representative_germ_eq] at this
  simp only [coeff_sum, coeff_smul, smul_eq_mul, ← f2, ← map_sum]
  exact (congrArg φ this).trans φ.map_zero

end AlgebraicCoordinates_1.admissible_local_sections.U
