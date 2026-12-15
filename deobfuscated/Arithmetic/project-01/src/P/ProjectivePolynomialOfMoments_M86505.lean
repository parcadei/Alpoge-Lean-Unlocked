import P.AnalyticLocalSection_M94713
import P.ExistsPrimeLeOfDerivativeDetNotMem_M18398

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties_1

theorem projective_polynomial_of_moments : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → analytic_section_coordinate_condition → linear_system_solution_quot_size_bound → NormalizedMomentBounds → projective_polynomial_condition := by
  intro exists_subst_hom_preserving_constant gb fb cr tendsto_diagonal_of_uniform N c k J _ _ _ G rk exi_136 L _ φ x on
  classical
  obtain ⟨ι, κ, hΔ⟩ := rk L φ x on
  haveI : CharZero L := charZero_of_injective_ringHom φ.injective
  obtain ⟨evr_100, blm_100, -⟩ := (gb N k J G).2.2.2 L φ
  have def_100 := ((gb N k (Fin c) (G ∘ ι)).2.2.2 L φ).1
  obtain ⟨s1, s2, -, determinant_product_equations_of_pos, -⟩ := exists_subst_hom_preserving_constant N L (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))
  obtain ⟨-, -, -, -, -, -, inv_seven_mem_valuation_subring⟩ := exists_subst_hom_preserving_constant N k (gen G)
  have d : eval x (row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) id κ) ≠ 0 := by
    rw [show row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) id κ = row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) ι κ from rfl, blm_100, eval_map]
    exact hΔ
  have def_101 : power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) (RingHom.id L) x := by
    rw [evr_100]
    exact ((inv_seven_mem_valuation_subring L φ).2.1 L (RingHom.id L) x).1.2 (by rwa [RingHom.id_comp])
  have finset_condition_4 : ∀ f ∈ exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)), eval x f = 0 := fun f hf =>
    (eval₂_id f).symm.trans (((determinant_product_equations_of_pos L (RingHom.id L) x).1.2 def_101).2 f hf)
  have mem : ∀ l, eval_eq_zero_of_aeval_eq_zero_of_indep φ G l ∈ exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) := fun l => s1 (Ideal.subset_span ⟨l, rfl⟩)
  have hW : ∀ j, ∀ f ∈ exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)), ∑ i, pderiv i f * idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) κ j (X i) ∈ exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) := fun j => by
    have a : ∀ f ∈ gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G), ∑ i, pderiv i f * idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) κ j (X i) ∈ exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) := fun f hf => by
      refine Submodule.span_induction
        (p := fun f _ => ∑ i, pderiv i f * idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) κ j (X i) ∈ exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))) ?_ (by simp)
        (fun a b _ _ ha hb => ?_) (fun a b hb h => ?_) hf
      · rintro _ ⟨l, rfl⟩
        have e : idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) κ j (eval_eq_zero_of_aeval_eq_zero_of_indep φ G l) =
            row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (Fin.cons l ι : Fin (c + 1) → J) (Fin.cons j κ : Fin (c + 1) → Fin N) :=
          congrArg Matrix.det (Matrix.ext fun a b => Fin.cases rfl (fun _ => rfl) a)
        rw [← (cr N c L _ κ j).1, e, blm_100, evr_100]
        exact (inv_seven_mem_valuation_subring L φ).1 (Ideal.mem_map_of_mem _ (exi_136 _ _))
      · simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact Ideal.add_mem _ ha hb
      · rw [smul_eq_mul, PolynomialDegree_6.coeff_product_leibniz]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (s1 hb))
    intro f hf
    refine s2.le (show IsSaturated_1 (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))) _ from fun l => ?_)
    obtain ⟨e, he⟩ := (show IsSaturated_1 _ f from hf) l
    have := a _ he
    rw [PolynomialDegree_6.coeff_product_leibniz] at this
    exact ⟨e, (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hf)).1 this⟩
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := tendsto_diagonal_of_uniform N c L (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) κ x (fun i => finset_condition_4 _ (mem (ι i))) d
  have le : gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) ≤ exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact mem (ι i))
  have exists_bounded_integer_kernel_generators : ∀ l, ∃ h, eval x h ≠ 0 ∧ h * eval_eq_zero_of_aeval_eq_zero_of_indep φ G l ∈ gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) := fun l => deriv_eq_sub_base_value _ _ fun r => by
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := derivation_coordinate_eq_sum (eval_eq_zero_of_aeval_eq_zero_of_indep φ G l) r
    have := PolynomialDegree_6.exists_quartic_duplication_matrix κ x _ d (fun j i => idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep φ (G ∘ ι)) κ j (X i)) (fun j => (cr N c L _ κ j).2.2.1) _ finset_condition_4 hW r q bracket_quadratic_form_le
      ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (mem l))).1 (sup_le_sup_right le _ definable_formula_exists_arrays))
    rwa [this, map_zero, sub_zero] at definable_formula_exists_arrays
  choose h h1 h2 using exists_bounded_integer_kernel_generators
  letI := φ.toAlgebra
  have exi_145 := fun π => (fb N k L (gen (G ∘ ι))).2.2 Unit J (fun j _ => G j) (fun _ => ∏ l, h l) π fun j => by
    rw [Fintype.sum_unique]
    show eval_eq_zero_of_aeval_eq_zero_of_indep φ G j * ∏ l, h l ∈ (gen (G ∘ ι)).map (map φ)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_comm, mul_assoc]
    exact def_100.le (Ideal.mul_mem_left _ _ (h2 j))
  choose g g1 g2 using exi_145
  obtain ⟨π, hπ⟩ := PolynomialDegree_6.exists_prime_le_of_derivative_det_not_mem x (∏ l, h l) (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h1 l) (fun π => g π ()) fun π => g1 π ()
  refine ⟨ι, κ, g π (), fun j => ?_, ?_⟩
  · have := g2 π j
    rwa [Fintype.sum_unique, mul_comm] at this
  · rw [eval₂_mul]
    exact mul_ne_zero hπ hΔ

end ProjectiveVarieties_1
