import P.WedgeDerivativePullbackSmul_M39739
import P.AevalPderivPolynomialAeval_M61288
import P.PolynomialExpressionBoundMapOfMonomial_M32277

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace ScaledDerivationConditions

theorem analytic_at_det_2 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] [DecidableEq ι] {M : B → Matrix ι ι ℂ}
    {x : B} (h : ∀ i j, AnalyticAt ℂ (fun q => M q i j) x) : AnalyticAt ℂ (fun q => (M q).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem analytic_at_eval_partial_derivative {N k d : ℕ} {U : Set (E k)} (o : IsOpen U) {f : E k → GeneratedDegreeBound N} (h : generated_degree_family_condition U f)
    (hd : ∀ y ∈ U, (f y).IsHomogeneous d) (q : E N × E k) (m : q.2 ∈ U) (i : Fin N) :
    AnalyticAt ℂ (fun q : E N × E k => eval q.1 (pderiv i (f q.2))) q := by
  refine log_product_ratio_le_matrix_bound.ana_103 (d := d - 1) (f := fun y => pderiv i (f y)) o (fun α y hy => ?_) (fun y hy => (hd y hy).pderiv) q m
  simp only [coeff_pderiv]
  exact (h _ y hy).mul analyticAt_const

end ScaledDerivationConditions

open ScaledDerivationConditions in
theorem analytic_ring_condition : log_deriv_pullback_differential_condition := by
  intro σ J J' p U G G' P hc y hy x β
  have o := hc.base.isOpen
  have common_divisor_coordinates : ∀ y ∈ U, ((P y).h β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).1
  have map_partial_sum : ∀ y ∈ U, ((P y).u β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).2.1
  have h_loc_5319 : ∀ i j, ∀ y ∈ U, ((P y).ψ β i j).IsHomogeneous σ.e := fun i j y hy => (((hc.patch y hy).hom β).2.2 i).2 j
  have padic_series_coeff := log_product_ratio_le_matrix_bound.ana_103 o (hc.holo β).1 common_divisor_coordinates (x, y) hy
  have weighted_projectors_mul_inverse := log_product_ratio_le_matrix_bound.ana_103 o (hc.holo β).2.1 map_partial_sum (x, y) hy
  have h_mem_699 := fun i j => log_product_ratio_le_matrix_bound.ana_103 o ((hc.holo β).2.2 i j) (h_loc_5319 i j) (x, y) hy
  have is_homogeneous_det_1 := analytic_at_eval_partial_derivative o (hc.holo β).1 common_divisor_coordinates (x, y) hy
  have h_loc_16586 := fun i j => analytic_at_eval_partial_derivative o ((hc.holo β).2.2 i j) (h_loc_5319 i j) (x, y) hy
  refine ⟨padic_series_coeff, fun a ha => ⟨box_residue.eval_eq_sum_of_degree_cover (common_divisor_coordinates y hy) a x, ?_⟩, fun h0 => ⟨fun i => ?_, fun w => ?_⟩⟩
  · funext i j
    show eval (a • x) ((P y).ψ β i j) / eval (a • x) ((P y).h β) = eval x ((P y).ψ β i j) / eval x ((P y).h β)
    rw [box_residue.eval_eq_sum_of_degree_cover (common_divisor_coordinates y hy), box_residue.eval_eq_sum_of_degree_cover (h_loc_5319 i j y hy), mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  · exact AnalyticAt.pi fun j => (h_mem_699 i j).div padic_series_coeff h0
  · have B : ∀ {g : E σ.N' × E p → ℂ}, AnalyticAt ℂ g (x, y) →
        AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => g q.1) ((x, y), w) := fun h =>
      AnalyticAt.comp (f := Prod.fst) (x := ((x, y), w)) h analyticAt_fst
    have W : ∀ a m, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => q.2 a m) ((x, y), w) :=
      fun a m => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.N' => ℂ) m).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.r × Fin σ.n => E σ.N') a).analyticAt _).comp analyticAt_snd)
    unfold CompatibleCoordinateModel.gram_form_eq_quadratic_of_sum
    simp only [eval₂_id, map_sub, map_mul]
    refine (B (weighted_projectors_mul_inverse.div padic_series_coeff h0)).mul (analytic_at_det_2 fun a b => ?_)
    simp only [Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun m _ => AnalyticAt.mul ?_ (W a m)
    exact B (((padic_series_coeff.mul (h_loc_16586 _ _ m)).sub ((h_mem_699 _ _).mul (is_homogeneous_det_1 m))).div (padic_series_coeff.pow 2) (pow_ne_zero 2 h0))

end ProjectiveVarieties_1.centralizes_rational_vector
