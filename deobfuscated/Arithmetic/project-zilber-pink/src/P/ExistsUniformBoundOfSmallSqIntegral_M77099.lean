import P.WeightedIrreducibilityBounds_M79516
import P.PolynomialExpressionBoundMapOfMonomial_M22265
import P.ExistsRightInverseMinorBound_M98117

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.M
open MvPowerSeries finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.analytic_slice_decomposition finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.L Matrix Ideal.Quotient Topology
open Filter hiding mk

variable {D : IsHypersurfacePresentation} {PeriodGrowthBounds : D.LevelIndexedCoordinateFamily} {s : HomogeneousMonomialCircuit} {K : IntermediateField ℚ ℂ} {N k : ℕ} {g : integral_matrix_polynomial_bound.IntegerRingDomain PeriodGrowthBounds s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ ψ' : g.R →+* BasePointFreeForms σ} {Y Y' G : transform_compatible s.s.N (BasePointFreeForms σ)}
theorem g_of_lefschetz_and_symmetric_operators {B : Type} [CommRing B] (j : ℂ →+* B) : PairedRepresentationBounds s.H s.μ B :=
  PairedRepresentationBounds.map (A := ℚ) ⟨s.hH.1.scaled_mul_mem_filtration.isUnit, by norm_num, fun i => by
    have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ (j.comp (algebraMap ℚ ℂ))
theorem low_weight_pairing_eq_neg_one (j : Fin s.s.m) : s.H.wt (s.s.low j).1 ⬝ᵥ s.μ = -1 := by
  have := s.hH.2.2 (s.s.low j).1; rw [(s.s.low j).2] at this; simpa [add_eq_zero_iff_eq_neg] using this
section
variable {B : Type} [CommRing B] {I I' : Ideal B} {n : ℕ} {P Q : transform_compatible n B}
theorem mul_mem_matrix_ideal_mul (a : P ∈ I.matrix _) (b : Q ∈ I'.matrix _) : P * Q ∈ (I * I').matrix _ := fun i j =>
  show ∑ l, P i l * Q l j ∈ I * I' from sum_mem fun l _ => Ideal.mul_mem_mul (a i l) (b l j)
theorem minor_adjugate_product_identity {v : complex_coordinate_condition s.s.N B} (a : ∀ c, v c ∈ I) : ad s.H.L B v ∈ I.matrix _ := fun i j =>
  ad_entry v i j ▸ sum_mem fun c _ => Ideal.mul_mem_right _ _ (a c)
end
theorem sub_mem_matrix_ideal_of_constant_coeff_eq (h : Y.map constantCoeff = Y'.map constantCoeff) : Y - Y' ∈ (power_series_ideal σ ℂ).matrix _ := fun i j =>
  mem_image_iff_mul_vec_mem.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ h i j)))
omit [Fintype σ] in
theorem map_constant_coeff_one : (1 : transform_compatible s.s.N (BasePointFreeForms σ)).map constantCoeff = 1 := Matrix.map_one _ (map_zero _) (map_one _)
variable (g) in
def compatible_derivation (δ : Derivation ℂ (BasePointFreeForms σ) (BasePointFreeForms σ)) (ψ : g.R →+* BasePointFreeForms σ) (Y : transform_compatible s.s.N (BasePointFreeForms σ)) : Prop :=
  Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
theorem compatible_derivation_map (h : ∀ i, compatible_derivation g (pderiv i) ψ Y) {η : BasePointFreeForms σ →+* BasePointFreeForms τ} (l : preserves_base_point_free_forms η) (δ : Derivation ℂ (BasePointFreeForms τ) (BasePointFreeForms τ)) :
    compatible_derivation g δ (η.comp ψ) (Y.map η) := by
  have : (Y.map η).map δ = ∑ i, δ (η (X i)) • (Y.map (pderiv i)).map η := Matrix.ext fun a b => by
    rw [Matrix.sum_apply]; exact l.value_direct_sum_ge_log_card δ _
  unfold compatible_derivation at h ⊢
  simp only [this, h, Matrix.map_mul, ← map_matrix_ad, ← smul_mul_assoc, ← ad_smul_of_comm_ring, ← Finset.sum_mul, ← ad_sum_1]
  congr 2; funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply, Function.comp_apply, map_sum, map_mul,
    fun j => l.value_direct_sum_ge_log_card δ (ψ (g.t j)), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem compatible_derivation_of_action (h : ∀ i, compatible_derivation g (pderiv i) ψ Y) (δ : Derivation ℂ (BasePointFreeForms σ) (BasePointFreeForms σ)) : compatible_derivation g δ ψ Y :=
  compatible_derivation_map h (η := .id _) ⟨fun _ => rfl, fun _ => rfl⟩ δ
theorem hom_congr_mod_ideal_pow (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ power_series_ideal σ ℂ) (t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ power_series_ideal σ ℂ ^ k) (r) :
    ψ r - ψ' r ∈ power_series_ideal σ ℂ ^ k :=
  hom_ext_of_nilpotent_bounds g.exists_unique_adic_variable_lift (MvPolynomial.ringHom_ext (by simp [o]) fun j => by simpa using Ideal.Quotient.eq.2 (t j)) h r
theorem valuation_comparison_of_relations (com_109 : k ≠ 0) (h : ∀ r, ψ r - ψ' r ∈ power_series_ideal σ ℂ ^ k) (mixed_anticommutator_eq_scaled_delta : Y.map constantCoeff = 1) (y : Y - Y' ∈ (power_series_ideal σ ℂ ^ k).matrix _)
    (e : compatible_derivation g (integral_fraction_of_adjoin σ) ψ Y) (e' : compatible_derivation g (integral_fraction_of_adjoin σ) ψ' Y') :
    Y - Y' - ad s.H.L _ (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) ∈ (power_series_ideal σ ℂ ^ (k + 1)).matrix _ := by
  unfold compatible_derivation at e e'
  have a : ∀ c, (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ power_series_ideal σ ℂ ^ k := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)
  have b : ∀ c, (∑ j, integral_fraction_of_adjoin σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) c ∈ power_series_ideal σ ℂ := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (euler_operator_mem_power_series_ideal _)
  have c : ∀ c, ((∑ j, integral_fraction_of_adjoin σ (ψ (g.t j)) • fun c => ψ (g.A j c)) - (∑ j, integral_fraction_of_adjoin σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) -
      (k : BasePointFreeForms σ) • ∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ power_series_ideal σ ℂ ^ (k + 1) := fun c => by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_mem fun j _ => (congrArg (· ∈ _) ?_).mp (add_mem (Ideal.mul_mem_right (ψ (g.A j c)) _ (euler_sub_degree_mem (h (g.t j))))
      (frame_valuation_bound_2 (euler_operator_mem_power_series_ideal (ψ' (g.t j))) (h (g.A j c))))
    rw [map_sub]; ring
  have d : (Y - Y').map (integral_fraction_of_adjoin σ) - (k : BasePointFreeForms σ) • (Y - Y') ∈ (power_series_ideal σ ℂ ^ (k + 1)).matrix _ := fun i j => euler_sub_degree_mem (y i j)
  have a' := mul_mem_matrix_ideal_mul (minor_adjugate_product_identity a) (sub_mem_matrix_ideal_of_constant_coeff_eq (mixed_anticommutator_eq_scaled_delta.trans map_constant_coeff_one.symm))
  have b' := mul_mem_matrix_ideal_mul (minor_adjugate_product_identity b) y
  have c' := mul_mem_matrix_ideal_mul (I' := ⊤) (Q := Y) (minor_adjugate_product_identity c) fun _ _ => trivial
  rw [← pow_succ] at a'; rw [← pow_succ'] at b'; rw [Ideal.mul_top, ad_sub_1, ad_sub_1, ad_smul_of_comm_ring] at c'
  rw [Matrix.map_sub _ (map_sub _), e, e'] at d
  intro i j
  refine (Ideal.unit_mul_mem_iff_mem _ (map_natCast (C : ℂ →+* BasePointFreeForms σ) k ▸ (Nat.cast_ne_zero.2 com_109).isUnit.map C)).1
    ((congrArg (· ∈ _) ?_).mp (add_mem (sub_mem (add_mem (b' i j) (c' i j)) (d i j)) (Ideal.mul_mem_left _ (k : BasePointFreeForms σ) (a' i j))))
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem con_101 (com_109 : k ≠ 0) (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ power_series_ideal σ ℂ ^ k) (mixed_anticommutator_eq_scaled_delta : Y.map constantCoeff = 1)
    (y : Y - Y' ∈ (power_series_ideal σ ℂ ^ k).matrix _) (e : compatible_derivation g (integral_fraction_of_adjoin σ) ψ Y) (e' : compatible_derivation g (integral_fraction_of_adjoin σ) ψ' Y')
    (f : RingBifiltration s.H s.μ ((Y - Y').map (mk (power_series_ideal σ ℂ ^ (k + 1))))) :
    (∀ r, ψ r - ψ' r ∈ power_series_ideal σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (power_series_ideal σ ℂ ^ (k + 1)).matrix _ := by
  have a := valuation_comparison_of_relations com_109 h mixed_anticommutator_eq_scaled_delta y e e'
  rw [show (Y - Y').map (mk _) = (ad s.H.L _ _).map (mk _) from Matrix.ext fun i j => Ideal.Quotient.eq.2 (a i j), ← map_matrix_ad] at f
  have u := ((isUnit_iff_isUnit_det _).2 g.translated_coordinate_estimate).map ((mk (power_series_ideal σ ℂ ^ (k + 1))).comp ψ).mapMatrix
  have t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ power_series_ideal σ ℂ ^ (k + 1) := fun j => eq_zero_iff_mem.1 (congrFun (vecMul_injective_of_isUnit u
    (a₁ := fun j => mk _ (ψ (g.t j) - ψ' (g.t j))) (a₂ := 0) ((funext fun i => by_contra fun n => by
      have : 0 ≤ s.H.wt _ ⬝ᵥ s.μ := (g_of_lefschetz_and_symmetric_operators ((mk _).comp C)).sum_mul_map_sub_sum (complex_eigenspace_factorization.1 f) (s.s.low i).1 fun z => n (by
        simpa [vecMul, dotProduct] using z)
      have := low_weight_pairing_eq_neg_one i; omega).trans (zero_vecMul _).symm)) j)
  refine ⟨hom_congr_mod_ideal_pow o (fun r => Ideal.pow_le_self com_109 (h r)) t, sub_add_cancel (Y - Y') _ ▸ add_mem a (minor_adjugate_product_identity fun c => ?_)⟩
  rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (t j)
theorem lift_unique_of_jacobian (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, constantCoeff (ψ r) = constantCoeff (ψ' r)) (y : Y.map constantCoeff = 1)
    (y' : Y'.map constantCoeff = 1) (e : compatible_derivation g (integral_fraction_of_adjoin σ) ψ Y) (e' : compatible_derivation g (integral_fraction_of_adjoin σ) ψ' Y') (u : G.map constantCoeff = 1)
    (f : RingBifiltration s.H s.μ (Y * G)) (f' : RingBifiltration s.H s.μ (Y' * G)) : ψ = ψ' := by
  have : ∀ k, (∀ r, ψ r - ψ' r ∈ power_series_ideal σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (power_series_ideal σ ℂ ^ (k + 1)).matrix _ := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact ⟨fun r => mem_image_iff_mul_vec_mem.2 (by rw [map_sub, h, sub_self]), sub_mem_matrix_ideal_of_constant_coeff_eq (y.trans y'.symm)⟩
    | succ k ih =>
      refine con_101 k.succ_ne_zero o ih.1 y ih.2 e e' fun i j l => eq_zero_iff_mem.2 ?_
      have := mul_mem_matrix_ideal_mul ih.2 (sub_mem_matrix_ideal_of_constant_coeff_eq (map_constant_coeff_one.trans u.symm)) i j
      rwa [← pow_succ, mul_sub, mul_one, sub_mul, Matrix.sub_apply, Matrix.sub_apply (Y * G), f i j l, f' i j l, sub_self,
        sub_zero] at this
  exact RingHom.ext fun r => sub_eq_zero.1 (eq_zero_of_forall_pow_dvd tendsto_of_completion_fixed fun k => Ideal.pow_le_pow_right k.le_succ ((this k).1 r))
omit [Fintype σ] in
theorem constant_coeff_ex_eq_one {W : complex_coordinate_condition s.s.N (BasePointFreeForms σ)} (h : ∀ i, constantCoeff (W i) = 0) : (ex s.H W).map constantCoeff = 1 := by
  rw [(g_of_lefschetz_and_symmetric_operators (s := s) C).map_exp_sub_of_intertwines, show constantCoeff ∘ W = 0 from funext h]; simp [ex, ad_zero_2]
theorem analytic_polynomial_criterion_holds : generic_fiberwise_relations_uniqueness := fun _ _ _ _ _ _ _ _ _ h o ⟨_, y, f, e⟩ ⟨_, y', f', e'⟩ =>
  lift_unique_of_jacobian (σ := Unit) o h y y' (compatible_derivation_of_action (fun _ => e) _) (compatible_derivation_of_action (fun _ => e') _)
    (constant_coeff_ex_eq_one fun _ => (map_mul _ _ _).trans (mul_eq_zero_of_left (constantCoeff_X ()) _)) f f'

def analytic_on_complex_ball : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg
def ev (z : ℂ) : analytic_on_complex_ball →+* ℂ := (Pi.evalRingHom _ z).comp analytic_on_complex_ball.subtype
def exists_uniform_bound_of_small_sq_integral : ℂ →+* analytic_on_complex_ball := (Pi.constRingHom ℂ ℂ).codRestrict analytic_on_complex_ball fun _ => analyticAt_const
def padic_differential_relation (a : analytic_on_complex_ball) : analytic_on_complex_ball := ⟨deriv a.1, AnalyticAt.deriv a.2⟩
def adjoint_relation_of_local_coordinates : analytic_on_complex_ball →+ PowerSeries ℂ := .mk' (fun a => PowerSeries.mk fun n => iteratedDeriv n a.1 0 / n.factorial) fun a b =>
  PowerSeries.ext fun n => by simp [iteratedDeriv_add (AnalyticAt.contDiffAt a.2) (AnalyticAt.contDiffAt b.2), add_div]
theorem coeff_eq_iterated_deriv_div_factorial (a : analytic_on_complex_ball) (n : ℕ) : PowerSeries.coeff n (adjoint_relation_of_local_coordinates a) = iteratedDeriv n a.1 0 / n.factorial := by simp [adjoint_relation_of_local_coordinates]
theorem local_adjoint_relation_eq {a b : analytic_on_complex_ball} (h : ∀ᶠ z in 𝓝 0, ev z a = ev z b) : adjoint_relation_of_local_coordinates a = adjoint_relation_of_local_coordinates b := PowerSeries.ext fun n => by
  rw [coeff_eq_iterated_deriv_div_factorial, coeff_eq_iterated_deriv_div_factorial, EventuallyEq.iteratedDeriv_eq (f := a.1) (g := b.1) n h]
theorem series_derivative_compatibility (a : analytic_on_complex_ball) : adjoint_relation_of_local_coordinates (padic_differential_relation a) = PowerSeries.derivative (adjoint_relation_of_local_coordinates a) := PowerSeries.ext fun n => by
  rw [PowerSeries.coeff_derivative, coeff_eq_iterated_deriv_div_factorial, coeff_eq_iterated_deriv_div_factorial, iteratedDeriv_succ', Nat.factorial_succ, padic_differential_relation]; push_cast; field_simp
theorem constant_coeff_eq_eval_zero (a : analytic_on_complex_ball) : PowerSeries.constantCoeff (adjoint_relation_of_local_coordinates a) = ev 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eq_iterated_deriv_div_factorial]; simp [ev]
theorem coordinates_constant (c : ℂ) : adjoint_relation_of_local_coordinates (exists_uniform_bound_of_small_sq_integral c) = PowerSeries.C c := PowerSeries.derivative.ext (by
  rw [← series_derivative_compatibility, show padic_differential_relation (exists_uniform_bound_of_small_sq_integral c) = 0 from Subtype.ext (deriv_const' c), map_zero, PowerSeries.derivative_C]) (constant_coeff_eq_eval_zero _)
def T : analytic_on_complex_ball →+* PowerSeries ℂ where
  __ := adjoint_relation_of_local_coordinates
  map_one' := coordinates_constant 1
  map_mul' a b := PowerSeries.ext fun n => show PowerSeries.coeff n (adjoint_relation_of_local_coordinates (a * b)) = PowerSeries.coeff n (adjoint_relation_of_local_coordinates a * adjoint_relation_of_local_coordinates b) by
    induction n generalizing a b with
    | zero => simp [constant_coeff_eq_eval_zero]
    | succ n ih =>
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, ← series_derivative_compatibility, Derivation.leibniz, ← series_derivative_compatibility, ← series_derivative_compatibility,
        local_adjoint_relation_eq (b := a * padic_differential_relation b + b * padic_differential_relation a), map_add, map_add, ih, ih, map_add, smul_eq_mul, smul_eq_mul]
      filter_upwards [AnalyticAt.eventually_analyticAt a.2, AnalyticAt.eventually_analyticAt b.2] with z u v
      exact (deriv_mul u.differentiableAt v.differentiableAt).trans ((add_comm _ _).trans (congrArg _ (mul_comm _ _)))
theorem invariant_pair_iterate_eq {a b : analytic_on_complex_ball} : T a = T b ↔ ∀ᶠ z in 𝓝 0, ev z a = ev z b := ⟨fun h => by
  have := AnalyticAt.hasFPowerSeriesAt (a - b).2
  rw [show (fun n => _) = 0 from funext fun n => (coeff_eq_iterated_deriv_div_factorial (a - b) n).symm.trans (by
    rw [show adjoint_relation_of_local_coordinates (a - b) = 0 from (map_sub T a b).trans (sub_eq_zero.2 h)]; rfl),
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).2 rfl] at this
  exact this.eventually_eq_zero.mono fun z => sub_eq_zero.1, local_adjoint_relation_eq⟩
theorem taylor_map_const (c : ℂ) : T (exists_uniform_bound_of_small_sq_integral c) = PowerSeries.C c := coordinates_constant c
def projective_filtration_family : analytic_on_complex_ball := ⟨id, analyticAt_id⟩
theorem taylor_parameter_eq_x : T projective_filtration_family = PowerSeries.X := PowerSeries.derivative.ext ((series_derivative_compatibility projective_filtration_family).symm.trans (by
  rw [show padic_differential_relation projective_filtration_family = 1 from Subtype.ext deriv_id', PowerSeries.derivative_X]; exact map_one T))
  ((constant_coeff_eq_eval_zero _).trans PowerSeries.constantCoeff_X.symm)
theorem taylor_map_eq_of_differential {φ S} (h : DifferentialTaylorMap φ S) : T ⟨φ, h.1⟩ = S := PowerSeries.ext fun n => (coeff_eq_iterated_deriv_div_factorial _ n).trans (h.2 n).symm
theorem differential_taylor_map_of_eventually_eq {φ} {a : analytic_on_complex_ball} (h : ∀ᶠ z in 𝓝 0, ev z a = φ z) : DifferentialTaylorMap φ (T a) :=
  ⟨AnalyticAt.congr a.2 h, fun n => (coeff_eq_iterated_deriv_div_factorial a n).trans (by rw [EventuallyEq.iteratedDeriv_eq (f := a.1) n h])⟩

variable {x : g.R →+* ℂ} {y : complex_coordinate_condition D.n ℝ} {E : DifferentialGeneratingSystem s D} {w : ℂ → complex_coordinate_condition D.n ℝ} {Z : complex_coordinate_condition s.s.N ℂ}
theorem zero_free_polydisc_zero_iff : ZeroFreePolydisc s E 0 y ↔ y ∈ D.X ∧ integral_matrix_polynomial_bound.Frame s.s y E := by simp [ZeroFreePolydisc, ex, ad_zero_2]
theorem zero_free_of_series_evaluation (h : g.power_series_evaluation_condition x y E) : ZeroFreePolydisc s E 0 y := zero_free_polydisc_zero_iff.2 ⟨(g.fr x y E h).1, (g.fr x y E h).2.1⟩
theorem theta_frame_representative_formula (h : g.power_series_evaluation_condition x y E) : PeriodGrowthBounds.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = SiegelGeometry.F.exists_intermediate_field_with_indep_generators (PeriodGrowthBounds.θ 3) g.i y j :=
  have n : PeriodGrowthBounds.θ 3 y g.i ≠ 0 := fun z => (PeriodGrowthBounds.base 3 three_pos dvd_rfl).1.model.ne y (g.fr x y E h).1 (funext fun j => by
    rw [← (g.fr x y E h).2.2.1 j, z, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n ((g.fr x y E h).2.2.1 j)⟩
theorem representation_mul_inv (h : ZeroFreePolydisc s E 0 y) : ∃ S : Matrix (Fin D.n) (Fin s.s.N) ℂ, E * S = 1 := by
  obtain ⟨S, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq
    ((zero_free_polydisc_zero_iff.1 h).2.1.trans (Module.finrank_fin_fun ℂ).symm))
  exact ⟨LinearMap.toMatrix' S, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact e)⟩
theorem exp_neg_mul_exp {B : Type} [CommRing B] (j : ℂ →+* B) {Z : complex_coordinate_condition s.s.N B} (h : ad s.H.L B Z ^ 3 = 0) : ex s.H (-Z) * ex s.H Z = 1 := by
  have t : (Ring.inverse (2 : B) * 2) • ad s.H.L B Z ^ 2 = ad s.H.L B Z ^ 2 := by rw [(g_of_lefschetz_and_symmetric_operators (s := s) j).exists_rescaled_parameter_bounds, one_smul]
  rw [ex, ex, ad_neg_2, neg_sq]
  generalize ad s.H.L B Z = a, Ring.inverse (2 : B) = c at h t
  have h4 : a ^ 2 * a ^ 2 = 0 := by rw [← pow_add, pow_succ, h, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, smul_mul_assoc, mul_smul_comm, h4]
  simp only [← pow_succ, ← pow_succ', ← sq]
  linear_combination (norm := module) t
theorem exists_local_analytic_lift (h : g.power_series_evaluation_condition x y E) (wei_121 : w 0 = y) (m : ∀ᶠ z in 𝓝 0, w z ∈ D.X) (ana_103 : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0) :
    ∃ (ξ : ℂ → g.R →+* ℂ) (F : ℂ → DifferentialGeneratingSystem s D), ξ 0 = x ∧ F 0 = E ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g.power_series_evaluation_condition (ξ z) (w z) (F z) ∧
      (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
        ((ad s.s.L ℂ (∑ j, deriv (ξ · (g.t j)) z • fun c' => ξ z (g.A j c')) * F z) c k) z := by
  by_cases c : ∀ᶠ z in 𝓝 0, w z = y
  · exact ⟨fun _ => x, fun _ => E, rfl, rfl, c.mono fun z e => ⟨e ▸ h, fun _ => differentiableAt_const _, fun c k => by
      simpa [ad_zero_2] using hasDerivAt_const z _⟩⟩
  obtain ⟨ε, e0, b⟩ := Metric.eventually_nhds_iff_ball.1 (m.and ana_103.eventually_analyticAt)
  have e1 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 e0.ne'
  have l : ∀ t : ℂ, ε * t ∈ Metric.ball (0 : ℂ) ε ↔ t ∈ Metric.ball (0 : ℂ) 1 := fun t => by simp [abs_of_pos e0, e0]
  obtain ⟨z, n, r⟩ := ((not_eventually.1 c).and_eventually (Metric.ball_mem_nhds 0 e0)).exists
  obtain ⟨ξ, F, a0, a1, a⟩ := g.analytic_comp_along_curve x y E (fun t => w (ε * t)) h ⟨fun i t m => ((differentiableAt_pi.1
    (b _ ((l t).2 m)).2.differentiableAt i).comp t (differentiableAt_id.const_mul _)).differentiableWithinAt,
    fun t m => (b _ ((l t).2 m)).1, (ε : ℂ)⁻¹ * z, (l _).1 (by rwa [mul_inv_cancel_left₀ e1]), by
      simpa only [mul_inv_cancel_left₀ e1, mul_zero, wei_121] using n⟩ (by rw [mul_zero, wei_121])
  refine ⟨fun z => ξ ((ε : ℂ)⁻¹ * z), fun z => F ((ε : ℂ)⁻¹ * z), by simpa using a0, by simpa using a1,
    (((continuous_const_mul (ε : ℂ)⁻¹).tendsto' 0 0 (mul_zero _)).eventually a).mono fun z ⟨u, v, d⟩ =>
    ⟨by rwa [mul_inv_cancel_left₀ e1] at u, fun r => (v r).comp z (differentiableAt_id.const_mul _), fun c k => ?_⟩⟩
  refine ((d c k).comp z (hasDerivAt_const_mul (ε : ℂ)⁻¹)).congr_deriv ?_
  simp only [fun r => deriv_comp_mul_left (ε : ℂ)⁻¹ (ξ · r) z, smul_assoc, ← Finset.smul_sum, ad_smul_of_comm_ring, Matrix.smul_mul,
    Matrix.smul_apply]
  exact mul_comm _ _
theorem polynomial_condition_of_analytic_family (analytic_condition_of_extension : zero_free_polydisc_criterion) : generic_fiberwise_taylor_realization := fun D PeriodGrowthBounds s K N g x y E Z w h l => by
  obtain ⟨u, -, -, -, b⟩ := analytic_condition_of_extension D s E y (zero_free_of_series_evaluation h)
  obtain ⟨ξ, F, rfl, rfl, a⟩ := exists_local_analytic_lift h (u _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :)) (l.2.mono fun _ => And.left) ((b Z l.1).2 w l).1
  obtain ⟨S, e⟩ := representation_mul_inv (zero_free_of_series_evaluation h)
  let Ξ : g.R →+* analytic_on_complex_ball := (RingHom.pi ξ).codRestrict analytic_on_complex_ball fun r =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 (a.mono fun z k => k.2.1 r)
  have d := a.mono fun z k i j => HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (k.2.2 i c).mul_const (S c j)
  let Y : transform_compatible s.s.N analytic_on_complex_ball := of fun i j => ⟨fun z => (F z * S) i j,
    Complex.analyticAt_iff_eventually_differentiableAt.2 (d.mono fun z k => (k i j).differentiableAt)⟩
  have y : ∀ z, Y.map (ev z) = F z * S := fun _ => rfl
  refine ⟨T.comp Ξ, fun r => constant_coeff_eq_eval_zero _, fun c => (invariant_pair_iterate_eq.2 (a.mono fun z k => ((g.all _).1 ⟨_, _, k.1⟩ c).trans
    ((g.all _).1 ⟨_, _, h⟩ c).symm)).trans (taylor_map_const _), ⟨Y.map T, (Matrix.ext fun i j => constant_coeff_eq_eval_zero _).trans e, fun i j o => ?_,
    Matrix.ext fun i j => (series_derivative_compatibility _).symm.trans ?_⟩, fun j => differential_taylor_map_of_eventually_eq (a.mono fun z k => (theta_frame_representative_formula k.1).2 j)⟩
  · rw [show (fun i => PowerSeries.X * PowerSeries.C (Z i)) = T ∘ fun i => projective_filtration_family * exists_uniform_bound_of_small_sq_integral (Z i) from funext fun i => by simp [taylor_parameter_eq_x, taylor_map_const],
      ← (g_of_lefschetz_and_symmetric_operators (s := s) exists_uniform_bound_of_small_sq_integral).map_exp_sub_of_intertwines, ← Matrix.map_mul]
    refine (invariant_pair_iterate_eq.2 ((a.and l.2).mono fun z k => ?_)).trans (map_zero T)
    obtain ⟨q, -, f, r⟩ := (analytic_condition_of_extension D s _ _ (zero_free_polydisc_zero_iff.2 k.2)).2.2.1 _ (zero_free_of_series_evaluation k.1.1)
    rw [map_zero, ← map_apply (f := ev z), Matrix.map_mul, (g_of_lefschetz_and_symmetric_operators (s := s) exists_uniform_bound_of_small_sq_integral).map_exp_sub_of_intertwines, y, show F z * S = q * ex s.H (-(z • Z)) from
      (congrArg (· * S) r).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _ ((Matrix.mul_assoc _ _ _).trans
        ((congrArg _ e).trans (mul_one _))))), mul_assoc, show ev z ∘ (fun i => projective_filtration_family * exists_uniform_bound_of_small_sq_integral (Z i)) = z • Z from rfl, exp_neg_mul_exp (.id ℂ) (by
        rw [ad_smul_of_comm_ring, smul_pow, l.1, smul_zero]), mul_one, f i j o]
  · refine (local_adjoint_relation_eq (b := (ad s.H.L analytic_on_complex_ball (∑ j, padic_differential_relation (Ξ (g.t j)) • fun c => Ξ (g.A j c)) * Y) i j) (d.mono fun z k =>
      (k i j).deriv.trans ?_)).trans (congrFun₂ ((Matrix.map_mul (f := T)).trans ?_) i j)
    · rw [← map_apply (f := ev z), Matrix.map_mul, ← map_matrix_ad, y, ← Matrix.mul_assoc, mul_apply, s.hH.2.1]
      congr! 5; funext c; simp only [Finset.sum_apply, Function.comp_apply, map_sum]; rfl
    · rw [← map_matrix_ad]; congr 2; funext c
      simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (series_derivative_compatibility _)

end finite_scale_index.PadicLieComparison.M
