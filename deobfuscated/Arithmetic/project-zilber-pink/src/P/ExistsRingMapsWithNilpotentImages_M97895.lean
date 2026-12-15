import P.FormalPointLift_M42851
import P.ExistsUniformBoundOfSmallSqIntegral_M77099

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.M
open MvPowerSeries finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.analytic_slice_decomposition finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.L Matrix Ideal.Quotient Topology
open Filter hiding mk map_map

theorem map_unit_inv_eq_of_map_eq {R B : Type} [CommRing R] [CommRing B] {f f' : R →+* B} (u : Rˣ) (h : f u = f' u) : f u⁻¹.1 = f' u⁻¹.1 :=
  (u.isUnit.map f).mul_left_cancel (by rw [← map_mul, h, ← map_mul, u.mul_inv, map_one, map_one])
open Polynomial in
theorem derivation_zero_of_integral {O R : Type} [CommRing O] [IsDomain O] [CharZero O] [CommRing R] [IsDomain R] {o : O →+* R} (i : ∀ a, o a = 0 → a = 0)
    {a : O} (h : IsIntegral ℤ a) (d : Derivation ℤ R R) : d (o a) = 0 := by
  have e : ∀ P : ℤ[X], aeval (o a) P = o (aeval a P) := aeval_algHom_apply o.toIntAlgHom a
  have := d.map_aeval (minpoly ℤ a) (o a)
  rw [e, e, minpoly.aeval, map_zero, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun z => (degree_derivative_lt (minpoly.ne_zero h)).not_ge
    (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (mt derivative_eq_zero.1 (minpoly.natDegree_pos h).ne') (i _ z))

variable {D : IsHypersurfacePresentation} {PeriodGrowthBounds : D.LevelIndexedCoordinateFamily} {s : HomogeneousMonomialCircuit} {K : IntermediateField ℚ ℂ} {N : ℕ} {g : integral_matrix_polynomial_bound.IntegerRingDomain PeriodGrowthBounds s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ : g.R →+* BasePointFreeForms σ} {Y G : transform_compatible s.s.N (BasePointFreeForms σ)} {W : complex_coordinate_condition s.s.N (BasePointFreeForms σ)} {x : g.R →+* ℂ} {η : BasePointFreeForms σ →+* BasePointFreeForms τ} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l}
section
variable {B B' : Type} [CommRing B] [CommRing B'] (j : ℂ →+* B) {q q' Y : transform_compatible s.s.N B} {Z W : complex_coordinate_condition s.s.N B}
theorem map_laurent_series_coefficients (a : wit_100 s.H s.μ Λ Z) (f : B →+* B') : wit_100 s.H s.μ Λ (f ∘ Z) := fun i e => a i fun z => e ((congrArg f z).trans (map_zero f))
theorem polynomial_subspace_neg_top (a : wit_100 s.H s.μ Λ Z) : wit_100 s.H s.μ ⊤ (-Z) := fun i e => ⟨(a i (neg_ne_zero.1 e)).1, trivial⟩
theorem ring_bifiltration_one : RingBifiltration s.H s.μ (1 : transform_compatible s.s.N B) := fun _ _ l => one_apply_ne fun e => l.ne (e ▸ rfl)
theorem ex_conjugation (a : SurjectiveParabolicLieEndomorphism s.H.L q) (e : q * q' = 1) (Z : complex_coordinate_condition s.s.N B) : ex s.H (q *ᵥ Z) = q * ex s.H Z * q' := by
  simp only [ex, a.adjoint_matrix_eq e, mul_add, add_mul, mul_one, e, sq, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc q' q, mul_eq_one_comm.1 e, one_mul]
include j
theorem eq_zero_of_exponential_filtration (a : valuation_transform_condition s.H ⊤ q) (f : RingBifiltration s.H s.μ q) (l : wit_100 s.H s.μ ⊤ Z) (h : RingBifiltration s.H s.μ (q * ex s.H Z)) : Z = 0 :=
  ((g_of_lefschetz_and_symmetric_operators j).exi_138 a ((g_of_lefschetz_and_symmetric_operators j).bifiltration_bound_is_unit a f)).unique ⟨l, h⟩ ⟨fun _ e => (e rfl).elim, by simpa [ex, ad_zero_2] using f⟩
theorem exists_ring_maps_with_nilpotent_images (a : valuation_transform_condition s.H ⊤ q) (f : RingBifiltration s.H s.μ q) (l : wit_100 s.H s.μ Λ Z) (l' : wit_100 s.H s.μ ⊤ W) (h : RingBifiltration s.H s.μ (Y * ex s.H W))
    (h' : RingBifiltration s.H s.μ (ex s.H (-Z) * q * ex s.H W)) : RingBifiltration s.H s.μ (Y * ex s.H (q⁻¹ *ᵥ Z)) := by
  have e := nonsing_inv_mul _ (analytic_at_det_of_entries a)
  rw [ex_conjugation (eval_fixed_of_mem a).1.2 e, ← mul_assoc]
  refine exists_leibniz_correction (ring_bifiltration_of_mul_right h' (analytic_at_det_of_entries (siegel_arithmetic_action_mul (siegel_arithmetic_action_mul ((g_of_lefschetz_and_symmetric_operators j).extension_condition_of_polynomial_subspace (polynomial_subspace_neg_top l)) a) ((g_of_lefschetz_and_symmetric_operators j).extension_condition_of_polynomial_subspace l'))).isRegular ?_) f
  simp only [mul_assoc]
  rwa [← mul_assoc (ex s.H Z), mul_eq_one_comm.1 ((g_of_lefschetz_and_symmetric_operators j).ex_mul_ex_eq_one_of_add_eq_zero l), one_mul, ← mul_assoc _ q, e, one_mul]
theorem map_ring_bifiltration_exp_mul_exp {c : transform_compatible s.s.N ℂ} (h : RingBifiltration s.H s.μ (ex s.H (-Z) * c.map j * ex s.H W)) (f : B →+* B') {j' : ℂ →+* B'}
    (e : ∀ c, f (j c) = j' c) : RingBifiltration s.H s.μ (ex s.H (-(f ∘ Z)) * c.map j' * ex s.H (f ∘ W)) := by
  have := induced_homology_map h f
  rwa [Matrix.map_mul, Matrix.map_mul, (g_of_lefschetz_and_symmetric_operators (s := s) j).map_exp_sub_of_intertwines, (g_of_lefschetz_and_symmetric_operators (s := s) j).map_exp_sub_of_intertwines, map_map, show f ∘ j = j' from funext e,
    show f ∘ (-Z) = -(f ∘ Z) from funext fun _ => map_neg f _] at this
end
omit [Fintype σ] in
theorem is_unit_of_map_constant_coeff (h : IsUnit (G.map constantCoeff)) : IsUnit G := (isUnit_iff_isUnit_det _).2
  (isUnit_iff_constantCoeff.2 (RingHom.map_det constantCoeff G ▸ (isUnit_iff_isUnit_det _).1 h))
omit [Fintype σ] in
theorem one_le_valuation_of_integral_ratios (a : valuation_transform_condition s.H ⊤ G) (f : RingBifiltration s.H s.μ (G.map constantCoeff)) :
    ∃ W, (wit_100 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧ RingBifiltration s.H s.μ (G * ex s.H W) := by
  obtain ⟨W, ⟨l, h⟩, -⟩ := (g_of_lefschetz_and_symmetric_operators C).exi_138 a (is_unit_of_map_constant_coeff (by rw [map_derivation_matrix_eq_sum_1]; exact (g_of_lefschetz_and_symmetric_operators (.id ℂ)).bifiltration_bound_is_unit (map_aeval_matrix a _) f))
  refine ⟨W, ⟨l, congrFun (eq_zero_of_exponential_filtration (Z := constantCoeff ∘ W) (.id ℂ) (map_aeval_matrix a _) f (map_laurent_series_coefficients l _) ?_)⟩, h⟩
  rw [← (g_of_lefschetz_and_symmetric_operators (s := s) C).map_exp_sub_of_intertwines, ← Matrix.map_mul]; exact induced_homology_map h _
omit [Fintype σ] in
theorem map_adjoint_derivation (δ : Derivation ℂ (BasePointFreeForms σ) (BasePointFreeForms σ)) (v : complex_coordinate_condition s.s.N (BasePointFreeForms σ)) : (ad s.H.L _ v).map δ = ad s.H.L _ (δ ∘ v) :=
  Matrix.ext fun i j => by simp [ad_entry, mul_comm]
theorem valuation_transform_of_integral_fraction (y : Y.map constantCoeff = 1) (e : compatible_derivation g (integral_fraction_of_adjoin σ) ψ Y) : valuation_transform_condition s.H ⊤ Y := by
  refine ⟨⟨is_unit_of_map_constant_coeff (y ▸ isUnit_one), LinearMap.congr_fun ((Pi.basisFun (BasePointFreeForms σ) _).ext (f₁ := .mulLeft _ Y ∘ₗ matrix_to_derivation_polynomial s.H.L _)
    (f₂ := .mulRight _ Y ∘ₗ matrix_to_derivation_polynomial s.H.L _ ∘ₗ Y.mulVecLin) fun i => ?_)⟩, fun _ _ _ => trivial⟩
  unfold compatible_derivation at e
  generalize hω : (∑ j, integral_fraction_of_adjoin σ (ψ (g.t j)) • fun c => ψ (g.A j c)) = ω at e
  rw [Pi.basisFun_apply]
  refine sub_eq_zero.1 (matrix_eq_zero_of_differential_equation (Y := Y * ad s.H.L _ (Pi.single i 1) - ad s.H.L _ (Y *ᵥ Pi.single i 1) * Y) (c := 0)
    (minor_adjugate_product_identity (v := ω) fun c => ?_) (fun _ => ?_) ?_)
  · rw [← hω, Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (euler_operator_mem_power_series_ideal _)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ← map_matrix_ad, ← map_matrix_ad, ← map_mul_vec_comp_eq_comp_mul_vec, y]; simp
  · rw [Matrix.map_sub _ (map_sub _), derivation_map_matrix_mul, derivation_map_matrix_mul, map_adjoint_derivation, map_adjoint_derivation, show integral_fraction_of_adjoin σ ∘ (Y *ᵥ Pi.single i 1) = Y.map (integral_fraction_of_adjoin σ) *ᵥ Pi.single i 1 by
      rw [mulVec_single_one, mulVec_single_one]; rfl, show integral_fraction_of_adjoin σ ∘ Pi.single i 1 = 0 from funext fun k => by
      simp [Pi.single_apply, apply_ite (integral_fraction_of_adjoin σ)], e, ← mulVec_mulVec, ad_mul_vec_eq_commutator, ad_zero_2, zero_smul]
    noncomm_ring
variable (x ψ W) in
def DefinableFormula : Prop := ((∀ r, constantCoeff (ψ r) = x r) ∧ ∀ a, ψ (g.o a) = C (x (g.o a))) ∧ (wit_100 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧
  ∃ Y : transform_compatible s.s.N (BasePointFreeForms σ), Y.map constantCoeff = 1 ∧ RingBifiltration s.H s.μ (Y * ex s.H W) ∧ ∀ δ, compatible_derivation g δ ψ Y
theorem DefinableFormula.map (h : DefinableFormula ψ W x) (l : preserves_base_point_free_forms η) : DefinableFormula (η.comp ψ) (η ∘ W) x := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  refine ⟨⟨fun r => (l.2 _).trans (a.1 r), fun c => (congrArg η (a.2 c)).trans (l.1 _)⟩, ⟨map_laurent_series_coefficients b.1 η, fun i => (l.2 _).trans (b.2 i)⟩,
    Y.map η, (Matrix.ext fun _ _ => l.2 _).trans y, ?_, compatible_derivation_map (fun _ => e _) l⟩
  rw [← (g_of_lefschetz_and_symmetric_operators (s := s) C).map_exp_sub_of_intertwines, ← Matrix.map_mul]; exact induced_homology_map f η
theorem DefinableFormula.exists_rescaled_parameter_bounds (h : DefinableFormula ψ W x) : (∀ r, ψ r - C (x r) ∈ power_series_ideal σ ℂ ^ 2) ↔ ∀ i, W i ∈ power_series_ideal σ ℂ ^ 2 := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  have h1 : ∀ r, ψ r - (C.comp x) r ∈ power_series_ideal σ ℂ ^ 1 := fun r => (pow_one (power_series_ideal σ ℂ)).ge (mem_image_iff_mul_vec_mem.2 (by simp [a.1]))
  have mixed_anticommutator_eq_scaled_delta : Y - 1 ∈ (power_series_ideal σ ℂ ^ 1).matrix _ := (pow_one (power_series_ideal σ ℂ)).symm ▸ sub_mem_matrix_ideal_of_constant_coeff_eq (y.trans map_constant_coeff_one.symm)
  have e1 : compatible_derivation g (integral_fraction_of_adjoin σ) (C.comp x) 1 := Matrix.ext fun i j => by
    simp [show ∀ c, integral_fraction_of_adjoin σ (C c) = 0 from (integral_fraction_of_adjoin σ).map_algebraMap, ad_zero_2, one_apply, apply_ite (integral_fraction_of_adjoin σ)]
  replace f := induced_homology_map f (mk (power_series_ideal σ ℂ ^ 2))
  rw [Matrix.map_mul, (g_of_lefschetz_and_symmetric_operators (s := s) C).map_exp_sub_of_intertwines] at f
  refine ⟨fun h i => eq_zero_iff_mem.1 (congrFun (eq_zero_of_exponential_filtration ((mk _).comp C) one_action_witt_lift ring_bifiltration_one (map_laurent_series_coefficients b.1 _) ?_) i), fun h =>
    (con_101 one_ne_zero a.2 h1 y mixed_anticommutator_eq_scaled_delta (e _) e1 fun i j l => ?_).1⟩
  · rwa [← (mk (power_series_ideal σ ℂ ^ 2)).mapMatrix.map_one, show (mk _).mapMatrix 1 = Y.map (mk (power_series_ideal σ ℂ ^ 2)) from Matrix.ext fun i j =>
      (Ideal.Quotient.eq.2 ((sub_add_cancel (Y - 1) _ ▸ add_mem (valuation_comparison_of_relations one_ne_zero h1 y mixed_anticommutator_eq_scaled_delta (e _) e1) (minor_adjugate_product_identity fun c => by
        rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)) :) i j)).symm]
  · rw [show mk _ ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (h i)] at f
    simpa [ex, ad_zero_2, ring_bifiltration_one i j l] using f i j l
theorem exists_etale_algebra_of_polynomials (h : ∀ a, x (g.o a) = (a : K)) (w : wit_100 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) : ∃ ψ, DefinableFormula ψ W x := by
  obtain ⟨ψ, a, b⟩ := exists_congruent_ring_hom_lift g.exists_unique_adic_variable_lift (g := C.comp x) tendsto_of_completion_fixed (MvPolynomial.eval₂Hom (C.comp (x.comp g.o)) fun i => C (x (g.t i)) + X i)
    (MvPolynomial.ringHom_ext (by simp) fun i => by simp [eq_zero_iff_mem.2 (variable_mem_neg_weight (A := ℂ) i)])
  have o : ∀ c, ψ (g.o c) = C (x (g.o c)) := fun c => by simpa using a (.C c)
  have t : ∀ i, ψ (g.t i) = C (x (g.t i)) + X i := fun i => by simpa using a (.X i)
  have := g.dom
  have d : ∀ i r, pderiv i (ψ r) = ψ (g.d i r) := fun i r => sub_eq_zero.1 (derivation_mem_invariant_frame g.exists_unique_adic_variable_lift (g := ψ) (δ := .mk'
    (fun r => pderiv i (ψ r) - ψ (g.d i r)) fun a b => by simp only [map_add]; ring) (fun a b => by simp; ring) (fun P => by
      refine sub_eq_zero.2 ?_
      induction P using MvPolynomial.induction_on with
      | C c => simp [o, derivation_zero_of_integral (o := g.o) (fun a z => by simpa [z] using (h a).symm) (NumberField.RingOfIntegers.isIntegral c)]
      | add p q u v => simp only [map_add, u, v]
      | mul_X p j u =>
        simp only [map_mul, Derivation.leibniz, u, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X', g.dt]
        simp [t, pderiv_X, Pi.single_apply, apply_ite ψ, eq_comm]) r)
  obtain ⟨Y, y, e⟩ := flat (A := fun i => ad s.H.L _ (ψ ∘ g.A i)) fun i j => by
    rw [map_adjoint_derivation, map_adjoint_derivation, ← ad_sub_1, ← ad_mul_vec_eq_commutator, map_matrix_ad, map_mul_vec_comp_eq_comp_mul_vec, s.hH.2.1]
    exact congrArg _ (funext fun c => by simp only [Pi.sub_apply, Function.comp_apply, d, ← map_sub, g.is_algebraic_of_forall_valuation_subrings])
  have e' := compatible_derivation_of_action (g := g) (ψ := ψ) fun i => (e i).trans (by simp [d, g.dt, apply_ite ψ]; rfl)
  obtain ⟨U, u, f⟩ := one_le_valuation_of_integral_ratios (valuation_transform_of_integral_fraction y (e' _)) (y ▸ ring_bifiltration_one)
  have F : DefinableFormula ψ U x := ⟨⟨fun r => by simpa [sub_eq_zero] using mem_image_iff_mul_vec_mem.1 (b r), o⟩, u, Y, y, f, e'⟩
  have lo : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → ∃ k, (s.s.low k).1 = i := fun i l => ⟨s.s.low.symm ⟨i, Fin.ext (by
    have := s.hH.2.2 i; change (s.s.w i : ℕ) = 0; omega)⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨φ, p, -, q⟩ := exi_104 (G := fun k => U (s.s.low k).1) (fun _ => u.2 _) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v z => by
    obtain ⟨η, l⟩ := exists_lie_structure_constants v
    have := (F.map l.1).exists_rescaled_parameter_bounds.2 fun i => by_contra fun n => by
      obtain ⟨k, rfl⟩ := lo i (map_laurent_series_coefficients u.1 η i fun e => n (e ▸ zero_mem _)).1
      exact n (by simpa [u.2] using l.exists_rescaled_parameter_bounds z k)
    exact funext fun k => constant_eq_zero_of_ideal_pow_mem (k := 1) (by simpa [t, l.1.1, l.2] using this (g.t k)))
  obtain ⟨η, l, r⟩ := exists_substitution_of_zero_constant (b := fun k => W (s.s.low k).1) fun _ => w.2 _
  refine ⟨_, (congrArg (DefinableFormula _ · x) (funext fun i => by_contra fun n => ?_)).mp (F.map (l.comp p))⟩
  obtain ⟨k, rfl⟩ := lo i ((ne_or_eq (W i) 0).elim (fun e => (w.1 i e).1) fun e => (map_laurent_series_coefficients u.1 _ i (e ▸ n)).1)
  exact n ((congrArg η (q k)).trans (r k))

variable {y : complex_coordinate_condition D.n ℝ} {E : DifferentialGeneratingSystem s D} {w : ℂ → complex_coordinate_condition D.n ℝ} {Z : complex_coordinate_condition s.s.N ℂ} {q : transform_compatible s.s.N ℂ}
theorem analytic_at_orbit_coordinates (analytic_condition_of_extension : zero_free_polydisc_criterion) (h : g.power_series_evaluation_condition x y E) (a : valuation_transform_condition s.H ⊤ q) (f : RingBifiltration s.H s.μ q) {ψ : g.R →+* BasePointFreeForms Unit} {W} (F : DefinableFormula ψ W x)
    (l : wit_100 s.H s.μ Λ Z) (k : RingBifiltration s.H s.μ (ex s.H (-fun i => X () * C (Z i)) * q.map C * ex s.H W)) (n : BranchedFiberData s (q * E) Z w) (j) :
    DifferentialTaylorMap (fun z => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (PeriodGrowthBounds.θ 3) g.i (w z) j) (ψ (g.f j)) := by
  have e := nonsing_inv_mul _ (analytic_at_det_of_entries a)
  obtain ⟨ψ', a1, a2, a3, le_one_sub_inv_mul⟩ := polynomial_condition_of_analytic_family analytic_condition_of_extension D PeriodGrowthBounds s K N g x y E (q⁻¹ *ᵥ Z) w h ⟨by
    have := congrArg (q⁻¹ * · * q) n.1
    simpa only [SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (eval_fixed_of_mem a).1.2 e, pow_three, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries a), zero_mul, mul_zero]
      using this, n.2.mono fun z m => by
    have := zero_free_polydisc_zero_iff.1 ((analytic_condition_of_extension D s _ _ (zero_free_polydisc_zero_iff.2 m)).2.1 _ (eval_fixed_of_mem a).1 (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries a)))
    rw [ZeroFreePolydisc, ← mulVec_smul, ← mulVec_neg, ex_conjugation (eval_fixed_of_mem a).1.2 e, Matrix.mul_assoc, Matrix.mul_assoc]
    exact this⟩
  obtain ⟨b, c, Y, y, u, v⟩ := F
  have := exists_ring_maps_with_nilpotent_images C (map_aeval_matrix a C) (induced_homology_map f C) (fun i e => l i fun z => e (by rw [z, map_zero, mul_zero])) c.1 u k
  rw [← map_weighted_eval_sum_iff (analytic_at_det_of_entries a), show (fun i => X () * C (Z i)) = (X () : BasePointFreeForms Unit) • C ∘ Z from rfl, mulVec_smul, map_mul_vec_comp_eq_comp_mul_vec] at this
  rw [analytic_polynomial_criterion_holds D PeriodGrowthBounds s K N g ψ ψ' _ (fun r => (b.1 r).trans (a1 r).symm) (fun r => (b.2 r).trans (a2 r).symm) ⟨Y, y, this, v (pderiv ())⟩ a3]
  exact le_one_sub_inv_mul j
theorem polynomial_relation_of_analytic_family (analytic_condition_of_extension : zero_free_polydisc_criterion) : intermediate_field_descent_condition_1 := fun D PeriodGrowthBounds s K N g x y E Λ q c n δ h a f hk exists_gl_of_dyadic_inverse e => by
  classical
  replace a : valuation_transform_condition s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  obtain ⟨-, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr, -⟩ := analytic_condition_of_extension D s E y (zero_free_of_series_evaluation h)
  obtain ⟨c', a', f', e'⟩ : ∃ c', valuation_transform_condition s.H ⊤ c' ∧ RingBifiltration s.H s.μ c' ∧ c' * c = 1 := by
    obtain ⟨β, -, b, -⟩ := hk.2.2
    have k : E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ = E := by
      rw [Matrix.mul_assoc, show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ = 1 from (map_mul (Rat.castHom ℂ).mapMatrix β δ).symm.trans (b ▸ map_one _),
        Matrix.mul_one]
    obtain ⟨c', a', f', e'⟩ := exi_119 _ (exists_gl_of_dyadic_inverse ▸ exists_affine_fourth_power_repr n δ _ hk k :)
    obtain ⟨S, r⟩ := representation_mul_inv (zero_free_of_series_evaluation h)
    exact ⟨c', ⟨a', fun _ _ _ => trivial⟩, f', by
      rw [← mul_one (c' * c), ← r, ← Matrix.mul_assoc, Matrix.mul_assoc c', ← e, ← Matrix.mul_assoc c']
      exact congrArg (· * S) ((congrArg (fun F : DifferentialGeneratingSystem s D => (F * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ : DifferentialGeneratingSystem s D)) e'.symm).trans k)⟩
  let ε : _ ≃ Fin (det_linear_evaluations_eq_det_mul_det s Λ) := Finite.equivFin {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
  obtain ⟨Z, z, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ Z : complex_coordinate_condition s.s.N (BasePointFreeForms (Fin (det_linear_evaluations_eq_det_mul_det s Λ))), wit_100 s.H s.μ Λ Z ∧ (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ k, Z (ε.symm k).1 = X k) ∧ ∀ v η, LieStructureConstants v η → ∃ V, wit_100 s.H s.μ Λ V ∧ η ∘ Z = fun i => X () * C (V i) :=
    ⟨fun i => if m : _ then X (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), fun i => by
      dsimp only; split_ifs <;> simp, fun k => (dite_eq_left (ε.symm k).2).trans (congrArg X (ε.apply_symm_apply k)), fun v η l =>
      ⟨fun i => if m : _ then v (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), funext fun i => by
        dsimp only [Function.comp_apply]; split_ifs <;> simp [l.2]⟩⟩
  have cl := fun {Z : complex_coordinate_condition s.s.N (BasePointFreeForms (Fin (det_linear_evaluations_eq_det_mul_det s Λ)))} {q : transform_compatible s.s.N ℂ} (l : wit_100 s.H s.μ ⊤ (-Z)) (z : ∀ i, constantCoeff (Z i) = 0)
    (a : valuation_transform_condition s.H ⊤ q) (f : RingBifiltration s.H s.μ q) => one_le_valuation_of_integral_ratios (siegel_arithmetic_action_mul ((g_of_lefschetz_and_symmetric_operators C).extension_condition_of_polynomial_subspace l) (map_aeval_matrix a C)) (by
      rwa [Matrix.map_mul, constant_coeff_ex_eq_one fun i => by simp [z], one_mul])
  obtain ⟨W, w, k⟩ := cl (polynomial_subspace_neg_top z) z0 a f
  obtain ⟨W', w', k'⟩ := cl (polynomial_subspace_neg_top w.1) w.2 a' f'
  have n := (g_of_lefschetz_and_symmetric_operators C).ex_mul_ex_eq_one_of_add_eq_zero w.1
  obtain ⟨ψ, F⟩ := exists_etale_algebra_of_polynomials ((g.all x).1 ⟨_, _, h⟩) w
  obtain ⟨ψ', F'⟩ := exists_etale_algebra_of_polynomials ((g.all x).1 ⟨_, _, h⟩) w'
  obtain ⟨I, i⟩ := exists_complementary_rank_minor (M := polynomial_expression_bound_map_of_monomials (ψ ∘ g.f)) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v o => by
    obtain ⟨η, l⟩ := exists_lie_structure_constants v
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := g.eta
    have G := F.map l.1
    have t : Subring.closure (Set.range g.o ∪ Set.range g.f) ≤ ((mk (power_series_ideal Unit ℂ ^ 2)).comp (η.comp ψ)).eqLocus ((mk _).comp (C.comp x)) :=
      Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun c => congrArg (mk _) (G.1.2 c))
        (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.2 (F.1.1 (g.f j) ▸ l.exists_rescaled_parameter_bounds o j :)))
    have r := map_ring_bifiltration_exp_mul_exp C (map_ring_bifiltration_exp_mul_exp C k η l.1.1) (mk (power_series_ideal Unit ℂ ^ 2)) (j' := (mk _).comp C) fun _ => rfl
    rw [show mk _ ∘ η ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (G.exists_rescaled_parameter_bounds.1 (hom_ext_of_nilpotent_bounds mem_subfield_of_algebraic_sequence (g' := C.comp x) (RingHom.ext fun r =>
      (Subring.closure_le (t := RingHom.eqLocus _ _)).2 (Set.insert_subset (map_unit_inv_eq_of_map_eq u (t u1))
        (Subring.subset_closure.trans t)) r.2) fun r => mem_image_iff_mul_vec_mem.2 (by rw [map_sub, G.1.1]; exact sub_self _)) i),
      show ex s.H 0 = 1 by simp [ex, ad_zero_2], mul_one] at r
    have := eq_zero_of_exponential_filtration ((mk (power_series_ideal Unit ℂ ^ 2)).comp C) one_action_witt_lift ring_bifiltration_one (polynomial_subspace_neg_top (map_laurent_series_coefficients (map_laurent_series_coefficients z η) (mk _)))
      (by rw [one_mul]; exact ring_bifiltration_of_mul_right (induced_homology_map f _) (analytic_at_det_of_entries (map_aeval_matrix a _)).isRegular r)
    refine funext fun k => constant_eq_zero_of_ideal_pow_mem (k := 1) ?_
    rw [pow_one, ← l.2, ← map_zeta_ratio_inv_action]
    exact eq_zero_iff_mem.1 (neg_eq_zero.1 (congrFun this (ε.symm k).1)))
  obtain ⟨φ, p, -, r⟩ := exi_104 (G := fun i => ψ (g.f (I i)) - C (x (g.f (I i)))) (by simp [F.1.1]) (by
    convert i; ext; simp [← constant_coeff_pderiv])
  refine ⟨I, φ.comp ψ, φ.comp ψ', φ ∘ W, φ ∘ W', φ ∘ Z, ⟨(F.map p).1, (F.map p).2.1, (F.map p).2.2⟩,
    ⟨(F'.map p).1, (F'.map p).2.1, (F'.map p).2.2⟩, fun i => eq_add_of_sub_eq' (by rw [← r, map_sub, p.1]; rfl), map_laurent_series_coefficients z φ,
    fun v v' o => ?_, map_ring_bifiltration_exp_mul_exp C k φ p.1, map_ring_bifiltration_exp_mul_exp C ?_ φ p.1, fun R m => ?_⟩
  · refine mulVec_injective_of_isUnit (.of_mul_eq_one_right _ ((p.polynomial_expression_bound_map_of_monomials _).symm.trans ((congrArg polynomial_expression_bound_map_of_monomials (funext r)).trans frobenius_substitution_x)))
      (funext fun k => ?_)
    simpa [mulVec, dotProduct, ← map_zeta_ratio_inv_action k] using congrFun o (ε.symm k).1
  · have u : ex s.H (-W') * c.map C * ex s.H W * (ex s.H (-W) * c'.map C * ex s.H W') = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (c.map C), ← Matrix.map_mul, mul_eq_one_comm.1 e',
        Matrix.map_one _ (map_zero _) (map_one _), one_mul, (g_of_lefschetz_and_symmetric_operators C).ex_mul_ex_eq_one_of_add_eq_zero w'.1]
    exact inv_eq_left_inv u ▸ exists_nonzero_product_inv_mem k' (isUnit_det_of_left_inverse u)
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (MvPolynomial.aeval _).toRingHom)
    (g := φ.comp (MvPolynomial.eval₂Hom C (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)))) (fun c => by simp [p.1]; rfl)
    (by rintro (j | j) <;> simp)) R).trans ((congrArg φ (exists_finite_coordinates_of_rel_prime fun v η l => ?_)).trans (map_zero φ))
  obtain ⟨V, v1, v2⟩ := determinant_product_equations_of_fintype v η l
  obtain ⟨w, b⟩ := ((analytic_condition_of_extension D s _ y (exists_square_decomposition_of_quartic q a.1 f)).2.2.2.2 V (by rw [pow_three]; exact (g_of_lefschetz_and_symmetric_operators (.id ℂ)).exi_200 v1 v1 v1)).1
  have t := analytic_at_orbit_coordinates analytic_condition_of_extension h a f (F.map l.1) v1 (v2 ▸ map_ring_bifiltration_exp_mul_exp C k η l.1.1) b
  have t' := analytic_at_orbit_coordinates analytic_condition_of_extension h (siegel_arithmetic_action_mul a a') (exists_leibniz_correction f f') (F'.map l.1) v1 (w := fun z => integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ (w z)) (v2 ▸ map_ring_bifiltration_exp_mul_exp C (by
    have := exists_leibniz_correction k k'
    simp only [mul_assoc] at this
    rwa [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (q.map C), ← Matrix.map_mul, ← mul_assoc] at this) η l.1.1)
    ⟨b.1, b.2.mono fun z m => zero_free_polydisc_zero_iff.1 ((analytic_condition_of_extension D s _ _ (zero_free_polydisc_zero_iff.2 m)).2.2.2.1 _ δ _ hk (by
      simp only [Matrix.mul_assoc]; rw [e, ← Matrix.mul_assoc c', e', Matrix.one_mul]; rfl))⟩
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := η.comp _) (g := T.comp (MvPolynomial.eval₂Hom exists_uniform_bound_of_small_sq_integral
    (Sum.elim (fun j => ⟨_, (t j).1⟩) fun j => ⟨_, (t' j).1⟩))) (fun c => by simp [taylor_map_const, l.1.1]; rfl) ?_) R).trans
    ((invariant_pair_iterate_eq.2 ((m V w v1 b).mono fun z m => (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (ev z).comp _)
      (g := MvPolynomial.eval _) (fun c => by simp; rfl) (by rintro (j | j) <;> simp <;> rfl)) R).trans
        (Set.mem_ofPred_eq.mp m))).trans (map_zero T))
  rintro (j | j)
  exacts [by simpa using (taylor_map_eq_of_differential (t j)).symm, by simpa using (taylor_map_eq_of_differential (t' j)).symm]

end finite_scale_index.PadicLieComparison.M
