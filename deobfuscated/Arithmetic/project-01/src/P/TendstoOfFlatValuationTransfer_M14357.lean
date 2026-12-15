import P.NumberFieldCoordinateConditions_M25323
import P.Valuation_InterField_M78117
import P.AlgebraicIndependentOfAdjoinEqTop_M33084
import P.IsTranscendenceBasisSumElim_M25861
import P.ExistsRingMapsWithNilpotentImages_M32420
import P.DistLeOfRareResidueError_M82773
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem.N.K
open MvPolynomial IntermediateField Set Function Submodule ValuedFieldExtensions_6 Filter
noncomputable section
variable {Ω R σ : Type} [Field Ω] [Field R] [Algebra Ω R]
section
variable [Fintype σ] {x : σ → R} {O : ValuationSubring R}
theorem valuation_le_iff_div_mem_1 (O : ValuationSubring R) {a b : R} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]
theorem valuation_le_sup_of_eq_coord (i : σ) : O.valuation (x i) ≤ sup_coordinate_valuation O x := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem sup_coordinate_valuation_le {c} (h : ∀ i, O.valuation (x i) ≤ c) : sup_coordinate_valuation O x ≤ c := Finset.sup_le fun i _ => h i
theorem valuation_aeval_le (o : Over Ω O) {n : ℕ} {g : R} (h : g ∈ span Ω (range x) ^ n) : O.valuation g ≤ sup_coordinate_valuation O x ^ n := by
  have c := fun r => (O.valuation_le_one_iff _).2 (o r)
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact (c r).trans_eq (pow_zero _).symm
  | add _ _ _ _ _ u v => exact O.valuation.map_add_le u v
  | mem_mul a m _ _ _ u =>
    rw [map_mul, pow_succ']
    refine mul_le_mul' ?_ u
    induction m using span_induction with
    | mem a m => obtain ⟨i, rfl⟩ := m; exact valuation_le_sup_of_eq_coord i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ u v => exact O.valuation.map_add_le u v
    | smul r _ _ u => rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le (c r) u
theorem _root_.ValuedFieldExtensions_3.DifferentialGeneratingSystem.N.GeometricallyPrimeLinearPresentation.sup_valuation_le_eval {I : Ideal (MvPolynomial σ Ω)} {κ : ℕ} {ℓ : Fin (κ + 1) → MvPolynomial σ Ω} (h : GeometricallyPrimeLinearPresentation I ℓ) (n : coordinate_images_linear_independent I ℓ x) (o : Over Ω O) :
    sup_coordinate_valuation O x ≤ sup_coordinate_valuation O fun a => aeval x (ℓ a) := by
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (aeval x (ℓ a))) Finset.univ_nonempty
  have z : aeval x (ℓ a) ≠ 0 := fun z => by simpa [z, n.2] using m 0 (Finset.mem_univ _)
  let := ((algebraMap Ω R).codRestrict O o).toAlgebra
  have : IsScalarTower Ω O R := .of_algebraMap_eq fun _ => rfl
  refine sup_coordinate_valuation_le fun j => le_trans ((valuation_le_iff_div_mem_1 O z).2 ?_) (valuation_le_sup_of_eq_coord (x := fun a => aeval x (ℓ a)) a)
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.int O (h.smul n.1 (aeval x (ℓ a))⁻¹) (fun b =>
    ⟨⟨_, (valuation_le_iff_div_mem_1 O z).1 (m b (Finset.mem_univ b))⟩, by rw [h.polynomial_expression_bound_map_of_monomials]; exact div_eq_inv_mul _ _⟩) j)
  rw [div_eq_inv_mul]
  exact (congrArg (· ∈ O) e).mp c.2
end
theorem is_algebraic_over_adjoin_range (w : σ → R) (i : σ) : IsAlgebraic (Algebra.adjoin Ω (range w)) (w i) :=
  isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin Ω (range w))
theorem range_uncurry_const_singleton {α β : Type} (w : α → β) : range (uncurry fun _ : Fin 1 => w) = range w :=
  Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨p.2, e⟩, fun ⟨p, e⟩ => ⟨(0, p), e⟩⟩
class BoundedProductRing (K : Type) [Field K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
def valuation_subring_extension_condition : Prop := ∀ (E L σ : Type) [Field E] [BoundedProductRing E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), DifferentialGeneratingSystem (k := ℚ) Z D₀ → SeparatingLiftFamily ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, is_adapted_valuation_tuple ℚ O u → eval_coordinate_pair D u ≠ 0 ∧ ∃ u' i D', DifferentialGeneratingSystem (k := ℚ) u' D' ∧ DifferentialGeneratingSystem.Isr_100 (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (exists_section_derivative_matrix D' Z * u' i) * eval_coordinate_pair D u)
theorem eventually_analytic_orbit_relation : valuation_subring_extension_condition := by
  intro E L σ _ weierstrass_invariants_and_torsion_mem _ _ _ _ _ ψ Z D₀ n D y int_109 cr hy
  let _ := ψ.toAlgebra
  have := int_109.fin
  have maps_to_sup : IsTranscendenceBasis ℚ Z := int_109.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, eventually_eq_of_equal_invariants, hj⟩ := ExtensionPlace.exists_normal_closure_valuations maps_to_sup int_109.dual cr.tb cr.dual hy
  refine ⟨j, eventually_eq_of_equal_invariants, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have local_condition_of_not_dvd := ExtensionPlace.transcendence_basis_of_valuation cr.tb u0 ht hw
  obtain ⟨u', h_loc_16790, h1, h2, pr⟩ := ExtensionPlace.exists_independent_subfamily_span_eq maps_to_sup e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (valuation_condition_of_heights E σ u' weierstrass_invariants_and_torsion_mem.fg h_loc_16790).1
  refine ⟨ExtensionPlace.det_log_deriv_ne_zero local_condition_of_not_dvd cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (ExtensionPlace.valuation_specialization local_condition_of_not_dvd hk u0 ht hw (fun N K h c hc => ?_) e h_loc_16790 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.inertia_action_of_finite_order (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

theorem weierstrass_invariants_and_torsion_mem [BoundedProductRing Ω] [Finite σ] {w : σ → R} (t : adjoin Ω (range w) = ⊤) : BoundedProductRing R :=
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap Ω R).injective
  { fg := by
      have := fg_top_iff.1 (BoundedProductRing.fg (K := Ω))
      have := fg_top_iff.1 (t ▸ IntermediateField.fg_adjoin_of_finite (F := Ω) (finite_range w))
      exact fg_top_iff.2 (.comp ℚ Ω R) }
variable [BoundedProductRing Ω] (Φ : S.Inv_100 ℚ Ω)
structure PlaneCurveParametrizationData (ℓ : Fin (Φ.κ + 1) → OrthogonalTripotentDecomposition Φ.M Ω) (x : Fin (Φ.M + 1) → R) : Prop where
  mul_le_small_rpow : GeometricallyPrimeLinearPresentation Φ.I ℓ
  rat : ∀ a, ∃ c : Fin (Φ.M + 1) → ℚ, ℓ a = ∑ i, C (c i : Ω) * X i
  valuation_eq_uniformizer_pow_2 : coordinate_images_linear_independent Φ.I ℓ x
  ind : AlgebraicIndependent Ω (analytic_jet_coordinates ℓ x)
  top : adjoin Ω (range x) = ⊤
  ker : ∀ (P : OrthogonalTripotentDecomposition Φ.M Ω) d, P.IsHomogeneous d → aeval x P = 0 → P ∈ Φ.I
theorem exists_plane_curve_parametrization_1 : ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (ℓ : _) (x : _ → R), PlaneCurveParametrizationData Φ ℓ x := by
  have : Φ.I.IsPrime := by
    have := Φ.exists_iterate_stable_prime_subset Ω
    rwa [show MvPolynomial.map (algebraMap Ω Ω) = RingHom.id _ from RingHom.ext fun P => MvPolynomial.map_id P, Ideal.map_id] at this
  obtain ⟨K, _, _, ξ, k, t, d⟩ := con_100 Φ.I
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Ω K).injective
  rw [Φ.dim] at d
  obtain ⟨c, -, i⟩ := homogeneous_ideal_dependence (k := ℚ) (K := Ω) ξ (Φ.κ + 1) (by rw [trdeg_of_independent_coordinate_polynomials, t, topEquiv.trdeg_eq, d]) 1 one_ne_zero
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (Φ.κ + 1) → OrthogonalTripotentDecomposition Φ.M Ω, ∀ a, ℓ a = ∑ i, C (c (a, i) : Ω) * X i := ⟨_, fun _ => rfl⟩
  rw [show (fun a => ∑ i, c (a, i) • ξ i) = fun a => aeval ξ (ℓ a) from _root_.funext fun a => by simp [hℓ, Rat.smul_def]] at i
  have h : GeometricallyPrimeLinearPresentation Φ.I ℓ := ⟨Φ.hom, Φ.exists_iterate_stable_prime_subset, fun a => hℓ a ▸ IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun j =>
    (exists_complementary_projections (i j)).imp fun p q => ⟨q.1, (k _).1 ((Polynomial.hom_eval₂ p _ (aeval (R := Ω) ξ).toRingHom _).trans (by
      rw [← q.2, show (aeval (R := Ω) ξ).toRingHom.comp (aeval ℓ).toRingHom = (aeval fun a => aeval ξ (ℓ a)).toRingHom from
        ringHom_ext (fun c => by simp) fun i => by simp]
      exact congrArg (p.eval₂ _) (aeval_X ξ j)))⟩⟩
  have := is_algebraic_of_adjoin_eq_top_1 _ t fun j => (i j).isAlgebraic
  have z : aeval ξ (ℓ 0) ≠ 0 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω (fun a => aeval ξ (ℓ a))
    (by simp [d])).1.linearIndependent.ne_zero 0
  have n : coordinate_images_linear_independent Φ.I ℓ ((aeval ξ (ℓ 0))⁻¹ • ξ) := ⟨h.smul (fun P p => (k P).2 p) _, by rw [h.polynomial_expression_bound_map_of_monomials, inv_mul_cancel₀ z]⟩
  have e := smul_inv_smul₀ z ξ
  generalize (aeval ξ (ℓ 0))⁻¹ • ξ = ζ at n e
  generalize aeval ξ (ℓ 0) = u at e
  subst e
  obtain ⟨v, v0, v1⟩ : ∃ v : Fin (Φ.κ + 1) → K, v 0 = u ∧ v ∘ Fin.succ = analytic_jet_coordinates ℓ ζ :=
    ⟨Fin.cons u (analytic_jet_coordinates ℓ ζ), Fin.cons_zero _ _, _root_.funext (Fin.cons_succ _ _)⟩
  have := is_algebraic_of_adjoin_eq_top_1 (Algebra.adjoin Ω (range v)) t fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← v0]
    exact (is_algebraic_over_adjoin_range v 0).mul (h.is_integral_of_jet_coordinates (Algebra.adjoin Ω (range v)) n
      (fun k => ⟨⟨_, Algebra.subset_adjoin (mem_range_self k.succ)⟩, congrFun v1 k⟩) j).isAlgebraic
  have a := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω v (by simp [d])).1.comp _ (Fin.succ_injective _)
  rw [v1] at a
  obtain ⟨x, hx, s⟩ := exists_generators_in_adjoin Ω ζ
  generalize adjoin Ω (range ζ) = E at x hx s
  subst hx
  exact ⟨E, _, _, ℓ, x, h, fun a => ⟨_, hℓ a⟩, (coordinate_relation_comp_injective E.val.injective).1 n, .of_comp E.val (by rwa [← analytic_jet_map]), s,
    fun P d p q => (k P).1 (by rw [eval2_smul_of_is_homogeneous p, polynomial_intertwine_of_linear, q, map_zero, mul_zero])⟩
variable {Φ} {ℓ : Fin (Φ.κ + 1) → OrthogonalTripotentDecomposition Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem symplectic_lattice_comparison_of_linear_map (z : IsSymplecticLatticeComparison Φ.I x) : IsSymplecticLatticeComparison Φ.I (cont_diff_at_complex_linear_apply Φ.F x) := fun P p => (aeval_bind₁ x Φ.F P).symm.trans (z _ (Φ.maps P p))
theorem coordinate_mem_span_pow (x : Fin (Φ.M + 1) → R) (j) : cont_diff_at_complex_linear_apply Φ.F x j ∈ span Ω (range x) ^ Φ.δ := lift_aeval_aeval_mem_integer.2 ⟨_, Φ.induced_element_map j, rfl⟩
variable (g : PlaneCurveParametrizationData Φ ℓ x)
include g
theorem PlaneCurveParametrizationData.tendsto_of_flat_valuation_transfer : 1 ≤ span Ω (range x) := one_le.2 (g.valuation_eq_uniformizer_pow_2.2 ▸ pow_one (span Ω (range x)) ▸ lift_aeval_aeval_mem_integer.2 ⟨_, g.mul_le_small_rpow.one 0, rfl⟩)
theorem PlaneCurveParametrizationData.transcendence_under_algebraic_extension : IsTranscendenceBasis Ω (analytic_jet_coordinates ℓ x) := g.ind.isTranscendenceBasis_iff_isAlgebraic.2 (is_algebraic_of_adjoin_eq_top_1 _ g.top fun j =>
  (g.mul_le_small_rpow.is_integral_of_jet_coordinates _ g.valuation_eq_uniformizer_pow_2 (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, rfl⟩) j).isAlgebraic)
theorem PlaneCurveParametrizationData.hom {L : Type} [Field L] [Algebra Ω L] {w : _ → L} (n : coordinate_images_linear_independent Φ.I ℓ w) (i : AlgebraicIndependent Ω (analytic_jet_coordinates ℓ w)) :
    ∃ ψ : R →ₐ[Ω] L, ψ ∘ x = w :=
  (exists_alg_hom_of_same_relations g.top fun _ => ⟨g.mul_le_small_rpow.prime_ideal_dimension_comparison g.valuation_eq_uniformizer_pow_2 g.ind n, g.mul_le_small_rpow.prime_ideal_dimension_comparison n i g.valuation_eq_uniformizer_pow_2⟩).imp fun _ => _root_.funext
theorem PlaneCurveParametrizationData.derivation_frame_base_change (c : R) : IsAlgebraic Ω c → c ∈ (⊥ : IntermediateField Ω R) := g.mul_le_small_rpow.derivation_frame_base_change (z := fun _ : Fin 1 => x)
  ⟨fun _ => g.valuation_eq_uniformizer_pow_2, g.ind.comp Prod.snd Prod.snd_injective⟩ (by rw [range_uncurry_const_singleton, g.top])
theorem PlaneCurveParametrizationData.exists_scaled_comparison_maps : ∃ (φ : R →ₐ[Ω] R) (c : R), c ≠ 0 ∧ (fun i => c * φ (x i)) = cont_diff_at_complex_linear_apply Φ.F x := by
  have v : ∀ O, Over Ω O → ∀ u ∈ span Ω (range x), O.valuation u ≤ sup_coordinate_valuation O (cont_diff_at_complex_linear_apply Φ.F x) := fun O o u m =>
    (valuation_aeval_le o (le_self_pow g.tendsto_of_flat_valuation_transfer (by have := Φ.two; omega) m)).trans_eq (Φ.cont_diff_and_polynomial_of_linear_generators R O x (fun _ => o _) (fun _ => o _) g.valuation_eq_uniformizer_pow_2.1).symm
  obtain ⟨j, z⟩ : ∃ j, cont_diff_at_complex_linear_apply Φ.F x j ≠ 0 := by_contra fun c => by
    simpa using (v ⊤ (fun _ => trivial) 1 (one_le.1 g.tendsto_of_flat_valuation_transfer)).trans (sup_coordinate_valuation_le (c := 0) fun i => by rw [not_not.1 (not_exists.1 c i), map_zero])
  have a : ∀ u ∈ span Ω (range x), IsAlgebraic (adjoin Ω (range ((cont_diff_at_complex_linear_apply Φ.F x j)⁻¹ • cont_diff_at_complex_linear_apply Φ.F x))) (u / cont_diff_at_complex_linear_apply Φ.F x j) := fun u m =>
    (valuation_algebra_map_pow_1 (Ω := adjoin Ω (range ((cont_diff_at_complex_linear_apply Φ.F x j)⁻¹ • cont_diff_at_complex_linear_apply Φ.F x))) fun O o =>
      (valuation_le_iff_div_mem_1 O z).1 ((v O (fun c => o (algebraMap Ω _ c)) u m).trans (sup_coordinate_valuation_le fun i => (valuation_le_iff_div_mem_1 O z).2 (by
      rw [div_eq_inv_mul]; exact o ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩)))).isAlgebraic
  have := is_algebraic_of_adjoin_eq_top_1 _ g.top fun i => (div_div_div_cancel_right₀ z (x i) 1).trans (div_one _) ▸ (div_eq_mul_inv (x i / _) _).symm ▸
    (a _ (subset_span ⟨i, rfl⟩)).mul (a 1 (one_le.1 g.tendsto_of_flat_valuation_transfer)).inv
  have d := trdeg_add_eq Ω (adjoin Ω (range ((cont_diff_at_complex_linear_apply Φ.F x j)⁻¹ • cont_diff_at_complex_linear_apply Φ.F x))) (A := R)
  rw [trdeg_eq_zero (A := R), add_zero, ← g.transcendence_under_algebraic_extension.cardinalMk_eq_trdeg, Cardinal.mk_fin] at d
  obtain ⟨c, w, e, p, -⟩ := g.mul_le_small_rpow.algebraic_independent_of_adjoin_eq_top Φ.pos (x := fun _ : Fin 1 => (cont_diff_at_complex_linear_apply Φ.F x j)⁻¹ • cont_diff_at_complex_linear_apply Φ.F x)
    (fun _ => ⟨⟨g.mul_le_small_rpow.smul (symplectic_lattice_comparison_of_linear_map g.valuation_eq_uniformizer_pow_2.1) _, j, inv_mul_cancel₀ z⟩, d⟩) (by rw [range_uncurry_const_singleton, d, one_mul])
  obtain ⟨ψ, q⟩ := g.hom (p.1 0) (p.tendsto_of_flat_valuation_transfer 0)
  refine ⟨(IntermediateField.val _).comp ψ, cont_diff_at_complex_linear_apply Φ.F x j * c 0, mul_ne_zero z fun t => (e 0).1 (Subtype.ext t), _root_.funext fun i => ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq₀ z, AlgHom.comp_apply, show ψ (x i) = _ from congrFun q i]
  exact (congrFun (e 0).2 i).symm
theorem PlaneCurveParametrizationData.sd (fx : intermediate_field_valuation_condition_20) (nu : eval_zero_set_volume_zero) (total_degree_aeval_le_sq : trace_mem_span_pow_of_valuation_bounds) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [BoundedProductRing R] {Y : Type} [Field Y] [BoundedProductRing Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = analytic_jet_coordinates ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : HeightGrowthBounds ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.AffineRelationSystem ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x := by
  obtain ⟨φ, u, u0, e⟩ := g.exists_scaled_comparison_maps
  obtain ⟨_, D, d, m, m1⟩ := is_transcendence_basis_sum_elim Y g.top (g.mul_le_small_rpow.is_integral_of_jet_coordinates Y g.valuation_eq_uniformizer_pow_2 fun k => ⟨y k, congrFun hy k⟩) g.tendsto_of_flat_valuation_transfer
  have h_loc_19286 : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have evr_100 := N.transcendence_under_algebraic_extension ht (h_loc_19286.isTranscendenceBasis_iff_isAlgebraic.2 (is_algebraic_of_adjoin_eq_top_1 _ ty (is_algebraic_over_adjoin_range y)))
  have blm_100 : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.transcendence_under_algebraic_extension ht g.transcendence_under_algebraic_extension using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at blm_100
  have def_100 : IsTranscendenceBasis ℚ (φ ∘ z) := (blm_100.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    blm_100.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z BoundedProductRing.fg blm_100).1
  obtain ⟨⟨E', f'⟩, eventually_eq_of_equal_invariants⟩ := fx R _ _ BoundedProductRing.fg def_100
  replace eventually_eq_of_equal_invariants := eventually_eq_of_equal_invariants z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.valuation_eq_uniformizer_pow_2.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.mul_le_small_rpow.sup_valuation_le_eval g.valuation_eq_uniformizer_pow_2 o))
    fun a => lift_aeval_aeval_mem_integer.2 ⟨_, g.mul_le_small_rpow.one a, rfl⟩).and (nu Ω R _ _ x (cont_diff_at_complex_linear_apply Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.cont_diff_and_polynomial_of_linear_generators R O x (fun _ => o _) (fun _ => o _) g.valuation_eq_uniformizer_pow_2.1).ge) (coordinate_mem_span_pow x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => preimage_of_embedding (φ : R →+* R) (a / exists_section_derivative_matrix E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change preimage_of_embedding _ (s • a / _) = s • preimage_of_embedding _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← preimage_mul_image_left]
    exact congrArg (fun w => preimage_of_embedding (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t BoundedProductRing.fg ht).1, (fx Y _ _ BoundedProductRing.fg evr_100).1, E, f, eventually_eq_of_equal_invariants, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ coordinate_mem_span_pow x i), c2⟩, rfl, rfl, rfl⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (total_degree_aeval_le_sq Ω Y R _ y a j h_loc_19286 ty fun O o => (valuation_aeval_le o s).trans
      (pow_le_pow_left' ((g.mul_le_small_rpow.sup_valuation_le_eval g.valuation_eq_uniformizer_pow_2 o).trans (sup_coordinate_valuation_le (Fin.cases (by rw [g.valuation_eq_uniformizer_pow_2.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact valuation_le_sup_of_eq_coord k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @trace_one_ne_zero_of_finite_extension R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self eventually_eq_of_equal_invariants]
    exact LinearMap.congr_fun s _
end
end ValuedFieldExtensions_3.DifferentialGeneratingSystem.N.K
