import P.ExistsIntermediateFieldWithIndepGenera_M30787
import P.BoundedWeightedFamilyEstimate_M28101
import P.ExistsComplementaryRankMinor_M08780
import P.ContDiffAndPolynomialOfLinearGenerator_M04286

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization)
open holds_after_finite_extension.NaturalScalarFamilyCondition (mem_homogeneous_system_of_mem_domain)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n N : ℕ} {c : WeightedAutomorphyFactor μ n} {y : complex_coordinate_condition D.n ℝ} {ι κ κ' : Type}
local notation "scaled_different_family" => algebraMap ℂ (HolomorphicCoordinatePair.M μ)

variable (μ y) in
def is_complex_matrix_lift (S : Matrix ι κ μ.M) (S' : Matrix ι κ ℂ) : Prop := ∀ i j, IntegralMatrixHypotheses μ y (S i j) (S' i j)
section
variable (hy : y ∈ D.X)
include hy
theorem is_complex_matrix_lift.mul [Fintype κ] {S : Matrix ι κ μ.M} {S'} {T : Matrix κ κ' μ.M} {T'} (h : is_complex_matrix_lift μ y S S') (h' : is_complex_matrix_lift μ y T T') :
    is_complex_matrix_lift μ y (S * T) (S' * T') := fun i j => IntegralMatrixHypotheses.pol_100 hy (fun k => (h i k).mul hy (h' k j)) univ
theorem is_complex_matrix_lift.const (S : Matrix ι κ ℂ) : is_complex_matrix_lift μ y (S.map scaled_different_family) S := fun i j => IntegralMatrixHypotheses.const hy (S i j)
theorem IntegralMatrixHypotheses.dot_singleton_coordinate [Fintype κ] {u v : κ → μ.M} {u' v'} (h : ∀ i, IntegralMatrixHypotheses μ y (u i) (u' i)) (h' : ∀ i, IntegralMatrixHypotheses μ y (v i) (v' i)) :
    IntegralMatrixHypotheses μ y (u ⬝ᵥ v) (u' ⬝ᵥ v') := IntegralMatrixHypotheses.pol_100 hy (fun k => (h k).mul hy (h' k)) univ
theorem IntegralMatrixHypotheses.int (z : ℤ) : IntegralMatrixHypotheses μ y z z := (congrArg (IntegralMatrixHypotheses μ y · _) (map_intCast scaled_different_family z)).mp (IntegralMatrixHypotheses.const hy _)
theorem is_complex_matrix_lift.det {S : transform_compatible N μ.M} {S'} (h : is_complex_matrix_lift μ y S S') : IntegralMatrixHypotheses μ y S.det S'.det := by
  rw [det_apply', det_apply']
  exact IntegralMatrixHypotheses.pol_100 hy (fun σ => (IntegralMatrixHypotheses.int hy _).mul hy (IntegralMatrixHypotheses.witt_filtration_finset_prod hy (fun i => h _ _) univ)) univ
theorem is_complex_matrix_lift.matrix_relation_combine {s : Fin N → transform_compatible N μ.M} {s'} (h : ∀ i, is_complex_matrix_lift μ y (s i) (s' i)) {u u'} (h' : ∀ i, IntegralMatrixHypotheses μ y (u i) (u' i)) :
    is_complex_matrix_lift μ y (matrix_relation_combine s u) (matrix_relation_combine s' u') := fun i j => by
  rw [valuation_matrix_subring.matrix_relation_combine, valuation_matrix_subring.matrix_relation_combine, Matrix.sum_apply, Matrix.sum_apply]
  exact IntegralMatrixHypotheses.pol_100 hy (fun k => (h' k).mul hy (h k i j)) univ
theorem is_complex_matrix_lift.tendsto_of_flat_valuation_transfer : is_complex_matrix_lift μ y (1 : transform_compatible N μ.M) 1 := (congrArg (is_complex_matrix_lift μ y · 1) (Matrix.map_one _ (map_zero scaled_different_family) (map_one scaled_different_family))).mp (.const hy 1)
theorem is_complex_matrix_lift.exi_104 {S : transform_compatible N μ.M} {S'} (h : is_complex_matrix_lift μ y S S') (d : S'.det ≠ 0) : IsUnit S.det ∧ is_complex_matrix_lift μ y S⁻¹ S'⁻¹ := by
  have e := h.det hy
  have u : IsUnit S.det := Ne.isUnit fun z => d (e.2.symm.trans (z ▸ (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy).2))
  have m := inv_mem' (μ.O y).toSubring (mul_nonsing_inv S u) (fun i j => (h i j).1)
    (((μ.hom y hy).2.2.2 _ e.1).1 (e.2.trans_ne d))
  have := h.mul hy (T' := S⁻¹.map (μ.val y)) fun i j => ⟨m i j, rfl⟩
  rw [mul_nonsing_inv S u] at this
  rw [inv_eq_right_inv (Matrix.ext fun i j => (this i j).2.symm.trans (is_complex_matrix_lift.tendsto_of_flat_valuation_transfer hy i j).2)]
  exact ⟨u, fun i j => ⟨m i j, rfl⟩⟩
theorem eq_of_common_integral_witnesses {a a' : μ.M} (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, IntegralMatrixHypotheses μ x a z ∧ IntegralMatrixHypotheses μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, IntegralMatrixHypotheses μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.exi_106 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
theorem eventually_mem_finite_family [Finite ι] {a : ι → μ.M} (h : ∀ i, a i ∈ μ.O y) : ∀ᶠ x in 𝓝[D.X] y, ∀ i, a i ∈ μ.O x :=
  eventually_all.2 fun i => ((μ.hom y hy).2.2.2 _ (h i)).2.2.1
theorem e721402 : ∃ S : transform_compatible D.n μ.M, ∀ x ∈ D.X, is_complex_matrix_lift μ x S (analytic_on_complex_ball.P.E D x) := by
  refine ⟨1 + ad D.L μ.M (K.B.map scaled_different_family *ᵥ μ.v) + scaled_different_family 2⁻¹ • (ad D.L μ.M (K.B.map scaled_different_family *ᵥ μ.v) * ad D.L μ.M (K.B.map scaled_different_family *ᵥ μ.v)),
    fun x m i j => ?_⟩
  have Z : is_complex_matrix_lift μ x (ad D.L μ.M (K.B.map scaled_different_family *ᵥ μ.v)) (ad D.L ℂ (K.B *ᵥ K.cd x)) :=
    is_complex_matrix_lift.matrix_relation_combine m (fun k i j => IntegralMatrixHypotheses.int m _) fun k => IntegralMatrixHypotheses.dot_singleton_coordinate m (is_complex_matrix_lift.const m K.B k) (μ.hom x m).2.1
  rw [analytic_on_complex_ball.P.E, ← (K.bij.2 x m).2.2, IsHypersurfacePresentation.e2, sq]
  exact ((is_complex_matrix_lift.tendsto_of_flat_valuation_transfer m i j).add m (Z i j)).add m ((IntegralMatrixHypotheses.const m _).mul m (Z.mul m Z i j))
end
theorem exists_field_of_partial_mem_ideal [Fintype ι] (a : ι → μ.M) : ∃ y ∈ D.X, ∀ i, a i ∈ μ.O y := by
  choose b evr_100 blm_100 def_100 using fun i => (μ.hom _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).2.2.1 (a i)
  obtain ⟨x, p, m, q, r⟩ := ((not_eventually.1 (mt ((μ.hom _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).2.2.2 _ (prod_mem fun i (_ : i ∈ univ) => evr_100 i)).2.2.2.2.1
    (prod_ne_zero_iff.2 fun i _ => blm_100 i))).and_eventually (.and self_mem_nhdsWithin
      ((eventually_mem_finite_family analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients evr_100).and (eventually_mem_finite_family analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients def_100)))).exists
  refine ⟨x, m, fun i => inv_mul_cancel_left₀ (blm_100 i) (a i) ▸ mul_mem (((μ.hom x m).2.2.2 _ (q i)).1 fun z => p ?_) (r i)⟩
  exact (IntegralMatrixHypotheses.witt_filtration_finset_prod m (fun i => ⟨q i, rfl⟩) univ).2.trans (prod_eq_zero (mem_univ i) z)
theorem eq_of_local_integral_values {a a' : μ.M} (h : ∀ y ∈ D.X, a ∈ μ.O y → IntegralMatrixHypotheses μ y a' (μ.val y a)) : a = a' :=
  let ⟨y, m, p⟩ := exists_field_of_partial_mem_ideal fun _ : Unit => a
  eq_of_common_integral_witnesses m (((eventually_mem_finite_family m p).and self_mem_nhdsWithin).mono fun x q => ⟨_, ⟨q.1 (), rfl⟩, h x q.2 (q.1 ())⟩)
theorem compatible_lift_unique {α : transform_compatible D.n ℚ} {π π' : μ.M ≃ₐ[ℂ] μ.M} (p : μ.ring_lift_compatible α π) (p' : μ.ring_lift_compatible α π') (a : μ.M) : π a = π' a :=
  eq_of_local_integral_values fun y m o => have o' := ((p' a).2 y m).1.2 (((p a).2 y m).1.1 o)
    ⟨o', (((p' a).2 y m).2 o').trans (((p a).2 y m).2 o).symm⟩
theorem row_vec_mul_eq {α : transform_compatible D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M} (u : IsUnit (intermediate_field_of_polynomial_hypotheses α).det) (p : μ.ring_lift_compatible α π) (h : ∀ b, π (c.t b) = c.t b)
    (w : List (Fin n)) (b : Fin n) : (π ∘ c.row w b) ᵥ* (intermediate_field_of_polynomial_hypotheses α).map scaled_different_family = c.row w b := by
  have e : (pull c u p).δ = c.δ := funext fun j => Derivation.ext fun a => by
    rw [coordinate_change_expansion c]
    simp [fun i => (congrArg ((pull c u p).δ j) (h i)).symm.trans ((pull c u p).dt j i)]
  rw [← mapped_row_mul_matrix c u p]
  exact funext fun k => by rw [WeightedAutomorphyFactor.row, e]; exact congrArg (fun z => w.foldr _ (μ.ξ _ z)) (h b)
theorem residue_vector_mul_eq_row {A : Type} [CommRing A] {P : BoundedMatrixComparison A N n} {φ : A →+* μ.M} {𝓔} (h : Real c P φ 𝓔) (w : List (Fin n)) (b : Fin n) :
    (φ ∘ P.exists_glued_residue_data w b) ᵥ* 𝓔 = c.row w b := by
  induction w with
  | nil => exact (h.co b).2.2.1
  | cons i w ih =>
    refine Eq.trans ?_ ((derivation_vec_mul ((c.δ i).restrictScalars ℤ) _ 𝓔).symm.trans (congrArg (c.δ i ∘ ·) ih))
    rw [show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (h.co i).2.2.2, ← vecMul_vecMul, ← add_vecMul]
    exact congrArg (· ᵥ* 𝓔) (funext fun k => (map_add φ _ _).trans (congrArg₂ _ ((h.co i).2.1 _) (φ.map_vecMul _ _ k)))
theorem exists_right_inverse_of_full_rank {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) F, E * X = 1 := by
  obtain ⟨g, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun F).symm))
  exact ⟨LinearMap.toMatrix' g, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e x⟩
theorem rank_eq_rows_of_right_inverse {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (h : E * X = 1) : E.rank = N :=
  le_antisymm (rank_le_height E) ((show N = (E * X).rank by rw [h, rank_one, Fintype.card_fin]).trans_le (rank_mul_le_left _ _))

theorem exists_ad_nilpotent_eigenvector_of_row_pairings (weighted_projectors_mul_inverse : finite_scale_index.N.zilber_pink_height_bound_13) (tendsto_diagonal_of_uniform : dedekind_ideal_property) (r : c.EquivariantDomainMap y) {z : complex_coordinate_condition D.n ℂ} (h0 : ∀ b, (μ.val y ∘ c.row [] b) ⬝ᵥ z = 0)
    (h1 : ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ z = if i = b then -1 else 0) : ∃ p, D.complex_structure_intertwine y *ᵥ p = I • p ∧ ad D.L ℂ (-p) ^ 3 = 0 ∧
      finite_scale_index.N.ProductFieldAutomorphism D (D.e2 (-p)) ∧ D.e2 (-p) *ᵥ (-I • block_mem_lie_algebra_iff y) = -I • block_mem_lie_algebra_iff y + p ∧ is_admissible_complex_vector D (z - (-I • block_mem_lie_algebra_iff y + p)) := by
  obtain ⟨k, v⟩ := (tendsto_diagonal_of_uniform D K μ n c).2 y r
  have e := holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain r.1) (z - -I • block_mem_lie_algebra_iff y)
  have frame_residual : D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff y = 0 := funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_eq_neg_swap (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y)) k)
  have q := (k (z - -I • block_mem_lie_algebra_iff y)).2.1.1 fun w b l => match w, l with
    | [], _ => by
      rw [dotProduct_sub, h0, dotProduct_smul, (k _).1.2 (by simp [holds_after_finite_extension.NaturalScalarFamilyCondition.pm_mul_vec_apply, frame_residual]) [] b le_rfl, smul_zero, sub_zero]
    | [i], _ => by rw [dotProduct_sub, h1, dotProduct_smul, v]; split_ifs <;> simp
  generalize D.exi_101 y *ᵥ (z - -I • block_mem_lie_algebra_iff y) = p at e q
  have e' : D.complex_structure_intertwine y *ᵥ -p = I • -p := by rw [mulVec_neg, e, smul_neg]
  have curve_point_vanishing_of_fiber_hypotheses : ad D.L ℂ (-p) ^ 3 = 0 := ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact holds_after_finite_extension.NaturalScalarFamilyCondition.analytic_tensor_entry (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (holds_after_finite_extension.NaturalScalarFamilyCondition.mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain r.1)) (holds_after_finite_extension.NaturalScalarFamilyCondition.shift e') x
  have a : ad D.L ℂ (-p) *ᵥ (-I • block_mem_lie_algebra_iff y) = p := by
    rw [mulVec_smul, ad_mul_vec_eq_neg_swap, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ -p = _ from e', neg_smul_neg, smul_smul, I_mul_I, neg_smul_neg, one_smul]
  refine ⟨p, e, curve_point_vanishing_of_fiber_hypotheses, (weighted_projectors_mul_inverse D).1 _ curve_point_vanishing_of_fiber_hypotheses, ?_, by rwa [← sub_sub]⟩
  rw [IsHypersurfacePresentation.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a, ad_neg_2, neg_mulVec,
    show ad D.L ℂ p *ᵥ p = 0 from funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_eq_neg_swap p p) k), neg_zero, smul_zero,
    add_zero]

variable {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ψ : T.F →+* μ.M} (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ) {x : T.X}
theorem local_inclusion_injective : Function.Injective T.ι := IsFractionRing.injective _ _
theorem ext_apply_inclusion (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem algebra_map_mem_level_zero (c : Alg_100) : T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R c) := fun s x => by simp
theorem mem_subgroup_space_of_mem_top (i : m.κ) : m.z i ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem is_unit_det_action (g : T.G) : IsUnit (intermediate_field_of_polynomial_hypotheses (o.mat g)).det := isUnit_det_of_right_inverse (B := intermediate_field_of_polynomial_hypotheses (o.mat g⁻¹))
  ((Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one]; simp))
theorem fixed_of_conjugate_fixed {g : T.G} {π} (p : Int_100 g π) (h : g ∈ m.Γ) {a z} (v : Val m.Γ x a z) : π a = a := by
  obtain ⟨j, f, f1, f', f2, -, -, z0, e, -⟩ := v
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) e
  rw [map_mul, ext_apply_inclusion, ext_apply_inclusion, ← p] at this
  exact T.φ.injective (mul_right_cancel₀ ((map_ne_zero_iff _ local_inclusion_injective).2 fun z => z0 (by rw [z, map_zero]))
    (((congrArg (fun s => _ * T.ι s) (f2 _ (inv_mem h)).symm).trans this).trans ((congrArg _ (f1 _ (inv_mem h))).trans e.symm)))
theorem exists_coordinate_value (a : ConvexCoordinateChart m n) (h : a.GeneratedFunctionAlgebra x) (b : Fin n) : ∃ z, Val m.Γ x (a.t b) z :=
  have z0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨_, 1, _, mem_subgroup_space_of_mem_top _, _, mem_subgroup_space_of_mem_top _, m.map_zeta_ratio_inv_action _, m.map_zeta_ratio_inv_action _, z0, by
    rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_injective).2 fun z => z0 (by rw [z, map_zero]))], div_mul_cancel₀ _ z0⟩
include transcendence_basis_specialization_step
theorem lift_fixes_value (va : prime_field_principle) {g : T.G} (h : g ∈ m.Γ) {π} (p : μ.ring_lift_compatible (o.mat g) π) {a z} (v : Val m.Γ x a z) : π (ψ a) = ψ a := by
  obtain ⟨π₀, q, -⟩ := (va T).2.1 g
  obtain ⟨π', p1, p2⟩ := transcendence_basis_specialization_step.pull g π₀ q
  rw [compatible_lift_unique p p1, ← p2, fixed_of_conjugate_fixed q h v]
variable {L : Subring T.F} (hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z)
include hL
theorem image_mem_local_ring (f : L) : ψ f ∈ μ.O (o.pr x) := let ⟨_, h⟩ := (hL _).1 f.2; ((transcendence_basis_specialization_step.val _ _ _).1 (val_bot_of_val h)).1
theorem paired_eigenvalues_mul_eq_one (va : prime_field_principle) (f : L) (h : μ.val (o.pr x) (ψ f) ≠ 0) : f.1⁻¹ ∈ L := by
  obtain ⟨L', ε, a, b⟩ := (va T).1 m.Γ x
  obtain ⟨z, v⟩ := (hL _).1 f.2
  obtain ⟨p, e⟩ := (a _ _).1 v
  exact (hL _).2 ⟨_, (a _ _).2 ⟨b ⟨_, p⟩ (e.trans_ne (((transcendence_basis_specialization_step.val _ _ _).1 (val_bot_of_val v)).2 ▸ h)), rfl⟩⟩
theorem exists_dual_tangent_expansion [Fintype κ] (a : κ → μ.M) (h : ∀ j, a j ∈ μ.O (o.pr x) ∧ ∀ γ ∈ m.Γ, ∀ π, μ.ring_lift_compatible (o.mat γ) π → π (a j) = a j) :
    ∃ (k : ℕ) (z : Fin k → ℂ) (g : Fin k → L) (f : Fin k → κ → L), LinearIndependent Alg_100 z ∧
      (∃ i, μ.val (o.pr x) (ψ (g i)) ≠ 0) ∧ ∀ j, a j * ∑ i, z i • ψ (g i) = ∑ i, z i • ψ (f i j) := by
  classical
  have hy : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
  have logarithmic_error_bound_1 : Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) = (Algebra.adjoin ℂ (L.map ψ : Set μ.M)).toSubmodule := by
    rw [Algebra.adjoin_eq_span, ← Set.ext hL]
    exact congrArg (fun s : Submonoid μ.M => Submodule.span ℂ (s : Set μ.M)) (Submonoid.closure_eq (L.map ψ).toSubmonoid).symm
  choose g g1 g2 lift_compatibility_of_intertwining using fun j => transcendence_basis_specialization_step.inv x (a j) (h j).1 (h j).2
  have go : ∀ j, g j ∈ μ.O (o.pr x) := fun j => (Submodule.span_le (p := (μ.O _).toSubmodule)).2
    (by rintro _ ⟨f, p, rfl⟩; exact image_mem_local_ring transcendence_basis_specialization_step hL ⟨f, (hL f).2 p⟩) (g1 j)
  have s : ∀ j : Option κ, j.elim 1 a * ∏ i, g i ∈ Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) := fun j => by
    rw [logarithmic_error_bound_1] at g1 lift_compatibility_of_intertwining ⊢
    cases j with
    | none => exact Subalgebra.mul_mem _ (one_mem _) (Subalgebra.prod_mem _ fun i _ => g1 i)
    | some j =>
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
      exact Subalgebra.mul_mem _ (lift_compatibility_of_intertwining j) (Subalgebra.prod_mem _ fun i _ => g1 i)
  choose r cf v e using fun j => Submodule.mem_span_set'.1 (s j)
  choose f f1 f2 using fun j l => (v j l).2
  have algebraic_relation_of_cofinite_specializations : ∀ q : Alg_100, ∃ f : L, ψ f = scaled_different_family q := fun q => by
    obtain ⟨f, p⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨0, algebraMap Alg_100 _ q, algebraMap Alg_100 _ 1, algebra_map_mem_level_zero _, algebra_map_mem_level_zero _, rfl⟩
    have : ∀ x, Val m.Γ x f q := fun x => ⟨0, _, fun g _ => (T.ρ g).commutes q, _, fun g _ => (T.ρ g).commutes 1, algebra_map_mem_level_zero _,
      algebra_map_mem_level_zero _, by simp, by simp [p], by simp⟩
    refine ⟨⟨f, (hL f).2 ⟨_, this x⟩⟩, (eq_of_local_integral_values fun y p _ => ?_).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge p
    exact (IntegralMatrixHypotheses.const (μ := μ) p _).2.symm ▸ (transcendence_basis_specialization_step.val _ _ _).1 (val_bot_of_val (this x))
  choose u hu using algebraic_relation_of_cofinite_specializations
  let W := Submodule.span Alg_100 (Set.range fun p : Σ j, Fin (r j) => cf p.1 p.2)
  have : Module.Finite Alg_100 W := .span_of_finite _ (Set.finite_range _)
  let β := Module.finBasis Alg_100 W
  have q : ∀ j, j.elim 1 a * ∏ i, g i = ∑ i, (β i).1 • ψ (∑ l, u (β.repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩ i) *
      ⟨f j l, (hL _).2 (f1 j l)⟩ : L) := fun j => by
    simp only [← e, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, map_sum, map_mul, hu, f2, smul_sum, ← Algebra.smul_def,
      smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul]
    refine congrArg (· • _) ((congrArg Subtype.val (β.sum_repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩)).symm.trans ?_)
    rw [AddSubmonoidClass.coe_finset_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, _, _, fun i j => _, β.linearIndependent.map' W.subtype W.ker_subtype, not_forall.1 fun z => ?_,
    fun j => (congrArg _ ((q none).symm.trans (one_mul _))).trans (q (some j))⟩
  refine prod_ne_zero_iff.2 (fun i _ => g2 i) ((IntegralMatrixHypotheses.witt_filtration_finset_prod hy (fun i => ⟨go i, rfl⟩) univ).2.symm.trans ?_)
  rw [← one_mul (∏ i, g i), show 1 * ∏ i, g i = _ from q none]
  simpa using (IntegralMatrixHypotheses.pol_100 hy (fun i => IntegralMatrixHypotheses.smul hy (β i).1 ⟨image_mem_local_ring transcendence_basis_specialization_step hL _, z i⟩) univ).2

end finite_scale_index.valuation_matrix_subring.P
