import P.WittCoordinateLift_M25747
import P.EquivariantDomainMap_M96860
import P.ExistsResidueSpecialization_M20525
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExistsGeometricBoundOfGenerators_M57893
import P.WedgeDerivativePullbackSmul_M76441

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.A
open Matrix Finset Filter Topology finite_scale_index.has_prescribed_valuation_exponents finite_scale_index.L
open E (Equ_100)
open multivariate_polynomial_analytic_hypothesis (Eqv)

variable {l n m : ℕ} [hl : Fact l.Prime]
section
variable {u u' : ℕ → transform_compatible n ℤ} {g g' X : transform_compatible n ℚ_[l]}
abbrev homogeneous_frobenius_lift (l : ℕ) [Fact l.Prime] (A : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℚ_[l] := A.map (Int.castRingHom _)
abbrev eigenvalue_valuation_eq_of_integral_left_mul (R : Type) [Field R] [CharZero R] (a : complex_coordinate_condition n ℚ) : complex_coordinate_condition n R := fun i => a i
theorem padic_inv_norm_le_of_dvd {a : ℤ} {k : ℕ} (h : ((l ^ k : ℕ) : ℤ) ∣ a) : ‖(a : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa using (Padic.norm_int_le_pow_iff_dvd a k).2 (by simpa using h)
theorem tendsto_inv_pow_at_top_zero : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem transcendence_basis_specialization_step (k : ℕ) : 0 < l ^ k := pow_pos hl.out.pos k
theorem tendsto_padic_of_pow_dvd_sub {a b : ℕ → ℤ} {c : ℚ_[l]} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ a k - b k) (t : Tendsto (fun k => (a k : ℚ_[l])) atTop (𝓝 c)) :
    Tendsto (fun k => (b k : ℚ_[l])) atTop (𝓝 c) := by
  simpa using t.sub (squeeze_zero_norm (fun k => padic_inv_norm_le_of_dvd (h k)) tendsto_inv_pow_at_top_zero)
def converges_adically (u : ℕ → transform_compatible n ℤ) (g : transform_compatible n ℚ_[l]) : Prop := Tendsto (fun k => homogeneous_frobenius_lift l (u (l ^ k))) atTop (𝓝 g)
theorem converges_adically.symplectic_similitude_restriction (t : converges_adically u g) (h : ∀ N, 0 < N → ConjugatePeriodLattice N (u N) (u' N)) : converges_adically u' g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_padic_of_pow_dvd_sub (fun k => h _ (transcendence_basis_specialization_step k) i j) (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
theorem converges_adically.mul (t : converges_adically u g) (t' : converges_adically u' g') : converges_adically (fun N => u N * u' N) (g * g') := (Tendsto.mul t t').congr fun _ => Matrix.map_mul.symm
theorem converges_adically.aeval_preserves_congruence (t : converges_adically u g) {a : complex_coordinate_condition n ℤ} {b : ℕ → complex_coordinate_condition n ℤ} (h : ∀ k i, ((l ^ k : ℕ) : ℤ) ∣ (u (l ^ k) *ᵥ a - b k) i) :
    Tendsto (fun k => eigenvalue_valuation_eq_of_integral_left_mul ℚ_[l] (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b k))) atTop (𝓝 (g *ᵥ eigenvalue_valuation_eq_of_integral_left_mul _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))) := tendsto_pi_nhds.2 fun i =>
  (tendsto_padic_of_pow_dvd_sub (fun k => h k i) ((tendsto_pi_nhds.1 (((continuous_id.matrix_mulVec continuous_const).tendsto g).comp t) i).congr fun k => by
    simp [mulVec, dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, eigenvalue_valuation_eq_of_integral_left_mul])).congr fun _ => (Rat.cast_intCast _).symm
theorem converges_adically.int (t : converges_adically u g) (i j : Fin n) : ‖g i j‖ ≤ 1 :=
  le_of_tendsto' (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).norm fun _ => Padic.norm_int_le_one _
theorem converges_adically_of_two_point_test (h : TwoPointTestFunction u g) : converges_adically u g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (h k i j)) tendsto_inv_pow_at_top_zero)
theorem converges_adically.map_sub_sum_zsmul (t : converges_adically u g) {ψ : ℕ → transform_compatible n ℚ} (h : ∀ k, ∃ q, l.Coprime q ∧ Eqv q (l ^ k) (ψ k) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (u (l ^ k)))) :
    Tendsto (fun k => (ψ k).map (Rat.castHom ℚ_[l])) atTop (𝓝 g) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
  simpa using (squeeze_zero_norm (f := fun k => (ψ k i j - u (l ^ k) i j : ℚ_[l])) (fun k => by
    obtain ⟨q, c, s, A, e⟩ := h k
    have := padic_inv_norm_le_of_dvd (l := l) (dvd_mul_right ((l ^ k : ℕ) : ℤ) (A i j))
    replace e := congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun (congrFun e i) j)
    simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at e
    push_cast at e this
    rwa [← e, norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c, one_pow, one_mul] at this) tendsto_inv_pow_at_top_zero).add
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
section
variable (c : ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N'))
include c
theorem cyclotomic_exponents_compatible {k k' : ℕ} (a : k ≤ k') (i j : Fin n) : ‖(u (l ^ k') i j - u (l ^ k) i j : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa [norm_sub_rev] using padic_inv_norm_le_of_dvd (c _ _ (transcendence_basis_specialization_step k') (pow_dvd_pow l a) i j)
theorem converges_adically.uniform_bound_of_projective_generators (t : converges_adically u g) : TwoPointTestFunction u g := fun k i j => le_of_tendsto
  ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).sub_const _).norm (eventually_atTop.2 ⟨k, fun _ a => cyclotomic_exponents_compatible c a i j⟩)
theorem exists_adic_limit_1 : ∃ g : transform_compatible n ℚ_[l], converges_adically u g := by
  choose g h using fun i j => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => (u (l ^ k) i j : ℚ_[l])) _
    (fun _ _ a => (dist_eq_norm' _ _).trans_le (cyclotomic_exponents_compatible c a i j)) tendsto_inv_pow_at_top_zero)
  exact ⟨of g, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i)⟩
end
theorem norm_mul_entry_le {r s : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) (h' : ∀ i j, ‖g' i j‖ ≤ s) (i j : Fin n) : ‖(g * g') i j‖ ≤ r * s :=
  have tendsto_inv_pow_at_top_zero := (norm_nonneg _).trans (h i j)
  (congrArg norm mul_apply).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg tendsto_inv_pow_at_top_zero ((norm_nonneg _).trans (h' i j))) fun c _ => (norm_mul _ _).trans_le (mul_le_mul (h i c) (h' c j) (norm_nonneg _) tendsto_inv_pow_at_top_zero))
theorem matrix_bounds_mul_both {a a' : transform_compatible n ℚ_[l]} (h : RationalMatrixFamilyBounds g X) (e : a * a' = 1) (i : ∀ i j, ‖a i j‖ ≤ 1) (i' : ∀ i j, ‖a' i j‖ ≤ 1) :
    RationalMatrixFamilyBounds (a * g * a') (a * X * a') := by
  have s : a * g * a' - 1 = a * (g - 1) * a' := by rw [mul_sub, sub_mul, mul_one, e]
  refine ⟨fun x y => s ▸ (norm_mul_entry_le (norm_mul_entry_le i h.1) i' x y).trans_eq (by ring), ((h.2.mul_left a).mul_right a').congr_fun fun k => ?_⟩
  rw [s, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ (Units.conj_pow ⟨a, a', e, mul_eq_one_comm.1 e⟩ _ _)
def ideal_tuple_condition {F : Type} [NormedField F] (l : ℕ) (g X : transform_compatible n F) : Prop :=
  Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)
theorem ideal_tuple_condition.map {F : Type} [NormedField F] (h : ideal_tuple_condition l g X) {J : ℚ_[l] →+* F} (c : Continuous J) : ideal_tuple_condition l (g.map J) (X.map J) :=
  (((continuous_id.matrix_map c).tendsto X).comp h).congr fun k => by
    rw [← J.mapMatrix_apply, ← map_pow, ← map_one J.mapMatrix, ← map_sub]
    exact Matrix.ext fun i j => by simp
theorem ideal_tuple_condition.int {g' X' : transform_compatible m ℚ_[l]} (h : ideal_tuple_condition l g X) (h' : ideal_tuple_condition l g' X') {B : Matrix (Fin m) (Fin n) ℚ_[l]} {W : Submodule ℚ_[l] (complex_coordinate_condition n ℚ_[l])}
    (e : ∀ a ∈ W, g *ᵥ a ∈ W ∧ g' *ᵥ B *ᵥ a = B *ᵥ g *ᵥ a) {a : complex_coordinate_condition n ℚ_[l]} (w : a ∈ W) : X *ᵥ a ∈ W ∧ X' *ᵥ B *ᵥ a = B *ᵥ X *ᵥ a := by
  have p : ∀ k : ℕ, g ^ k *ᵥ a ∈ W ∧ g' ^ k *ᵥ B *ᵥ a = B *ᵥ g ^ k *ᵥ a := fun k => by
    induction k with
    | zero => simpa using w
    | succ k ih => simp only [pow_succ', ← mulVec_mulVec, ih.2]; exact e _ ih.1
  have t := ((continuous_id.matrix_mulVec (continuous_const (y := a))).tendsto X).comp h
  refine ⟨W.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => ?_), tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto X').comp h')
    ((((continuous_const.matrix_mulVec continuous_id).tendsto _).comp t).congr fun k => ?_)⟩ <;>
    simp only [Function.comp, id, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, (p _).2]
  exact W.smul_mem _ (sub_mem (p _).1 w)
theorem ideal_tuple_condition.map_coefficients_of_algebra_compatibility (h : ideal_tuple_condition l g X) {a : complex_coordinate_condition n ℚ_[l]} (e : g *ᵥ a = a) : X *ᵥ a = 0 := by
  simpa using ((show ideal_tuple_condition l (1 : transform_compatible n ℚ_[l]) 0 by simp [ideal_tuple_condition]).int h (B := 1) (W := LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun a e => by simpa using e) e).2
def map_aeval_eq_zero_of_ker_le (l : ℕ) [Fact l.Prime] (U : RootCorootAxioms n) : Submodule ℚ_[l] (complex_coordinate_condition n ℚ_[l]) := .span _ (eigenvalue_valuation_eq_of_integral_left_mul _ '' U)
theorem chart_bound_le_of_column_choice {U : RootCorootAxioms n} {W : Submodule ℚ_[l] (complex_coordinate_condition n ℚ_[l])} (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → eigenvalue_valuation_eq_of_integral_left_mul _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ∈ W) : map_aeval_eq_zero_of_ker_le l U ≤ W :=
  Submodule.span_le.2 (Set.forall_mem_image.2 fun a m => by
    obtain ⟨d, A, -, d0, e, -⟩ := fib_100.exists_common_denominator_pair a a
    have := h A (e ▸ U.smul_mem _ m)
    rwa [e, show eigenvalue_valuation_eq_of_integral_left_mul ℚ_[l] ((d : ℚ) • a) = (d : ℚ_[l]) • eigenvalue_valuation_eq_of_integral_left_mul _ a from funext fun i => by simp [eigenvalue_valuation_eq_of_integral_left_mul],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this)
theorem converges_adically.operator_relations_of_anticommutation (t : converges_adically u g) {U : RootCorootAxioms n} (h : FinitePrefixPermutation u U U) : ∀ a ∈ map_aeval_eq_zero_of_ker_le l U, g *ᵥ a ∈ map_aeval_eq_zero_of_ker_le l U :=
  chart_bound_le_of_column_choice (W := (map_aeval_eq_zero_of_ker_le l U).comap g.mulVecLin) fun a m => by
    choose b evr_100 blm_100 using fun k => h _ (transcendence_basis_specialization_step (l := l) k) a m
    exact (map_aeval_eq_zero_of_ker_le l U).closed_of_finiteDimensional.mem_of_tendsto (t.aeval_preserves_congruence blm_100) (.of_forall fun k => Submodule.subset_span ⟨_, evr_100 k, rfl⟩)
theorem comp_chart_mem_uniform_family (j : ℚ_[l] →+* ℂ) {U : RootCorootAxioms n} {a : complex_coordinate_condition n ℚ_[l]} (h : a ∈ map_aeval_eq_zero_of_ker_le l U) : j ∘ a ∈ exists_uniform_bound_of_small_sq_integral U := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, h, rfl⟩ := h; exact Submodule.subset_span ⟨a, h, funext fun i => (map_ratCast j _).symm⟩
  | zero => exact (funext fun _ => map_zero j : j ∘ (0 : complex_coordinate_condition n ℚ_[l]) = 0) ▸ zero_mem _
  | add a b _ _ x y => exact (funext fun _ => map_add j _ _ : j ∘ (a + b) = j ∘ a + j ∘ b) ▸ add_mem x y
  | smul c a _ x => exact (funext fun _ => map_mul j _ _ : j ∘ (c • a) = j c • j ∘ a) ▸ Submodule.smul_mem _ _ x
end
omit hl in
theorem valuation_bound_of_canonical_data {R S : Type} [CommRing R] [CommRing S] {L : IntegralLieBracket n} (φ : R →+* S) (x : complex_coordinate_condition n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
omit hl in
theorem ring_hom_comp_mul_vec {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : complex_coordinate_condition n R) :
    φ ∘ (A *ᵥ x) = A.map φ *ᵥ (φ ∘ x) := funext fun i => φ.map_mulVec A x i
theorem transform_germ_unique (j : ℚ_[l] →+* ℂ) (a : complex_coordinate_condition n ℚ) : j ∘ eigenvalue_valuation_eq_of_integral_left_mul _ a = eigenvalue_valuation_eq_of_integral_left_mul ℂ a := funext fun _ => map_ratCast j _

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (y : complex_coordinate_condition D.n ℝ) {σ σ' : InvariantTensorStabilizer} {g g' X : transform_compatible D.n ℚ_[l]} {x x' : complex_coordinate_condition D.n ℚ_[l]} {k k' : Equ_100}
def preserves_invariant_tensors (σ : InvariantTensorStabilizer) (g : transform_compatible D.n ℚ_[l]) : Prop := ∃ u, C.GaloisLevelCompatibility σ y y u ∧ converges_adically u g
def PlaneCurveParametrizationData (σ : InvariantTensorStabilizer) (g : transform_compatible D.n ℚ_[l]) (x : complex_coordinate_condition D.n ℚ_[l]) : Prop := preserves_invariant_tensors C y σ g ∧ RationalMatrixFamilyBounds g (ad D.L _ x)
variable {C y}
theorem parametrization_le_iff {P : PadicComplexValuation l} {W : WeightedIrreducibilityBounds D.n ℂ} : lie_residual_commutes C k y P ≤ W ↔ ∀ σ g x, bou_100 k σ → PlaneCurveParametrizationData C y σ g x → P.j ∘ x ∈ W := Submodule.span_le.trans
  ⟨fun h σ g x f ⟨⟨u, m, t⟩, e⟩ => h ⟨u, g, x, ⟨σ, f, m⟩, t.uniform_bound_of_projective_generators (C.wf _ _ _ _ m).2.2.2.1, e, rfl⟩,
    fun h _ ⟨u, g, x, ⟨σ, f, m⟩, t, e, z⟩ => z ▸ h σ g x f ⟨⟨u, m, converges_adically_of_two_point_test t⟩, e⟩⟩
theorem preserves_invariant_tensors.mul : preserves_invariant_tensors C y σ g → preserves_invariant_tensors C y σ' g' → preserves_invariant_tensors C y (σ * σ') (g * g') := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, C.mul _ _ _ _ _ _ _ m' m, t.mul t'⟩
theorem preserves_invariant_tensors.pow (h : preserves_invariant_tensors C y σ g) (m : ℕ) : preserves_invariant_tensors C y (σ ^ (m + 1)) (g ^ (m + 1)) := by
  induction m with
  | zero => rwa [zero_add, pow_one, pow_one]
  | succ m ih => rw [pow_succ, pow_succ g]; exact ih.mul h
theorem preserves_invariant_tensors.exi_104 : preserves_invariant_tensors C y σ g → ∃ g', preserves_invariant_tensors C y σ⁻¹ g' ∧ g * g' = 1 := fun ⟨u, m, t⟩ => by
  obtain ⟨u', m', e⟩ := C.inv _ _ _ _ m
  obtain ⟨g', t'⟩ := exists_adic_limit_1 (l := l) (C.wf _ _ _ _ m').2.2.2.1
  exact ⟨g', ⟨u', m', t'⟩, mul_eq_one_comm.1 (tendsto_nhds_unique ((t'.mul t).symplectic_similitude_restriction (u' := fun _ => 1) e)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm))⟩
theorem preserves_invariant_tensors.rational_matrix_bound_base : preserves_invariant_tensors C y σ g → SurjectiveParabolicLieEndomorphism D.L g := fun ⟨u, m, t⟩ x => by
  refine chart_bound_le_of_column_choice (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft _ g ∘ₗ matrix_to_derivation_polynomial D.L _)
    (LinearMap.mulRight _ g ∘ₗ matrix_to_derivation_polynomial D.L _ ∘ₗ g.mulVecLin)) (fun a _ => ?_) (mem_rat_span_iff_forall_linear.2 fun _ => trivial)
  have e : ∀ a, homogeneous_frobenius_lift l (ad D.L ℤ a) = ad D.L _ (eigenvalue_valuation_eq_of_integral_left_mul ℚ_[l] (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) := fun a =>
    (valuation_bound_of_canonical_data _ a).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))
  exact tendsto_nhds_unique ((t.mul (u' := fun _ => ad D.L ℤ a) (tendsto_const_nhds.congr fun _ => (e a).symm)).symplectic_similitude_restriction fun N p =>
    ((C.wf _ _ _ _ m).2.2.2.2 N p a).1) (converges_adically.mul (u := fun N => ad D.L ℤ (u N *ᵥ a))
      ((((matrix_to_derivation_polynomial D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (t.aeval_preserves_congruence fun k i => by
        rw [sub_self]; exact dvd_zero _)).congr fun k => (e _).symm) t)
theorem preserves_invariant_tensors.exists_base_coordinates_of_galois_stable_line (t1 : polynomial_family_property_1) : preserves_invariant_tensors C y σ g → ∀ a ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y), g *ᵥ eigenvalue_valuation_eq_of_integral_left_mul _ a = eigenvalue_valuation_eq_of_integral_left_mul _ a := fun ⟨u, m, t⟩ a h =>
  chart_bound_le_of_column_choice (W := LinearMap.eqLocus g.mulVecLin LinearMap.id) (fun a h => tendsto_nhds_unique (t.aeval_preserves_congruence (b := fun _ => a) fun k i =>
    t1 D C σ y u m a (mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span h) y (small_range_sequence_of_det (C.wf _ _ _ _ m).1).2.2) _ i (transcendence_basis_specialization_step k)) tendsto_const_nhds)
    (Submodule.subset_span ⟨a, h, rfl⟩)
variable (eta_100 : polynomial_relation_condition_18) (P : PadicComplexValuation l)
include eta_100 P
theorem coefficient_bound_of_algebraic_independence {g X : transform_compatible n ℚ_[l]} (h : RationalMatrixFamilyBounds g X) : ideal_tuple_condition l g X := ((eta_100 l _ P.j).2.1 g X h).2.2
theorem deep (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (fin : complex_family_condition) (h : C.GeneratedFunctionAlgebra k y) : ∃ E : Equ_100, FiniteDimensional ℚ E ∧ k ≤ E ∧ ∀ σ, bou_100 E σ →
    ∃ (g : transform_compatible D.n ℚ_[l]) (x : _), PlaneCurveParametrizationData C y σ g x := by
  obtain ⟨E, _, hE⟩ := (fin D C k y h _ (transcendence_basis_specialization_step (l := l) 2)).2
  have := h.2.1
  refine ⟨k ⊔ E, inferInstance, le_sup_left, fun σ f => ?_⟩
  obtain ⟨u, m⟩ := (integral_base_of_positive_level D C k y h).2.1 σ fun a x => f a (le_sup_left (b := E) x)
  obtain ⟨g, t⟩ := exists_adic_limit_1 (l := l) (C.wf _ _ _ _ m).2.2.2.1
  obtain ⟨X, e⟩ := (eta_100 l _ P.j).1 g fun i j => (congrArg _ (by simp [one_apply])).trans_le ((Padic.nonarchimedean _ _).trans
    (max_le (t.uniform_bound_of_projective_generators (C.wf _ _ _ _ m).2.2.2.1 2 i j) (padic_inv_norm_le_of_dvd (hE σ u (fun a x => f a (le_sup_right (a := k) x)) m i j))))
  have d := coefficient_bound_of_algebraic_independence eta_100 P e
  obtain ⟨x, rfl⟩ := exists_ad_eq_of_derivation (local_approximation_bound.mem_homogeneous_system h.1) (δ := X) fun a => by
    have z := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := l))).smul d).add_const 1
    rw [zero_smul, zero_add] at z
    refine (mul_one _).symm.trans (tendsto_nhds_unique ((((matrix_to_derivation_polynomial D.L ℚ_[l] ∘ₗ toLin'.toLinearMap.flip a
      ).continuous_of_finiteDimensional.tendsto X).comp d).mul z) (((d.mul_const _).sub (d.const_mul _)).congr fun s => ?_))
    obtain ⟨r, x⟩ := Nat.exists_eq_succ_of_ne_zero (transcendence_basis_specialization_step (l := l) s).ne'
    have := (preserves_invariant_tensors.pow ⟨u, m, t⟩ r).rational_matrix_bound_base a
    rw [← show l ^ s = r + 1 from x] at this
    rw [smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)), sub_add_cancel]
    change _ = ad D.L _ ((_ • _) *ᵥ a) * _
    rw [smul_mulVec, sub_mulVec, one_mulVec, ad_smul_of_comm_ring, ad_sub_1, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul (ad _ _ _),
      ← this]
    exact congrArg _ (by noncomm_ring)
  exact ⟨g, x, ⟨u, m, t⟩, e⟩
theorem residual_independent_of_field (a : k ≤ k') [FiniteDimensional ℚ k'] : lie_residual_commutes C k' y P = lie_residual_commutes C k y P := by
  obtain ⟨_ | N, is_compatible_lie_extension, hN⟩ := exists_uniform_stabilizer_power k'
  · exact is_compatible_lie_extension.false.elim
  refine (parametrization_le_iff.2 fun σ g x f => parametrization_le_iff.1 le_rfl σ g x fun b m => f b (a m)).antisymm (parametrization_le_iff.2 fun σ g x _ h => ?_)
  have := parametrization_le_iff.1 (le_refl (lie_residual_commutes C k' y P)) _ _ (((N + 1 : ℕ) : ℚ_[l]) • x) (hN σ) ⟨h.1.pow N, by
    rw [ad_smul_of_comm_ring, Nat.cast_smul_eq_nsmul]; exact ((eta_100 l _ P.j).2.1 _ _ h.2).2.1 _⟩
  rwa [show P.j ∘ (((N + 1 : ℕ) : ℚ_[l]) • x) = ((N + 1 : ℕ) : ℂ) • P.j ∘ x from funext fun i => by simp,
    Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')] at this
theorem lie_residual_subalgebra : Lie.Sub D.L (lie_residual_commutes C k y P) := fun a ha b hb => by
  rw [Lie.exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, neg_mem_iff]
  refine (parametrization_le_iff (W := (lie_residual_commutes C k y P).comap (ad D.L ℂ b).mulVecLin)).2 (fun σ g x f h => ?_) ha
  rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap, neg_mem_iff, ← valuation_bound_of_canonical_data]
  obtain ⟨g', h', e⟩ := h.1.exi_104
  have st : ∀ b ∈ lie_residual_commutes C k y P, g.map P.j *ᵥ b ∈ lie_residual_commutes C k y P :=
    (parametrization_le_iff (W := (lie_residual_commutes C k y P).comap (g.map P.j).mulVecLin)).2 fun τ c z f' w => (ring_hom_comp_mul_vec P.j g z ▸ parametrization_le_iff.1 le_rfl _ _ _
      ((projection_sum_smul_eq_self k).mul_mem ((projection_sum_smul_eq_self k).mul_mem f f') ((projection_sum_smul_eq_self k).inv_mem f)) ⟨(h.1.mul w.1).mul h', h.1.rational_matrix_bound_base.adjoint_matrix_eq e z ▸
        matrix_bounds_mul_both w.2 e h.1.choose_spec.2.int h'.choose_spec.2.int⟩ : g.map P.j *ᵥ _ ∈ _)
  have := ((eta_100 l _ P.j).2.1 _ _ h.2).1.ge (Algebra.self_mem_adjoin_singleton _ _)
  generalize ad D.L _ x = X at this
  induction this using Algebra.adjoin_induction generalizing b with
  | mem _ z => exact z ▸ st b hb
  | algebraMap r => rw [algebraMap_eq_diagonal, diagonal_map (map_zero _)]; exact (congrArg (· ∈ lie_residual_commutes C k y P)
      (funext fun i => mulVec_diagonal (fun _ => P.j r) b i)).mpr (Submodule.smul_mem _ (P.j r) hb)
  | add _ _ _ _ p q => rw [Matrix.map_add _ (map_add _), add_mulVec]; exact add_mem (p b hb) (q b hb)
  | mul _ _ _ _ p q => rw [Matrix.map_mul, ← mulVec_mulVec]; exact p _ (q b hb)

end finite_scale_index.BinaryPolynomial_1.A
