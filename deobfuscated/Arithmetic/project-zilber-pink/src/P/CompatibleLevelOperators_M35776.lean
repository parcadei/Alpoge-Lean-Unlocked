import P.EventuallyCommonZeroCondition_M76053
import P.ExistsRingModelOfGaloisRatFunc_M70898
import P.MemOfCoordinateExtension_M39962

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Complex finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT finite_scale_index.LT.M
open NormedSpace (exp)
open polynomial_differentiation_condition_1 (com_124)
open Lie (Ab WeightReflectionOrbit complex_matrix_function_condition)
variable {n : ℕ} (L : IntegralLieBracket n) {ι : Type} [Fintype ι] [DecidableEq ι] (R : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Submodule ℂ (complex_coordinate_condition n ℂ))

def analytic_image_condition : Prop := ∀ a ∈ S, ∀ b ∈ S, R (exists_integral_commutator_expansion L a b) = R a * R b - R b * R a
def CompatibleLevelOperators (y : complex_coordinate_condition n ℝ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ X, X * X = -1 ∧ ∀ b ∈ S, X * R b - R b * X = (2 * I) • R (exists_integral_commutator_expansion L (σ ∘ (-I • block_mem_lie_algebra_iff y)) b)
variable {L R S}
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem abelian_range {r J E} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.ComplexVectorPairData L J E A ⊤) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (cm : complex_matrix_function_condition E) (z : J ≠ 0) (h : analytic_image_condition L R (exists_uniform_bound_of_small_sq_integral ⊤))
    (d : R ≠ 0) (t : CompatibleLevelOperators L R (exists_uniform_bound_of_small_sq_integral ⊤) J) : Ab A (Set.range P.μ) := by
  have lie : ∀ x y, ⁅R x, R y⁆ = R (ad L ℂ x *ᵥ y) := fun x y => (h x (Top.U.top_coordinate_bound x) y (Top.U.top_coordinate_bound y)).symm
  obtain ⟨σ, i₀, n0⟩ : ∃ (σ : ℂ ≃+* ℂ) (i : _), R (σ ∘ P.e i) ≠ 0 := by
    by_contra! k
    exact d (LinearMap.ext (ModularBranchData.gen P (LinearMap.ker R) (fun x (u : R x = 0) y _ => (lie x y).symm.trans (by rw [u, zero_lie])) k))
  have partial_derivative_relations : Bou_100 A (fun i => R (σ ∘ P.e i)) fun i => R (σ ∘ P.f i) :=
    have r := (ModularBranchData.partial_derivative_relations P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg R (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg R (r.hf i j), fun i j d => by rw [lie, ← R.map_zero]; exact congrArg R (r.lie_generators_eq_smul i j d)⟩
  have ne : ∀ i, R (σ ∘ P.e i) ≠ 0 := fun i => (P.operator_relations_of_anticommutation.1.con {i | R (σ ∘ P.e i) ≠ 0} ⟨i₀, n0⟩ fun i u j v w =>
    smul_ne_zero (Int.cast_ne_zero.2 v) u ((Int.cast_smul_eq_zsmul ℂ _ _).trans ((partial_derivative_relations.he i j).symm.trans
      (by simp only [w, zero_lie])))).ge (Set.mem_univ i)
  obtain ⟨l, analytic_at_of_local_condition, v, v0, q⟩ := partial_derivative_relations.wt (V := ι → ℂ) P.operator_relations_of_anticommutation.1.two ne i₀ fun q =>
    n0 (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have exists_ring_maps_with_nilpotent_images : ∀ τ, Lie.LieFactorIsomorphism A l (P.μ τ) := fun τ => by
    obtain ⟨x, sq, e⟩ := t (τ.symm.trans σ)
    have affine_relation_system_and : ∀ (y : complex_coordinate_condition n ℂ) (m : ℤ), ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ τ ∘ y = (I * m) • τ ∘ y → ⁅x, R (σ ∘ y)⁆ = (m * (2 * I)) • R (σ ∘ y) :=
      fun y m u => (e _ (Top.U.top_coordinate_bound _)).trans (by
        rw [show σ ∘ y = τ.symm.trans σ ∘ τ ∘ y from congrArg (σ ∘ ·) (symm_comp_cancel τ y).symm, exists_integral_commutator_expansion, ← map_ad_mul_vec, ad_smul_of_comm_ring, smul_mulVec, u, smul_smul,
          comp_smul_1, map_smul, smul_smul, show -I * (I * m) = m by rw [← mul_assoc, neg_mul, I_mul_I]; ring, map_intCast, mul_comm])
    have a := fun i => And.intro (affine_relation_system_and _ _ (P.con_105 τ i)) ((affine_relation_system_and _ (-P.μ τ i) (by simpa using ModularBranchData.weighted_product_bound P cm τ i)).trans
      (congrArg (· • _) (by push_cast; ring : _ = -(P.μ τ i * (2 * I)))))
    obtain ⟨c, w⟩ := integer_family_weight_condition.z (A := A) a v0 q
    have k : ∀ m, WeightReflectionOrbit A l m → integer_family_weight_condition (ι → ℂ) x c A _ _ (P.μ τ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s partial_derivative_relations P.operator_relations_of_anticommutation.1.two ne a i
    exact fun m m' o o' => (k m o).exists_rescaled_parameter_bounds (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨τ, u⟩ := Top.U.exists_nonzero_weight_of_nonzero_ideal P blo_104 z
  exact ⟨l, ⟨analytic_at_of_local_condition, transpose_integer_weight P.operator_relations_of_anticommutation.1 u (exists_ring_maps_with_nilpotent_images τ)⟩, Set.forall_mem_range.2 exists_ring_maps_with_nilpotent_images⟩
theorem exists_finite_basis_subset (dyadic_quadratic_valuation_bound : Lie.uniform_valuative_condition) {𝔰 : Type} [LieRing 𝔰] [LieAlgebra ℂ 𝔰] [FiniteDimensional ℂ 𝔰] [LieAlgebra.IsSimple ℂ 𝔰]
    {H : LieSubalgebra ℂ 𝔰} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) {𝓥} (a : Ab b.A 𝓥) : ∃ (s : Finset (Fin r → ℤ))
    (ρ : 𝔰 →ₗ[ℂ] Matrix s s ℂ), ρ ≠ 0 ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ x : H, ∀ μ ∈ 𝓥, differential_function_condition b x μ →
      ∃ X, X * X = -1 ∧ ∀ y, X * ρ y - ρ y * X = (2 * I) • ρ ⁅x.1, y⁆ := by
  obtain ⟨ϖ, w, a⟩ := a
  obtain ⟨s, ρ, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := dyadic_quadratic_valuation_bound 𝔰 H r b ϖ w
  refine ⟨s, ρ, fun z => w.1 (funext fun i => by_contra fun d => ?_), s2, fun x μ m v => ?_⟩
  · have k : ∀ m m' : s, m'.1 ≠ m.1 + Pi.single i 1 := fun m m' e => by simpa [z, e] using congrFun₂ (mul_vec_eq_zero_of_det_ne_zero i).1 m m'
    have := abs_le.1 (abs_weight_le_one w.2 i)
    have o := (s1 _).2 (.s 0 i .z)
    rw [Pi.zero_apply] at d
    obtain e | e : ϖ i = 1 ∨ ϖ i = -1 := by omega
    exacts [k ⟨0, (s1 0).2 .z⟩ ⟨_, o⟩ (by simp [e]), k ⟨_, o⟩ ⟨0, (s1 0).2 .z⟩ (by simp [e, Pi.single_neg])]
  obtain ⟨k, hk⟩ := exists_two_consecutive_values (ν := fun m : s => m.1 ⬝ᵥ μ) fun p q => sub_dotProduct p.1 q.1 μ ▸ a μ m _ _ ((s1 _).1 p.2) ((s1 _).1 q.2)
  refine ⟨diagonal fun m => I * (2 * k + 1 - 2 * (m.1 ⬝ᵥ μ : ℤ)), ?_, fun y => ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
    exact congrArg _ (funext fun m => by rcases hk m with e | e <;> rw [e] <;> push_cast <;> linear_combination I_mul_I)
  have := (MultiplicativeBifiltration.lie_generators_eq_smul (b' := b) (f := LieHom.id) (x := x.1) (z := x) fun _ => rfl)
  simp only [LieHom.id_apply, v _] at this
  induction b.span_ef.ge (LieSubalgebra.mem_top y) using LieSubalgebra.lieSpan_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [lie_add, map_add, map_add, smul_add, ← u, ← v]; noncomm_ring
  | smul _ _ _ u => rw [lie_smul, map_smul, map_smul, smul_comm, ← u, mul_smul_comm, smul_mul_assoc, smul_sub]
  | lie _ _ _ _ u v =>
    rw [leibniz_lie, map_add, s2 _ ⁅_, _⁆, s2 ⁅_, _⁆, smul_add, smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm,
      ← smul_mul_assoc, ← u, ← v, s2]
    noncomm_ring
  | mem y u =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := u <;> ext m m' <;>
      simp only [this, map_smul, mul_vec_eq_zero_of_det_ne_zero, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, transpose_apply, of_apply,
        smul_eq_mul] <;> split_ifs with e <;> simp [e] <;> ring

variable {D : IsHypersurfacePresentation} {R : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {U V : RootCorootAxioms D.n} {x y Y : complex_coordinate_condition D.n ℝ}
theorem exp_ad_preserves_residue_set (s : D.Sub V) (m : Y ∈ derivation_residue_set V) (u : y ∈ derivation_residue_set V) : exp (ad D.L ℝ Y) *ᵥ y ∈ derivation_residue_set V :=
  sub_add_cancel (_ *ᵥ y) y ▸ add_mem (MatrixNorm_1.exp_div_mem_ball (lie_sub_of_sub s Y m) (lie_sub_of_sub s Y m y u)) u
open scoped Matrix.Norms.Operator in
theorem conjugate_adjoint_exp (s : D.Sub V) (m : Y ∈ derivation_residue_set V) (h : analytic_image_condition D.L R (exists_uniform_bound_of_small_sq_integral V)) : ∃ G G', G' * G = 1 ∧
    ∀ b ∈ exists_uniform_bound_of_small_sq_integral V, G' * R ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b) * G = R b := by
  have k : ∀ G G' A, (∀ b ∈ V, G' * R (A *ᵥ rational_to_complex_linear D.n b) * G = R (rational_to_complex_linear D.n b)) → ∀ b ∈ exists_uniform_bound_of_small_sq_integral V, G' * R (A *ᵥ b) * G = R b := fun G G' A =>
    (linear_map_mem_of_span (S := LinearMap.eqLocus ((LinearMap.mulLeftRight ℂ (G', G)).comp (R.comp A.mulVecLin)) R)).2
  refine ⟨exp (R (block_mem_lie_algebra_iff Y)), exp (-R (block_mem_lie_algebra_iff Y)), matrix_eq_zero_of_differential_equation ℝ _, k _ _ _ fun b u => ?_⟩
  let Φ : transform_compatible D.n ℝ →ₗ[ℝ] Matrix ι ι ℂ := (R.restrictScalars ℝ).comp ((ofRealCLM.toLinearMap.compLeft _).comp
    ((mulVecBilin ℝ ℝ).flip (cartier_operator_of_perfect_field b)))
  have e : ∀ A, Φ A = R (block_mem_lie_algebra_iff (A *ᵥ cartier_operator_of_perfect_field b)) := fun _ => rfl
  have := has_deriv_at_deformation (R (block_mem_lie_algebra_iff Y)) (φ := fun t : ℝ => Φ (exp (t • ad D.L ℝ Y))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' _ t)).congr_deriv ((e _).trans (by
      rw [e, ← mulVec_mulVec, complexify_mul_vec_1, ← ad_complexification, ← ad_smul_of_comm_ring]
      exact h _ (block_mem_of_residue m) _ (block_mem_of_residue (exp_ad_preserves_residue_set s (Submodule.smul_mem _ t m) (rational_cast_mem_real_span u)))))
  rw [rational_coordinate_eq_block, ← complexify_mul_vec_1]
  simp only [e, one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  exact this
theorem CompatibleLevelOperators.move (a : D.SmallRangeSequence V y) (m : x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y) (h : analytic_image_condition D.L R (exists_uniform_bound_of_small_sq_integral V)) (t : CompatibleLevelOperators D.L R (exists_uniform_bound_of_small_sq_integral V) x) : CompatibleLevelOperators D.L R (exists_uniform_bound_of_small_sq_integral V) y := fun σ => by
  obtain ⟨Y, o, rfl⟩ := (MatrixNorm_1.symplectic_matrix_identity D V y (lie_compatible_of_small_range a) x).1 m
  obtain ⟨X, sq, e⟩ := t σ
  obtain ⟨G, G', g1, g2⟩ : ∃ G G', G' * G = 1 ∧ ∀ b ∈ exists_uniform_bound_of_small_sq_integral V, G' * R (σ ∘ ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b)) * G = R (σ ∘ b) := by
    let φ : Matrix ι ι ℂ ≃+* Matrix ι ι ℂ := σ.mapMatrix
    obtain ⟨G, G', g1, g2⟩ := conjugate_adjoint_exp (R := ⟨⟨fun b => φ.symm (R (σ ∘ b)), fun b c => by
      rw [← map_add, ← map_add]; exact congrArg (fun z => φ.symm (R z)) (funext fun _ => map_add σ _ _)⟩, fun c b =>
      show φ.symm (R (σ ∘ (c • b))) = c • φ.symm (R (σ ∘ b)) by rw [comp_smul_1, map_smul]; ext; simp [φ]⟩)
      a.2.1 o fun b u c v => show φ.symm _ = φ.symm _ * φ.symm _ - φ.symm _ * φ.symm _ by
        rw [exists_integral_commutator_expansion, map_ad_mul_vec, h _ (galois_comp_mem_root_set σ u) _ (galois_comp_mem_root_set σ v), map_sub, map_mul, map_mul]
    exact ⟨φ G, φ G', by rw [← map_mul, g1, map_one], fun b u => by simpa using congrArg φ (g2 b u)⟩
  have lift_compatibility_of_intertwining := mul_eq_one_comm.1 g1
  refine ⟨G' * X * G, by rw [← g1]; linear_combination (norm := noncomm_ring) G' * X * lift_compatibility_of_intertwining * X * G + G' * sq * G,
    forall_of_comp_automorphism σ fun b u => ?_⟩
  replace u : b ∈ exists_uniform_bound_of_small_sq_integral V := symm_comp_cancel σ b ▸ galois_comp_mem_root_set σ.symm u
  have k := e _ (galois_comp_mem_root_set σ (mul_vec_mem_of_span (A := (exp (ad D.L ℝ Y)).map ofReal) (fun c v => by
    rw [rational_coordinate_eq_block, ← complexify_mul_vec_1]; exact block_mem_of_residue (exp_ad_preserves_residue_set a.2.1 o (rational_cast_mem_real_span v))) b u))
  have l : Matrix.map _ ofReal * Matrix.map _ ofReal = Matrix.map _ ofReal * Matrix.map _ ofReal := (Matrix.map_mul
    (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (map_exp_ad_eq_conj (L := D.L) Y y)).trans (Matrix.map_mul (f := ofRealHom)))
  rw [exists_integral_commutator_expansion, ← map_ad_mul_vec, ad_smul_of_comm_ring, smul_mulVec, ad_complexification, mulVec_mulVec, ← l, ← mulVec_mulVec, ← mulVec_smul] at k
  rw [exists_integral_commutator_expansion, ← map_ad_mul_vec, ← g2 b u, ← g2 _ (commutator_mem_of_ad_mem a.2.1 _ (Submodule.smul_mem _ _ (block_mem_of_residue a.2.2)) b u), ← smul_mul_assoc, ← mul_smul_comm,
    exists_integral_commutator_expansion, ad_smul_of_comm_ring, smul_mulVec, ad_complexification, show (2 * I) • R _ = _ from k.symm]
  generalize R _ = Z
  linear_combination (norm := noncomm_ring) G' * X * lift_compatibility_of_intertwining * Z * G - G' * Z * lift_compatibility_of_intertwining * X * G
theorem exists_finite_evaluation_subspace (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : ∀ U, D.ultrafilter_bounded U y → U ≤ D.subobject_of_weighted_submodule y → ¬ U ≤ V → ∃ U' ≤ U, FiniteEvaluationScheme D y U' ∧ ¬ U' ≤ V :=
  fun U => by
    induction U using WellFoundedLT.induction with | _ U ih =>
    intro t l d
    obtain ⟨A, B, a1, a2, -, rfl, iterate_two_pow_le_ack⟩ := split count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 t l fun e => d (e.le.trans bot_le)
    by_cases c : A ≤ V
    · exact (ih B iterate_two_pow_le_ack a2 (iterate_two_pow_le_ack.le.trans l) fun e => d (sup_le c e)).imp fun _ u => ⟨u.1.trans iterate_two_pow_le_ack.le, u.2⟩
    · exact ⟨A, le_sup_left, a1, c⟩
theorem compatible_level_operator_bound {S : DerivationEmbeddingInvariance} (X : Ext S) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (on : Sym_100.local_automorphism_compatibility_criterion) (e : embedded_point_condition D U y) (l : U ≤ V)
    (h : analytic_image_condition D.L R (exists_uniform_bound_of_small_sq_integral V)) (t : CompatibleLevelOperators D.L R (exists_uniform_bound_of_small_sq_integral V) y) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, R a = 0 := by
  refine (linear_map_mem_of_span (S := LinearMap.ker R)).2 (by_contra fun d => ?_)
  obtain ⟨U', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_finite_evaluation_subspace count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 (V := ((LinearMap.ker R).restrictScalars ℚ).comap (rational_to_complex_linear D.n)) U e.1 e.2.1 d
  obtain ⟨D₁, φ, s, em, f1, f2, -⟩ := X.complexity_select_option.2.2.1 D U' y mem_subfield_of_algebraic_sequence
  obtain rfl := Top.IntegralMatrices_2.map_frobenius_matrix_equation f1
  have o := MatrixNorm_1.normalizer_eq_top_iff_1 (D := D₁) (mem_connectedComponentIn D₁.mem)
  rw [ad_sub_1, Matrix.sub_mul, sub_eq_zero, Lie.graph_coordinates, ← Top.IntegralMatrices_2.map_mul_ad_eq_ad_mul em.2, ← Top.IntegralMatrices_2.representation_cast_eq] at f2
  have w : frame_kernel_comparison D₁ D ⊤ (pairing_condition_of_abs_det_le φ) D₁.y₀ y := ⟨e.1.1.1, fun a _ => ⟨fun b _ => by
    rw [mulVec_mulVec, mulVec_mulVec, Top.IntegralMatrices_2.map_mul_ad_eq_ad_mul em.2], by rw [← lifted_matrix_mul_vec, mulVec_mulVec, mulVec_mulVec, f2]⟩⟩
  have c1 : ∀ a b, com_124 (pairing_condition_of_abs_det_le φ) *ᵥ exists_integral_commutator_expansion D₁.L a b = exists_integral_commutator_expansion D.L (com_124 (pairing_condition_of_abs_det_le φ) *ᵥ a) (com_124 (pairing_condition_of_abs_det_le φ) *ᵥ b) := fun a b => by
    rw [show com_124 (pairing_condition_of_abs_det_le φ) = φ.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _, exists_integral_commutator_expansion, exists_integral_commutator_expansion, mulVec_mulVec b, mulVec_mulVec b,
      Top.IntegralMatrices_2.map_mul_ad_eq_ad_mul em.2]
  have c2 : ∀ a ∈ exists_uniform_bound_of_small_sq_integral ⊤, com_124 (pairing_condition_of_abs_det_le φ) *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral V := mul_vec_mem_of_span fun a _ => complexify_quadratic_matrix_mul_vec _ a ▸ ex_mem_closed_unit_ball (l (u1 ⟨a, trivial, rfl⟩))
  have h' : analytic_image_condition D₁.L (R.comp (com_124 (pairing_condition_of_abs_det_le φ)).mulVecLin) (exists_uniform_bound_of_small_sq_integral ⊤) := fun a u b v => (congrArg R (c1 a b)).trans (h _ (c2 a u) _ (c2 b v))
  have t' : CompatibleLevelOperators D₁.L (R.comp (com_124 (pairing_condition_of_abs_det_le φ)).mulVecLin) (exists_uniform_bound_of_small_sq_integral ⊤) D₁.y₀ := fun σ => (t σ).imp fun X k => ⟨k.1, forall_of_comp_automorphism σ fun b u =>
    (k.2 _ (c2 _ u)).trans (congrArg (fun z => (2 * I) • R z) (by
      have := congrArg (·.map ofRealHom) f2
      simp only [Matrix.map_mul] at this
      rw [mulVecLin_apply, exists_integral_commutator_expansion, exists_integral_commutator_expansion, ← map_ad_mul_vec, ← complexify_fixed_by_automorphism σ, ← theta_data_image, ← theta_data_image, ← map_ad_mul_vec, ad_smul_of_comm_ring, ad_smul_of_comm_ring, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_mulVec, mulVec_mulVec, ad_complexification, ad_complexification]
      exact congrArg (fun A => σ ∘ (-I • A *ᵥ b)) this))⟩
  obtain ⟨J, derivation_coordinate_eq_sum, E, r, A, cm, P, -⟩ := X.lie.1 _ _ _ D₁.mem ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  obtain ⟨g, m, ⟨C⟩⟩ := (X.lie.2.1 _ _ J (local_approximation_bound.mem_homogeneous_system derivation_coordinate_eq_sum) E r A P cm).1 (or_iff_not_imp_left.2 fun z => abelian_range P (local_approximation_bound.mem_homogeneous_system derivation_coordinate_eq_sum) cm z h'
    (fun k => triple_sub_one_mul_eq_zero (Submodule.map_le_iff_le_comap.2 fun a _ => (congrArg R (complexify_quadratic_matrix_mul_vec _ a).symm).trans (LinearMap.congr_fun k _)))
    (t'.move ⟨derivation_coordinate_eq_sum, o.2.1, mem_derivation_residue_set_top⟩ ⟨o.1, mem_derivation_residue_set_top⟩ h'))
  obtain ⟨β, evr_100, blm_100⟩ := w.symm o fun a _ k => ((s.2 (LinearMap.ker (pairing_condition_of_abs_det_le φ).mulVecLin) fun b c (v : _ *ᵥ c = 0) =>
    ((w.2 b trivial).1 c trivial).trans (by rw [v, mulVec_zero])).resolve_right fun z => mem_subfield_of_algebraic_sequence.1.2 (by
      rw [LinearMap.ker_eq_top.1 z, Submodule.map_zero])).le k
  exact (embedded_point_iff_unique_periodic_preimage.1 e).2.2 _ u1 mem_subfield_of_algebraic_sequence.1.2 mem_subfield_of_algebraic_sequence.1.1 (blm_100.base_point_free_of_frame_comparison (U' := ⊤) (box_parametrization_map fun a _ k => by
    rw [(evr_100 a trivial).symm.trans k, map_zero]) (fun _ _ => trivial) (base_point_free_of_quotient_relation on C ((connectedComponentIn_eq derivation_coordinate_eq_sum).le o.1)))

end finite_scale_index.indexed_polynomial_row.R
