import P.InvolutionPreservingRepresentation_M48376
import P.CommuteOfMemAdjoin_M67319
import P.FieldRangeLeOfRatiosGenerate_M76490
import P.EqOfCoefficientMapEq_M50669

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix Finset NormedSpace finite_scale_index.L
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair rational_matrix_bound_2 bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le LieEndomorphismCompatibility ModularDivisibilityData RationalLieEmbedding com_124 eval_comp_const com_120 EquivariantThetaMap)
open polynomial_differentiation_condition_1.A is_adjoint_weight_basis is_adjoint_weight_basis.Int_101
open is_adjoint_weight_basis.int_102 hiding M
variable {D H H' H₁ : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a f : transform_compatible m ℚ} {z G : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c : complex_coordinate_condition D.n ℝ} {c' : complex_coordinate_condition H.n ℝ} {l : transform_compatible D.n ℚ}
theorem aeval_preserves_congruence {R : Type} [CommRing R] {i j k k' : ℕ} {A : Matrix (Fin i) (Fin k) R} {B : Matrix (Fin k) (Fin j) R}
    {A' : Matrix (Fin i) (Fin k') R} {B' : Matrix (Fin k') (Fin j) R} (h : A * B = A' * B') (v : complex_coordinate_condition j R) :
    A *ᵥ B *ᵥ v = A' *ᵥ B' *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem mem_of_contains_all_generators {n : ℕ} {W : Submodule ℝ (complex_coordinate_condition n ℝ)} (h : ∀ x, cartier_operator_of_perfect_field x ∈ W) (v : complex_coordinate_condition n ℝ) : v ∈ W := mul_vec_mem_of_generators.2 (fun x _ => h x) mem_derivation_residue_set_top
theorem eq_zero_of_rational_dual {n : ℕ} {v : complex_coordinate_condition n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = 0) : v = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => congrFun (h f) i
variable (ρ) in
def rho_sq_eq : complex_coordinate_condition D.n ℚ →ₗ[ℚ] transform_compatible m ℚ := Fintype.linearCombination ℚ ρ
theorem up_real_rational_coordinates (x : complex_coordinate_condition D.n ℚ) : up ℝ (rho_sq_eq ρ x) = real_linear_combination ρ (cartier_operator_of_perfect_field x) := extend_sum_smul x
theorem map_mul_algebra_map_matrix (f : ℝ →ₗ[ℚ] ℚ) (v : complex_coordinate_condition D.n ℝ) : (real_linear_combination ρ v).map f = rho_sq_eq ρ (f ∘ v) := Matrix.ext fun i j => by
  simp [real_linear_combination, rho_sq_eq, Fintype.linearCombination_apply, Matrix.sum_apply, bifiltration_and_deriv_compatibility_of_over, mul_comm (v _), ← Rat.smul_def, mul_comm (ρ _ _ _)]
variable (ρ a φ) in
def IndependentResidueFamily : Set (transform_compatible m ℚ) := insert a (Set.range fun i => rho_sq_eq ρ (φ *ᵥ Pi.single i 1))
theorem sum_mul_vec_smul {Z : Type} [CommRing Z] [Algebra ℚ Z] (x : complex_coordinate_condition H.n Z) :
    ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) = ∑ i, x i • up Z (rho_sq_eq ρ (φ *ᵥ Pi.single i 1)) := by
  simp only [rho_sq_eq, Fintype.linearCombination_apply, mulVec_single_one, map_sum, map_smul, smul_sum, mulVec, dotProduct, sum_smul,
    mul_comm _ (x _), mul_smul, map_apply, algebraMap_smul]
  exact sum_comm
theorem sum_lifted_coordinates_mem {Z : Type} [CommRing Z] [Algebra ℚ Z] {W : Submodule Z (transform_compatible m Z)} (h : ∀ x, up Z (rho_sq_eq ρ (φ *ᵥ Pi.single x 1)) ∈ W)
    (x : complex_coordinate_condition H.n Z) : ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) ∈ W := sum_mul_vec_smul x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
structure NaturalMatrixEmbedding (H D : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : complex_coordinate_condition D.n ℝ) : Prop where
  s : valuative_differential_condition H
  inj : Function.Injective (exists_positive_trace_ratio φ).mulVec
  hom : ∀ x v, ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x) *ᵥ exists_positive_trace_ratio φ *ᵥ v = exists_positive_trace_ratio φ *ᵥ ad H.L ℝ x *ᵥ v
  prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ v, ad D.L ℝ c *ᵥ exists_positive_trace_ratio φ *ᵥ v = 0
  exists_common_valuation_denominator : (∀ ω ∈ matrix_sequence_congruence D, ∃ ω' ∈ matrix_sequence_congruence H, ω * φ = φ * ω') ∧ ∀ ω' ∈ matrix_sequence_congruence H, ∃ ω ∈ matrix_sequence_congruence D, ω * φ = φ * ω'
theorem antilinear_part_eq (s : RationalLieEmbedding D l H φ c) : NaturalMatrixEmbedding H D φ c := ⟨s.hom.1, (injective_iff_map_eq_zero (exists_positive_trace_ratio φ).mulVecLin).2 fun v k => eq_zero_of_rational_dual fun f =>
    (LinearMap.ker_eq_bot'.1 (show LinearMap.ker φ.mulVecLin = ⊥ from Submodule.finrank_eq_zero.1 (by
      have := φ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = H.n from s.hom.2.1] at this
      omega))) _ ((linear_map_comp_rat_mul_vec f φ v).symm.trans ((congrArg (f ∘ ·) k).trans (funext fun _ => map_zero f))),
  fun x v => mem_of_contains_all_generators (W := LinearMap.eqLocus ((mulVecBilin ℝ ℝ).flip (exists_positive_trace_ratio φ *ᵥ v) ∘ₗ matrix_to_derivation_polynomial D.L ℝ ∘ₗ (exists_positive_trace_ratio φ).mulVecLin)
    ((exists_positive_trace_ratio φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v ∘ₗ matrix_to_derivation_polynomial H.L ℝ)) (fun x => aeval_preserves_congruence (show ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ cartier_operator_of_perfect_field x) * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * ad H.L ℝ (cartier_operator_of_perfect_field x) by
      rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← (s.hom.2.2 x).1, matrix_transform_mul_1]) v) x,
  mem_of_contains_all_generators (W := LinearMap.ker ((ad D.L ℝ c).mulVecLin ∘ₗ (exists_positive_trace_ratio φ).mulVecLin)) fun x => (congrArg _ (lifted_matrix_mul_vec φ x)).trans (s.hom.2.2 x).2, s.exists_common_valuation_denominator⟩
theorem identity_matrix_embedding (s : valuative_differential_condition D) : NaturalMatrixEmbedding D D 1 0 := ⟨s, fun _ _ => by simp [trace_ratio_one], by simp [trace_ratio_one], by simp [ad_zero_2],
  fun ω k => ⟨ω, k, by simp⟩, fun ω k => ⟨ω, k, by simp⟩⟩
theorem NaturalMatrixEmbedding.comp (u : NaturalMatrixEmbedding H D φ c) (v : NaturalMatrixEmbedding H' H φ' c') : NaturalMatrixEmbedding H' D (φ * φ') (exists_positive_trace_ratio φ *ᵥ c' + c) :=
  ⟨v.s, fun _ _ k => v.inj (u.inj (by simpa only [matrix_transform_mul_1, mulVec_mulVec] using k)),
    fun _ _ => by simp only [matrix_transform_mul_1, ← mulVec_mulVec, u.hom, v.hom],
    fun _ => by simp only [matrix_transform_mul_1, ← mulVec_mulVec, ad_add_3, add_mulVec, u.hom, u.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, v.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec_zero, add_zero],
    fun ω k => (u.exists_common_valuation_denominator.1 ω k).elim fun ω' k => (v.exists_common_valuation_denominator.1 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, k.2, Matrix.mul_assoc, r.2, Matrix.mul_assoc]⟩,
    fun ω k => (v.exists_common_valuation_denominator.2 ω k).elim fun ω' k => (u.exists_common_valuation_denominator.2 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, r.2, Matrix.mul_assoc, k.2, Matrix.mul_assoc]⟩⟩
open scoped Matrix.Norms.Operator in
theorem NaturalMatrixEmbedding.exp (u : NaturalMatrixEmbedding H D φ c) (x : complex_coordinate_condition H.n ℝ) : exp (ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x)) * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * exp (ad H.L ℝ x) := by
  have k : ∀ i, ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x) ^ i * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * ad H.L ℝ x ^ i := fun i => mulVec_injective (funext fun v => by
    induction i with
    | zero => simp
    | succ i k => simp only [pow_succ', ← mulVec_mulVec] at k ⊢; rw [k, u.hom])
  refine mulVec_injective (funext fun v => ?_)
  have s := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x))).mapL (LinearMap.toContinuousLinearMap ((mulVecBilin ℝ ℝ).flip (exists_positive_trace_ratio φ *ᵥ v)))
  have s' := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad H.L ℝ x)).mapL (LinearMap.toContinuousLinearMap ((exists_positive_trace_ratio φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v))
  simp only [map_smul] at s s'
  simpa only [← mulVec_mulVec] using! s.unique (s'.congr_fun fun i => congrArg _ (aeval_preserves_congruence (k i) v))
theorem subspace_dichotomy_of_dual (s : valuative_differential_condition H) {W : Set (complex_coordinate_condition H.n ℝ)} (i : ∀ x, ∀ v ∈ W, ad H.L ℝ x *ᵥ v ∈ W) {N : Type} [AddCommGroup N] [Module ℚ N]
    (δ : complex_coordinate_condition H.n ℚ →ₗ[ℚ] N) (h : ∀ v ∈ W, ∀ f : ℝ →ₗ[ℚ] ℚ, δ (f ∘ v) = 0) : (∀ v ∈ W, v = 0) ∨ ∀ x, δ x = 0 := by
  refine (s.2 (Submodule.span ℚ {x | ∃ v ∈ W, ∃ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = x}) fun x y r => Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
    (ad H.L ℚ x).mulVecLin _)).2 ?_ r)).imp (fun k v p => eq_zero_of_rational_dual fun f => k.le (Submodule.subset_span ⟨v, p, f, rfl⟩))
    fun k x => (Submodule.span_le (p := LinearMap.ker δ)).2 ?_ (k.ge (Submodule.mem_top (x := x)))
  · rintro _ ⟨v, p, f, rfl⟩
    exact Submodule.subset_span ⟨_, i (cartier_operator_of_perfect_field x) v p, f, by rw [ad_rat_cast_2, linear_map_comp_rat_mul_vec]; rfl⟩
  rintro _ ⟨v, p, f, rfl⟩
  exact h v p f
theorem lie_embedding_left_fixed (s : RationalLieEmbedding D l H φ c) : l * φ = φ := by
  have k : ∀ x, ∀ v ∈ analytic_matrix_data.MatrixNorms.exists_generic_point_of_prime H, exists_positive_trace_ratio (l * φ - φ) *ᵥ ad H.L ℝ x *ᵥ v = 0 := fun x => (Submodule.span_le (p := LinearMap.ker
    ((exists_positive_trace_ratio (l * φ - φ)).mulVecLin ∘ₗ (ad H.L ℝ x).mulVecLin))).2 fun y p => (analytic_matrix_data.MatrixNorms.has_deriv_at_linear_exp_action _ y (exists_positive_trace_ratio (l * φ - φ)).mulVecLin).unique
      ((hasDerivAt_const _ (c - exists_positive_trace_ratio l *ᵥ c)).congr_of_eventuallyEq (.of_forall fun r => by
        have : exists_positive_trace_ratio l *ᵥ (exists_positive_trace_ratio φ *ᵥ _ + c) = exists_positive_trace_ratio φ *ᵥ _ + c := (s.prime_degree_bounds_map_cast_int_matrix.subset ⟨_, (finite_family_of_mem_centralizer (exp_ad_mem_centralizer (r • x))).2 y p, rfl⟩).2
        rw [ad_smul_of_comm_ring, mulVec_add] at this
        simp only [mulVecLin_apply, show exists_positive_trace_ratio (l * φ - φ) = exists_positive_trace_ratio l * exists_positive_trace_ratio φ - exists_positive_trace_ratio φ from matrix_transform_mul_1 l φ ▸ Matrix.ext fun _ _ => Rat.cast_sub _ _,
          sub_mulVec, ← mulVec_mulVec]
        linear_combination this))
  refine (subspace_dichotomy_of_dual s.hom.1 (W := {v ∈ analytic_matrix_data.MatrixNorms.exists_generic_point_of_prime H | exists_positive_trace_ratio (l * φ - φ) *ᵥ v = 0}) (fun x v p => ⟨analytic_matrix_data.MatrixNorms.valuation_approximation_of_dedekind x p.1, k x v p.1⟩)
    (l * φ - φ).mulVecLin fun v p f => (linear_map_comp_rat_mul_vec f _ v).symm.trans ((congrArg (f ∘ ·) p.2).trans (funext fun _ => map_zero f))).elim
    (fun h => (s.hom.1.1 (eq_zero_of_ad_eq_zero H.mem (mulVec_injective (funext fun x => ?_)))).elim) fun h =>
      sub_eq_zero.1 (mulVec_injective (funext fun x => (h x).trans (zero_mulVec x).symm))
  have := Submodule.subset_span (R := ℝ) (analytic_matrix_data.MatrixNorms.base_point_mem_1 (D := H))
  rw [ad_mul_vec_eq_neg_swap, h _ ⟨analytic_matrix_data.MatrixNorms.valuation_approximation_of_dedekind x this, k x _ this⟩, neg_zero, zero_mulVec]
theorem mem_of_contains_commuting_generators {v : complex_coordinate_condition D.n ℝ} {S : Set (transform_compatible m ℚ)} (h : ∀ s ∈ S, Commute (up ℝ s) (real_linear_combination ρ v)) {W : Submodule ℝ (complex_coordinate_condition D.n ℝ)}
    (k : ∀ x, (∀ s ∈ S, Commute s (rho_sq_eq ρ x)) → cartier_operator_of_perfect_field x ∈ W) : v ∈ W :=
  (mul_vec_mem_of_generators (U := (Subalgebra.centralizer ℚ S).toSubmodule.comap (rho_sq_eq ρ))).2 k (mem_real_span_of_rational_duals.2 fun f s p => map_mul_algebra_map_matrix f v ▸
    (norm_at_i_le f s _).1.symm.trans ((congrArg (Matrix.map · f) (h s p)).trans (norm_at_i_le f s _).2))

variable (p : Pair D m ρ ψ a z t e)
include p
theorem exists_local_automorphic_expansion : polynomial_base ψ := ⟨p.cm.1, p.cm.2.1⟩
theorem conjugation_eq_neg : coefficient_bound_of_algebraic_independence ψ a = -a := (exists_local_automorphic_expansion p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.1).trans (mul_neg _ _).symm)
theorem adjoint_real_combination (v : complex_coordinate_condition D.n ℝ) : coefficient_bound_of_algebraic_independence ψ (real_linear_combination ρ v) = -real_linear_combination ρ v := (exists_local_automorphic_expansion p).iff.2 ((weight_intertwine_neg p v).trans (mul_neg _ _).symm)
theorem adjoint_representation_eq_neg (v : complex_coordinate_condition D.n ℚ) : coefficient_bound_of_algebraic_independence ψ (rho_sq_eq ρ v) = -rho_sq_eq ρ v := up_injective_2 (K := ℝ) (by rw [← coefficient_map_upper_block, map_neg, up_real_rational_coordinates, adjoint_real_combination p])
theorem exists_integral_commutator_expansion (x y : complex_coordinate_condition D.n ℝ) : real_linear_combination ρ (ad D.L ℝ x *ᵥ y) = real_linear_combination ρ x * real_linear_combination ρ y - real_linear_combination ρ y * real_linear_combination ρ x := weight_bracket_eq_commutator p x y
theorem zero_free_polydisc_iff_ring_bifiltration {y : complex_coordinate_condition D.n ℝ} (k : AlgebraicCoordinateData ρ ψ z y) : ZeroFreePolydisc ψ (real_coordinate_matrix_1 ρ z y) := fun x u => trace_adjoint_mul_nonneg_and_eq_zero k (by
  have : coefficient_bound_of_algebraic_independence ψ (real_coordinate_matrix_1 ρ z y) = -real_coordinate_matrix_1 ρ z y := by
    rw [real_coordinate_matrix_1, map_add, map_smul, coordinate_map_eq_sum, adjoint_real_combination p, (exists_local_automorphic_expansion p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.2.2.1).trans (mul_neg _ _).symm),
      neg_add, smul_neg]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) ((exists_local_automorphic_expansion p).iff.1 rfl)).trans ((mul_assoc _ _ _).trans ((congrArg _
    (((exists_local_automorphic_expansion p).adjoint_commutator_estimate this u).smul_left (Real.pi / 2)).exp_left.symm).trans (mul_assoc _ _ _).symm))))
theorem exists_adjoin_generator_smul_sq : ∃ ω ∈ matrix_sequence_congruence D, (∀ v, real_linear_combination ρ (exists_positive_trace_ratio ω *ᵥ v) = up ℝ a * up ℝ a * real_linear_combination ρ v) ∧ matrix_sequence_congruence D ⊆ Algebra.adjoin ℚ {ω} :=
  p.cm.2.2.2.2.2.2.imp fun ω k => ⟨k.1, LinearMap.congr_fun (f := real_linear_combination ρ ∘ₗ (exists_positive_trace_ratio ω).mulVecLin) (g := LinearMap.mulLeft ℝ _ ∘ₗ real_linear_combination ρ)
    ((Pi.basisFun ℝ _).ext fun i => by
      have := (extend_sum_smul fun j => ω j i).symm.trans (congrArg bifiltration_and_deriv_compatibility_of_over (k.2.1 i))
      simp only [rational_transform_eq, map_mul] at this
      simpa [← coordinate_map_eq_sum, weighted_sum_single, ← mul_assoc] using! this), k.2.2⟩
variable (u : NaturalMatrixEmbedding H D φ c)
include u
theorem mul_vec_mem_of_embedding {ι : Matrix (Fin H.n) (Fin H₁.n) ℚ} {N X : ℕ} (b : bounded_presentation_embedding H₁ H ι N X) {W : Submodule ℝ (transform_compatible m ℝ)}
    (k : ∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) (h : ∀ x, real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ exists_positive_trace_ratio ι *ᵥ cartier_operator_of_perfect_field x) ∈ W) (v : complex_coordinate_condition H.n ℝ) : real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ v) ∈ W := by
  obtain ⟨ω₁, -, def_101, ist_100⟩ := exists_adjoin_generator_smul_sq p
  have s : ∀ ω ∈ Algebra.adjoin ℚ {ω₁}, ∀ v, real_linear_combination ρ v ∈ W → real_linear_combination ρ (up ℝ ω *ᵥ v) ∈ W := fun ω r => by
    induction r using Algebra.adjoin_induction with
    | mem _ r => exact fun v w => r ▸ (def_101 v).symm ▸ k _ w
    | algebraMap r =>
      intro v w
      simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec, Rat.cast_smul_eq_qsmul] using W.smul_mem (r : ℝ) w
    | add _ _ _ _ r s => exact fun v w => by simpa only [map_add, add_mulVec] using add_mem (r v w) (s v w)
    | mul _ _ _ _ r s => exact fun v w => by simpa only [map_mul, mulVec_mulVec] using r _ (s v w)
  refine mem_of_contains_all_generators (W := W.comap (real_linear_combination ρ ∘ₗ (exists_positive_trace_ratio φ).mulVecLin)) (fun x => show real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ cartier_operator_of_perfect_field x) ∈ W from lifted_matrix_mul_vec φ x ▸ up_real_rational_coordinates (ρ := ρ) _ ▸
    gen b (P := (W.restrictScalars ℚ).comap ((up ℝ).toLinearMap ∘ₗ rho_sq_eq ρ ∘ₗ φ.mulVecLin)) (fun ω r y => ?_) x) v
  obtain ⟨ω', r', w⟩ := u.exists_common_valuation_denominator.2 ω r
  show up ℝ (rho_sq_eq ρ (φ *ᵥ _)) ∈ W
  rw [← aeval_preserves_congruence w, up_real_rational_coordinates, ← lifted_matrix_mul_vec, ← lifted_matrix_mul_vec, ← lifted_matrix_mul_vec]
  exact s _ (ist_100 r') _ (h y)
theorem mem_adjoin_iff_exists_preimage : ∀ y ∈ LinearMap.range (real_linear_combination ρ ∘ₗ (exists_positive_trace_ratio φ).mulVecLin), up ℝ a * up ℝ a * y ∈ LinearMap.range (real_linear_combination ρ ∘ₗ (exists_positive_trace_ratio φ).mulVecLin) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨ω, o, def_101, -⟩ := exists_adjoin_generator_smul_sq p
  obtain ⟨ω', -, w⟩ := u.exists_common_valuation_denominator.1 ω o
  exact ⟨exists_positive_trace_ratio ω' *ᵥ v, (congrArg _ (aeval_preserves_congruence (by rw [← matrix_transform_mul_1, ← w, matrix_transform_mul_1]) v)).trans (def_101 _)⟩
theorem linear_combination_intertwines (v : complex_coordinate_condition H.n ℝ) : Commute (real_linear_combination ρ c) (real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ v)) := sub_eq_zero.1 ((exists_integral_commutator_expansion p _ _).symm.trans (by rw [u.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, map_zero]))
theorem linear_combination_kernel_trivial (k : ∀ v, Commute (up ℝ f) (real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ v))) {x : complex_coordinate_condition H.n ℚ} (h : real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ cartier_operator_of_perfect_field x) * up ℝ f ≠ 0) :
    ∀ v, real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ v) * up ℝ f = 0 → v = 0 :=
  (subspace_dichotomy_of_dual u.s (W := {v | real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ v) * up ℝ f = 0}) (fun x v (r : _ = _) => show _ = _ by
    rw [← u.hom, exists_integral_commutator_expansion p, sub_mul, mul_assoc, r, mul_assoc, ← (k x).eq, ← mul_assoc _ (up ℝ f), r, mul_zero, zero_mul, sub_zero])
    (LinearMap.mulRight ℚ f ∘ₗ rho_sq_eq ρ ∘ₗ φ.mulVecLin) fun v (r : _ = _) g => show rho_sq_eq ρ (φ *ᵥ _) * f = 0 by
      rw [← linear_map_comp_rat_mul_vec, ← map_mul_algebra_map_matrix, ← (norm_at_i_le g f _).2, r, Matrix.map_zero _ (map_zero g)]).resolve_right fun r => h (by
    rw [lifted_matrix_mul_vec, ← up_real_rational_coordinates, ← map_mul]; exact (congrArg _ (r x)).trans (map_zero _))
theorem exists_finite_iterate_representatives : ∀ β ∈ BoundedCentralizerWitness H, ∃ h ∈ BoundedCentralizerWitness D, ∃ A, Lift ρ ψ a h A ∧ h * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * β ∧
    ∀ y, (∀ v, Commute y (real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ v))) → Commute y A := by
  suffices k : ∀ P : transform_compatible H.n ℝ → Prop, P 1 → (∀ g x, P g → P (exp (ad H.L ℝ x) * g)) → ∀ β ∈ BoundedCentralizerWitness H, P β from
    k _ ⟨1, one_mem_bounded_centralizer, 1, lift_one_1, by simp, fun _ _ => .one_right _⟩ fun g x ⟨h, r, A, r1, r2, add_le_mul_add_div⟩ => ⟨_, bounded_centralizer_mul_mem (exp_ad_mem_centralizer _) r, _, lift_mul_1 (lift_exp_ad p (exists_positive_trace_ratio φ *ᵥ x)) r1, by
    rw [Matrix.mul_assoc, r2, ← Matrix.mul_assoc, u.exp, Matrix.mul_assoc], fun y s => (s x).exp_right.mul_right (add_le_mul_add_div y s)⟩
  exact fun P o k => constant_of_local_ad_invariance isPreconnected_connectedComponentIn subset_rfl one_mem_bounded_centralizer Filter.univ_mem (fun g _ x _ _ => ⟨k g x, fun r => by
    simpa only [← mul_assoc, ad_neg_2, mul_eq_one_comm.1 (L.exp_mul_exp_neg (ad H.L ℝ x)), one_mul] using k _ (-x) r⟩) o
theorem nondegenerate_adjoin_frame {y : complex_coordinate_condition H.n ℝ} (hy : exists_positive_trace_ratio φ *ᵥ y + c ∈ D.X) (k : AlgebraicCoordinateData ρ ψ z (exists_positive_trace_ratio φ *ᵥ y + c)) :
    Non_101 (Algebra.adjoin ℚ (IndependentResidueFamily ρ a φ)).toSubmodule := nondegenerate_adjoin_of_adjoint_closed k (by
  rintro _ (rfl | ⟨i, rfl⟩)
  · refine ⟨_, neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩), (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (transpose_mul_eq_neg_mul p)).trans ?_)⟩
    simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(bifiltration_and_deriv_compatibility_of_over ψ * w)) (commute_coordinate_exponent p (Commute.refl _) (commute_of_representation p _).symm).eq
  refine ⟨-real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ affine_map_intertwines H.L y *ᵥ cartier_operator_of_perfect_field (Pi.single i 1)), neg_mem (sum_lifted_coordinates_mem (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℝ (up ℝ '' IndependentResidueFamily ρ a φ)).toSubmodule)
    (fun j => Algebra.subset_adjoin ⟨_, .inr ⟨j, rfl⟩, rfl⟩) _), ?_⟩
  have := weighted_action_identity p hy (exists_positive_trace_ratio φ *ᵥ cartier_operator_of_perfect_field (Pi.single i 1))
  simp only [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_add_3, u.hom, u.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, add_zero] at this
  simp only [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, up_real_rational_coordinates, ← lifted_matrix_mul_vec]
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (weight_intertwine_neg p _)).trans ?_)
  simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(bifiltration_and_deriv_compatibility_of_over ψ * w)) this)
omit u
variable (inj : Function.Injective (real_linear_combination ρ)) {q : ℕ} (q0 : 0 < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (scaled_product_le : (scaled_mul_mem_filtration D.L ℤ).det ∣ q)
include inj q0 dq scaled_product_le
theorem exists_coordinate_abs_ge_one {x : complex_coordinate_condition D.n ℝ} (h : real_linear_combination ρ x ∈ Λ m) : ∃ y : complex_coordinate_condition D.n ℤ, ∀ i, (y i : ℝ) = q ^ 2 * x i := by
  obtain ⟨x, rfl⟩ : ∃ y, cartier_operator_of_perfect_field y = x := by
    obtain ⟨g, k⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨y, r⟩ := (lam h).2.2.2
    exact ⟨g ∘ x, inj (by rw [← up_real_rational_coordinates, ← map_mul_algebra_map_matrix, ← r]; exact congrArg _ (Matrix.ext fun _ _ => LinearMap.congr_fun k _))⟩
  let O : Subring (transform_compatible D.n ℝ) := {
    carrier := {T | ∀ v, real_linear_combination ρ v ∈ Λ m → real_linear_combination ρ (T *ᵥ v) ∈ Λ m}
    mul_mem' := fun r s v w => by simpa only [mulVec_mulVec] using r _ (s v w)
    one_mem' := fun v w => (one_mulVec v).symm ▸ w
    add_mem' := fun r s v w => by simpa only [add_mulVec, map_add] using add_mem (r v w) (s v w)
    zero_mem' := fun v w => by simpa only [zero_mulVec, map_zero] using zero_mem _
    neg_mem' := fun r v w => by simpa only [neg_mulVec, map_neg] using neg_mem (r v w) }
  have b : ∀ k, real_linear_combination ρ (q • Pi.single k 1) ∈ Λ m := fun k => by rw [map_nsmul, ← coordinate_map_eq_sum, weighted_sum_single]; exact dq k
  have h_loc_2993 : ∀ v, real_linear_combination ρ v ∈ Λ m → ad D.L ℝ v ∈ O := fun v w y r => exists_integral_commutator_expansion p v y ▸ sub_mem (mul_mem w r) (mul_mem r w)
  have fg : (subalgebraOfSubring O).toSubmodule.FG := Submodule.fg_of_fg_map_injective (LinearMap.pi fun k =>
    (real_linear_combination ρ ∘ₗ (mulVecBilin ℝ ℝ).flip (q • Pi.single k 1)).restrictScalars ℤ) (fun T T' r => Matrix.ext fun i k => by
      simpa using congrFun (eq_of_nsmul_eq_of_pos q0 ((mulVec_smul T q _).symm.trans ((inj (congrFun r k)).trans (mulVec_smul T' q (Pi.single k 1))))) i) ((Submodule.fg_pi fun _ => Submodule.fg_range
        (Algebra.ofId ℤ ℝ).mapMatrix.toLinearMap).of_le (Submodule.map_le_iff_le_comap.2 fun T r k _ => r _ (b k)))
  choose w hw using fun k => finitary_prime_condition.MatrixAction.translated_fraction_normalization (A := ad D.L ℚ (q • Pi.single k 1) * ad D.L ℚ x) ((isIntegral_algHom_iff
    ((up ℝ).restrictScalars ℤ) up_injective_2).1 (IsIntegral.of_mem_of_fg _ fg _ (by
      have := mul_mem (h_loc_2993 _ (b k)) (h_loc_2993 _ h)
      rwa [show q • Pi.single k 1 = cartier_operator_of_perfect_field (q • Pi.single k 1) from funext fun l => by by_cases r : l = k <;> simp [cartier_operator_of_perfect_field, r], ad_rat_cast_2, ad_rat_cast_2,
        ← matrix_transform_mul_1] at this)))
  obtain ⟨s, hs⟩ := scaled_product_le
  refine ⟨s • (scaled_mul_mem_filtration D.L ℤ).adjugate *ᵥ w, fun i => ?_⟩
  have e1 : (Int.castRingHom ℚ) ∘ w = scaled_mul_mem_filtration D.L ℚ *ᵥ (q • x) := funext fun k => (hw k).trans (by
    rw [← dot_killing_mul_vec_eq_trace_2, smul_dotProduct, single_one_dotProduct, mulVec_smul]; rfl)
  have e2 := (Int.castRingHom ℚ).map_mulVec (scaled_mul_mem_filtration D.L ℤ).adjugate w i
  rw [e1, mulVec_mulVec, show scaled_mul_mem_filtration D.L ℚ = (scaled_mul_mem_filtration D.L ℤ).map (Int.castRingHom ℚ) from rfl, ← Matrix.map_mul, adjugate_mul] at e2
  have spe_100 : (((scaled_mul_mem_filtration D.L ℤ).adjugate *ᵥ w) i : ℚ) = (scaled_mul_mem_filtration D.L ℤ).det * (q * x i) := e2.trans (by
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _), mulVec_diagonal]; simp)
  have finite_prime_condition_of_max_valuation_diff : (q : ℚ) = (scaled_mul_mem_filtration D.L ℤ).det * s := by exact_mod_cast hs
  exact_mod_cast (show ((s * ((scaled_mul_mem_filtration D.L ℤ).adjugate *ᵥ w) i : ℤ) : ℝ) = ((q ^ 2 * x i : ℚ) : ℝ) by
    rw [← Rat.cast_intCast]; congr 1; push_cast; rw [spe_100, sq]; linear_combination -(q * x i) * finite_prime_condition_of_max_valuation_diff).trans (by simp [cartier_operator_of_perfect_field])
theorem congruence_normalizer_estimate (derivative_transformed_section : ∀ x ∈ Λ m, q • coefficient_bound_of_algebraic_independence ψ x ∈ Λ m) {N : ℕ} (is_compatible_lie_extension : 0 < N) {v : transform_compatible m ℝ} (wed_100 : v ∈ Λ m) (h_loc_16674 : G = 1 + (q ^ 4 * N) • v)
    (g1 : coefficient_bound_of_algebraic_independence ψ G * G = 1) (h : ∀ x, G * real_linear_combination ρ x * coefficient_bound_of_algebraic_independence ψ G ∈ LinearMap.range (real_linear_combination ρ)) :
    ∃ γ : matrix_transformation_group D.n, ConjugatePeriodLattice N γ.1 1 ∧ SurjectiveParabolicLieEndomorphism D.L (exists_congruent_lift_of_small_coordinates ℝ γ) ∧ ∀ x, G * real_linear_combination ρ x * coefficient_bound_of_algebraic_independence ψ G = real_linear_combination ρ (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x) := by
  choose x hx using fun k => h (Pi.single k 1)
  have e1 : coefficient_bound_of_algebraic_independence ψ G = 1 + (q ^ 3 * N) • q • coefficient_bound_of_algebraic_independence ψ v := by rw [h_loc_16674, map_add, (exists_local_automorphic_expansion p).tendsto_of_flat_valuation_transfer, map_nsmul]; module
  have n0 : (q ^ 2 * N : ℝ) ≠ 0 := by positivity
  choose y hy using fun k => exists_coordinate_abs_ge_one p inj q0 dq scaled_product_le (x := (q ^ 2 * N : ℝ)⁻¹ • (x k - Pi.single k 1)) (by
    convert add_mem (nsmul_mem (mul_mem (mul_mem wed_100 (dq k)) (e1 ▸ add_mem (one_mem _) (nsmul_mem (derivative_transformed_section v wed_100) _) : coefficient_bound_of_algebraic_independence ψ G ∈ Λ m)) q)
      (mul_mem (dq k) (derivative_transformed_section v wed_100)) using 1
    rw [map_smul, inv_smul_eq_iff₀ n0, map_sub, hx, ← coordinate_map_eq_sum, weighted_sum_single, congrArg (· * bifiltration_and_deriv_compatibility_of_over (ρ k) * coefficient_bound_of_algebraic_independence ψ G) h_loc_16674, add_mul, add_mul, one_mul,
      congrArg (bifiltration_and_deriv_compatibility_of_over (ρ k) * ·) e1]
    simp only [mul_add, mul_one, smul_mul_assoc, mul_smul_comm, show bifiltration_and_deriv_compatibility_of_over (ρ k) = up ℝ (ρ k) from rfl]
    module)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : transform_compatible D.n ℤ, Γ = 1 + of fun i k => N * y k i := ⟨_, rfl⟩
  have e2 : ∀ x, G * real_linear_combination ρ x * coefficient_bound_of_algebraic_independence ψ G = real_linear_combination ρ (Γ.map Int.cast *ᵥ x) := LinearMap.congr_fun
    (f := LinearMap.mulLeftRight ℝ (G, coefficient_bound_of_algebraic_independence ψ G) ∘ₗ real_linear_combination ρ) (g := real_linear_combination ρ ∘ₗ mulVecLin _) ((Pi.basisFun ℝ _).ext fun k => by
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, ← hx, mulVecLin_apply, mulVec_single_one]
      refine congrArg _ (funext fun i => ?_)
      simp [hΓ, hy, one_apply, Pi.single_apply]
      field_simp
      ring)
  have hm : SurjectiveParabolicLieEndomorphism D.L (Γ.map (Int.cast : ℤ → ℝ)) := fun x => mulVec_injective (funext fun y => inj (by
    simp only [← mulVec_mulVec, exists_integral_commutator_expansion p, ← e2, mul_sub, sub_mul, mul_assoc, ← mul_assoc _ G, g1, one_mul]))
  obtain ⟨w, hw⟩ := (mulVec_injective_iff_isUnit.1 fun x y r => inj (by
    simpa only [mul_assoc, ← mul_assoc _ G, g1, one_mul, mul_one] using
      congrArg (coefficient_bound_of_algebraic_independence ψ G * · * G) ((e2 x).trans ((congrArg _ r).trans (e2 y).symm)))).exists_right_inv
  have d := congrArg det (hm.scaled_mul_mem_filtration hw)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det Γ).2 (.of_mul_eq_one Γ.det (by exact_mod_cast d))
  exact ⟨γ, fun i j => ⟨y j i, by rw [hΓ, add_sub_cancel_left]; rfl⟩, hm, e2⟩

end finite_scale_index.PolynomialMatrixIntegrals
