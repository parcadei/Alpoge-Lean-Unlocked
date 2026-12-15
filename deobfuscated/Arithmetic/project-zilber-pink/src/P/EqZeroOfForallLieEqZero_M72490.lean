import P.ExistsComplementaryRankMinor_M76790
import P.ExistsUniformResidueBound_M25955
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsBoundedAnnihilatorOfAeval_M52583
import P.ExistsBoundedEliminantOfInvariantFamil_M74086

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ArithmeticAlgebra.E
open Matrix finite_scale_index finite_scale_index.L ArithmeticMatrix PolynomialMethods.K PolynomialMethods.AckermannBounds_1 Filter
open ArithmeticMatrix.S hiding normalized_vector_mem_succ GeneratedDegreeBound
open PolynomialMethods (ContainsSpecialLinear_1 A is_dependent_over_set dependent_automorphy_entries WeightedAutomorphyFactor smooth_transition_chain_rule complex_series_value)
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation)
open is_admissible_matrix (bounded_aeval_of_common_denominator block_coordinate_linearity_and_recovery)
variable {s : Sc} {n m g r i j l R : ℕ} {D : ApproximateRootTranslations n} {K σ τ : Type} [Field K] [CharZero K] [Fintype σ] [Fintype τ]

instance tot_100 {x : complex_coordinate_condition n ℚ} [BoundedProjectionData ℚ s x j] : BoundedProjectionData K s (derivation_valuation_bound_mono K x) (j + 1) := ⟨fun y => (BoundedProjectionData.exists_intermediate_field_with_indep_generators (q := x y.1)).al y.2⟩
instance scaled_observable_family {A : Matrix σ τ ℚ} [BoundedProjectionData ℚ s A j] : BoundedProjectionData K s (minpoly_eq_of_monic_irreducible K A) (j + 1) := .bounded_projection_data_rat_cast
instance is_term_grouped_coefficients : BoundedProjectionData K s (2 : transform_compatible n K) 2 := ⟨one_add_one_eq_two (R := transform_compatible n K) ▸ exists_uniform_bound_of_small_sq_integral s 2⟩
instance relation_idempotent_presentation : BoundedProjectionData ℚ s (J (Fin g) ℚ) 2 := exists_uniform_residue_bound (by
  rintro (x | x) (y | y) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> exact exists_bounded_projective_scaling s _)
theorem block_matrix_complexity_bound [ScaleDominates s g i] {c : ℚ} {a : upper_half_plane_relation g ℚ} {v : is_admissible_matrix.is_projective_tensor_power g r ℚ} {S : is_admissible_matrix.IteratedIdealBounds r ℚ} [BoundedProjectionData ℚ s c i] [BoundedProjectionData ℚ s a i] [BoundedProjectionData ℚ s v i] [BoundedProjectionData ℚ s S i] :
    PolynomialMethods.IteratedIdealBounds (s.arithmetic_function_family_of_intertwining (i + 6)) (bounded_aeval_of_common_denominator c a v S) := fun x y => by
  obtain ⟨x | x | x, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective x <;> obtain ⟨y | y | y, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective y <;>
    simp only [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr] <;> exact exists_bounded_projective_scaling s _
variable [u : EvenHeightInequalities s D.L 0] [BoundedProjectionData ℚ s D.w 0]
instance bounded_projection_weight : BoundedProjectionData K s (W D K) 4 := ⟨by unfold W; exact exists_uniform_bound_of_small_sq_integral s _⟩
instance bounded_projection_local_subgroup : BoundedProjectionData K s (local_matrix_subgroup D K) 9 := have := u.dim; ⟨by unfold local_matrix_subgroup; exact exists_uniform_bound_of_small_sq_integral s _⟩
instance correction_mul_eq_intertwiner : BoundedProjectionData K s (scaled_corrections_mem_valuation_subring D K) 9 := have := u.dim; ⟨by unfold scaled_corrections_mem_valuation_subring; exact exists_uniform_bound_of_small_sq_integral s _⟩
instance bounded_projection_binary_polynomial : BoundedProjectionData K s (BinaryPolynomial_1 D K) 9 := have := u.dim; ⟨by unfold BinaryPolynomial_1; exact exists_uniform_bound_of_small_sq_integral s _⟩
instance bounded_projection_zero_free_polydisc {χ : complex_coordinate_condition n ℚ} [BoundedProjectionData ℚ s χ 0] : BoundedProjectionData ℚ s (ZeroFreePolydisc D ℚ χ) 15 := have := u.dim; ⟨by unfold ZeroFreePolydisc; exact exists_uniform_bound_of_small_sq_integral s _⟩
instance eq_zero_of_forall_lie_eq_zero {x : complex_coordinate_condition n ℚ} [BoundedProjectionData ℚ s x j] : BoundedProjectionData ℚ s (exists_ring_maps_with_nilpotent_images D ℚ x) (j + 14) := by
  have := u.dim
  have : BoundedProjectionData ℚ s (D.w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ D.w) 8 := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
  have : BoundedProjectionData ℚ s ((D.w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ D.w)⁻¹ • scaled_mul_mem_filtration D.L ℚ *ᵥ D.w) 10 := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
  exact ⟨by unfold exists_ring_maps_with_nilpotent_images; exact exists_uniform_bound_of_small_sq_integral s _⟩
instance bounded_relation_complexity_comp {α : Type} [WeightedAutomorphyFactor ℝ α] {f : α → complex_coordinate_condition n ℝ} [h : MapComplexityBound ℝ s f i] [ScaleDominates s l 0] : HasBoundedRelationComplexity complex_series_value s (fun _ a => f a ∈ transfer_invariant_valuation_predicate D.L D.w ℝ l) (i + 9) :=
  have := u.dim; have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.p.c⟩
  (HasBoundedRelationComplexity.eq (f := fun a => W D ℝ *ᵥ f a) (g := fun a => (l : ℝ) • f a)).up

theorem exists_bounded_matrix_splitting [ScaleDominates s r 0] {J₀ : complex_coordinate_condition n ℝ} (h : PrincipalPartBasis D J₀) (χ : Fin r → complex_coordinate_condition n ℚ) [BoundedProjectionData ℚ s χ 0] (p : ∀ j, S.GeneratedDegreeBound D J₀ (derivation_valuation_bound_mono ℝ (χ j))) :
    ∃ g ≤ r * n, ∃ k : OrthogonalMatrixSplitting D g r, k.χ = χ ∧ ∀ j, BoundedProjectionData ℚ s (k.F j) (20 * (r * n) + 20) ∧ k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * ZeroFreePolydisc D ℚ (χ j)) := by
  have := u.dim
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → complex_coordinate_condition n ℚ) →ₗ[ℚ] (Fin r → complex_coordinate_condition n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ ZeroFreePolydisc D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (ZeroFreePolydisc D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (scaled_corrections_mem_valuation_subring D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, supported_monomial_degree_bound]
  have coordinate_transform : ∀ {t x y}, BoundedProjectionData ℚ s x (t + 20) → BoundedProjectionData ℚ s y (t + 20) → BoundedProjectionData ℚ s (B x y) (t + 25) := fun _ _ => ⟨hB _ _ ▸ exists_uniform_bound_of_small_sq_integral s _⟩
  obtain ⟨g, admissible_polynomial_family_estimate, b, evr_100, blm_100, def_100⟩ := normalized_vector_mem_succ B (fun u v => by
      simp only [hB, dot_matrix_eq_neg_adjoint_pairing, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [ad_mul_vec_eq_neg_swap, dotProduct_neg])
    (fun t => {x | BoundedProjectionData ℚ s x (10 * t + 20)}) (fun _ _ _ _ q => ⟨q.up⟩) (fun t x (a : BoundedProjectionData _ _ _ _) y (b : BoundedProjectionData _ _ _ _) =>
      ⟨have := coordinate_transform b a; ⟨exists_uniform_bound_of_small_sq_integral s _⟩, fun z (c : BoundedProjectionData _ _ _ _) => have := coordinate_transform a c; have := coordinate_transform b c; ⟨exists_uniform_bound_of_small_sq_integral s _⟩⟩) (r * n) 0
    (Submodule.pi Set.univ fun _ => G D ℚ 1) ((Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])) (fun v m => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      rw [← (matrix_actions_of_mem_middle (m j trivial)).2.1, pi_eq_sum_univ' (v j), mulVec_sum, ← LinearMap.coe_single ℚ (fun _ : Fin r => complex_coordinate_condition n ℚ), map_sum]
      refine sum_mem fun i _ => ?_
      rw [mulVec_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sg j _, ⟨fun y => by
        change is_dependent_over_set _ (Pi.single (M := fun _ => complex_coordinate_condition n ℚ) j _ y.1 y.2.1)
        rw [Pi.single_apply]
        split_ifs <;> exact exists_bounded_projective_scaling s _⟩⟩)) fun v m q => funext fun j => by_contra fun z => by
      have e : ZeroFreePolydisc D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (ZeroFreePolydisc D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, dot_matrix_eq_neg_adjoint_pairing, (matrix_actions_of_mem_middle (supported_monomial_degree_bound _)).2.1] at this
        rwa [dot_matrix_eq_neg_adjoint_pairing])
      have m' : derivation_valuation_bound_mono ℝ (v j) ∈ G D ℝ 1 := map_mem_generated_group (Rat.castHom ℝ) (m j trivial)
      have := dot_matrix_eq_neg_adjoint_pairing (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ derivation_valuation_bound_mono ℝ (v j)) (derivation_valuation_bound_mono ℝ (v j))
      rw [← base_change_zero_free_polydisc, rational_cast_mul_vec, e, (matrix_actions_of_mem_middle m').2.1, (matrix_actions_of_mem_middle (ad_mem_add_grade (j := 0) h.1 m')).2.1, ad_mul_vec_eq_neg_swap (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, pair_eq_code_of_equality, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ : ∃ F : Fin r → Matrix (Fin n) (power_series_order_ideal g) ℚ, (∀ j, BoundedProjectionData ℚ s (F j) (20 * (r * n) + 20)) ∧ (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ ZeroFreePolydisc D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (ZeroFreePolydisc D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j => exists_uniform_residue_bound fun a i => (evr_100 i).2.up (by omega) (j, a, ()), fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) ((evr_100 i).1 j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← blm_100, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, ZeroFreePolydisc D ℚ (χ j) * scaled_corrections_mem_valuation_subring D ℚ = ZeroFreePolydisc D ℚ (χ j) ∧ (scaled_corrections_mem_valuation_subring D ℚ)ᵀ * ZeroFreePolydisc D ℚ (χ j) = ZeroFreePolydisc D ℚ (χ j) := fun j =>
    ⟨exists_endomorphism_of_transcendence_basis fun u v => by rw [← mulVec_mulVec, dot_matrix_eq_neg_adjoint_pairing, dot_matrix_eq_neg_adjoint_pairing, (matrix_actions_of_mem_middle (supported_monomial_degree_bound _)).2.1], exists_endomorphism_of_transcendence_basis fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_matrix_eq_neg_adjoint_pairing, dot_matrix_eq_neg_adjoint_pairing, (matrix_actions_of_mem_middle (supported_monomial_degree_bound _)).2.1]⟩
  have sec_103 : ∀ M : Matrix (power_series_order_ideal g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have gradient_eq_fderiv_sum : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * ZeroFreePolydisc D ℚ (χ j))) = if i = j then scaled_corrections_mem_valuation_subring D ℚ else 0 := fun i j => matrix_ext_of_eval_eq fun v => by
    have := congrFun (def_100 ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * ZeroFreePolydisc D ℚ (χ j))) *ᵥ v) - Pi.single j (scaled_corrections_mem_valuation_subring D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => complex_coordinate_condition n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, map_ring_bifiltration_exp_mul_exp, mulVec_mulVec, sec_103, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, admissible_polynomial_family_estimate, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * ZeroFreePolydisc D ℚ (χ j)), F, ?_, gradient_eq_fderiv_sum, fun i j => ?_⟩, rfl, fun j => ⟨pair_eq_code_of_equality j, rfl⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, map_ring_bifiltration_exp_mul_exp, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, sec_103, ← Matrix.mul_assoc, ← transpose_mul, gradient_eq_fderiv_sum]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]


theorem bounded_projection_splitting [ScaleDominates s g 0] [ScaleDominates s r 0] (k : OrthogonalMatrixSplitting D g r) [BoundedProjectionData ℚ s k.χ 0] [∀ j, BoundedProjectionData ℚ s (k.F j) 0]
    (e : ∀ j, k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * ZeroFreePolydisc D ℚ (k.χ j))) (x : complex_coordinate_condition n ℚ) [BoundedProjectionData ℚ s x 1] :
    BoundedProjectionData ℚ s (k.s ℚ x) 30 ∧ PolynomialMethods.IteratedIdealBounds (s.arithmetic_function_family_of_intertwining 36) (k.ρ₀ ℚ x) := by
  have := u.dim
  have : ∀ j, BoundedProjectionData ℚ s (k.E j) 19 := fun j => ⟨e j ▸ exists_uniform_bound_of_small_sq_integral s _⟩
  have : BoundedProjectionData ℚ s (k.s ℚ x) 30 := ⟨exists_uniform_bound_of_small_sq_integral s _ (b := diagonal fun j => 2 * derivation_valuation_bound_mono ℚ (k.χ j) ⬝ᵥ BinaryPolynomial_1 D ℚ *ᵥ x)⟩
  have : BoundedProjectionData ℚ s (k.v ℚ x) 30 := ⟨exists_uniform_bound_of_small_sq_integral s _ (b := of fun i j => (k.E j *ᵥ x) i)⟩
  have : BoundedProjectionData ℚ s (k.a ℚ x) 30 := ⟨exists_uniform_bound_of_small_sq_integral s _ (b := ∑ j, k.E j * ad D.L ℚ x * k.F j - exists_ring_maps_with_nilpotent_images D ℚ x • 1)⟩
  have : BoundedProjectionData ℚ s (-exists_ring_maps_with_nilpotent_images D ℚ x) 30 := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
  have : ScaleDominates s g 30 := ⟨o097893 s _ _⟩
  exact ⟨inferInstance, block_matrix_complexity_bound (i := 30)⟩
end ArithmeticAlgebra.E
