import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeQuotientSubstitutionRelations_M39144
import P.OfLocalJacobianCriterion_M22808
import P.AutomorphicRationalCharacterIdentity_M52939
import P.IntegralCoordinateSpecialization_M99256
import P.AnalyticImmersionAlgebraicDependence_M74828
import P.ExistsMajorantOfComputable_M58183
import P.EvalHomogeneousComponentEqZero_M91930

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem block_normal_form_map {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ} {y : FiniteRelationWitnesses (Fin g) r → k} (h : BlockNormalFormConditions ζ D ⊤ y) :
    BlockNormalFormConditions (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → FiniteRelationWitnesses (Fin g) r) M, row m (e ζ) M = e (row m ζ M) := fun m M => by
    simp only [row, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → FiniteRelationWitnesses (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem eval_eq_zero_of_block_normal_form (z : r ≠ 0) {D : ℕ} {y : FiniteRelationWitnesses (Fin g) r → ℂ} (h : BlockNormalFormConditions (ex (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (FiniteRelationWitnesses (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ relation_locus g r, eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ := (TupleClosureAxioms.H.homogeneous_eval_iff_sum_products_1 id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (exists_complementary_rank_minor z x).1 (fun Ω s => (hx (integral_field_realization_norm_of_coords r Ω)).symm.trans (complex_coordinate_families_condition.rational_matrix_prime_condition.eval_homogeneous_component_eq_zero (fun c => ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ => eval (c • integral_field_realization_norm_of_coords r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem linear_projection_relation (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (ZeroFreePolydisc g) + 1) → FiniteRelationWitnesses (Fin g) r → ℂ, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ relation_locus g r, eval (fun j => L j ⬝ᵥ v) Q = 0) {y : FiniteRelationWitnesses (Fin g) r → ℂ}
    (p : CoordinateComplexityBounds (y · ≠ 0)) (h : BlockNormalFormConditions (ex (1 / r ^ 2)) D ⊤ y) : y ∈ relation_locus g r := by
  obtain ⟨o, c, u₀, s₀⟩ := orbit_domain_open_preconnected_nonempty (g := g)
  have im := fun u (s : u ∈ {u : ZeroFreePolydisc g | Adj_101 (cont_diff_at_smul_fderiv_apply u)}) => injective_derivative_of_zero_locus ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : ZeroFreePolydisc g | Adj_101 (cont_diff_at_smul_fderiv_apply u)}, common_zero_iff_of_span_eq r u ∈ relation_locus g r := fun u s => adjoint_orbit_locus_eq ▸ ⟨u, s, rfl⟩
  obtain ⟨I, differential_lie_comparison_reindex, hI⟩ := complex_coordinate_families_condition.rational_matrix_prime_condition.analytic_evaluation_kernel o c ⟨u₀, s₀⟩ (analytic_on_nhd_orbit_domain (r := r))
  obtain ⟨w, hw⟩ := complex_coordinate_families_condition.rational_matrix_prime_condition.analytic_normalized_coordinates (analytic_on_nhd_orbit_domain u₀ s₀) (im u₀ s₀)
  have a := complex_coordinate_families_condition.rational_matrix_prime_condition.mat_100 differential_lie_comparison_reindex D₁ (X ∘ w) (fun Q q => hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [eval_aeval_eq_eval_comp]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k => eval_eq_zero_of_block_normal_form z h k (by
        rw [← adjoint_orbit_locus_eq]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using coordinate_bounds_of_even_nonzero ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine ofl_100 d z ?_ p
  rw [← adjoint_orbit_locus_eq]
  refine analytic_immersion_algebraic_dependence o c analytic_on_nhd_orbit_domain im (fun t => ?_) (x := ∏ i, X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, common_zero_iff_of_span_eq] using b₂
  · rw [adjoint_orbit_locus_eq] at k ⊢
    refine ofl_100 d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem automorphic_norm_ne_zero_2 {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (s : Adj_101 Ω) :
    CoordinateComplexityBounds fun b : FiniteRelationWitnesses (Fin g) r => EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) ≠ 0 := coordinate_bounds_of_even_nonzero ((by norm_num : 2 ∣ 8).trans d) z s

open TupleClosureAxioms.H in
theorem scalar_extension_size_bound : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : FiniteRelationWitnesses (Fin g) r → k, CoordinateComplexityBounds (y · ≠ 0) →
      BlockNormalFormConditions ζ (D (g + r)) ⊤ y → ProjectiveOrbitConditions e y := by
  obtain ⟨A, isa_101, hA⟩ := integral_coordinate_specialization
  obtain ⟨B, coordinate_transform, hB⟩ := exists_majorant_of_computable isa_101
  have q := identity_filtered_coefficients.mul identity_filtered_coefficients
  refine ⟨_, ((q.add (filtered_coefficients_const 2)).mul (((coordinate_transform.smooth_mollifier_commutator_deriv_bound.mul (q.add (filtered_coefficients_const 3))).pow (q.add (filtered_coefficients_const 1))).add
    (filtered_coefficients_const 1))).1, fun g r k _ e ζ h_loc_2791 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ := linear_projection_relation d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ := complex_coordinate_families_condition.rational_matrix_prime_condition.exists_relation_of_dimension_bound (fun u : relation_locus g r => u.1) (hA g r ((by norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (ZeroFreePolydisc g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (h_loc_2791 ▸ block_normal_form_map e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, integral_field_realization_norm_of_coords]

end finite_place_sum.K.DifferentialGeneratingSystem

end
