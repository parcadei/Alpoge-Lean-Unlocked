import P.NumberFieldCoordinateConditions_M03694

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.ValuationLinearAlgebra.Q (projection_denominator_iff cyclotomic_exponents_compatible eventually_mem_of_pos dependent_mul galois_theta_div exists_conjugate_period_lattice_2 trace_one_ne_zero_of_finite_extension)
open finite_scale_index.LT.A (B bracket_eq_ad_mul_vec_1 local_parameter not_mem_of_residue_relations local_parameter_mul)
open finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension (linear_map_mem_of_span)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le int_mul_vec_cast_rat integer_matrix_map_injective exists_common_positive_denominator centralizes_rational_vector graded_matrix_ring conjugate_period_lattice_of_dvd_1 is_symm_congr conjugate_period_lattice_trans dvd_mul_vec_sub_1)
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 root_coroot_compatibility ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses filtered_action_condition admissible_real_coordinates mem_and_fixed_by_compatible_automorphisms)
open finite_scale_index.Top.IntegralMatrices_2 (matrix_mul_left_cancel_of_injective ker_mul_vec_eq_bot real_mul_vec_injective_of_full_rank representation_cast_eq map_frobenius_matrix_equation)

variable {N M d j p : ℕ} {D D₁ : IsHypersurfacePresentation} {c z : complex_coordinate_condition D.n ℝ} {𝔱 U : RootCorootAxioms D.n} {h_arg_2064 : RootCorootAxioms D₁.n} {φ : InvolutionPreservingRepresentation D.n D₁.n ℤ} {v : PadicComplexValuation p}
theorem exists_uniform_power_bound_1 {m n : ℕ} (hp : p.Prime) (h : m ≤ n) (a : M ∈ filtered_action_condition n p) : M ∈ filtered_action_condition m p := ⟨a.1, fun l b e k => a.2 l b e (by
  have := Fact.mk b
  rw [card_GL_field, ZMod.card, hp.dvd_mul] at k ⊢
  refine k.imp_right fun k => ?_
  obtain ⟨i, -, k⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 k
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine (k.mul_right (l ^ r)).trans ?_
  rw [Nat.sub_mul, ← pow_add, ← pow_add]
  exact Finset.dvd_prod_of_mem (fun i : Fin (m + r) => l ^ (m + r) - l ^ (i : ℕ)) (Finset.mem_univ (i.addNat r)))⟩
theorem mem_principal_ideal_iff {O : Subring ℂ} {a : ℂ} : a ∈ (exists_finite_exceptional_valuation_set O N).I ↔ ∃ w ∈ O, a = N * w := exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem cast_mem_ideal_of_dvd {O : Subring ℂ} (h : M ∣ N) : (N : ℂ) ∈ (exists_finite_exceptional_valuation_set O M).I := let ⟨r, e⟩ := h; mem_principal_ideal_iff.2 ⟨r, natCast_mem _ r, by simp [e]⟩
theorem ideal_cancel_coprime_factor (J : ComplexSubringIdeal) (e : J.O = v.V.toSubring) (hp : p.Prime) (h : d.Coprime p) {a : ℂ} (k : d * a ∈ J.I) : a ∈ J.I := by
  have u := valuation_eq_one_of_coprime (v := v) hp h
  have := J.mul (d : ℂ)⁻¹ (e ▸ (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one])) _ k
  rwa [inv_mul_cancel_left₀ fun z => by simp [z] at u] at this
theorem complex_structure_kills_local_parameter {a} {y} (h : centralizes_rational_vector D y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) : D.complex_structure_intertwine y *ᵥ local_parameter a = 0 :=
  local_parameter_of_coordinate a ▸ (LT.A.coordinates_ad_mul_vec y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))).symm.trans ((congrArg block_mem_lie_algebra_iff h).trans (funext fun _ => Complex.ofReal_zero))
theorem complex_structure_expansion (y : complex_coordinate_condition D.n ℝ) (ω ω' : ℂ) : 1 + (ω - 1) • D.pm y + (ω' - 1) • D.exi_101 y =
    1 + (Complex.I * (ω - ω') / 2) • D.complex_structure_intertwine y + (1 - (ω + ω') / 2) • D.complex_structure_intertwine y ^ 2 := by
  rw [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.exi_101]; match_scalars <;> ring

section
variable (l : IntegralMatrixWitness c 𝔱 U D₁ h_arg_2064 φ z)
include l
theorem exists_bounded_degree_map : ∃ ψ : InvolutionPreservingRepresentation D₁.n D.n ℤ, ψ * φ = 1 ∧ ∀ x ∈ U, pairing_condition_of_abs_det_le φ *ᵥ pairing_condition_of_abs_det_le ψ *ᵥ x = x := by
  obtain ⟨P, hP⟩ := exists_matrix_descent U
  choose x hx using fun j => (l.affine_lie_morphism_of_torsion_fixed.2.2 (P *ᵥ Pi.single j 1)).1 (int_mul_vec_cast_rat P _ ▸ (hP _).1)
  have e : φ * of (fun i j => x j i) = P := ext_of_mulVec_single fun j => by rw [hx, ← mulVec_mulVec, mulVec_single_one]; rfl
  refine ⟨of fun i j => x j i, matrix_mul_left_cancel_of_injective l.affine_lie_morphism_of_torsion_fixed.2.1 ?_, fun y u => by rw [mulVec_mulVec, ← coordinate_map_mul_vec, e, (hP y).2 u]⟩
  rw [← Matrix.mul_assoc, e, Matrix.mul_one]
  exact ext_iff_mulVec.2 fun a => integer_matrix_map_injective (by rw [← mulVec_mulVec, int_mul_vec_cast_rat P]; exact (hP _).2 ((l.affine_lie_morphism_of_torsion_fixed.2.2 _).2 ⟨a, rfl⟩))
theorem injective_of_comp_etale {x} (h : not_mem_of_residue_relations φ *ᵥ x = 0) : x = 0 := by
  obtain ⟨ψ, e, -⟩ := exists_bounded_degree_map l
  rw [← one_mulVec x, ← Matrix.map_one (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_one, ← e]
  exact (congrArg (· *ᵥ x) (residue_transform_mul ψ φ)).trans (by rw [← mulVec_mulVec, h, mulVec_zero])
theorem mem_expansion_set_iff (x) : pairing_condition_of_abs_det_le φ *ᵥ x ∈ U := (map_frobenius_matrix_equation l.affine_lie_morphism_of_torsion_fixed.2.2).ge ⟨x, trivial, rfl⟩
theorem exists_finite_valuation_cover_2 : c = exists_positive_trace_ratio (pairing_condition_of_abs_det_le φ) *ᵥ D₁.y₀ + z := (representation_cast_eq φ).symm ▸ l.pt.1
theorem matrix_relation_combine (y) : D.complex_structure_intertwine (exists_positive_trace_ratio (pairing_condition_of_abs_det_le φ) *ᵥ y + z) * not_mem_of_residue_relations φ = not_mem_of_residue_relations φ * D₁.complex_structure_intertwine y := by
  have := congrArg (·.map Complex.ofRealHom) (ad_intertwines_trace_ratio l.affine_lie_morphism_of_torsion_fixed.1 y)
  simp only [Matrix.map_mul] at this
  rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ad_complexification, show not_mem_of_residue_relations φ = (exists_positive_trace_ratio (pairing_condition_of_abs_det_le φ)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [not_mem_of_residue_relations, exists_positive_trace_ratio]]
  exact this
theorem complex_structure_intertwine_1 : D.complex_structure_intertwine c * not_mem_of_residue_relations φ = not_mem_of_residue_relations φ * D₁.complex_structure_intertwine D₁.y₀ := (congrArg (D.complex_structure_intertwine · * not_mem_of_residue_relations φ) (exists_finite_valuation_cover_2 l)).trans (matrix_relation_combine l _)
theorem intertwine_and_conjugate_hom {ψ : InvolutionPreservingRepresentation D₁.n D.n ℤ} (h2 : ∀ x ∈ U, pairing_condition_of_abs_det_le φ *ᵥ pairing_condition_of_abs_det_le ψ *ᵥ x = x) {α} (h : D.Hom D α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a) :
    α * pairing_condition_of_abs_det_le φ = pairing_condition_of_abs_det_le φ * (pairing_condition_of_abs_det_le ψ * α * pairing_condition_of_abs_det_le φ) ∧ D₁.Hom D₁ (pairing_condition_of_abs_det_le ψ * α * pairing_condition_of_abs_det_le φ) := by
  have e : α * pairing_condition_of_abs_det_le φ = pairing_condition_of_abs_det_le φ * (pairing_condition_of_abs_det_le ψ * α * pairing_condition_of_abs_det_le φ) := ext_iff_mulVec.2 fun x => by
    simp only [← mulVec_mulVec]; exact (h2 _ (valuation_specialization_of_integral_generator l.one.2.1 l.one.2.2.2.1 h.1 f (mem_expansion_set_iff l x))).symm
  generalize pairing_condition_of_abs_det_le ψ * α * pairing_condition_of_abs_det_le φ = β at e ⊢
  have iq := ker_mul_vec_eq_bot l.affine_lie_morphism_of_torsion_fixed.2.1
  have lie : ∀ x, pairing_condition_of_abs_det_le φ * ad D₁.L ℚ x = ad D.L ℚ (pairing_condition_of_abs_det_le φ *ᵥ x) * pairing_condition_of_abs_det_le φ := l.affine_lie_morphism_of_torsion_fixed.1.lie
  refine ⟨e, fun x => matrix_mul_left_cancel_of_injective (φ := pairing_condition_of_abs_det_le φ) (LinearMap.ker_eq_bot.1 iq) ?_, fun y u => ?_⟩
  · rw [← Matrix.mul_assoc (pairing_condition_of_abs_det_le φ) β, ← e, Matrix.mul_assoc α, lie, ← Matrix.mul_assoc α, h.1, ← Matrix.mul_assoc (pairing_condition_of_abs_det_le φ), lie,
      Matrix.mul_assoc, Matrix.mul_assoc, e, mulVec_mulVec, mulVec_mulVec, e]
  have dou_100 : z ∈ derivation_residue_set 𝔱 := (add_mem_cancel_left (derivation_residue_set_le_iff.2 (l.tor.le.trans inf_le_right)
    ((map_mem_of_generators_mem _).ge ⟨_, l.one.1.1.1.2.2, rfl⟩))).1 ((exists_finite_valuation_cover_2 l).subst (motive := (· ∈ derivation_residue_set 𝔱)) l.one.2.1.1.2.2)
  have az : exists_positive_trace_ratio α *ᵥ z = z :=
    mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio α).mulVecLin .id).2 (fun a o => (lifted_matrix_mul_vec α a).trans (congrArg _ (f a o))) dou_100
  have k : exists_positive_trace_ratio α *ᵥ (exists_positive_trace_ratio (pairing_condition_of_abs_det_le φ) *ᵥ y + z) = exists_positive_trace_ratio (pairing_condition_of_abs_det_le φ) *ᵥ exists_positive_trace_ratio β *ᵥ y + z := by
    rw [mulVec_add, az, mulVec_mulVec, ← matrix_transform_mul_1, e, matrix_transform_mul_1, ← mulVec_mulVec]
  obtain ⟨y', u', q⟩ := l.pt.2.le (show exists_positive_trace_ratio (pairing_condition_of_abs_det_le φ) *ᵥ exists_positive_trace_ratio β *ᵥ y + z ∈ D.analytic_sequence_of_auxiliary_hypotheses U c from ⟨k ▸ h.2 _ (l.affine_lie_morphism_of_torsion_fixed.1.mem y u), by
    rw [congrArg (_ - ·) (exists_finite_valuation_cover_2 l), add_sub_add_right_eq_sub, ← mulVec_sub]
    exact mem_residue_set_comap.1 (derivation_residue_set_le_iff.2 (fun x _ => mem_expansion_set_iff l x) mem_derivation_residue_set_top)⟩)
  rw [← representation_cast_eq] at q
  exact (real_mul_vec_injective_of_full_rank iq (add_right_cancel q)).subst (motive := (· ∈ D₁.X)) u'
theorem exists_residue_specialization {δ : transform_compatible D.n ℚ} (t : SelfAdjointLieProjection v c 𝔱 δ) : ∃ δ₁ : transform_compatible D₁.n ℚ, SelfAdjointLieProjection v D₁.y₀ h_arg_2064 δ₁ ∧ δ * pairing_condition_of_abs_det_le φ = pairing_condition_of_abs_det_le φ * δ₁ := by
  obtain ⟨ψ, h1, h2⟩ := exists_bounded_degree_map l
  obtain ⟨⟨j, eventually_eq_of_equal_invariants, hm, β, hb, ist_101, ite_101, exi_145⟩, f, ⟨k, A, e⟩, ty⟩ := t
  obtain ⟨a1, a2⟩ := intertwine_and_conjugate_hom l h2 hm f
  obtain ⟨evr_100, blm_100⟩ := intertwine_and_conjugate_hom l h2 hb fun a u => (congrArg (β *ᵥ ·) (f a u)).symm.trans (by rw [mulVec_mulVec, ist_101, one_mulVec])
  have bracket_quadratic_form_le : pairing_condition_of_abs_det_le ψ * pairing_condition_of_abs_det_le φ = 1 := by rw [← coordinate_map_mul_vec, h1]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have sc : ∀ X : transform_compatible D.n ℚ, (∀ i k, ((p ^ j : ℕ) * X i k).den = 1) → ∀ i k, ((p ^ j : ℕ) * (pairing_condition_of_abs_det_le ψ * X * pairing_condition_of_abs_det_le φ) i k).den = 1 :=
    fun X h => let ⟨A, e⟩ := projection_denominator_iff.1 h; projection_denominator_iff.2 ⟨ψ * A * φ, by rw [coordinate_map_mul_vec, coordinate_map_mul_vec, e, Matrix.mul_smul, Matrix.smul_mul]⟩
  refine ⟨_, ⟨⟨j, eventually_eq_of_equal_invariants, a2, _, blm_100, by rw [Matrix.mul_assoc, ← a1, Matrix.mul_assoc, ← Matrix.mul_assoc β, ist_101, Matrix.one_mul, bracket_quadratic_form_le],
    by rw [Matrix.mul_assoc, ← evr_100, Matrix.mul_assoc, ← Matrix.mul_assoc δ, ite_101, Matrix.one_mul, bracket_quadratic_form_le],
    fun i k => ⟨sc δ (fun i k => (exi_145 i k).1) i k, sc β (fun i k => (exi_145 k i).2) k i⟩⟩, fun a u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, f (pairing_condition_of_abs_det_le φ *ᵥ a) (l.tor.le ⟨a, u, rfl⟩).2, mulVec_mulVec, bracket_quadratic_form_le, one_mulVec],
    ⟨k, ψ * A * φ, ?_⟩, fun x r s x0 w w' => ty (not_mem_of_residue_relations φ *ᵥ x) r s (mt (injective_of_comp_etale l) x0) ?_ ?_⟩, a1⟩
  · show _ = _ • pairing_condition_of_abs_det_le _
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← show _ = _ • pairing_condition_of_abs_det_le A from e, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, bracket_quadratic_form_le]
  · rw [ad_smul_of_comm_ring, smul_mulVec] at w ⊢
    rw [← mulVec_smul (not_mem_of_residue_relations φ), ← w, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (_ • · *ᵥ x) (complex_structure_intertwine_1 l)
  · rw [← mulVec_smul, ← w', mulVec_mulVec, mulVec_mulVec, aeval_tower_eq_eval_map a1]
theorem exists_prime_le_of_derivative_det_not_mem (J : ComplexSubringIdeal) (hN : (N : ℂ) ∈ J.I) {g : transform_compatible D.n ℂ} {g₁ : transform_compatible D₁.n ℂ} {u : transform_compatible D.n ℤ} {u₁ : transform_compatible D₁.n ℤ} (e : g * not_mem_of_residue_relations φ = not_mem_of_residue_relations φ * g₁)
    (cg : ConjugatePeriodLattice N (u * φ) (φ * u₁)) {x : complex_coordinate_condition D.n ℂ} (a : x ∈ exists_uniform_bound_of_small_sq_integral U) (o : ∀ i, x i ∈ J.O) 
    (k : ∀ x₁ : complex_coordinate_condition D₁.n ℂ, (∀ i, x₁ i ∈ J.O) → not_mem_of_residue_relations φ *ᵥ x₁ = x → ∀ i, ((g₁ - not_mem_of_residue_relations u₁) *ᵥ x₁) i ∈ J.I) (i) :
    ((g - not_mem_of_residue_relations u) *ᵥ x) i ∈ J.I := by
  obtain ⟨ψ, -, h⟩ := exists_bounded_degree_map l
  have q : not_mem_of_residue_relations φ *ᵥ not_mem_of_residue_relations ψ *ᵥ x = x := linear_map_mem_of_span (V := LinearMap.eqLocus ((not_mem_of_residue_relations φ).mulVecLin ∘ₗ (not_mem_of_residue_relations ψ).mulVecLin) .id).2 (fun a u =>
    ((LT.A.matrix_lift_mul_2 φ _).trans (congrArg _ (LT.A.matrix_lift_mul_2 ψ a))).symm.trans (congrArg _ (h a u))) a
  have def_101 := J.mul_vec_mem_valuation_ring (J.matrix_entry_mem_valuation_ring ψ) o
  generalize not_mem_of_residue_relations ψ *ᵥ x = y at q def_101
  subst q
  rw [show (g - not_mem_of_residue_relations u) *ᵥ not_mem_of_residue_relations φ *ᵥ y = not_mem_of_residue_relations φ *ᵥ (g₁ - not_mem_of_residue_relations u₁) *ᵥ y - (not_mem_of_residue_relations (u * φ) - not_mem_of_residue_relations (φ * u₁)) *ᵥ y by
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, residue_transform_mul, residue_transform_mul, Matrix.sub_mul, Matrix.mul_sub, e, sub_sub_sub_cancel_right]]
  exact sub_mem (J.mul_vec_mem_ideal_1 (J.matrix_entry_mem_valuation_ring φ) (k y def_101 rfl) i) (J.mul_vec_mem_ideal (J.symplectic_similitude_restriction hN cg) def_101 i)
theorem level_action_intertwines (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (matrix_reduction_of_auxiliary_bounds : fib_100.differential_continuity_condition_35) (pc : fib_100.joint_weight_filtration) {C : D.LevelIndexedCoordinateFamily} {C₁ : D₁.LevelIndexedCoordinateFamily} {σ u u₁} (m₁ : C₁.GaloisLevelCompatibility σ D₁.y₀ D₁.y₀ u₁)
    (m : C.GaloisLevelCompatibility σ c c u) (hN : 0 < N) : ConjugatePeriodLattice N (u N * φ) (φ * u₁ N) := fun i k => by
  obtain ⟨b, A, -, e, h, h'⟩ := commute_local_parameter_pow count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds (pc D₁ D C₁ C) ((exists_finite_valuation_cover_2 l).symm.subst (motive := fib_100.CanonicalAnticommutationRelations D₁ D ⊤ (pairing_condition_of_abs_det_le φ) D₁.y₀)
    (anticommutation_of_bounded l.affine_lie_morphism_of_torsion_fixed.1 l.one.1.2.1)) m₁ m hN (a := Pi.single k 1) trivial (int_mul_vec_cast_rat φ _)
  obtain rfl := integer_matrix_map_injective (e.trans (int_mul_vec_cast_rat φ b).symm)
  have := dvd_sub (h' i) (deriv_mul_eventually φ h i)
  rwa [← Pi.sub_apply, mulVec_sub, sub_sub_sub_cancel_right, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, mulVec_single_one] at this
end

theorem identity_satisfies_polynomial_condition : ind_102 D 1 := ⟨one_mul _, fun x => by simp⟩
variable (hp : p.Prime) (b : ContainsSpecialLinear_1 D c 𝔱) (G : GeneralPosition_1 c 𝔱 d) (dp : d.Coprime p) {C : D.LevelIndexedCoordinateFamily} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
  (m : C.GaloisLevelCompatibility σ c c u)
include hp b G dp m
theorem integral_projection_criterion {E} (ce : ind_102 D E) (kl : ∀ x, weighted_integrality_condition D x ↔ E *ᵥ x = x) (sum_range_double_even_odd : ∀ i j, E i j ∈ v.V) {δ : transform_compatible D.n ℚ} (hm : SurjectiveParabolicLieEndomorphism D.L δ)
    (fx : ∀ a, centralizes_rational_vector D c a → intermediate_field_of_polynomial_hypotheses δ *ᵥ LT.A.intermediate_field_of_polynomial_hypotheses a = LT.A.intermediate_field_of_polynomial_hypotheses a) (M0 : 0 < M * d) (h : ∀ U, root_coroot_compatibility c 𝔱 U → ∃ (D₁ : IsHypersurfacePresentation) (h_arg_2064 : _)
      (φ : InvolutionPreservingRepresentation D.n D₁.n ℤ) (z : _) (δ₁ : transform_compatible D₁.n ℚ) (u₁ : transform_compatible D₁.n ℤ),
      IntegralMatrixWitness c 𝔱 U D₁ h_arg_2064 φ z ∧ δ * pairing_condition_of_abs_det_le φ = pairing_condition_of_abs_det_le φ * δ₁ ∧ ConjugatePeriodLattice (M * d * p ^ j) (u (M * d * p ^ j) * φ) (φ * u₁) ∧ characters_agree_on_domain v (M * d) j δ₁ (pairing_condition_of_abs_det_le u₁)) :
    characters_agree_on_domain v M j δ (pairing_condition_of_abs_det_le (u (M * p ^ j))) := by
  have is_compatible_lie_extension := mul_pos M0 (pow_pos hp.pos j)
  have wf := (C.wf _ _ _ _ m).2.2.2.2 _ is_compatible_lie_extension
  have hc : SurjectiveParabolicLieEndomorphism D.L (intermediate_field_of_polynomial_hypotheses δ) := Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℂ hm
  have co := is_symm_congr (cyclotomic_exponents_compatible m (M * p ^ j) _ is_compatible_lie_extension ⟨d, mul_right_comm _ _ _⟩)
  have fx' : ∀ a, (∀ y ∈ D.X, centralizes_rational_vector D y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) → intermediate_field_of_polynomial_hypotheses δ *ᵥ local_parameter a = local_parameter a := fun a r => local_parameter_of_coordinate a ▸ fx _ (r c b.1.1)
  refine ⟨(equiv_iff_entrywise_congruent hp.ne_zero).2 fun i k => ?_, fun x o r i => ?_⟩
  · have n := cast_mem_ideal_of_dvd (O := residue_factors_through_zmod p) (Dvd.intro (p ^ j) (rfl (a := M * d * p ^ j)))
    obtain ⟨w, tez_100, twm_100⟩ := mem_principal_ideal_iff.1 (exists_quartic_duplication_matrix _ b G n wf hc identity_satisfies_polynomial_condition (one_entry_mem_subring _)
      (fun a r => ⟨one_mulVec _, fx' a r⟩) (fun U r x a o _ => by
        obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
        exact exists_prime_le_of_derivative_det_not_mem l _ n (aeval_tower_eq_eval_map e) cg a o fun x₁ o₁ _ => ComplexSubringIdeal.mul_vec_mem_ideal _ (integer_matrix_image_eq_residue _ ▸ (equiv_iff_entrywise_congruent hp.ne_zero).1 s.1) o₁) i k)
    rw [mul_one, Nat.cast_mul, mul_comm _ (d : ℂ), mul_assoc (d : ℂ), mul_right_inj' (Nat.cast_ne_zero.2 (pos_of_mul_pos_right M0
      M.zero_le).ne')] at twm_100
    have := add_mem (mem_principal_ideal_iff.2 ⟨w, tez_100, twm_100⟩) (ComplexSubringIdeal.symplectic_similitude_restriction _ (cast_mem_ideal_of_dvd (Dvd.intro _ rfl)) co i k)
    rwa [← Matrix.add_apply, sub_add_sub_cancel, ← integer_matrix_image_eq_residue] at this
  have n := cast_mem_ideal_of_dvd (O := v.V.toSubring) (Dvd.intro_left (M * d) (rfl (a := M * d * p ^ j)))
  have := add_mem (ComplexSubringIdeal.mul_vec_mem_ideal _ (fun i k => ideal_cancel_coprime_factor _ rfl hp dp (exists_quartic_duplication_matrix _ b G n wf hc ce sum_range_double_even_odd
    (fun a r => ⟨(kl _).1 fun y t => complex_structure_kills_local_parameter (r y t), fx' a r⟩) (fun U r x a o q => by
      obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
      refine exists_prime_le_of_derivative_det_not_mem l _ n (aeval_tower_eq_eval_map e) cg a o fun x₁ o₁ t i => mem_principal_ideal_iff.2 ?_
      rw [← integer_matrix_image_eq_residue, ← matrix_map_sub, Nat.cast_pow]
      exact s.2 x₁ o₁ (fun y w => injective_of_comp_etale l (by
        rw [mulVec_mulVec, ← matrix_relation_combine l, ← mulVec_mulVec, t, (kl x).2 q _ (l.affine_lie_morphism_of_torsion_fixed.1.mem y w)])) i) i k)) o i)
    (ComplexSubringIdeal.mul_vec_mem_ideal _ (ComplexSubringIdeal.symplectic_similitude_restriction _ (cast_mem_ideal_of_dvd (Dvd.intro_left _ rfl)) co) o i)
  rw [← mulVec_mulVec, (kl x).1 r, ← Pi.add_apply, ← add_mulVec, sub_add_sub_cancel, mem_principal_ideal_iff, Nat.cast_pow, ← integer_matrix_image_eq_residue] at this
  exact (matrix_map_sub _ _).symm ▸ this
theorem local_congruence_of_intertwining {ω ω' : ℂ} (e : ω * ω' = 1) (h : ∀ U, root_coroot_compatibility c 𝔱 U → ∃ (D₁ : IsHypersurfacePresentation) (h_arg_2064 : _) (φ : InvolutionPreservingRepresentation D.n D₁.n ℤ) (z : _) (u₁ : transform_compatible D₁.n ℤ),
      IntegralMatrixWitness c 𝔱 U D₁ h_arg_2064 φ z ∧ ConjugatePeriodLattice p (u p * φ) (φ * u₁) ∧
      ∀ i j, v.V.valuation ((intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le u₁) - (1 + (ω - 1) • D₁.pm D₁.y₀ + (ω' - 1) • D₁.exi_101 D₁.y₀) : transform_compatible D₁.n ℂ) i j) < 1) (i k) :
    v.V.valuation ((intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u p)) - (1 + (ω - 1) • D.pm c + (ω' - 1) • D.exi_101 c)) i k) < 1 := by
  have ope_100 : ∀ {n : ℕ} (A : transform_compatible n ℤ) (X : transform_compatible n ℂ) i j, v.V.valuation ((intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le A) - X) i j) < 1 ↔ (X - not_mem_of_residue_relations A) i j ∈ (homogeneous_relation_matrix v.V).I :=
    fun A X i j => by rw [integer_matrix_image_eq_residue, Matrix.sub_apply, v.V.valuation.map_sub_swap]; rfl
  simp only [complex_structure_expansion, ope_100] at h ⊢
  have := ideal_cancel_coprime_factor (homogeneous_relation_matrix v.V) rfl hp dp (exists_quartic_duplication_matrix (homogeneous_relation_matrix v.V) b G v.lt ((C.wf _ _ _ _ m).2.2.2.2 _ hp.pos)
    (eventually_exists_algebraic_model (ad_cube_eq_neg (connectedComponentIn_subset _ _ b.1.1)) (a := Complex.I * (ω - ω') / 2) (b := 1 - (ω + ω') / 2)
      (by linear_combination e + (ω - ω') ^ 2 / 4 * Complex.I_sq)) identity_satisfies_polynomial_condition (one_entry_mem_subring _) (fun a r => ⟨one_mulVec _, by
        have : ad D.L ℂ (block_mem_lie_algebra_iff c) *ᵥ local_parameter a = 0 := complex_structure_kills_local_parameter (r c b.1.1)
        simp only [add_mulVec, smul_mulVec, one_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]⟩)
    (fun U r x a o _ => by
      obtain ⟨D₁, _, φ, _, _, l, cg, s⟩ := h U r
      have q : ad D.L ℂ (block_mem_lie_algebra_iff c) * not_mem_of_residue_relations φ = _ := complex_structure_intertwine_1 l
      refine exists_prime_le_of_derivative_det_not_mem l (homogeneous_relation_matrix v.V) v.lt ?_ cg a o fun x₁ o₁ _ => ComplexSubringIdeal.mul_vec_mem_ideal (homogeneous_relation_matrix v.V) s o₁
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, q]
      rw [← Matrix.mul_assoc (ad D.L ℂ _), q, Matrix.mul_assoc]) i k)
  rwa [mul_one] at this

omit hp b G dp m
theorem invariant_form_family_bound : even_theta_of_valuation_hypotheses := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds coordinate_bound_of_growth trace_mul_nilpotent_eq_zero partial_derivative_relations - sub rc valued_subfield_condition_holds D C c 𝔱 ⟨S⟩ b
  obtain ⟨d, d0, G⟩ := gen sp b
  obtain ⟨E, ce, kl, sum_range_double_even_odd⟩ := proj_comp_smul_add D
  have : Finite {U // root_coroot_compatibility c 𝔱 U} := (partial_derivative_relations D c 𝔱 b).2.1
  choose D₁ h_arg_2064 φ z l using fun U : {U // root_coroot_compatibility c 𝔱 U} => sub D c 𝔱 U b U.2
  choose K f k using fun U => trace_mul_nilpotent_eq_zero (D₁ U) (S.C _) _ 3 (partial_derivative_relations _ _ _ (l U).one.1.1).1 three_pos dvd_rfl
  have mk := eventually_ring_hom_forall fun U => eventually_ring_hom_mono_1 (coordinate_bound_of_growth.1 (K U) (f U)) fun p v _ h σ t => (k U σ (h σ t)).2.1
  have r := fun U => rc _ (S.C _) _ (l U).one.1
  have o : SurjectiveParabolicLieEndomorphism D.L (1 : transform_compatible D.n ℚ) ∧ ∀ a, centralizes_rational_vector D c a → intermediate_field_of_polynomial_hypotheses 1 *ᵥ LT.A.intermediate_field_of_polynomial_hypotheses a = LT.A.intermediate_field_of_polynomial_hypotheses a := ⟨fun x => by simp, fun a _ => by rw [transform_single_one, one_mulVec]⟩
  have a := valuation_condition_and (valuation_condition_and mk sum_range_double_even_odd) (valuation_condition_and (coprime_subgroup_coefficient_ring d0) (coprime_subgroup_coefficient_ring three_pos))
  refine ⟨⟨eventually_ring_hom_mono_1 (valuation_condition_and (valuation_condition_and a (eventually_ring_hom_of_prime_condition (eventually_mem_of_pos D.n d0))) (eventually_ring_hom_forall fun U => (r U).1))
      fun p v hp ⟨⟨⟨⟨mk, sum_range_double_even_odd⟩, dp, _⟩, al⟩, h⟩ M scaled_different_family σ u F m => integral_projection_criterion hp b G dp m ce kl sum_range_double_even_odd o.1 o.2 (mul_pos scaled_different_family.1 d0) fun U t => ?_,
    finite_extension_of_finite_family (ι := _ ⊕ _) (R := Sum.elim _ fun U p v => WeightFiltrationSplitting (K U) v.V p) (Sum.forall.2 ⟨fun U => (r U).2, fun U =>
      ⟨K U, f U, 1, one_pos, fun _ _ _ _ _ _ s => s⟩⟩) a fun p v hp h ⟨⟨mk, sum_range_double_even_odd⟩, dp, projection_eq_of_bracket_eq_zero⟩ M j scaled_observable_family => ?_⟩,
    finite_extension_of_finite_family (fun U => valued_subfield_condition_holds _ (S.C _) _ (l U).one.1) a fun p v hp h ⟨⟨mk, _⟩, dp, _⟩ σ u π F m e => local_congruence_of_intertwining hp b G dp m ?_ fun U t => ?_⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, level_action_intertwines (l _) count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc m₁ m (by simpa using ⟨scaled_different_family.1, d0⟩), h _ _ (exists_uniform_power_bound_1 hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (ker_mul_vec_eq_bot (l ⟨U, t⟩).affine_lie_morphism_of_torsion_fixed.2.1))) (dependent_mul scaled_different_family al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using scaled_observable_family))) d0
    have is_compatible_lie_extension := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => integral_projection_criterion hp b G dp m ce kl sum_range_double_even_odd o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      integral_projection_criterion hp b G dp m ce kl sum_range_double_even_odd ty.1.choose_spec.2.1.1 (fun _ => orthogonal_relation_expansion hp projection_eq_of_bracket_eq_zero b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, level_action_intertwines (l _) count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc m₁ m is_compatible_lie_extension, (h (.inl ⟨U, t⟩) _ j (scaled_observable_family.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨h (.inr ⟨U, t⟩), F⟩)
      obtain ⟨δ₁, t₁, e⟩ := exists_residue_specialization (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, level_action_intertwines (l _) count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc m₁ m is_compatible_lie_extension, (h (.inl ⟨U, t⟩) _ j (scaled_observable_family.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, level_action_intertwines (l _) count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
