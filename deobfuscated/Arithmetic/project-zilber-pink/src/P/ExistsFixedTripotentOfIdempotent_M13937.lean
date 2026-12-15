import P.FgAdjoinAndIsTranscendenceBasis_M03104
import P.ExistsRingMapsWithNilpotentImages_M22643

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.power_series_evaluation_condition
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open growth_subalgebra.binary_lie_comparison_property (exists_uniform_fixed_space_bounds exi_103)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over permutation_support_condition pairing_condition_of_abs_det_le)
variable {p : ℕ} (v : integral_matrix_polynomial_bound.PadicComplexValuation p)
theorem cartier_operator_inverse {z : ℤ} (c : IsCoprime z p) : ∃ w ∈ v.V, w * z = 1 := by
  obtain ⟨r, s, t⟩ := c.map (Int.castRingHom v.V)
  obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
    v.lt.ne (by simpa using (v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
  exact ⟨w, w.2, by simpa using congrArg v.V.subtype q⟩
theorem exists_fixed_tripotent_of_idempotent {w : ℂ} (h : w ∈ v.V) : w * p ≠ 1 := fun q => by
  have := congrArg v.V.valuation q
  rw [map_mul, map_one] at this
  exact ((mul_le_of_le_one_left' ((v.V.valuation_le_one_iff w).2 h)).trans_lt v.lt).ne this
theorem mem_of_ramification_not_dvd {x : ℚ} (h : (x : ℂ) ∈ v.V) : ¬ p ∣ x.den := fun ⟨r, e⟩ => by
  obtain ⟨w, m, q⟩ := cartier_operator_inverse v (z := x.num) (Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.coprime_dvd_right ⟨r, e⟩ x.reduced))
  have : (x.num : ℂ) = x * (p * r) := by
    have := x.mul_den_eq_num
    rw [e] at this
    exact_mod_cast this.symm
  exact exists_fixed_tripotent_of_idempotent v (mul_mem (mul_mem m h) (natCast_mem _ r)) (by rw [← q, this]; ring)
theorem eventually_one_le_weighted_norm_sq {F : Type} [Field F] (f : F →+* ℂ) (d : ℕ) (c : d.Coprime p) : IsUnit (d : (v.V.comap f).toSubring) := by
  obtain ⟨w, m, q⟩ := cartier_operator_inverse v (Nat.isCoprime_iff_coprime.2 c)
  rw [Int.cast_natCast, ← map_natCast f] at q
  exact IsUnit.of_mul_eq_one ⟨(d : F)⁻¹, show f _ ∈ v.V by rwa [map_inv₀, inv_eq_of_mul_eq_one_left q]⟩
    (Subtype.ext (by simpa using mul_inv_cancel₀ (a := (d : F)) fun z => by simp [z] at q))
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {α α' β : transform_compatible D.n ℚ} {d j N : ℕ}
theorem scaled_matrix_mem_generated_algebra (h : WeightedPullbackData D D d α) : GeneratedFunctionAlgebra v.V ((d : ℂ) • intermediate_field_of_polynomial_hypotheses α) := fun a b => by
  obtain ⟨Z, z⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
  have z' : (Z a b : ℂ) = d * α a b := by exact_mod_cast (congrFun₂ z a b : (Z a b : ℚ) = d * α a b)
  exact (z' ▸ intCast_mem v.V (Z a b) : (d : ℂ) * α a b ∈ v.V)
theorem generated_function_algebra_of_intertwining : int_102 D p α → GeneratedFunctionAlgebra v.V (intermediate_field_of_polynomial_hypotheses α) := fun ⟨d, c, h⟩ => by
  obtain ⟨w, m, q⟩ := cartier_operator_inverse v (Nat.isCoprime_iff_coprime.2 c)
  have := (scaled_matrix_mem_generated_algebra v h).smul m
  rwa [smul_smul, ← Int.cast_natCast, q, one_smul] at this
theorem intertwining_inv : int_102 D p α → int_102 D p α⁻¹ := fun ⟨d, c, h⟩ => ⟨d, c, exists_left_inverse_pullback h⟩
theorem projection_mul_vec_2 : int_102 D p α → int_102 D p β → int_102 D p (α * β) := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.mul_left c', weighted_pullback_comp h h'⟩
theorem intertwining_of_level_element {γ} (h : γ ∈ D.norm_kronecker_eq_mul N) : int_102 D p (inv_height_bound_iff_mul_mem γ) := ⟨1, Nat.coprime_one_left p, exists_intertwining_congruence_element h⟩
variable [Fact p.Prime]
theorem ad_sq_sub_two_i_smul_ad_eq_zero (j : ℕ) : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)
theorem exists_coprime_multiplier (h : WeightedPullbackData D D d α) (k : skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3) (u : GeneratedFunctionAlgebra v.V (((p ^ j : ℕ) : ℂ) • intermediate_field_of_polynomial_hypotheses α)) (u' : GeneratedFunctionAlgebra v.V (((p ^ j : ℕ) : ℂ) • intermediate_field_of_polynomial_hypotheses α⁻¹)) :
    WeightedPullbackData D D (p ^ j) α := by
  have t : ∀ α : transform_compatible D.n ℚ, (∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α)) → GeneratedFunctionAlgebra v.V (((p ^ j : ℕ) : ℂ) • intermediate_field_of_polynomial_hypotheses α) → ∃ A, pairing_condition_of_abs_det_le A = ((p ^ j : ℕ) : ℚ) • α := fun α i u =>
    is_integral_adjoin_iff_monic_eval_eq_zero.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · exact mem_of_ramification_not_dvd v (by simpa using u a b) (z ▸ ld)
      · refine not_dvd_den_of_padic_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
        rw [Rat.cast_mul, Rat.cast_natCast, norm_mul]
        exact mul_le_one₀ (padic_inv_norm_le_of_dvd _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, a, b, c, -⟩ := weighted_pullback_self_iff.1 h
  exact weighted_pullback_self_iff.2 ⟨pow_pos prod_vars_is_homogeneous.pos _, a, b, c, t _ (fun _ => cartier_operator_and_inv k) u, t _ (fun q => inv_skew_adjoint_eq (p := p) h ▸ unit_condition_iff_cartier.1 k.2.2 q) u'⟩

variable (e : RationalMatrixAlgebraConditions D 𝒞 p)
abbrev differential_subsystem_condition : e.W →+* ℂ := e.w.V.subtype.comp e.ι
def fixed_subfield : Subfield ℂ := e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)
variable {e} {g g' : transform_compatible e.s.N ℂ} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {S : Matrix (Fin D.n) (Fin e.s.N) e.W}
theorem configuration_permutation_compatibility (h : WeightedPullbackData D D d α) (o : permutation_support_condition e.w D α) : permutation_support_condition e.w D α⁻¹ := fun x c => by
  have := o _ (complex_structure_mul_vec_eq_zero (exists_left_inverse_pullback h) c)
  rwa [mulVec_mulVec, pullback_factor_mul_inv h, one_mulVec, Iff.comm] at this
theorem generated_algebra_of_weighted_family {a b : Type} (x : Matrix a b e.W) : GeneratedFunctionAlgebra e.w.V (bounded_weighted_family_estimate e x) := fun _ _ => (e.ι _).2
theorem eq_of_weighted_matrix_eq {a b : Type} {x y : Matrix a b e.W} (h : bounded_weighted_family_estimate e x = bounded_weighted_family_estimate e y) : x = y :=
  Matrix.ext fun i j => loc_embedding_injective _ (Subtype.ext (congrFun₂ h i j))
theorem weighted_estimate_one : bounded_weighted_family_estimate e (1 : valuation_polynomial_data_1 e) = 1 := map_one (differential_subsystem_condition e).mapMatrix
theorem weighted_map_pow (x : valuation_polynomial_data_1 e) (j : ℕ) : bounded_weighted_family_estimate e (x ^ j) = bounded_weighted_family_estimate e x ^ j := map_pow (differential_subsystem_condition e).mapMatrix x j
theorem map_diagonal (x : Fin e.s.N → e.W) : bounded_weighted_family_estimate e (diagonal x) = diagonal fun i => differential_subsystem_condition e (x i) := diagonal_map (map_zero (differential_subsystem_condition e))
theorem weighted_family_prime_smul {a b : Type} (x : Matrix a b e.W) (j : ℕ) : bounded_weighted_family_estimate e ((p : e.W) ^ j • x) = (p : ℂ) ^ j • bounded_weighted_family_estimate e x := Matrix.ext fun _ _ =>
  (map_mul (differential_subsystem_condition e) _ _).trans (by rw [map_pow, map_natCast]; rfl)
theorem anticommutation_relations_of_unit {b : Type} {E : Matrix _ b ℂ} {k : valuation_polynomial_data_1 e} (u : IsUnit k) : CanonicalAnticommutationRelations e.w.V E (bounded_weighted_family_estimate e k * E) := anticommutation_of_unit_mul (f := differential_subsystem_condition e) (fun _ => (e.ι _).2) u
theorem toW (h : ∀ i j, g i j ∈ fixed_subfield e) (u : GeneratedFunctionAlgebra e.w.V g) : ∃ G : valuation_polynomial_data_1 e, bounded_weighted_family_estimate e G = g ∧ G.map e.valuation_ring_endomorphism = G :=
  ⟨of fun i j => ⟨⟨g i j, (h i j).1⟩, u i j⟩, rfl, Matrix.ext fun i j => Subtype.ext (Subtype.ext ((e.hK.1 _).trans (h i j).2))⟩
theorem padic_subfield_transport {Γ Γ' : valuation_polynomial_data_1 e} (h : L.SurjectiveParabolicLieEndomorphism e.H.L g) (i : g * g' = 1) (s : g ∈ growth_subalgebra.HomogeneousMonomialCircuit e.H ℂ (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ)) (a : bounded_weighted_family_estimate e Γ = (p : ℂ) ^ N • g)
    (b : bounded_weighted_family_estimate e Γ' = (p : ℂ) ^ N • g') : bounded_lattice_pairs_of_mem p e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) N Γ := by
  refine ⟨fun x => eq_of_weighted_matrix_eq ?_, ⟨Γ', eq_of_weighted_matrix_eq ?_⟩, fun i j z => by_contra fun c => z (loc_embedding_injective _ (Subtype.ext ?_))⟩
  · have k : ∀ x, bounded_weighted_family_estimate e (ad e.H.L _ x) = _ := fun x => (map_matrix_ad (differential_subsystem_condition e) x).symm
    rw [weighted_family_prime_smul, action_mul_apply, action_mul_apply, k, k, ← map_mul_vec_comp_eq_comp_mul_vec, show Γ.map (differential_subsystem_condition e) = _ from a, a, smul_mulVec, L.ad_smul_of_comm_ring, smul_mul_assoc, h,
      smul_mul_assoc, mul_smul_comm]
  · rw [action_mul_apply, a, b, weighted_family_prime_smul, weighted_estimate_one, smul_mul_smul_comm, i, ← pow_add, two_mul]
  · exact (congrFun₂ a i j).trans (by rw [Matrix.smul_apply, s i j c, smul_zero, map_zero]; rfl)
theorem diagonal_exponent_le_add_one {u u'} {a b : Fin e.s.N → ℕ} (h : GeneratedFunctionAlgebra e.w.V ((p : ℂ) • g))
    (k : g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u * diagonal fun i => (p : e.W) ^ a i) = bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u' * diagonal fun i => (p : e.W) ^ b i)) (i) :
    a i ≤ b i + 1 := not_lt.1 fun l => by
  obtain ⟨r, q⟩ := Nat.exists_eq_add_of_lt l
  have := congrFun₂ k i i
  simp only [exists_uniform_fixed_space_bounds, diagonal_mul_diagonal, map_diagonal, mul_diagonal, diagonal_apply_eq, map_mul, map_pow, map_natCast, q] at this
  have z := congrArg (differential_subsystem_condition e) (exi_103 u' (e.H.wt i)).mul_inv
  rw [map_mul, map_one] at z
  refine exists_fixed_tripotent_of_idempotent e.w (mul_mem (mul_mem (h i i) (e.ι (exi_103 u (e.H.wt i) * (exi_103 u' (e.H.wt i))⁻¹.1)).2) (pow_mem (natCast_mem _ p) r))
    (mul_left_cancel₀ (ad_sq_sub_two_i_smul_ad_eq_zero (p := p) (b i)) ?_)
  change _ * (p * g i i * differential_subsystem_condition e _ * _ * _) = _
  rw [map_mul]
  linear_combination differential_subsystem_condition e (exi_103 u' (e.H.wt i))⁻¹.1 * this + p ^ b i * z
theorem conjugate_projection_mem_algebra (w : comm_ring_condition p e.W) (eventually_eq_of_equal_invariants : 0 < j) (i : g' * g = 1) {ν} (b : ∀ i, |e.H.wt i ⬝ᵥ ν| ≤ 1) (u)
    (h : GeneratedFunctionAlgebra e.w.V (g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u * bounded_bilinear_relation_complexity p e.H ν e.W) ^ j * g')) : GeneratedFunctionAlgebra e.w.V (g * IsScaledOrthogonalProjection ℂ e.H ν 1 * g') := by
  rw [← weighted_map_pow, exists_uniform_fixed_space_bounds, bounded_bilinear_relation_complexity, diagonal_mul_diagonal, diagonal_pow, map_diagonal] at h
  refine proj (u := h) i (fun _ => (e.ι _).2) _ fun i k a a' => ?_
  have := abs_le.1 (b k)
  obtain ⟨c, q⟩ := (is_unit_of_congruent w.2 ((exi_103 u (e.H.wt i)).isUnit.pow j).neg (b := (exi_103 u (e.H.wt k) * p ^ (1 - e.H.wt k ⬝ᵥ ν).toNat) ^ j -
    exi_103 u (e.H.wt i) ^ j) (by
      rw [sub_neg_eq_add, sub_add_cancel]
      exact dvd_pow ((dvd_pow_self _ (by omega)).mul_left _) eventually_eq_of_equal_invariants.ne')).exists_left_inv
  exact ⟨differential_subsystem_condition e c, (e.ι c).2, by
    change _ * (differential_subsystem_condition e _ - differential_subsystem_condition e _) = 1
    rw [← map_sub, ← map_mul, ← map_one (differential_subsystem_condition e), ← q]; simp [a]⟩

variable (F S) in
def valuation_matrix_aeval (α : transform_compatible D.n ℚ) : transform_compatible e.s.N ℂ := bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α * bounded_weighted_family_estimate e S
theorem pullback_mem_generated_algebra (h : WeightedPullbackData D D d α) : GeneratedFunctionAlgebra e.w.V ((d : ℂ) • valuation_matrix_aeval F S α) := by
  rw [valuation_matrix_aeval, ← Matrix.smul_mul, ← Matrix.mul_smul]; exact ((generated_algebra_of_weighted_family F).mul (scaled_matrix_mem_generated_algebra _ h)).mul (generated_algebra_of_weighted_family S)
variable (hS : F * S = 1 ∧ ∀ d α, WeightedPullbackData D D d α → Commute (intermediate_field_of_polynomial_hypotheses α) (bounded_weighted_family_estimate e (S * F)))
include hS
theorem exists_local_analytic_test : bounded_weighted_family_estimate e F * bounded_weighted_family_estimate e S = 1 := by rw [← action_mul_apply, hS.1, weighted_estimate_one]
theorem weighted_family_mul_right_cancel (h : g * bounded_weighted_family_estimate e F = g' * bounded_weighted_family_estimate e F) : g = g' := by
  simpa only [Matrix.mul_assoc, exists_local_analytic_test hS, mul_one] using congrArg (· * bounded_weighted_family_estimate e S) h
theorem map_legendre_cubic (h : WeightedPullbackData D D d α) : valuation_matrix_aeval F S α * bounded_weighted_family_estimate e F = bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α := by
  rw [valuation_matrix_aeval, Matrix.mul_assoc, Matrix.mul_assoc, ← action_mul_apply, hS.2 d α h, action_mul_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, exists_local_analytic_test hS, Matrix.one_mul]
theorem valuation_matrix_mul_1 (h : WeightedPullbackData D D d α) : valuation_matrix_aeval F S α * valuation_matrix_aeval F S β = valuation_matrix_aeval F S (α * β) := by
  rw [valuation_matrix_aeval.eq_1 F S β, ← Matrix.mul_assoc, ← Matrix.mul_assoc, map_legendre_cubic hS h, valuation_matrix_aeval, matrix_lift_mul_2, Matrix.mul_assoc _ (intermediate_field_of_polynomial_hypotheses α)]
theorem matrix_aeval_mul_inv (h : WeightedPullbackData D D d α) : valuation_matrix_aeval F S α * valuation_matrix_aeval F S α⁻¹ = 1 := by rw [valuation_matrix_mul_1 hS h, mul_inv_eq_one_of_weighted_pullback h, valuation_matrix_aeval, transform_single_one, Matrix.mul_one, exists_local_analytic_test hS]
variable (f : SplitInvariantFrame e F)
include f
theorem valuation_matrix_parabolic (h : WeightedPullbackData D D d α) : L.SurjectiveParabolicLieEndomorphism e.H.L (valuation_matrix_aeval F S α) := fun x => weighted_family_mul_right_cancel hS (by
  have k : ∀ z, intermediate_field_of_polynomial_hypotheses α * ad D.L ℂ z = ad D.L ℂ (intermediate_field_of_polynomial_hypotheses α *ᵥ z) * intermediate_field_of_polynomial_hypotheses α := B.map_ad_intertwining (Rat.castHom ℂ) h.2.1.1
  have r := f.fr.1.2.1
  rw [← e.hH.2.1] at r
  rw [← one_mulVec x, ← exists_local_analytic_test hS, ← mulVec_mulVec, mulVec_mulVec _ (valuation_matrix_aeval F S α), Matrix.mul_assoc, ← r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (valuation_matrix_aeval F S α),
    map_legendre_cubic hS h, Matrix.mul_assoc, k, ← Matrix.mul_assoc, r, mulVec_mulVec _ (bounded_weighted_family_estimate e F), Matrix.mul_assoc])
theorem aeval_entry_mem_fixed_subfield (h : WeightedPullbackData D D d α) (i j) : valuation_matrix_aeval F S α i j ∈ fixed_subfield e := by
  have a : (bounded_weighted_family_estimate e F).map e.v.σ.toRingHom = bounded_weighted_family_estimate e F := by
    conv_rhs => rw [← f.fr.2.1]
    exact Matrix.ext fun i j => (e.hK.1 (F i j).1).symm
  have b : (intermediate_field_of_polynomial_hypotheses α).map e.v.σ.toRingHom = intermediate_field_of_polynomial_hypotheses α := Matrix.ext fun _ _ => map_ratCast e.v.σ.toRingHom _
  refine ⟨show _ ∈ e.K from ?_, congrFun₂ (weighted_family_mul_right_cancel (g := (valuation_matrix_aeval F S α).map e.v.σ.toRingHom) (g' := valuation_matrix_aeval F S α) hS ?_) i j⟩
  · simp only [valuation_matrix_aeval, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (F i l).1.2 (SubfieldClass.ratCast_mem _ (α l k))) (S k j).1.2
  conv_lhs => rw [← a, ← Matrix.map_mul, map_legendre_cubic hS h, Matrix.map_mul, a, b, ← map_legendre_cubic hS h]
theorem det_linear_evaluations_eq_det_mul_det : ∃ u, (exists_uniform_fixed_space_bounds e.H u).map e.valuation_ring_endomorphism = exists_uniform_fixed_space_bounds e.H u ∧ (p : ℂ) • (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses e.δ) = bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u * bounded_bilinear_relation_complexity p e.H e.μ e.W) * bounded_weighted_family_estimate e F := by
  obtain ⟨-, ν, t, ⟨ht, st⟩, l, v⟩ := f.ty1 1 1 ⟨0, ⟨⟨0, orbit_approximation_even_scale⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩, fun x i l n u v => by
    rw [L.ad_zero_2, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
    rw [transform_single_one, one_mulVec] at v
    rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, weighted_pullback_self (pow_pos prod_vars_is_homogeneous.pos _), zero_mem _,
    fun x _ => by rw [L.ad_zero_2, zero_mulVec]⟩
  obtain ⟨τ, t', ⟨ht', -⟩, ⟨-, -, k, -⟩, v'⟩ := f.ty2 1 (-ν) fun i => by rw [dotProduct_neg, abs_neg]; exact l i
  obtain ⟨u, -, rfl⟩ := growth_subalgebra.binary_lie_comparison_property.mem_coordinate_space_iff.1 ht
  obtain ⟨u', -, rfl⟩ := growth_subalgebra.binary_lie_comparison_property.mem_coordinate_space_iff.1 ht'
  rw [pow_one] at k
  rw [one_mul, action_mul_apply] at v
  rw [matrix_lift_mul_2, ← Matrix.mul_assoc, ← map_legendre_cubic hS k, Matrix.mul_assoc, ← Matrix.mul_smul, v, ← Matrix.mul_assoc, action_mul_apply _ F] at v'
  have e1 := weighted_family_mul_right_cancel hS v'
  have e2 := congrArg (valuation_matrix_aeval F S τ⁻¹ * ·) e1.symm
  simp only [← mul_assoc, mul_eq_one_comm.1 (matrix_aeval_mul_inv hS k), one_mul] at e2
  have : integral_exponent_matrix p e.H e.μ 1 ν e.W = (p : e.W) ^ 1 • bounded_bilinear_relation_complexity p e.H e.μ e.W := by
    rw [bounded_bilinear_relation_complexity, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => (congrArg _ ?_).trans (pow_add _ _ _))
    have a := diagonal_exponent_le_add_one (pullback_mem_generated_algebra k) e1 i
    have b := diagonal_exponent_le_add_one (pullback_mem_generated_algebra (exists_left_inverse_pullback k)) e2 i
    have := abs_le.1 (l i)
    have := abs_le.1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit i)
    simp only [dotProduct_add, dotProduct_neg, Nat.cast_one, one_smul] at a b ⊢
    omega
  rw [this, mul_smul_comm, weighted_family_prime_smul, Matrix.smul_mul, two_mul, pow_add, mul_smul, pow_one, pow_one] at v
  exact ⟨u, st, smul_right_injective _ (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero) v⟩
theorem quotient_mem_algebra {d'} (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d' α') (o : permutation_support_condition e.w D α) (o' : permutation_support_condition e.w D α')
    (r : CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α) (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α')) : GeneratedFunctionAlgebra e.w.V (intermediate_field_of_polynomial_hypotheses (α' * α⁻¹)) := by
  obtain ⟨k, -, u, -, -, r⟩ := r.mul (intermediate_field_of_polynomial_hypotheses α⁻¹)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_lift_mul_2, pullback_factor_mul_inv h, Matrix.mul_one] at r
  rw [← mul_one (intermediate_field_of_polynomial_hypotheses _), ← add_sub_cancel (bounded_weighted_family_estimate e (S * F)) 1, mul_add, hS.2 _ _ (weighted_pullback_comp h' (exists_left_inverse_pullback h))]
  refine .add ?_ fun a b => (permutation_support_mul (exists_left_inverse_pullback h) o' (configuration_permutation_compatibility h o) (fun i => (1 - bounded_weighted_family_estimate e (S * F)) i b) ((f.fr.1.2.2.1 _).1
    (funext fun i => ?_))).1 (fun i => exists_bounded_weight_map.fg_adjoin_and_is_transcendence_basis (generated_algebra_of_weighted_family _) i b) a
  · rw [action_mul_apply, Matrix.mul_assoc, r]; exact (generated_algebra_of_weighted_family S).mul (u.mul (generated_algebra_of_weighted_family F))
  · change (bounded_weighted_family_estimate e F * (1 - bounded_weighted_family_estimate e (S * F) : transform_compatible D.n ℂ) : OrthogonalTripotentDecomposition e) i b = 0
    rw [Matrix.mul_sub, action_mul_apply, ← Matrix.mul_assoc, exists_local_analytic_test hS, Matrix.one_mul, Matrix.mul_one, sub_self]; rfl
theorem inj {d'} (h3 : 3 < p) (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d' α') (o : permutation_support_condition e.w D α) (o' : permutation_support_condition e.w D α') (k : skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3)
    (k' : skew_adjoint_of_hermitian_contraction p α' ∈ exists_subgroup_matrix_decomposition D p 3) (r : CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α) (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α')) : ∃ γ ∈ D.norm_kronecker_eq_mul 3, α' = inv_height_bound_iff_mul_mem γ * α := by
  have q : skew_adjoint_of_hermitian_contraction p (α' * α⁻¹) ∈ exists_subgroup_matrix_decomposition D p 3 := by rw [local_matrix_map_mul, ← inv_skew_adjoint_eq h]; exact mul_mem_matrix_set k' (inv_mem_matrix_set h3 k)
  obtain ⟨γ, m, z⟩ := exists_witness_of_equiv_pullbacks (exists_coprime_multiplier e.w (j := 0) (weighted_pullback_comp h' (exists_left_inverse_pullback h)) q (by simpa using quotient_mem_algebra hS f h h' o o' r) (by
    rw [inv_eq_right_inv (growth_subalgebra.binary_lie_comparison_property.mul_reverse_mul_eq_one (mul_inv_eq_one_of_weighted_pullback h') (inv_mul_of_weighted_pullback h))]
    simpa using quotient_mem_algebra hS f h' h o' o r.symm)) (by simp) three_pos (curve_point_vanishing_of_fiber_hypotheses h3) q
  exact ⟨γ, m, by rw [← z, mul_assoc, inv_mul_of_weighted_pullback h, mul_one]⟩
theorem exists_column_choice_for_det_product (w : comm_ring_condition p e.W) (K : ∀ A A' : transform_compatible e.s.N (fixed_subfield e), L.SurjectiveParabolicLieEndomorphism e.H.L A → A * A' = 1 →
      GeneratedFunctionAlgebra (e.w.V.comap (fixed_subfield e).subtype) (A * IsScaledOrthogonalProjection _ e.H e.μ 1 * A') → GeneratedFunctionAlgebra (e.w.V.comap (fixed_subfield e).subtype) (A * IsScaledOrthogonalProjection _ e.H (-e.μ) 1 * A') →
      ∃ m m', L.SurjectiveParabolicLieEndomorphism e.H.L m' ∧ m' * m = 1 ∧ m' ∈ growth_subalgebra.HomogeneousMonomialCircuit e.H _ (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) ∧ GeneratedFunctionAlgebra (e.w.V.comap (fixed_subfield e).subtype) (A * m) ∧
        GeneratedFunctionAlgebra (e.w.V.comap (fixed_subfield e).subtype) (m' * A')) (h : WeightedPullbackData D D d α) (h1 : WeightedPullbackData D D (p ^ N) (α * (e.δ ^ N)⁻¹)) (eventually_eq_of_equal_invariants : 0 < j)
    (h2 : WeightedPullbackData D D (p ^ j) (α * e.δ ^ j * α⁻¹)) : ∃ Γ, bounded_lattice_pairs_of_mem p e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) N Γ ∧ Γ.map e.valuation_ring_endomorphism = Γ ∧
      CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e (Γ * bounded_bilinear_relation_complexity p e.H e.μ e.W ^ N) * bounded_weighted_family_estimate e F) ((p : ℂ) ^ (2 * N) • (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α)) := by
  obtain ⟨u, exists_injective_matrix_extension, dl⟩ := det_linear_evaluations_eq_det_mul_det hS f
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ j, (p : ℂ) ^ j • (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses (e.δ ^ j)) = bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u * bounded_bilinear_relation_complexity p e.H e.μ e.W) ^ j * bounded_weighted_family_estimate e F := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, pow_succ e.δ, matrix_lift_mul_2, ← Matrix.mul_assoc, ← Matrix.smul_mul, ih, Matrix.mul_assoc,
        ← Matrix.mul_smul, dl, pow_succ, Matrix.mul_assoc]
  have h_loc_18960 := (exists_weighted_pullback_of_prime_power f.del.1 f.del.2 N).1
  have indexed_univariate_polynomial : bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u⁻¹ * bounded_bilinear_relation_complexity p e.H (-e.μ) e.W) ^ j * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u * bounded_bilinear_relation_complexity p e.H e.μ e.W) ^ j = (p : ℂ) ^ (j + j) • 1 := by
    rw [← weighted_map_pow, ← weighted_map_pow, ← action_mul_apply, ← weighted_estimate_one, ← weighted_family_prime_smul, smul_one_eq_diagonal]
    simp only [exists_uniform_fixed_space_bounds, bounded_bilinear_relation_complexity, diagonal_mul_diagonal, diagonal_pow]
    refine congrArg (bounded_weighted_family_estimate e ∘ diagonal) (funext fun i => ?_)
    have := abs_le.1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit i)
    rw [Pi.pow_apply, Pi.pow_apply, ← mul_pow, mul_mul_mul_comm, ← Units.val_mul, ← growth_subalgebra.binary_lie_comparison_property.unit_pairing_mul_left, inv_mul_cancel, ← pow_add, dotProduct_neg,
      show (1 - -(e.H.wt i ⬝ᵥ e.μ)).toNat + (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 2 by omega, ← two_mul, pow_mul]
    simp [exi_103]
  obtain ⟨β, rfl⟩ : ∃ β, α = β * e.δ ^ N := ⟨_, by rw [mul_assoc α, inv_mul_of_weighted_pullback h_loc_18960, mul_one]⟩
  rw [mul_assoc, mul_inv_eq_one_of_weighted_pullback h_loc_18960, mul_one] at h1
  have r := matrix_aeval_mul_inv hS h1
  have l := mul_eq_one_comm.1 r
  have mixed_anticommutator_eq_scaled_delta : valuation_matrix_aeval F S β * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u * bounded_bilinear_relation_complexity p e.H e.μ e.W) ^ j * valuation_matrix_aeval F S β⁻¹ = (p : ℂ) ^ j • valuation_matrix_aeval F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹) := by
    rw [valuation_matrix_aeval.eq_1 F S β⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e F), ← exists_uniform_valuation_bound_of_is_algebraic, Matrix.mul_smul, ← Matrix.mul_assoc,
      map_legendre_cubic hS h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_rev, mul_assoc β, pow_mul_comm, ← mul_assoc, mul_assoc β, mul_assoc (e.δ ^ j),
      mul_inv_eq_one_of_weighted_pullback h_loc_18960, mul_one, valuation_matrix_aeval, matrix_lift_mul_2, matrix_lift_mul_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have y2 : valuation_matrix_aeval F S β * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H u⁻¹ * bounded_bilinear_relation_complexity p e.H (-e.μ) e.W) ^ j * valuation_matrix_aeval F S β⁻¹ = (p : ℂ) ^ j • valuation_matrix_aeval F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹)⁻¹ :=
    smul_right_injective _ (ad_sq_sub_two_i_smul_ad_eq_zero (p := p) j) (by
      dsimp only
      rw [← mul_one (_ * _ * _), ← matrix_aeval_mul_inv hS h2, ← mul_smul_comm, ← smul_mul_assoc, ← mixed_anticommutator_eq_scaled_delta, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (valuation_matrix_aeval F S β),
        l, mul_one, mul_assoc (valuation_matrix_aeval F S β), indexed_univariate_polynomial, mul_smul_comm, mul_one, smul_mul_assoc, r, smul_mul_assoc, one_mul, pow_add, mul_smul])
  have ist_101 := conjugate_projection_mem_algebra w eventually_eq_of_equal_invariants l (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) u (mixed_anticommutator_eq_scaled_delta ▸ Nat.cast_pow (α := ℂ) p j ▸ pullback_mem_generated_algebra h2)
  have ite_101 := conjugate_projection_mem_algebra w eventually_eq_of_equal_invariants l (fun i => by rw [dotProduct_neg, abs_neg]; exact functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit i) u⁻¹ (y2 ▸ Nat.cast_pow (α := ℂ) p j ▸ pullback_mem_generated_algebra (exists_left_inverse_pullback h2))
  have a1 := Nat.cast_pow (α := ℂ) p N ▸ pullback_mem_generated_algebra (F := F) (S := S) h1
  have a2 := Nat.cast_pow (α := ℂ) p N ▸ pullback_mem_generated_algebra (F := F) (S := S) (exists_left_inverse_pullback h1)
  have hm := valuation_matrix_parabolic hS f h1
  rw [matrix_lift_mul_2, ← Matrix.mul_assoc, ← map_legendre_cubic hS h1, Matrix.mul_assoc, two_mul, pow_add, mul_smul, ← Matrix.mul_smul, exists_uniform_valuation_bound_of_is_algebraic]
  let s := (fixed_subfield e).subtype.mapMatrix (m := Fin e.s.N)
  obtain ⟨A, a⟩ : ∃ A, s A = valuation_matrix_aeval F S β := ⟨of fun i j => ⟨_, aeval_entry_mem_fixed_subfield hS f h1 i j⟩, rfl⟩
  obtain ⟨A', a'⟩ : ∃ A, s A = valuation_matrix_aeval F S β⁻¹ := ⟨of fun i j => ⟨_, aeval_entry_mem_fixed_subfield hS f (exists_left_inverse_pullback h1) i j⟩, rfl⟩
  have pm : ∀ ν, IsScaledOrthogonalProjection ℂ e.H ν 1 = s (IsScaledOrthogonalProjection _ e.H ν 1) := fun ν => ((diagonal_map (map_zero _)).trans (by simp [IsScaledOrthogonalProjection, apply_ite])).symm
  rw [← a] at r l ist_101 ite_101 a1 hm ⊢
  rw [← a'] at r l ist_101 ite_101 a2
  rw [pm, ← map_mul, ← map_mul] at ist_101 ite_101
  obtain ⟨m, m', evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := K A A' (parabolic_automorphism_of_map_1 (fixed_subfield e).subtype.injective hm)
    (Matrix.map_injective (fixed_subfield e).subtype.injective (show s _ = s _ by rw [map_mul, r, map_one])) ist_101 ite_101
  replace blm_100 : s m' * s m = 1 := by rw [← map_mul, blm_100, map_one]
  replace par_102 : GeneratedFunctionAlgebra e.w.V (s A * s m) := map_mul s A m ▸ par_102
  replace auxiliary_height_bound : GeneratedFunctionAlgebra e.w.V (s m' * s A') := map_mul s m' A' ▸ auxiliary_height_bound
  have fx : ∀ m i j, ((p : ℂ) ^ N • s m) i j ∈ fixed_subfield e := fun m i j => mul_mem (pow_mem (natCast_mem _ p) N) (m i j).2
  obtain ⟨Γ, c1, c2⟩ := toW (fx m') (by have := auxiliary_height_bound.mul a1; rwa [mul_smul_comm, mul_assoc, l, mul_one] at this)
  obtain ⟨Γ', curve_point_vanishing_of_fiber_hypotheses, -⟩ := toW (fx m) (by have := a2.mul par_102; rwa [smul_mul_assoc, ← mul_assoc, l, one_mul] at this)
  have sum_vanishes_iff_on_uniqueness_sets : exists_uniform_fixed_space_bounds e.H u ^ N = exists_uniform_fixed_space_bounds e.H (u ^ N) := N.rec (by simp [growth_subalgebra.binary_lie_comparison_property.germ_map_one]) fun N ih => by rw [pow_succ, pow_succ, ih, growth_subalgebra.binary_lie_comparison_property.germ_map_mul_1]
  refine ⟨Γ * exists_uniform_fixed_space_bounds e.H (u ^ N), padic_subfield_transport (Γ' := exists_uniform_fixed_space_bounds e.H (u ^ N)⁻¹ * Γ') ((growth_subalgebra.map_parabolic_lie_automorphism _ evr_100).mul (growth_subalgebra.map_parabolic_lie_automorphism (differential_subsystem_condition e) (growth_subalgebra.binary_lie_comparison_property.torus_action_is_parabolic (u ^ N))))
    (growth_subalgebra.binary_lie_comparison_property.mul_reverse_mul_eq_one blm_100 ((action_mul_apply _ _).symm.trans (by rw [growth_subalgebra.binary_lie_comparison_property.germ_inverse_identities, weighted_estimate_one]))) (growth_subalgebra.mul_mem_homogeneous_circuit (fun i j c => ?_) (fun i j c => ?_) (growth_subalgebra.binary_lie_comparison_property.presentation_add_mem _))
    (by rw [action_mul_apply, c1, smul_mul_assoc]; rfl) (by rw [action_mul_apply, curve_point_vanishing_of_fiber_hypotheses, mul_smul_comm]), ?_, _, _, par_102, auxiliary_height_bound, ?_, ?_⟩
  · exact (congrArg (fixed_subfield e).subtype (def_100 i j c)).trans (map_zero _)
  · exact (congrArg (differential_subsystem_condition e) (growth_subalgebra.diagonal_mem_of_zero_mem (zero_mem _) _ i j c)).trans (map_zero _)
  · rw [Matrix.map_mul, c2, ← sum_vanishes_iff_on_uniqueness_sets, Matrix.map_pow, exists_injective_matrix_extension]
  · exact growth_subalgebra.binary_lie_comparison_property.mul_reverse_mul_eq_one blm_100 l
  · rw [← sum_vanishes_iff_on_uniqueness_sets, mul_assoc Γ, ← Commute.mul_pow (commute_diagonal _ _), action_mul_apply Γ, c1, weighted_map_pow, smul_mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc (s m'), ← Matrix.mul_assoc (_ * s m), mul_assoc, mul_eq_one_comm.1 blm_100, mul_one]

end finite_scale_index.period_coordinate_list.power_series_evaluation_condition
