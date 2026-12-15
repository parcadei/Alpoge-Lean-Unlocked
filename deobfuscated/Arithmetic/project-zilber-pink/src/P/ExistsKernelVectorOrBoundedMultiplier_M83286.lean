import P.DifferentialGeneratingSystem_M99013
import P.ExistsBoundedAnnihilatorOfAeval_M58032
import P.GradedFractionGenerators_M58596
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at.bounded_transcendence_basis_and_generators
open Matrix finite_scale_index finite_scale_index.L Module
open SiegelGeometry (upper_half_plane_relation exists_derivation_over_algebraic_extension PlaceSpecialization)
open is_admissible_matrix (bounded_aeval_of_common_denominator)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem exists_kernel_vector_or_bounded_multiplier {G : ℕ} (𝔭 : SiegelGeometry.Lie G) : ∃ (n : ℕ) (L : IntegralLieBracket n) (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation G ℚ), Function.Injective ρ ∧
    (∀ A, A ∈ 𝔭 ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ↔ ∃ B, ρ x = exists_derivation_over_algebraic_extension B) ∧ ∀ x y, ρ (ad L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := by
  let q : upper_half_plane_relation G ℤ →+* upper_half_plane_relation G ℚ := (Int.castRingHom ℚ).mapMatrix
  let M := (𝔭.toSubmodule.restrictScalars ℤ).comap q.toIntAlgHom.toLinearMap
  let b := finBasis ℤ M
  let T : M →ₗ[ℤ] M →ₗ[ℤ] M := .mk₂ ℤ (fun x y => ⟨x.1 * y.1 - y.1 * x.1, show q _ ∈ 𝔭 by
      rw [map_sub, map_mul, map_mul]; exact 𝔭.lie_mem x.2 y.2⟩) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])
  let L : IntegralLieBracket _ := ⟨fun i => LinearMap.toMatrix b b (T (b i)), fun i j k => by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← Finsupp.neg_apply, ← map_neg]
    exact congrArg (b.repr · k) (Subtype.ext (neg_sub _ _).symm), fun i j => by
    simp only [LinearMap.toMatrix_apply, ← map_smul, ← map_sum, b.sum_repr, ← LinearMap.toMatrix_mul, ← map_sub]
    exact congrArg _ (LinearMap.ext fun z => Subtype.ext (by simp [T]; noncomm_ring))⟩
  let ρ := Fintype.linearCombination ℚ fun i => q (b i)
  have bounded_relation_complexity_of_section_coordinate : ∀ x, ρ x = ∑ i, x i • q (b i) := Fintype.linearCombination_apply _ _
  have sum_mul_vec_smul : ∀ m : M, ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b.repr m)) = q m := fun m => by
    conv_rhs => rw [← b.sum_repr m, AddSubmonoidClass.coe_finset_sum, map_sum]
    exact (bounded_relation_complexity_of_section_coordinate _).trans <| Finset.sum_congr rfl fun k _ => ((map_zsmul q (b.repr m k) (b k).1).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm).symm
  have weighted_polynomial_degree : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (q.toIntAlgHom.toLinearMap ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
      ((Matrix.map_injective Int.cast_injective).comp Subtype.val_injective)))) x ((bounded_relation_complexity_of_section_coordinate x).symm.trans e))
  have mul_idempotent_both : ∀ x, ρ x ∈ 𝔭 := fun x => bounded_relation_complexity_of_section_coordinate x ▸ sum_mem fun i _ => 𝔭.smul_mem _ (b i).2
  refine ⟨_, L, ρ, weighted_polynomial_degree, fun A => ⟨fun h => ?_, fun ⟨x, e⟩ => e ▸ mul_idempotent_both x⟩, fun x => ⟨?_, fun ⟨B, e⟩ =>
    ⟨_, weighted_polynomial_degree (e.trans (sum_mul_vec_smul ⟨B, show exists_derivation_over_algebraic_extension B ∈ 𝔭 from e ▸ mul_idempotent_both x⟩).symm)⟩⟩, fun x y => ?_⟩
  · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i : _ × _ => A i.1 i.2
    choose B e using e
    have : q (of fun i j => B (i, j)) = (d.1 : ℚ) • A := Matrix.ext fun i j => (e (i, j)).trans (zsmul_eq_mul _ _)
    exact ⟨(d.1 : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b.repr ⟨_, show q _ ∈ 𝔭 from this ▸ 𝔭.smul_mem _ h⟩), by
      rw [map_smul, sum_mul_vec_smul, this, inv_smul_smul₀ (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d))]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (congrArg (ρ ∘ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) (b.equivFun.apply_symm_apply a).symm).trans (sum_mul_vec_smul _)⟩
  · rw [bounded_relation_complexity_of_section_coordinate, bounded_relation_complexity_of_section_coordinate, bounded_relation_complexity_of_section_coordinate]
    refine ad_sum_eq_commutator _ (fun i j => ?_) x y
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (sum_mul_vec_smul (T (b i) (b j))).symm.trans ((bounded_relation_complexity_of_section_coordinate _).trans (Finset.sum_congr rfl fun k _ => by simp [L, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, LinearMap.toMatrix_apply]))
theorem eq_zero_of_orthogonal_brackets (D : IsHypersurfacePresentation) (f : complex_coordinate_condition D.n ℚ →ₗ[ℚ] ℚ) (h : ∀ x y, f (ad D.L ℚ x *ᵥ y) = 0) (x) : f x = 0 := by
  have u := (isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℚ) D.mem).isUnit
  obtain ⟨z, e⟩ := mulVec_surjective_iff_isUnit.2 u fun j => f (Pi.single j 1)
  have k : ∀ x, f x = x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ z := fun x => by
    rw [e, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun j _ => congrArg (x j * f ·) (funext fun i => by simp [Pi.single_apply, eq_comm])
  rw [k, eq_zero_of_ad_eq_zero (L := D.L) (x := z) D.mem (Matrix.ext_iff_mulVec.2 fun x => mulVec_injective_iff_isUnit.2 u
    (dotProduct_eq _ _ fun y => ?_)), mulVec_zero, dotProduct_zero]
  rw [dotProduct_comm, ad_mul_vec_eq_neg_swap, mulVec_neg, dotProduct_neg, ← ad_skew_adjoint, ← k, h]; simp
theorem exists_idempotent_of_prime_components {n : ℕ} {P : transform_compatible n ℚ} (h : P * P = P) : 0 ≤ P.trace ∧ (P.trace = 0 → P = 0) := by
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [h]))).trace]
  exact ⟨Nat.cast_nonneg _, fun z => toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 z)))⟩
theorem sq_le_sum_coeff_mul_sum_norm {n : ℕ} {A : transform_compatible n ℚ} (h : A * A * A + (2 : ℚ) • A = (3 : ℚ) • (A * A)) (z : (A * A).trace = 0) : A * A = A := by
  have e := congrArg (· * A) h
  simp only [add_mul, smul_mul_assoc] at e
  have a := exists_idempotent_of_prime_components (P := (2 : ℚ) • A - A * A) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) e - h)
  have b := exists_idempotent_of_prime_components (P := (2 : ℚ)⁻¹ • (A * A - A)) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) (4 : ℚ)⁻¹ • (e + h))
  simp only [trace_sub, trace_smul, z, smul_eq_mul] at a b
  exact sub_eq_zero.1 ((smul_eq_zero.1 (b.2 (by linarith [a.1, b.1]))).resolve_left (by norm_num))
theorem exists_uniform_homogeneous_coordinates (m1 : is_admissible_matrix.block_coordinate_linearity_and_recovery) (core_condition_22 : is_admissible_matrix.analytic_continuity_condition_1) (sp : fib_100.graded_fraction_analytic_growth_condition) (g r) (𝔲 : is_admissible_matrix.Sub r) : ∃ (n : ℕ) (D : ApproximateRootTranslations n) (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ),
    Function.Injective ρ ∧ (∀ A, is_admissible_matrix.rational_block_condition A ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ↔ ∃ B, ρ x = exists_derivation_over_algebraic_extension B) ∧
      (∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) ∧ ρ D.w = -is_admissible_matrix.quotient_curve_label g r ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 := by
  obtain ⟨e1, e2, spe_100, -⟩ := m1 g r
  obtain ⟨-, ⟨𝔭, hp, -⟩, -⟩ := core_condition_22 g r
  obtain ⟨n, L, ρ, weighted_polynomial_degree, weierstrass_invariants_and_torsion_mem, it, exists_integral_commutator_expansion⟩ := exists_kernel_vector_or_bounded_multiplier 𝔭
  obtain ⟨D, ϱ, _, -, s1, -, s2, -⟩ := sp g
  have s0 : PlaceSpecialization (0 : upper_half_plane_relation g ℚ) := (s1 _).2 (zero_mem _)
  have li := fun t c c' a a' v v' S S' => (e1 ℚ c c' t a a' v v' S S').1
  have z0 : bounded_aeval_of_common_denominator (0 : ℚ) 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 = 0 := by simpa using li 1 0 0 0 0 0 0 0 0
  have cont_diff_at_smul_fderiv_apply : ∀ (t c : ℚ) a (v : is_admissible_matrix.is_projective_tensor_power g r ℚ) S, t • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (t * c) (t • a) (t • v) (t • S) := fun t c a v S => by
    simpa [z0] using li t 0 c 0 a 0 v 0 S
  have ex : ∀ c a, PlaceSpecialization a → ∃ x, ρ x = bounded_aeval_of_common_denominator c a 0 0 := fun c a h =>
    (weierstrass_invariants_and_torsion_mem _).1 ((hp _).2 (((e2 ℚ _ c).2 ⟨a, 0, 0, h, isSymm_zero, rfl⟩).imp_right fun k => ⟨_, k⟩))
  have pa : ∀ x, ∃ c a v S, PlaceSpecialization a ∧ ρ x = bounded_aeval_of_common_denominator c a v S := fun x =>
    let ⟨h, c, k⟩ := (hp _).1 ((weierstrass_invariants_and_torsion_mem _).2 ⟨x, rfl⟩)
    let ⟨a, v, S, p, _, q⟩ := (e2 ℚ _ (-c)).1 ⟨h, by rwa [neg_neg]⟩
    ⟨_, a, v, S, p, q⟩
  obtain ⟨w, hw⟩ := ex (-1) 0 s0
  have localize_at_element : ∀ {x c a v S}, PlaceSpecialization a → ρ x = bounded_aeval_of_common_denominator c a v S → ρ (ad L ℚ w *ᵥ x) = bounded_aeval_of_common_denominator 0 0 v ((2 : ℚ) • S) := fun h e => by
    rw [exists_integral_commutator_expansion, hw, e, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 s0 h]; simp [is_admissible_matrix.bilinear_operation_bound]
  have eventually_one_le_weighted_norm_sq : ad L ℚ w * ad L ℚ w * ad L ℚ w + (2 : ℚ) • ad L ℚ w = (3 : ℚ) • (ad L ℚ w * ad L ℚ w) := Matrix.ext_iff_mulVec.2 fun x => weighted_polynomial_degree (by
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    rw [add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_add, map_smul, map_smul,
      localize_at_element s0 (localize_at_element s0 (localize_at_element h e)), localize_at_element s0 (localize_at_element h e), localize_at_element h e, li, cont_diff_at_smul_fderiv_apply]
    congr 1 <;> first | module | simp)
  choose ψ hψ using fun z => ex 0 (ϱ z) ((s1 _).2 ⟨z, rfl⟩)
  have com_109 := eq_zero_of_orthogonal_brackets D ⟨⟨fun z => ψ z ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ w, fun z z' => by
      rw [← add_dotProduct, weighted_polynomial_degree (show ρ (ψ (z + z')) = ρ (ψ z + ψ z') by simpa [hψ] using (li 1 0 0 (ϱ z) (ϱ z') 0 0 0 0).symm)]⟩, fun t z => by
      simp only [weighted_polynomial_degree (show ρ (ψ (t • z)) = ρ (t • ψ z) by simp [hψ, cont_diff_at_smul_fderiv_apply]), smul_dotProduct, RingHom.id_apply]⟩ fun z z' => by
    have h := fun z => (s1 _).2 ⟨z, rfl⟩
    show ψ _ ⬝ᵥ _ = 0
    rw [weighted_polynomial_degree (show ρ (ψ _) = ρ (ad L ℚ (ψ z) *ᵥ ψ z') by
      rw [exists_integral_commutator_expansion, hψ, hψ, hψ, s2, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (h z) (h z')]; simp [is_admissible_matrix.bilinear_operation_bound]), ad_skew_adjoint, ad_mul_vec_eq_neg_swap,
      weighted_polynomial_degree (show ρ (ad L ℚ w *ᵥ ψ z) = ρ 0 by rw [localize_at_element (h z) (hψ z), smul_zero, z0, map_zero])]
    simp
  refine ⟨n, ⟨L, w, (is_admissible_matrix.bounded_doubled_coordinates g 𝔲).toSubmodule.comap ρ, ?_, fun x p k s q => by_contra fun z => ?_, fun x p => weighted_polynomial_degree ?_⟩, ρ, weighted_polynomial_degree,
    fun A => (hp A).symm.trans (weierstrass_invariants_and_torsion_mem A), it, exists_integral_commutator_expansion, by rw [hw, is_admissible_matrix.quotient_curve_label, ← neg_one_smul ℚ (bounded_aeval_of_common_denominator _ _ _ _), cont_diff_at_smul_fderiv_apply]; simp, fun _ => Iff.rfl⟩
  · rw [← one_add_one_eq_two]
    simp only [mul_sub, sub_mul, mul_add, mul_one]
    linear_combination (norm := module) eventually_one_le_weighted_norm_sq
  · replace p : ad L ℚ w *ᵥ x = 0 := p.trans (by simp)
    replace q : ad L ℚ w *ᵥ s = (2 : ℚ) • s := q
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    obtain ⟨-, -, rfl, i⟩ := (e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((localize_at_element h e).symm.trans (by rw [p, map_zero, ← z0]))
    obtain rfl := (smul_eq_zero.1 i).resolve_left two_ne_zero
    obtain ⟨y, rfl⟩ := (s1 a).1 h
    obtain ⟨c', a', v, S, h', e'⟩ := pa s
    have f := localize_at_element h' e'
    have f' := localize_at_element s0 f
    rw [q, mulVec_smul, map_smul, f, cont_diff_at_smul_fderiv_apply] at f'
    obtain rfl : v = 0 := by linear_combination (norm := module) ((e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 f').2.2.1
    rw [weighted_polynomial_degree (show ρ x = ρ (ψ y + -c • w) by rw [map_add, map_smul, hψ, hw, li, e]; simp), add_dotProduct, show ψ y ⬝ᵥ _ = 0 from com_109 y,
      zero_add, smul_dotProduct, smul_eq_zero, neg_eq_zero, dot_killing_mul_vec_eq_trace_2] at k
    refine z ((smul_eq_zero.1 (k.elim (fun k => weighted_polynomial_degree ?_) fun k => ?_)).resolve_left (two_ne_zero' ℚ))
    · rw [← mulVec_smul, ← q, exists_integral_commutator_expansion, e, f, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 h s0, k]; simp [is_admissible_matrix.bilinear_operation_bound, z0]
    · have := congrArg (· *ᵥ s) (sq_le_sum_coeff_mul_sum_norm eventually_one_le_weighted_norm_sq k)
      simp only [← mulVec_mulVec, q, mulVec_smul] at this
      rw [← mulVec_smul, show (2 : ℚ) • s = 0 by linear_combination (norm := module) this, mulVec_zero]
  · obtain ⟨S, -, e⟩ := (spe_100 𝔲 _).1 p
    exact (localize_at_element s0 e).trans (by rw [map_smul, e, cont_diff_at_smul_fderiv_apply]; simp)

end ArithmeticMatrix.matrix_analytic_at.bounded_transcendence_basis_and_generators
