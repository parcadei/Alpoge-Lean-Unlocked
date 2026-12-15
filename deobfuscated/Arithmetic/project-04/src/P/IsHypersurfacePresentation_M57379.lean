import P.FieldProductUniformBound_M27908
import P.WeightedIrreducibilityBounds_M87987
import P.ExistsResidueSpecialization_M50603

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.PrimeIdealExtensions
open Filter MvPolynomial Set IntermediateField GT

section
variable {k K L ν : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Finite ν] {ξ : ν → K}

theorem fg_top_of_tower (top : adjoin k (range ξ) = ⊤) : extension_valuation_condition k K := ⟨(finite_range ξ).toFinset, by rw [Finite.coe_toFinset]; exact top⟩

theorem is_algebraic_of_adjoin_eq_top_1 {S : Set L} (h : adjoin k S = ⊤) : Algebra.IsAlgebraic (adjoin k S) L :=
  ⟨fun z => isAlgebraic_algebraMap (⟨z, h.ge trivial⟩ : adjoin k S)⟩

theorem symplectic_similitude_product_transport [CharZero k] (sub : UniformBounds_1.parabolic_automorphism_condition) {η : ν → L} (t : adjoin k (range ξ) = ⊤) (t' : adjoin k (range η) = ⊤)
    (h : ∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ aeval η P = 0) (g : GeneralType_1 k K) : GeneralType_1 k L := by
  obtain ⟨j, rfl⟩ := hom t h
  exact sub k k L K j g (fg_top_of_tower t') (is_algebraic_of_adjoin_eq_top_1 (top_le_iff.1 (t'.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range _ _)))))

omit [Finite ν] in
theorem det_valuation_bound_of_submatrix (ξ : ν → K) (P : MvPolynomial ν k) :
    aeval (fun i => (⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range ξ))) P = 0 ↔ aeval ξ P = 0 :=
  (exists_scalar_same_valuation (adjoin k (range ξ)).val (fun i => ⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩) P).symm

theorem general_type_adjoin_iff [CharZero k] (sub : UniformBounds_1.parabolic_automorphism_condition) (t : adjoin k (range ξ) = ⊤) : GeneralType_1 k (adjoin k (range ξ)) ↔ GeneralType_1 k K :=
  ⟨symplectic_similitude_product_transport sub (simple_pole_generator_criterion ξ) t (det_valuation_bound_of_submatrix ξ), symplectic_similitude_product_transport sub t (simple_pole_generator_criterion ξ) fun P => (det_valuation_bound_of_submatrix ξ P).symm⟩

def IsHypersurfacePresentation (S : Set (MvPolynomial ν k)) (g : Prop) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ν → L), adjoin k (range ξ) = ⊤ ∧ BoundedCentralizerWitness S ξ ∧ (GeneralType_1 k L ↔ g)

variable {S : Set (MvPolynomial ν k)} {g g' : Prop}

omit [Finite ν] in
theorem BoundedCentralizerWitness.det_eq_vandermonde_sum (h : BoundedCentralizerWitness S ξ) (e : GeneralType_1 k (adjoin k (range ξ)) ↔ g) : IsHypersurfacePresentation S g :=
  ⟨_, _, _, _, simple_pole_generator_criterion ξ, fun P => (det_valuation_bound_of_submatrix ξ P).trans (h P), e⟩

theorem IsHypersurfacePresentation.lift_unique_of_jacobian [CharZero k] (sub : UniformBounds_1.parabolic_automorphism_condition) (a : IsHypersurfacePresentation S g) (b : IsHypersurfacePresentation S g') : g ↔ g' := by
  obtain ⟨K, _, _, ξ, t, p, e⟩ := a
  obtain ⟨L, _, _, η, t', p', e'⟩ := b
  exact e.symm.trans (Iff.trans ⟨symplectic_similitude_product_transport sub t t' fun P => (p P).trans (p' P).symm, symplectic_similitude_product_transport sub t' t fun P => (p' P).trans (p P).symm⟩ e')

variable [CharZero k] [IsAlgClosed k] (sub : UniformBounds_1.parabolic_automorphism_condition) (down : UniformBounds_1.mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (F : Type) [Field F] [Algebra k F] [IsAlgClosed F]
include sub down exists_ring_model_of_product_independence

theorem IsHypersurfacePresentation.ext (a : IsHypersurfacePresentation S g) : IsHypersurfacePresentation (MvPolynomial.map (algebraMap k F) '' S) g := by
  obtain ⟨K, _, _, ξ, top, p, e⟩ := a
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K (fg_top_of_tower top) F
  have le : adjoin k (range ξ) ≤ ((adjoin F (range (j ∘ ξ))).restrictScalars k).comap j :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin F (range (j ∘ ξ)) ⟨i, rfl⟩)
  have t' : adjoin F (range (j ∘ ξ)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => le (top.ge trivial))))
  exact ⟨L, _, _, j ∘ ξ, t', p.ext j (exists_ring_model_of_product_independence.1 k F L K j (fg_top_of_tower top) exists_iterate_stable_prime_subset fr).2.1,
    Iff.trans ⟨down k F L K j (fg_top_of_tower top) fr, fun g => sub k F L K j g (fg_top_of_tower t') (is_algebraic_of_adjoin_eq_top_1 fr.1)⟩ e⟩

theorem IsHypersurfacePresentation.exists_residue_specialization (a : IsHypersurfacePresentation (MvPolynomial.map (algebraMap k F) '' S) g) : IsHypersurfacePresentation S g := by
  obtain ⟨L, _, _, ξ, -, p, -⟩ := id a
  let := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq' rfl
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact p.exists_residue_specialization.det_eq_vandermonde_sum (((p.exists_residue_specialization.det_eq_vandermonde_sum Iff.rfl).ext sub down exists_ring_model_of_product_independence F).lift_unique_of_jacobian sub a)
end

section
variable {Q k k' ι ν : Type} [Field Q] [CharZero Q] [Field k] [Field k'] [Algebra Q k] [Algebra Q k'] [IsAlgClosed k] [IsAlgClosed k'] [Finite ν]
  {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} (sub : UniformBounds_1.parabolic_automorphism_condition) (down : UniformBounds_1.mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition)
include sub down exists_ring_model_of_product_independence

theorem con_101 (φ : k →ₐ[Q] k') (z : ι → k) : IsHypersurfacePresentation (exists_bounded_degree_map (φ ∘ z) '' T) g ↔ IsHypersurfacePresentation (exists_bounded_degree_map z '' T) g := by
  let := (φ : k →+* k').toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have e : exists_bounded_degree_map (φ ∘ z) '' T = MvPolynomial.map (algebraMap k k') '' (exists_bounded_degree_map z '' T) := by
    rw [image_image]
    exact image_congr fun A _ => (map_bounded_degree_polynomial φ z A).symm
  rw [e]
  exact ⟨IsHypersurfacePresentation.exists_residue_specialization sub down exists_ring_model_of_product_independence k', IsHypersurfacePresentation.ext sub down exists_ring_model_of_product_independence k'⟩

theorem exi_104 {c : ι → k} {c' : ι → k'} (h : ∀ P : MvPolynomial ι Q, aeval c P = 0 ↔ aeval c' P = 0) (a : IsHypersurfacePresentation (exists_bounded_degree_map c '' T) g) :
    IsHypersurfacePresentation (exists_bounded_degree_map c' '' T) g := by
  obtain ⟨M, _, _, _, z, φ, φ', rfl, rfl⟩ := exists_common_field_of_same_relations h
  exact (con_101 sub down exists_ring_model_of_product_independence φ' z).2 ((con_101 sub down exists_ring_model_of_product_independence φ z).1 a)
end

theorem low (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (model : UniformBounds_1.intermediate_field_valuation_extension_condition_2) (cert : UniformBounds_1.prime_power_window_valuation_extension_condition) {k F G E σ κ : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : TwoPointTestFunction π) (length_sq_le : TwoPointTestFunction ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Finite σ] [Fintype κ]
    {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (top : ∀ n, adjoin k (range (ξ n)) = ⊤) {e : κ → σ}
    (b : IsTranscendenceBasis F (y ∘ e)) (tb : ∀ᶠ n in hyperfilter ℕ, IsTranscendenceBasis k (ξ n ∘ e)) (g : GeneralType_1 F E) :
    ∃ n, GeneralType_1 k (B n) := by
  classical
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial F E g.1 κ _ b).1
  obtain ⟨M, x, θ, m, N, dyadic_quadratic_valuation_bound⟩ := model F E g.1 κ _ D hD g
  have this (n) : ∃ D' : κ → Derivation k (B n) (B n), IsTranscendenceBasis k (ξ n ∘ e) → OrthogonalTripotentDecomposition (ξ n ∘ e) D' := by
    by_cases c : IsTranscendenceBasis k (ξ n ∘ e)
    · exact (exists_homogeneous_of_bounded_polynomial k (B n) (fg_top_of_tower (top n)) κ _ c).1.exists.imp fun _ p _ => p
    · exact ⟨0, fun p => (c p).elim⟩
  choose D' hD' using this
  have r (a) (u : E) (f) (p : ϖ f = ρ u) : ρ (D a u) = ϖ fun n => D' n a (f n) := by
    let := ρ.toAlgebra
    let := (ρ.comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E G := .of_algebraMap_eq' rfl
    choose Δ hΔ using fun a => exists_ultraproduct_derivation l length_sq_le ρ h (fun _ => rfl) fun n => D' n a
    refine (ValuationFamily.exists_residue_specialization b hD.dual (D' := Δ) (fun a c => (congrArg (Δ a) (hy (e c))).trans ((hΔ a _).trans
      (((length_sq_le.eq _ (if a = c then 1 else 0)).2 (tb.mono fun n q => ((hD' n q).dual a c).trans ?_)).trans ?_))) a u).symm.trans
        ((congrArg (Δ a) p.symm).trans (hΔ a f))
    · split_ifs <;> rfl
    · split_ifs <;> simp
  choose x' hx using fun i => length_sq_le.exists_theta_mem_mul_with_smul_identity (ρ (x i))
  obtain ⟨θ', hθ⟩ := length_sq_le.exists_theta_mem_mul_with_smul_identity (ρ θ)
  have variable_degree_and_coeff_le : WeightedIrreducibilityBounds ϖ ρ (map_aeval_eq_zero_of_ker_le F x) fun n => map_aeval_eq_zero_of_ker_le k fun i => x' i n :=
    ⟨_, inferInstance, x, fun n i => x' i n, rfl, fun _ => rfl, fun i => (hx i).symm⟩
  have ope_100 : WeightedIrreducibilityBounds ϖ ρ (directional_polynomial_function_condition F (fun a => D a) x) fun n => directional_polynomial_function_condition k (fun a => D' n a) fun i => x' i n :=
    ⟨Option κ → Fin M, inferInstance, fun J => exists_auxiliary_polynomial_degree_bound (fun a => D a) (x ∘ J), fun n J => exists_auxiliary_polynomial_degree_bound (fun a => D' n a) ((fun i => x' i n) ∘ J), rfl,
      fun _ => rfl, fun J => map_det_eq_ultraproduct_det ρ fun a c => by
        cases a with
        | none => exact (hx _).symm
        | some a => exact r a _ _ (hx _)⟩
  have c1 := eventually_le_of_submodule_le l length_sq_le ρ h ((WeightedIrreducibilityBounds.tendsto_of_flat_valuation_transfer hθ.symm).mul (variable_degree_and_coeff_le.pow _)) ((ope_100.pow _).mul (variable_degree_and_coeff_le.pow _)) dyadic_quadratic_valuation_bound.cert
  have mem (a) (f) (p : a ∈ insert 1 (range (y ∘ e))) (q : ρ a = ϖ f) : ∀ᶠ n in hyperfilter ℕ, f n ∈ range fun i => x' i n := by
    obtain ⟨i, rfl⟩ := dyadic_quadratic_valuation_bound.mem p
    exact ((length_sq_le.eq _ _).1 ((hx i).trans q)).mono fun n z => ⟨i, z⟩
  have c2 := mem 1 1 (.inl rfl) ((map_one ρ).trans (map_one ϖ).symm)
  have curve_point_vanishing_of_fiber_hypotheses := eventually_all.2 fun a => mem _ _ (.inr ⟨a, rfl⟩) (hy (e a))
  have integer_ring_criterion_of_saturation := eventually_all.2 fun i => eventually_mem_adjoin_of_representative l length_sq_le ρ h (ξ := fun n i => x' i n) (fun i => (hx i).symm) (dyadic_quadratic_valuation_bound.top.ge trivial) (hy i)
  have curve_point_bound_of_auxiliary_bounds := Ultrafilter.eventually_not.2 fun z => dyadic_quadratic_valuation_bound.ne ((map_eq_zero ρ).1 (hθ.symm.trans ((length_sq_le.ker θ').2 z)))
  obtain ⟨n, ⟨p0, p1, p2⟩, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := ((tb.and (c1.and c2)).and (curve_point_vanishing_of_fiber_hypotheses.and (integer_ring_criterion_of_saturation.and curve_point_bound_of_auxiliary_bounds))).exists
  exact ⟨n, (cert k (B n) (fg_top_of_tower (top n)) κ _ (D' n) (hD' n p0) M (fun i => x' i n) (θ' n) m N ⟨insert_subset p2 (range_subset_iff.2 projection_eq_of_bracket_eq_zero),
    top_le_iff.1 ((top n).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 transpose_mul_form_eq_form_mul))), closed_pair_orbit_bound, dyadic_quadratic_valuation_bound.pos, p1⟩).1⟩

theorem uniform_bound_of_projective_generators (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (sub : UniformBounds_1.parabolic_automorphism_condition) (model : UniformBounds_1.intermediate_field_valuation_extension_condition_2) (cert : UniformBounds_1.prime_power_window_valuation_extension_condition) (pro_100 : UniformBounds_1.local_compatibility_valuation_condition) {Q k ι ν : Type} [Field Q] [CharZero Q] [Field k]
    [Algebra Q k] [IsAlgClosed k] [Finite ι] [Fintype ν] {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} {c : ℕ → ι → k}
    (a : ∀ n, IsHypersurfacePresentation (exists_bounded_degree_map (c n) '' T) g) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra Q F) (z : ι → F),
      (∀ P : MvPolynomial ι Q, aeval z P = 0 ↔ ∀ᶠ n in hyperfilter ℕ, aeval (c n) P = 0) ∧ IsHypersurfacePresentation (exists_bounded_degree_map z '' T) g := by
  choose B spec_sup_to_inverse integral_mem_local_ring ξ top gp e using a
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, length_sq_le, h, hk, hy, t⟩ := exists_fields_with_algebra_structures k ξ
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨_, hq⟩ : ∃ _ : Algebra Q F, ∀ r, algebraMap Q F r = π fun _ => algebraMap Q k r :=
    ⟨((algebraMap k F).comp (algebraMap Q k)).toAlgebra, fun r => hk _⟩
  obtain ⟨p, pt⟩ := transfer_polynomial_relations_to_factors l length_sq_le ρ h hq hy gp
  obtain ⟨κ, _, u, -, b⟩ := exists_finite_transcendence_basis_subfamily t
  exact ⟨F, _, l.ofl_100, _, fun i => π fun n => c n i, l.map_eval_two_eq_projection (RingHom.id F) (γ := algebraMap Q F) (g := fun _ => algebraMap Q k) hq
    (z := c) (y := fun i => π fun n => c n i) fun _ => rfl, E, _, _, y, t, p,
    fun q => (low exists_homogeneous_of_bounded_polynomial model cert l length_sq_le ρ h hy top b (exists_specialization_preserving_relations l length_sq_le ρ h hy top pt b) q).elim fun n => (e n).1,
    fun q => (general_type_adjoin_iff sub t).1 (field_product_uniform_bound sub pro_100 l length_sq_le ρ h hk hy pt id (fun _ => rfl) fun n => (general_type_adjoin_iff sub (top n)).2 ((e n).2 q))⟩

theorem bound_of_adjoint_spectral_condition : UniformBounds_1.intermediate_field_valuation_condition_62 := by
  intro exists_homogeneous_of_bounded_polynomial sub down exists_ring_model_of_product_independence model cert pro_100 _ ι ν _ _ T p hp
  by_contra H
  obtain ⟨s, s0, hs⟩ := exists_bounded_coeffs_of_mem_span p hp
  obtain ⟨M, _, _, _, hM⟩ := exists_universal_support_polynomial ℚ ι
  have key (g : Prop) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra ℚ F) (z : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval z P = 0 ↔ P ∈ p) ∧ IsHypersurfacePresentation (exists_bounded_degree_map z '' T) ¬ g := by
    have this (n) : ∃ c : ι → M, (∀ P ∈ p, aeval c P = 0) ∧ aeval c (s n) ≠ 0 ∧ IsHypersurfacePresentation (exists_bounded_degree_map c '' T) ¬ g := by
      by_contra z
      refine H ⟨s n, s0 n, g, fun k _ _ _ c c1 c2 L _ _ ξ hξ => by_contra fun w => ?_⟩
      obtain ⟨c', e⟩ := hM k c
      refine z ⟨c', fun P m => (e P).1 (c1 P m), mt (e _).2 c2, exi_104 sub down exists_ring_model_of_product_independence e (BoundedCentralizerWitness.det_eq_vandermonde_sum (ξ := ξ) (fun P => (hξ P).trans ?_)
        (iff_not_comm.1 (not_iff.1 w).symm))⟩
      simp only [forall_mem_image, aeval_partial_specialization_2]
      exact forall_congr' fun x => ⟨fun a b => a fun A m => b m, fun a b => a fun A m => b A m⟩
    choose c c1 c2 curve_point_vanishing_of_fiber_hypotheses using this
    obtain ⟨F, _, _, _, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := uniform_bound_of_projective_generators exists_homogeneous_of_bounded_polynomial sub model cert pro_100 curve_point_vanishing_of_fiber_hypotheses
    refine ⟨F, inferInstance, inferInstance, inferInstance, z, fun P => (map_zeta_ratio_inv_action P).trans ⟨fun a => by_contra fun w => ?_, fun m => .of_forall fun n => c1 n P m⟩, determinant_product_equations_of_fintype⟩
    obtain ⟨m, hm⟩ := hs P w
    obtain ⟨n, q, r⟩ := (a.and (eventually_ge_hyperfilter m)).exists
    obtain ⟨R, e⟩ := hm n r
    exact c2 n (by rw [e, map_mul, q, zero_mul])
  obtain ⟨F, _, _, _, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := key True
  obtain ⟨F', _, _, _, z', tez_100, twm_100⟩ := key False
  have := charZero_of_injective_algebraMap (algebraMap ℚ F').injective
  exact ((exi_104 sub down exists_ring_model_of_product_independence (fun P => (map_zeta_ratio_inv_action P).trans (tez_100 P).symm) determinant_product_equations_of_fintype).lift_unique_of_jacobian sub twm_100).2 not_false trivial

end UniformBounds_1.PrimeIdealExtensions
