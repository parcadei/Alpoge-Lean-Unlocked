import P.NumberFieldCoordinateConditions_M69038

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.FilteredSubspaces
open IntermediateField Set GT
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem exists_base_field_point [Algebra k Ω] [Algebra k R] (h : TorusCoordinateRealization k Ω) {S : Finset R} (ψ : Algebra.adjoin k (S : Set R) →ₐ[k] Ω) : Nonempty (Algebra.adjoin k (S : Set R) →ₐ[k] k) := by
  obtain ⟨T, e⟩ := ((Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset (R := k) S)).map ψ
  exact (h T).map fun χ => χ.comp (ψ.codRestrict _ fun x => e.ge ⟨x, trivial, rfl⟩)
theorem torus_realization_of_algebra_hom [Algebra k Ω] [Algebra k R] (j : R →ₐ[k] Ω) (h : TorusCoordinateRealization k Ω) : TorusCoordinateRealization k R := fun _ => exists_base_field_point h (j.comp (Subalgebra.val _))
theorem torus_coordinates_restrict_scalars [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (a : TorusCoordinateRealization k Ω) (b : TorusCoordinateRealization Ω R) : TorusCoordinateRealization k R := fun S => by
  obtain ⟨φ⟩ := b S
  have m : ∀ x : Algebra.adjoin k (S : Set R), algebraMap _ R x ∈ Algebra.adjoin Ω (S : Set R) := fun x =>
    (Algebra.adjoin_le Algebra.subset_adjoin : Algebra.adjoin k (S : Set R) ≤ (Algebra.adjoin Ω (S : Set R)).restrictScalars k) x.2
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set R) →+* Algebra.adjoin Ω (S : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(algebraMap _ R).codRestrict _ m, fun c => Subtype.ext (IsScalarTower.algebraMap_apply k Ω R c)⟩
  exact exists_base_field_point a ⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩
theorem geometric_reduction_of_torus_coordinates [Algebra Ω R] (h : TorusCoordinateRealization Ω R) : GeometricReductionHypotheses Ω R := fun a al => by
  obtain ⟨φ⟩ := h {a}
  obtain ⟨b, e⟩ : ∃ b : Algebra.adjoin Ω (({a} : Finset R) : Set R), (Subalgebra.val _) b = a := ⟨⟨a, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_singleton_self a))⟩, rfl⟩
  have z : Polynomial.aeval b (minpoly Ω a) = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply (Subalgebra.val _) b _).symm.trans ((congrArg (Polynomial.aeval · (minpoly Ω a)) e).trans (minpoly.aeval Ω a)))
  have r : (minpoly Ω a).IsRoot (φ b) := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, z, map_zero]
  exact mem_bot.2 (minpoly.mem_range_of_degree_eq_one Ω a (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible al.isIntegral) r))

theorem hypersurface_bound_of_jacobian (pow : differential_span_height_comparison) (sum_range_mul_projector : exists_general_type_subfield_algebraic_over_join) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (block_diagonal_adjoint : ∀ (W : Type) [Field W] [Algebra k W], GeneralType_1 k W → TorusCoordinateRealization k W → Algebra.IsAlgebraic k W) (a : TorusCoordinateRealization k Ω) (b : TorusCoordinateRealization Ω R) (g : GeneralType_1 Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := sum_range_mul_projector k Ω R (geometric_reduction_of_torus_coordinates b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, inv_mem_and_exists_lift, al⟩ := h (n + 1) n.le_succ L ι p
  have w := block_diagonal_adjoint W inv_mem_and_exists_lift (torus_realization_of_algebra_hom W.val (torus_coordinates_restrict_scalars a ((pow.2 Ω R g.1 (geometric_reduction_of_torus_coordinates b) L _ ι p).2.2.1 b)))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem geometric_reduction_of_coordinate_realization (pow : UniformBounds_1.differential_span_height_comparison) (sum_range_mul_projector : UniformBounds_1.exists_general_type_subfield_algebraic_over_join) (block_diagonal_adjoint : UniformBounds_1.local_basis_condition) : UniformBounds_1.torsion_action_condition := by
  intro Ω R _ _ _ _ _ a b
  refine ⟨geometric_reduction_of_torus_coordinates b, fun C g => eq_bot_iff.2 fun x m => geometric_reduction_of_torus_coordinates b x (((hypersurface_bound_of_jacobian pow sum_range_mul_projector (fun W _ i => ?_) a (torus_realization_of_algebra_hom C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact block_diagonal_adjoint W
end UniformBounds_1.FilteredSubspaces
