import P.ValuationAevalLe_M96953
import P.ProjectivePointFieldCondition_M16901
import P.ExistsFiniteFiberOffExceptionalSet_M88529
set_option autoImplicit false

namespace HomogeneousFieldForms
open ValuedFieldExtensions_3 MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal Matrix
noncomputable section
theorem norm_kernel_descent {ι τ : Type} [Fintype ι] [Fintype τ] (a : τ → MvPolynomial ι base_field) {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d) :
    ∃ C : ℝ, ∀ z, affineHeight_1 (fun j => aeval z (a j)) ≤ d * affineHeight_1 z + C := by
  by_contra! q
  have σ : RationalUltrascale := ⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  choose z hz using fun i : σ.I => q (σ.J i)
  obtain ⟨w, e⟩ := ValuedFieldExtensions_3.coordinate_valuation_1.exists_eventually_eq_representatives z
  have e' := eventually_all.2 fun j => ValuedFieldExtensions_3.coordinate_valuation_1.eventually_rep_aeval (MvPolynomial.map (algebraMap base_field σ.Q) (a j)) (fun _ => a j) (a j).support
    (fun _ _ => notMem_support_iff.1) (fun α => by rw [coeff_map]; exact σ.submodule_limit_of_constant _) w
  obtain ⟨C, hC⟩ := σ.exists_eventual_valuation_bound (fun j => aeval w (MvPolynomial.map (algebraMap base_field σ.Q) (a j))) w (fun c => by
    obtain ⟨i, a1, a2, a3, le_one_sub_inv_mul⟩ := (e.and (e'.and (σ.zero_section_action.and (σ.tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop 0)))).exists
    have := hz i
    rw [← a1, ← funext a2, funext fun j => (congrArg (σ.rep · i) (congrFun c j)).trans a3, affine_height_const] at this
    exact this.not_ge (add_nonneg (mul_nonneg d.cast_nonneg (affine_height_nonneg_2 _)) le_one_sub_inv_mul)) 1 d one_ne_zero fun O o => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun j _ => ?_
      have := ValuedFieldExtensions_3.coordinate_valuation_1.valuation_aeval_le O ((h j).map (algebraMap base_field σ.Q)) w 1 (d := 1) fun α _ => by
        rw [mul_one, coeff_map]; exact (O.valuation_le_one_iff _).2 (o _)
      rwa [mul_one, mul_one] at this
  obtain ⟨i, a1, a2, a3, le_one_sub_inv_mul⟩ := (e.and (e'.and (hC.and (σ.tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop C)))).exists
  rw [funext a2, a1, Nat.cast_one, one_mul] at a3
  exact (hz i).not_ge (a3.trans (add_le_add le_rfl le_one_sub_inv_mul))
theorem WeightedIrreducibilityBounds.smul {ι : Type} [Fintype ι] {g : (ι → base_field) → ι → base_field} {δ k : ℕ} (hg : ∀ (c : base_field) y, g (c • y) = c ^ δ • g y) {c : base_field}
    (c0 : c ≠ 0) {z : ι → base_field} : WeightedIrreducibilityBounds affineHeight_1 g δ (1 * (k + 1)) z → WeightedIrreducibilityBounds affineHeight_1 g δ k (c • z) :=
  WeightedIrreducibilityBounds.map affine_height_nonneg_2 (Z := fun v w => ∃ c : base_field, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, c0, e⟩ => ⟨_, pow_ne_zero δ c0, e ▸ hg c v⟩)
    (fun v _ ⟨c, c0, e⟩ => by rw [e, affine_height_smul v c0, Nat.cast_one, one_mul, add_zero]) ⟨c, c0, rfl⟩
structure FermionicVacuumRelations (σ : RationalUltrascale) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → OrthogonalTripotentDecomposition M base_field
  homogeneous_entries : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → OrthogonalTripotentDecomposition M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (OrthogonalTripotentDecomposition M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q x → cont_diff_at_complex_linear_apply F x = 0 → x = 0
variable {σ : RationalUltrascale}
def FermionicVacuumRelations.P (D : FermionicVacuumRelations σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q x ∧ (∀ j, ArithmeticProjectorData (x j)) ∧
  ∀ k, ∀ᶠ i in σ.U, WeightedIrreducibilityBounds affineHeight_1 (cont_diff_at_complex_linear_apply (D.f i)) D.δ k fun j => σ.rep (x j) i}
structure ModularDivisibilityData (σ : RationalUltrascale) extends FermionicVacuumRelations σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (OrthogonalTripotentDecomposition M σ.Q ⧸ I) = (κ + 1 : ℕ)
  trace_span_of_paired_scalars : ∀ x ∈ toFermionicVacuumRelations.P, ∃ c : σ.Q, c • cont_diff_at_complex_linear_apply F x ∈ toFermionicVacuumRelations.P
  dense : ∀ (G : OrthogonalTripotentDecomposition M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toFermionicVacuumRelations.P, eval x G ≠ 0
def ModularDivisibilityData.modular_divisibility_data_condition (D : ModularDivisibilityData σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  eval_eq_zero_of_mapped_theta_vanishing σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ sup_coordinate_valuation O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure PairedRepresentationBounds (σ : RationalUltrascale) extends ModularDivisibilityData σ where
  tendsto_of_completion_fixed : toModularDivisibilityData.modular_divisibility_data_condition
  frame : 1 ∈ toFermionicVacuumRelations.P ∧ ∀ j, Pi.single j 1 ∈ toFermionicVacuumRelations.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toFermionicVacuumRelations.P ∧ y i 0 = 1
  one : σ.recursive_weight_bound y.uncurry = 1
  transfer_definable_iff_from_distinguished_model : HasBoundedRelationComplexity (adjoin ℚ (Set.range y.uncurry)) I F
abbrev PairedRepresentationBounds.E (D : PairedRepresentationBounds σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev PairedRepresentationBounds.J (D : PairedRepresentationBounds σ) : Ideal (OrthogonalTripotentDecomposition D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def valuation_reduction_principle : Prop := ¬ projective_point_field_condition → ∃ σ, Nonempty (ModularDivisibilityData σ)
def matrix_descent_1 : Prop := ∀ σ, ModularDivisibilityData σ → ∃ D : ModularDivisibilityData σ, D.modular_divisibility_data_condition
def stabilizer_index_and_conjugate_bounds : Prop := ∀ σ (D : FermionicVacuumRelations σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → ArithmeticProjectorData c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, HasBoundedRelationComplexity E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → OrthogonalTripotentDecomposition D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def dehomogenization_coeff_spec_1 : Prop := ∀ σ (D : ModularDivisibilityData σ), D.modular_divisibility_data_condition → ∃ σ', Nonempty (PairedRepresentationBounds σ')
def has_bounded_valuation_representation : Prop := ∀ σ (D : PairedRepresentationBounds σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.recursive_weight_bound x ≤ C
def finite_place_chordal_distance_properties : Prop := ∀ σ (D : PairedRepresentationBounds σ), ∃ (A : SplitLieQuotient D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → compatible_level_coordinates D.J D.κ x → σ.recursive_weight_bound (C *ᵥ exists_ring_model_of_product_independence (A.P a) x) ≤ C₀
def chordal_properties_of_symplectic_action : Prop := stabilizer_index_and_conjugate_bounds → has_bounded_valuation_representation → extension_submodule_1 → signed_level_compact_cover_criterion → affine_relation_valuation_condition → finite_place_chordal_distance_properties
def CompatibleRealComplexCoordinates : Prop := ∀ σ (D : PairedRepresentationBounds σ), ∃ (A : SplitLieQuotient D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : OrthogonalTripotentDecomposition D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, cont_diff_at_complex_linear_apply D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.recursive_weight_bound (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def real_complex_compatibility_of_chordal_data : Prop := stabilizer_index_and_conjugate_bounds → paired_representation_bounds_empty → modular_matrix_condition_4 → finite_place_chordal_distance_properties → CompatibleRealComplexCoordinates
def number_field_polynomial_height_condition_6 : Prop := stabilizer_index_and_conjugate_bounds → admissible_growth → has_bounded_valuation_representation → CompatibleRealComplexCoordinates → ∀ σ, IsEmpty (PairedRepresentationBounds σ)

theorem matrix_coordinate_transfer (red : valuation_reduction_principle) (isi_100 : matrix_descent_1) (iterated_ratio_analytic_criterion : stabilizer_index_and_conjugate_bounds) (sat : paired_representation_bounds_empty) (transfer_definable_iff_from_distinguished_model : admissible_growth) (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (hb : has_bounded_valuation_representation) (subspace_discrepancy : extension_submodule_1) (loc : signed_level_compact_cover_criterion) (valued_matrix_criterion_1 : affine_relation_valuation_condition)
    (projection_eq_of_bracket_eq_zero : chordal_properties_of_symplectic_action) (det : modular_matrix_condition_4) (cr : real_complex_compatibility_of_chordal_data) (en : number_field_polynomial_height_condition_6) : projective_point_field_condition := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := isi_100 σ D
  obtain ⟨σ, ⟨G⟩⟩ := exists_homogeneous_of_bounded_polynomial σ D c
  exact (en iterated_ratio_analytic_criterion transfer_definable_iff_from_distinguished_model hb (cr iterated_ratio_analytic_criterion sat det (projection_eq_of_bracket_eq_zero iterated_ratio_analytic_criterion hb subspace_discrepancy loc valued_matrix_criterion_1)) σ).false G

end
end HomogeneousFieldForms
