import P.Closed_M31213
import P.ExistsIntermediateFieldWithIndepGenera_M07519

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def local_component_lifting (T : WittCoordinateLift (g + r)) : WittCoordinateLift g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def algebraic_descent_of_valuation_tests {R : Type} (A : upper_half_plane_relation (g + r) R) : upper_half_plane_relation g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def exists_homogeneous_of_bounded_polynomial (T : WittCoordinateLift (g + r)) : upper_half_plane_relation (g + r) ℂ := fromCols (stacked_period_matrix T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (stacked_period_matrix T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def transfer_invariant_valuation_predicate (T : WittCoordinateLift (g + r)) : upper_half_plane_relation (g + r) ℂ := exists_homogeneous_of_bounded_polynomial T * fromBlocks (I • 1) 0 0 (-I • 1) * (exists_homogeneous_of_bounded_polynomial T)⁻¹
def toC {G : ℕ} (A : upper_half_plane_relation G ℚ) : upper_half_plane_relation G ℂ := A.map (Rat.cast : ℚ → ℂ)
def exists_uniform_bound_of_small_sq_integral {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (upper_half_plane_relation G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (upper_half_plane_relation G ℚ)))
def rational_block_condition (A : upper_half_plane_relation (g + r) ℚ) : Prop := PlaceSpecialization A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def lie_subspace_compatible (𝔩 : Lie (g + r)) (T : WittCoordinateLift (g + r)) : Prop :=
  T ∈ theta_coordinate_value_pow_four_transform g r ∧ (∀ A ∈ 𝔩, rational_block_condition A) ∧ ∀ A ∈ 𝔩, transfer_invariant_valuation_predicate T * toC A - toC A * transfer_invariant_valuation_predicate T ∈ exists_uniform_bound_of_small_sq_integral 𝔩
def SmallRangeSequence (𝔥 : Lie (g + r)) (T : WittCoordinateLift (g + r)) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ (∀ A ∈ 𝔥, rational_block_condition A) ∧ transfer_invariant_valuation_predicate T ∈ exists_uniform_bound_of_small_sq_integral 𝔥
def analytic_sequence_of_auxiliary_hypotheses (𝔩 : Lie (g + r)) (T₀ : WittCoordinateLift (g + r)) : Set (WittCoordinateLift (g + r)) := {T ∈ theta_coordinate_value_pow_four_transform g r | transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate T₀ ∈ exists_uniform_bound_of_small_sq_integral 𝔩}
def dyadic_quadratic_valuation_bound {G : ℕ} (𝔩 : Lie G) (T : WittCoordinateLift G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => derivation_to_triples T * toC A * stacked_period_matrix T) '' (𝔩 : Set (upper_half_plane_relation G ℚ))))
def subobject_of_weighted_submodule (T : WittCoordinateLift (g + r)) : Lie (g + r) := sInf {𝔥 | transfer_invariant_valuation_predicate T ∈ exists_uniform_bound_of_small_sq_integral 𝔥}
def bounded_doubled_coordinates (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def witt_lie_lift (𝔲 : Sub r) (T : WittCoordinateLift (g + r)) : Lie (g + r) := subobject_of_weighted_submodule T ⊔ bounded_doubled_coordinates g 𝔲
def exists_quartic_duplication_matrix (𝔥 : Lie (g + r)) : Set (upper_half_plane_relation (g + r) ℚ) :=
  {A ∈ 𝔥 | algebraic_descent_of_valuation_tests A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = algebraic_descent_of_valuation_tests (A * B - B * A)}}
def PolynomialExpressionBound (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : GermExpressionBound (g + r), laurent_series_compatible γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : upper_half_plane_relation (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ exists_derivation_over_algebraic_extension B = exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1}

def exists_bounded_rational_witness (T : WittCoordinateLift (g + r)) (y : power_series_order_ideal (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev is_admissible_complex_matrix (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × FiniteRelationWitnesses g M
def co (M : ℕ) (T : WittCoordinateLift (g + r)) (k : is_admissible_complex_matrix g r M) : ℂ := exists_bounded_rational_witness T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def iterated_ratio_analytic_criterion (g r M : ℕ) : Subgroup (GermExpressionBound (g + r)) :=
  Subgroup.closure {γ | laurent_series_compatible γ ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (co M T) (co M (arithmeticAction_1 γ.1 T))}
def compare_compatible_matrix_images {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def exi_110 (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def monomial_compatibility {M : ℕ} (𝔲 : Sub r) (β β' : is_admissible_complex_matrix g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (exi_110 k.1 ⬝ᵥ S *ᵥ exi_110 k.1)) = β'.sum fun k e => (e : ℚ) * (exi_110 k.1 ⬝ᵥ S *ᵥ exi_110 k.1)
structure dist_le_of_observable_family_close (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → is_admissible_complex_matrix g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.ProjectiveImageCriterion (theta_coordinate_value_pow_four_transform g r) (fun T => compare_compatible_matrix_images α (co M T)) 𝒯
  sep : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ theta_coordinate_value_pow_four_transform g r,
    HomogeneousEliminationData (compare_compatible_matrix_images α (co M T)) (compare_compatible_matrix_images α (co M T')) ↔ T' ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T)
  perm : ∀ π : FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', monomial_compatibility 𝔲 (α i) (α i')
  gen : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : Finset (is_admissible_complex_matrix g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, monomial_compatibility 𝔲 β β') →
    ∃ (γ : is_admissible_complex_matrix g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace dist_le_of_observable_family_close
variable {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲)
def θ (T : WittCoordinateLift (g + r)) : Fin D.n → ℂ := compare_compatible_matrix_images D.α (co M T)
abbrev exists_valuation_comparison_family := F.exists_valuation_comparison_family D.θ
def is_subalgebra_orbit_image (_ : dist_le_of_observable_family_close g r M 𝔲) (S : Set (WittCoordinateLift (g + r))) : Prop :=
  ∃ 𝔥 T, SmallRangeSequence 𝔥 T ∧ bounded_doubled_coordinates g 𝔲 ≤ 𝔥 ∧ S = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)
def map_aeval_eq_zero_of_ker_le (_ : dist_le_of_observable_family_close g r M 𝔲) (T : WittCoordinateLift (g + r)) : Set (WittCoordinateLift (g + r)) := mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T)
def BoundedCoefficientFamily (_ : dist_le_of_observable_family_close g r M 𝔲) (S : Set (WittCoordinateLift (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, SmallRangeSequence 𝔥 T ∧ PolynomialExpressionBound 𝔥 N ∧ S = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)
def exists_column_choice_for_det_product (K : Subfield ℂ) (T : WittCoordinateLift (g + r)) := F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) D.θ K T
def total_degree_aeval_le_sq (T : WittCoordinateLift (g + r)) : ℕ := F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (D.exists_column_choice_for_det_product F.Alg_100 T)
def laurent_linear_map (W : Set (WittCoordinateLift (g + r))) : ℤ := F.local_derivation_defect (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family D.is_subalgebra_orbit_image W
def theta_locus_at (V : Set (WittCoordinateLift (g + r))) (T : WittCoordinateLift (g + r)) : Prop := F.theta_locus_at (theta_coordinate_value_pow_four_transform g r) D.θ D.map_aeval_eq_zero_of_ker_le V T
def TwoPointTestFunction (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → WittCoordinateLift (g + r)) (q : WittCoordinateLift (g + r)) : Prop :=
  q ∈ theta_coordinate_value_pow_four_transform g r ∧ ∀ f ∈ F.complex_point_set D.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
end dist_le_of_observable_family_close
structure ConjugateLiftConditions (σ : ℂ ≃+* ℂ) (T T' : WittCoordinateLift (g + r)) (u : ℕ → upper_half_plane_relation (g + r) ℤ) : Prop where
  src : T ∈ theta_coordinate_value_pow_four_transform g r
  tgt : T' ∈ theta_coordinate_value_pow_four_transform g r
  pure : GaloisLevelCompatibility σ (local_component_lifting T) (local_component_lifting T') fun N => algebraic_descent_of_valuation_tests (u N)
  cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u N) (u N')
  row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    congruent_at_prime N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : power_series_order_ideal (g + r) → ℤ,
    σ (exists_bounded_rational_witness T fun i => (y i : ℚ) / N) = κ * exists_bounded_rational_witness T' fun i => ((u N' *ᵥ y) i : ℚ) / N
structure LieSubalgebraReduction (𝔮 𝔟 h_arg_4013 : Lie (g + r)) (𝔲 : Sub r) : Prop where
  le : 𝔟 ≤ 𝔮 ∧ 𝔮 ≤ 𝔟.normalizer ∧ h_arg_4013 ≤ 𝔮 ∧ bounded_doubled_coordinates g 𝔲 ≤ h_arg_4013 ⊓ 𝔟
  ex : ∀ T, SmallRangeSequence 𝔮 T → ∃ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 T, SmallRangeSequence h_arg_4013 T' ∧ dyadic_quadratic_valuation_bound (h_arg_4013 ⊓ 𝔟) T' = Module.finrank ℚ 𝔲
def cone_add_add_swap (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def polynomial_sum_bound {g₁ r₁ : ℕ} (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) : WittCoordinateLift ((g₁ + g) + (r₁ + r)) :=
  reindex (cone_add_add_swap g₁ r₁ g r) (cone_add_add_swap g₁ r₁ g r) (fromBlocks s 0 0 T)
def witt_curve_condition_1 (T : ℂ → WittCoordinateLift (g + r)) : Prop := DifferentiablePointGerm (exists_uniform_residue_bound T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ theta_coordinate_value_pow_four_transform g r
def witt_subspace_condition (g r M : ℕ) (𝔲 : Sub r) (V : Set (WittCoordinateLift (g + r))) : Prop := ∃ j₀ : Fin r,
  𝔲 = Submodule.span ℚ {single j₀ j₀ 1} ∧
    V ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) {T ∈ theta_coordinate_value_pow_four_transform g r | ∀ j ≠ j₀, ∀ a ≠ Fin.natAdd g j, T a (Fin.natAdd g j) = 0}
abbrev PolynomialListBounds := ∀ g r _M : ℕ, Sub r → Set (WittCoordinateLift (g + r)) → Prop
def box_parametrization_principle : PolynomialListBounds := fun _ _ _ _ _ => True
def IntegralMatrixHypotheses (P : ∀ (g r M : ℕ) (𝔲 : Sub r), dist_le_of_observable_family_close g r M 𝔲 → Prop) : Prop :=
  ∀ g, ThresholdIndexedPath fun M => ∀ r 𝔲 D, P g r M 𝔲 D

def matrix_submodule_hypothesis : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (dist_le_of_observable_family_close g r M 𝔲)
def matrix_submodule_condition_5 : Prop := ∀ g r σ (T : WittCoordinateLift (g + r)) τ' u₀, T ∈ theta_coordinate_value_pow_four_transform g r → GaloisLevelCompatibility σ (local_component_lifting T) τ' u₀ → ∀ L, 0 < L →
  ∃ T' u, ConjugateLiftConditions σ T T' u ∧ local_component_lifting T' = τ' ∧ (∀ N, algebraic_descent_of_valuation_tests (u N) = u₀ N) ∧
    ∀ j, u L *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1
def invariant_valuation_matrix_submodule_condition : Prop := ∀ g r σ (T T' : WittCoordinateLift (g + r)) u (𝔲 : Sub r), ConjugateLiftConditions σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
  dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T') T' = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T) T ∧ FinitePrefixPermutation u (exists_quartic_duplication_matrix (witt_lie_lift 𝔲 T)) (exists_quartic_duplication_matrix (witt_lie_lift 𝔲 T'))
def integral_matrix_spec_and_dimension_formula : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => F.Spec (theta_coordinate_value_pow_four_transform g r) D.θ D.is_subalgebra_orbit_image D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, SmallRangeSequence 𝔥 T → bounded_doubled_coordinates g 𝔲 ≤ 𝔥 →
    F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound 𝔥 T
def submodule_matrix_condition_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r (T : ℂ → WittCoordinateLift (g + r)) (c₀ : is_admissible_complex_matrix g r M), witt_curve_condition_1 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, lie_subspace_compatible 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (T 0)) ∧
    ∀ a b, complex_family_growth a (exists_uniform_residue_bound T) → complex_family_growth b (fun t => F.exists_intermediate_field_with_indep_generators (co M) c₀ (T t)) → dyadic_quadratic_valuation_bound 𝔩 (T 0) + 1 ≤ a + b
def valuation_transfer_matrix_submodule_condition : Prop := IntegralMatrixHypotheses fun g r _ 𝔲 D => ∀ V (T : ℂ → WittCoordinateLift (g + r)), F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V → witt_curve_condition_1 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → complex_family_growth 1 (exists_uniform_residue_bound T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) (T 0)) → D.theta_locus_at V (T 0)
def matrix_submodule_condition_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r (W : Set (WittCoordinateLift (g + r))), F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) W →
  ∃ (B : Set (WittCoordinateLift (g + r))) (h : WittCoordinateLift (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.exists_valuation_comparison_family (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) B) ∧
    (∀ T ∈ B, lie_subspace_compatible 𝔩 T ∧ B ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧ ∀ h_arg_6425, B ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T → 𝔩 ≤ h_arg_6425) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → GermExpressionBound (g + r)),
      (∀ i, γ i ∈ iterated_ratio_analytic_criterion g r M ∧ ∀ T ∈ B, arithmeticAction_1 (γ i).1 T ∈ B) ∧ ∀ Y, rational_block_condition Y →
        A * Y - Y * A = ∑ i, c i • (exists_derivation_over_algebraic_extension (γ i).1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1 - Y)
def matrix_submodule_compatibility : Prop := IntegralMatrixHypotheses fun g r _ _ D => ∀ (g₁ r₁ : ℕ) V (ε : ℝ), F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁, ∀ (k N : ℕ) (S : Finset (WittCoordinateLift (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (D.map_aeval_eq_zero_of_ker_le p) = k ∧ ∃ 𝔥, SmallRangeSequence 𝔥 (polynomial_sum_bound s p) ∧ PolynomialExpressionBound 𝔥 N ∧
      ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence 𝔥 (polynomial_sum_bound s T) → T ∈ D.map_aeval_eq_zero_of_ker_le p) →
    (∀ p ∈ S, ∀ q ∈ S, HomogeneousEliminationData (D.θ p) (D.θ q) → p = q) → C * (N : ℝ) ^ ε < S.card → ∃ p ∈ S, D.theta_locus_at V p

def SL : Prop := ∀ g r (𝔮 𝔟 : Lie (g + r)) (𝔲 : Sub r) T, SmallRangeSequence 𝔮 T → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → bounded_doubled_coordinates g 𝔲 ≤ 𝔟 →
  ∃ h_arg_4013 admissible_subobject, 𝔲 ≤ admissible_subobject ∧ LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject ∧ ((∀ A ∈ 𝔮, ∀ B ∈ 𝔮, IsNilpotent A → IsNilpotent B → algebraic_descent_of_valuation_tests A = 0 →
    algebraic_descent_of_valuation_tests B = 0 → A * B - B * A ∈ bounded_doubled_coordinates g 𝔲) → admissible_subobject = 𝔲)
def tripotent_analytic_subfield_condition : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => ∀ (𝔮 : Lie (g + r)) (𝒰 : Ultrafilter ℕ) (p : ℕ → WittCoordinateLift (g + r)) (z : ℕ),
  bounded_doubled_coordinates g 𝔲 ≤ 𝔮 → 0 < z → (∀ m, SmallRangeSequence 𝔮 (p m) ∧ D.total_degree_aeval_le_sq (p m) = z) → ∃ 𝔟 q, bounded_doubled_coordinates g 𝔲 ≤ 𝔟 ∧ 𝔟 ≤ 𝔮 ∧
    SmallRangeSequence (𝔮 ⊓ 𝔟.normalizer) q ∧ D.TwoPointTestFunction F.Alg_100 𝒰 p q ∧ Module.finrank ℚ 𝔲 < dyadic_quadratic_valuation_bound 𝔟 q ∧
    ∀ h_arg_4013 admissible_subobject (D₁ : dist_le_of_observable_family_close g r M admissible_subobject), LieSubalgebraReduction (𝔮 ⊓ 𝔟.normalizer) 𝔟 h_arg_4013 admissible_subobject → ∃ (a a' : ℕ → WittCoordinateLift (g + r)), ∃ q' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 q,
      SmallRangeSequence h_arg_4013 q' ∧ D₁.TwoPointTestFunction F.Alg_100 𝒰 a' q' ∧ ∀ᶠ m in (𝒰 : Filter ℕ), D.exists_column_choice_for_det_product F.Alg_100 (a m) = D.exists_column_choice_for_det_product F.Alg_100 (p m) ∧
        a' m ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 (a m) ∧ lie_subspace_compatible 𝔟 (a m) ∧ SmallRangeSequence h_arg_4013 (a' m) ∧ D₁.total_degree_aeval_le_sq (a' m) = 0 ∧
        dyadic_quadratic_valuation_bound 𝔟 q + D₁.total_degree_aeval_le_sq q' + z ≤ dyadic_quadratic_valuation_bound (𝔟 ⊓ witt_lie_lift 𝔲 (a m)) (a m) + D.total_degree_aeval_le_sq q
def bounded_hypersurface_condition_2 (cls : PolynomialListBounds) : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → WittCoordinateLift (g + r)) q,
  (∀ m, p m ∈ theta_coordinate_value_pow_four_transform g r) → D.TwoPointTestFunction F.Alg_100 𝒰 p q → cls g r M 𝔲 (D.exists_column_choice_for_det_product F.Alg_100 q) →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 q) ≤ D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 (p m))
def polynomial_list_criterion (cls : PolynomialListBounds) : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => ∀ V, F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V → cls g r M 𝔲 V →
  {W | F.domain_pair_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family D.is_subalgebra_orbit_image V W}.Finite

def polynomial_list_admissible (cls : PolynomialListBounds) : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => ∀ (E : Subfield ℂ) V, FiniteDimensional ℚ E →
  ex (1 / (2 * M ^ 2)) ∈ E → F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set D.θ E) V → cls g r M 𝔲 V → ∃ c k : ℕ,
    ∀ d, ∀ p ∈ V, F.complex_polynomial_ideal_degree_condition E d (D.θ p) → ¬ D.theta_locus_at V p → D.BoundedCoefficientFamily (D.map_aeval_eq_zero_of_ker_le p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : WittCoordinateLift (g + r)) (𝔫 : Lie (g + r)), (∀ y ∈ E, σ y = y) ∧ F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) D.θ σ p p' ∧
        lie_subspace_compatible 𝔫 p' ∧ bounded_doubled_coordinates g 𝔲 ≤ 𝔫 ∧ analytic_sequence_of_auxiliary_hypotheses 𝔫 p' ⊆ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p') p' ∧ Module.finrank ℚ 𝔲 < dyadic_quadratic_valuation_bound 𝔫 p' ∧ PolynomialExpressionBound 𝔫 c
def projective_image_growth_condition_1 : Prop := (polynomial_list_admissible witt_subspace_condition → small_parameter_valuation_of_matrix_subgroup) ∧ (polynomial_list_admissible box_parametrization_principle → small_parameter_valuation_of_germ_subgroup ∧ small_parameter_valuation_of_matrix_subgroup)

theorem mollified_local_test_estimate {A : Type} : @is_admissible_matrix.Closed_1 A = @F.Closed_1 A := rfl
theorem cone_polynomial_dyadic_condition {A : Type} : @is_admissible_matrix.witt_lift_matrix_differential_condition A = @F.witt_lift_matrix_differential_condition A := rfl
theorem cone_polynomial_family_condition {A : Type} : @is_admissible_matrix.matrix_differential_condition_5 A = @F.matrix_differential_condition_5 A := rfl
end is_admissible_matrix
