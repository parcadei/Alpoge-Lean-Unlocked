import P.HomogeneousVanishingBound_M21158
import P.IntegralZeroSetBounds_M73250
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

structure GrowthDualityHypotheses : Prop where
  exists_map_of_projective_relations : NormalLevelSubgroup
  loc : CoordinateFrameHypotheses
  laurent : Local_1.SmallPolynomialParametrization
  gauge : SubmoduleSystem.WeightedRingFiltration
  valuation_transfer_condition_3 : FiniteValuationWeights.relative_valuation_condition_1
  valuation_transfer_estimate : FiniteValuationWeights.valued_extension_hypothesis_5
  reindex_places : FiniteValuationWeights.valued_extension_conclusion
  finite_field_subset_condition_3 : FiniteValuationWeights.relative_field_condition_2
  valuation_comparison_condition_26 : FiniteValuationWeights.relative_place_hypothesis
  valuation_restriction_condition_30 : FiniteValuationWeights.relative_valuation_estimate
  extended_local_parameter : FiniteValuationWeights.valued_field_comparison
  drop : FiniteValuationWeights.field_extension_and_tuple_algebraicity
  rings : discriminant_error_bound.ValuationRingParametrization
  one : discriminant_error_bound.zero_set_valuation_restriction_condition
  deg : discriminant_error_bound.valuation_extension_hypothesis_2
  mul : discriminant_error_bound.valuation_restriction_hypothesis_1
  discriminant_error_control : discriminant_error_bound.valuation_restriction_condition_1
  monodromy_comparison_of_scale_bounds : discriminant_error_bound.valued_subfield_condition_5
  val : Val.EquivariantRadialContraction

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def exists_ball_differentiable_scaled_chart (n : ℕ) : Set F := {q | q ∈ X.R n 0 ∧ frame_valuation X n b q ≤ 1}

def valuation_bounded_set : Set F := {φ | ∃ a ∈ exists_ball_differentiable_scaled_chart X b 7, ∃ a' ∈ exists_ball_differentiable_scaled_chart X b 7, φ = a * X.D a' - a' * X.D a}

def prods_1 (A B : Set F) : Set F := {φ | ∃ a ∈ A, ∃ a' ∈ B, φ = a * a'}

variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)

def comparison_condition_at (β : S.monodromy_comparison_condition) (a : F) : Prop := ∃ a₁ ∈ M.Pol_101 β, ∃ a₂ ∈ M.Pol_101 β, a = M.par β * a₁ + M.par (S.adj_100 β) * a₂

def local_sections_eq_near_of_eq (n : ℕ) (β : S.monodromy_comparison_condition) (q : F) : S.K β.1 := M.red β.1 (q * M.gen X β ^ n)

def weighted_order_bound (β : S.monodromy_comparison_condition) (y : S.K β.1) : Prop := y ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le y = if β ∈ S.filtration_data_of_injective_cast then 1 else 0

def GradedOperatorExpansion (S : FiniteFieldFamily L) (E : Finset S.monodromy_comparison_condition) : Prop := E ⊆ S.level_seven_fiber_relations ∧ ∀ β ∈ S.level_seven_fiber_relations, β ∈ E ↔ S.nonproportional_of_distinct_unit_residues β ∉ E

structure IndicatorDecomposition (T : Set S.ι) (l : ℝ) : Prop where
  finite_valuation_data_1 : S.LowValenceSubset T
  two : ∀ i ∈ T, S.val i = 2
  map_aeval_eq_aeval_map_of_compatible : S.degree_nonneg_and_genus_zero_of_degree_zero
  alt : ∀ γ ∈ S.filtration_data_of_injective_cast, γ.1 ∉ T → (S.d γ.1 = 0 ↔ 0 < S.d (S.next T γ).1)
  one : ∀ γ ∈ S.filtration_data_of_injective_cast, ∀ γ' ∈ S.filtration_data_of_injective_cast, γ ≠ γ' → γ.1 = γ'.1 → γ.1 ∉ T → S.d γ.1 = 0 →
    ((S.adj_100 γ).1 ∈ T ↔ (S.adj_100 γ').1 ∉ T)
  len : ∀ γ ∈ S.level_seven_fiber_relations, if (S.adj_100 γ).1 ∈ T then l < M.sum_nat_abs_coeff_le γ else M.sum_nat_abs_coeff_le γ = l

structure ContractingGradedExpansion (E : Finset S.monodromy_comparison_condition) (μ : Ω) : Prop where
  submodule_valuation_law : S.valuative_submodule_condition
  mat_110 : GradedOperatorExpansion S E
  small : μ ≠ 0 ∧ b μ < 1
  len : ∀ β ∈ E, M.sum_nat_abs_coeff_le (S.nonproportional_of_distinct_unit_residues β) = eta_100 (b μ) ∧ eta_100 (b μ) < M.sum_nat_abs_coeff_le β

structure MarkedNodePair (E : Finset S.monodromy_comparison_condition) (k : ℕ) (s t : F) : Prop where
  mem : s ∈ exists_ball_differentiable_scaled_chart X b k ∧ t ∈ exists_ball_differentiable_scaled_chart X b k ∧ s ≠ 0
  node : ∀ β ∈ S.filtration_data_of_injective_cast, comparison_condition_at M β (s * M.gen X β ^ k) ∧ comparison_condition_at M β (t * M.gen X β ^ k)
  long : ∀ β ∈ E, β.2.valuation_pow_degree_le_of_total_degree_le (local_sections_eq_near_of_eq X M k β s) = 1 ∧ β.2.finrank_le_sum_local_contributions 2 (local_sections_eq_near_of_eq X M k β t)
  short : ∀ β ∈ S.level_seven_fiber_relations, β ∉ E → β.2.valuation_pow_degree_le_of_total_degree_le (local_sections_eq_near_of_eq X M k β s) = 1 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (local_sections_eq_near_of_eq X M k β t) = 1
  smooth : ∀ β ∉ S.filtration_data_of_injective_cast, 0 < S.d β.1 → β.2.val (local_sections_eq_near_of_eq X M k β s) ≠ 0 ∨ β.2.val (local_sections_eq_near_of_eq X M k β t) ≠ 0

def pair_decomposition_compatible_1 (β : S.monodromy_comparison_condition) (k : ℕ) (s t a : F) : Prop :=
  ∃ u ∈ M.Pol_101 β, ∃ v ∈ M.Pol_101 β, a = s * M.gen X β ^ k * u + t * M.gen X β ^ k * v

omit [Algebra L Ω] in
theorem exists_scaled_chart_comparison (P : Finset S.monodromy_comparison_condition) (η : F) :
    η ∈ valuation_locus_1 X b M P ↔ η ∈ exists_ball_differentiable_scaled_chart X b 2 ∧ ∀ β ∈ P, comparison_condition_at M β (η * M.gen X β ^ 2) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section IndependentSum

variable {b} {A B : Set F}

theorem simultaneous_witness_eq_sum (A : Set F) : exists_simultaneous_valuation_witness (hom_100 b) A = Submodule.span b.integer A := by
  ext φ
  rw [SetLike.mem_coe, Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, q, h, rfl⟩
    exact ⟨n, fun i => ⟨c i, by exact_mod_cast (h i).2⟩, fun i => ⟨q i, (h i).1⟩, rfl⟩
  · rintro ⟨n, c, q, rfl⟩
    exact ⟨n, fun i => c i, fun i => q i, fun i => ⟨(q i).2, by exact_mod_cast (c i).2⟩, rfl⟩

theorem mem_valuation_witness {a : F} (h : a ∈ A) : a ∈ exists_simultaneous_valuation_witness (hom_100 b) A := by
  rw [simultaneous_witness_eq_sum]; exact Submodule.subset_span h

theorem valuation_witness_zero : (0 : F) ∈ exists_simultaneous_valuation_witness (hom_100 b) A := by
  rw [simultaneous_witness_eq_sum]; exact Submodule.zero_mem _

theorem weierstrass_operator_add {a a' : F} (h : a ∈ exists_simultaneous_valuation_witness (hom_100 b) A) (h' : a' ∈ exists_simultaneous_valuation_witness (hom_100 b) A) : a + a' ∈ exists_simultaneous_valuation_witness (hom_100 b) A := by
  rw [simultaneous_witness_eq_sum] at *; exact Submodule.add_mem _ h h'

theorem valuation_witness_smul {a : F} {c : Ω} (hc : b c ≤ 1) (h : a ∈ exists_simultaneous_valuation_witness (hom_100 b) A) : c • a ∈ exists_simultaneous_valuation_witness (hom_100 b) A := by
  rw [simultaneous_witness_eq_sum] at *; exact Submodule.smul_mem _ (⟨c, hc⟩ : b.integer) h

theorem valuation_witness_sum_smul {ι : Type} (s : Finset ι) (a : ι → F) (h : ∀ i ∈ s, a i ∈ exists_simultaneous_valuation_witness (hom_100 b) A) :
    ∑ i ∈ s, a i ∈ exists_simultaneous_valuation_witness (hom_100 b) A := by
  rw [simultaneous_witness_eq_sum] at *; exact Submodule.sum_mem _ h

theorem property_of_mem_valuation_locus (p : F → Prop) (h0 : p 0) (hA : ∀ a ∈ A, p a) (log_height_add_le_of_finrank_le : ∀ a a', p a → p a' → p (a + a'))
    (hs : ∀ (c : Ω) a, b c ≤ 1 → p a → p (c • a)) {a : F} (h : a ∈ exists_simultaneous_valuation_witness (hom_100 b) A) : p a := by
  rw [simultaneous_witness_eq_sum] at h
  induction h using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact log_height_add_le_of_finrank_le x y hx hy
  | smul c x _ hx => exact hs c x c.2 hx

theorem map_mem_valuation_witness (f : F →ₗ[Ω] F) (hf : ∀ a ∈ A, f a ∈ exists_simultaneous_valuation_witness (hom_100 b) B) {a : F} (h : a ∈ exists_simultaneous_valuation_witness (hom_100 b) A) :
    f a ∈ exists_simultaneous_valuation_witness (hom_100 b) B :=
  property_of_mem_valuation_locus (fun a => f a ∈ exists_simultaneous_valuation_witness (hom_100 b) B) (by simpa using valuation_witness_zero) hf
    (fun _ _ h h' => by simpa using weierstrass_operator_add h h') (fun _ _ hc h => by simpa using valuation_witness_smul hc h) h

theorem valuation_witness_mono (hAB : A ⊆ exists_simultaneous_valuation_witness (hom_100 b) B) : exists_simultaneous_valuation_witness (hom_100 b) A ⊆ exists_simultaneous_valuation_witness (hom_100 b) B := fun _ h => map_mem_valuation_witness .id hAB h

end IndependentSum

end w_arith.ValuedFieldExtensions_5.Loc
