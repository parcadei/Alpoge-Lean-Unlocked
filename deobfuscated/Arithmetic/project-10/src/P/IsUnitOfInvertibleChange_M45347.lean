module

public import P.IntegralPolynomialExtensionLemma_M77164

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantVectorCovectorFamily

theorem hom_ext_of_app_eq {G : Type} [Group G] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction G M} {b : AdmissibleSubobjectAction G N} {i j : AdmissibleActionHom a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := int_102.Hom.ext h
  rfl

theorem exists_dense_admissible_scales (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, measure_scale_condition p m (l n) := by
  have dense : Dense {l : ℝ≥0 | measure_scale_condition p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((countable_exceptional_measure_scales (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem compatible_theta_pair_of_frame_independence {σ : LocalMatrixApproximation K p} {Y P γ δ} (hY : σ.BaseChangeCompatibility Y γ) (hP : σ.BaseChangeCompatibility P δ) (hc : theta_transformation_law Y P) (hu : P.equivariant_pair_condition)
    (h : CompatibleThetaPair (σ.B.frame_vanishing_and_independence γ) (σ.B.frame_vanishing_and_independence δ)) : CompatibleThetaPair Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (matrix_norm_nonneg _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = field_tower_derivation_property_of_uniformity Y P ^ 2
  rw [σ.square_eq_galois_weight hY, ← σ.B.frame_square_eq_galois_weight σ.S.tgt.one, h.eq, pairing_quadratic_formula h.compat, pairing_quadratic_formula hc, (hY.operator_relations_of_anticommutation.local_sections_of_radial_contraction hP.operator_relations_of_anticommutation hc).2,
    hY.operator_relations_of_anticommutation.1, hP.operator_relations_of_anticommutation.1, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, norm_map_1]

structure Over (σ τ : LocalMatrixApproximation K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.coordinate_le_of_le E.i
  frame_vanishing_and_independence : ∀ γ, τ.B.frame_vanishing_and_independence γ = (σ.B.frame_vanishing_and_independence γ).coordinate_le_of_le E.i'
theorem push_over (σ : LocalMatrixApproximation K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.frame_coordinate_commutes σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.is_unit_of_invertible_change {σ τ : LocalMatrixApproximation K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.BaseChangeCompatibility Y γ) :
    τ.BaseChangeCompatibility (Y.coordinate_le_of_le E.i) γ :=
  ⟨h.X ▸ (transformation_law_reindex_iff E.i).2 hY.compat, h.frame_vanishing_and_independence γ ▸ E.bound_of_prescribed_local_factors hY.operator_relations_of_anticommutation⟩

theorem exists_equivariant_approximating_sequence (s : ℕ → LocalMatrixApproximation K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : LocalMatrixApproximation K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : EquivariantVectorCovectorFamily (s n).S.src.a), (Y.coordinate_le_of_le (E n).i).coordinate_le_of_le (L (n + 1)).i = Y.coordinate_le_of_le (L n).i := by
  obtain ⟨T, L, hL⟩ := exists_compatible_limit_maps (fun n => (s n).S) E
  have src : ∀ n (Y : EquivariantVectorCovectorFamily (s n).S.src.a), (Y.coordinate_le_of_le (E n).i).coordinate_le_of_le (L (n + 1)).i = Y.coordinate_le_of_le (L n).i := fun n Y =>
    congrArg Y.coordinate_le_of_le (hom_ext_of_app_eq (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : EquivariantVectorCovectorFamily (s n).S.tgt.a), (Y.coordinate_le_of_le (E n).i').coordinate_le_of_le (L (n + 1)).i' = Y.coordinate_le_of_le (L n).i' := fun n Y =>
    congrArg Y.coordinate_le_of_le (hom_ext_of_app_eq (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact push_over _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.frame_vanishing_and_independence, (h n).frame_vanishing_and_independence, tgt]⟩

end Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
