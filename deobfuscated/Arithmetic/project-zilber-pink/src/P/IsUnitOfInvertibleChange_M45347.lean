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
theorem hom_ext_of_app_eq {G : Type} [Group G] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction G M} {b : AdmissibleSubobjectAction G N}
    {i j : AdmissibleActionHom a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
theorem exists_dense_admissible_scales (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, measure_scale_condition p m (l n) := by
  obtain ⟨t, polynomial_criterion_of_level_bounds, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    (countable_exceptional_measure_scales (p := p) m) fun x _ => dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n => not_not.1 fun h => Set.mem_iInter₂.1 (polynomial_criterion_of_level_bounds ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem compatible_theta_pair_of_frame_independence {σ : LocalMatrixApproximation K p} {Y P γ δ} (hY : σ.BaseChangeCompatibility Y γ) (hP : σ.BaseChangeCompatibility P δ) (hc : theta_transformation_law Y P)
    (hu : P.equivariant_pair_condition) (h : CompatibleThetaPair (σ.B.frame_vanishing_and_independence γ) (σ.B.frame_vanishing_and_independence δ)) : CompatibleThetaPair Y P := by
  have e := hY.operator_relations_of_anticommutation.local_sections_of_radial_contraction hP.operator_relations_of_anticommutation hc
  have n : ∀ {Z γ}, σ.BaseChangeCompatibility Z γ → isi_100 ((σ.B.frame_vanishing_and_independence γ).f 0) ^ 2 = isi_100 (Z.f 0) ^ 2 := fun h =>
    (pairing_self_eq_norm_sq _).symm.trans ((h.operator_relations_of_anticommutation.local_sections_of_radial_contraction h.operator_relations_of_anticommutation (theta_transformation_refl _)).2.trans (pairing_self_eq_norm_sq _))
  have hS : Y.S = (σ.B.frame_vanishing_and_independence γ).S := (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1
    ((σ.square_eq_galois_weight hY).trans (σ.B.frame_square_eq_galois_weight σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← field_tower_derivation_property_of_uniformity, ← field_tower_derivation_property_of_uniformity, pairing_quadratic_formula hc, pairing_quadratic_formula e.1, e.2, n hY, n hP]
structure Over (σ τ : LocalMatrixApproximation K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.coordinate_le_of_le E.i
  frame_vanishing_and_independence : ∀ γ, τ.B.frame_vanishing_and_independence γ = (σ.B.frame_vanishing_and_independence γ).coordinate_le_of_le E.i'
theorem push_over (σ : LocalMatrixApproximation K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.frame_coordinate_commutes σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.is_unit_of_invertible_change {σ τ : LocalMatrixApproximation K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.BaseChangeCompatibility Y γ) :
    τ.BaseChangeCompatibility (Y.coordinate_le_of_le E.i) γ :=
  ⟨by rw [h.X]; exact (transformation_law_reindex_iff E.i).2 hY.compat, by rw [h.frame_vanishing_and_independence]; exact E.bound_of_prescribed_local_factors hY.operator_relations_of_anticommutation⟩
theorem exists_equivariant_approximating_sequence (s : ℕ → LocalMatrixApproximation K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : LocalMatrixApproximation K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : EquivariantVectorCovectorFamily (s n).S.src.a), (Y.coordinate_le_of_le (E n).i).coordinate_le_of_le (L (n + 1)).i = Y.coordinate_le_of_le (L n).i := by
  obtain ⟨T, L, hL⟩ := exists_compatible_limit_maps (fun n => (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨hom_ext_of_app_eq (hL n).1, hom_ext_of_app_eq (hL n).2⟩
  have hX n : (s n).X.coordinate_le_of_le (L n).i = (s 0).X.coordinate_le_of_le (L 0).i ∧
      ∀ γ, ((s n).B.frame_vanishing_and_independence γ).coordinate_le_of_le (L n).i' = ((s 0).B.frame_vanishing_and_independence γ).coordinate_le_of_le (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ => by rw [(h n).frame_vanishing_and_independence, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n => ⟨(hX n).1.symm, fun γ =>
    ((s 0).B.frame_coordinate_commutes (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y => congrArg Y.coordinate_le_of_le (k n).1⟩

end Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
