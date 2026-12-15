module

public import P.PairedIntegralsEqDiagonal_M44720
public import P.ExistsResidueSpecialization_M07125
import P.ExistsBoundedMatrixChain_M26448
import P.ExistsInvariantCompatibleSubspace_M08945

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → residue_linear_subgroup p := (witt_matrix_estimate ι).choose
structure CompatibleScaleExtensions (ι : ℕ ↪ ℕ) (S T : ScaleStepHypotheses K (residue_linear_subgroup p)) where
  E : Ext S T
  E' : Ext S (T.exists_residue_specialization (exists_reindex_transcendence_basis p ι))
  pairing_eq_of_eventually_eq : ∀ x y t, (∀ᶠ n in atTop, matrix_family_bilinear_form (S.src.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι n) x) y = t) →
    matrix_family_bilinear_form (E'.i.adjoint_sub_eq_smul_imaginary_unit x) (E.i.adjoint_sub_eq_smul_imaginary_unit y) = t
  pairing_eq_of_eventually_eq_1 : ∀ x y t, (∀ᶠ n in atTop, matrix_family_bilinear_form (S.tgt.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι n) x) y = t) →
    matrix_family_bilinear_form (E'.i'.adjoint_sub_eq_smul_imaginary_unit x) (E.i'.adjoint_sub_eq_smul_imaginary_unit y) = t
private theorem bounded_ultrafilter_limit {M Ω : Fin_101.{0} K} (U : SubobjectUltraproduct (hyperfilter ℕ) (fun _ => M) Ω) (one : M.paired_integrals_eq_diagonal = 1)
    {x : ℕ → M.F} (hx : ultrafilter_bounded (hyperfilter ℕ) (N := fun _ => M) x) (y : M.F) {t : ℝ}
    (h : ∀ᶠ n in atTop, matrix_family_bilinear_form (x n) y = t) : matrix_family_bilinear_form (U.lim x) (U.lim fun _ => y) = t :=
  tendsto_nhds_unique (U.tendsto_bilinear_form_1 (fun _ => one) hx (ultrafilter_bounded.const y))
    (tendsto_const_nhds.congr' (Eventually.mono (Nat.hyperfilter_le_atTop h) fun _ e => e.symm))
theorem exists_subset_shift_of_norm_le (ι : ℕ ↪ ℕ) (S : ScaleStepHypotheses K (residue_linear_subgroup p)) : ∃ T, Nonempty (CompatibleScaleExtensions ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (hyperfilter ℕ) S
  have hc (g : residue_linear_subgroup p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      approx p ι n * g * (approx p ι n)⁻¹ = exists_reindex_transcendence_basis p ι g := Nat.hyperfilter_le_atTop
        ((witt_matrix_estimate ι).choose_spec.2.2.1 g)
  obtain ⟨j, hj⟩ := FiniteProbabilityActions.exists_coprime_polynomial_pair ⟨E.U, E.act⟩ (approx p ι) (exists_reindex_transcendence_basis p ι) hc
  obtain ⟨j', hj'⟩ := FiniteProbabilityActions.exists_coprime_polynomial_pair ⟨E.U', E.act'⟩ (approx p ι) (exists_reindex_transcendence_basis p ι) hc
  refine ⟨T, ⟨E.toExt, ⟨j, j', fun x => ?_⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · change T.d.adjoint_sub_eq_smul_imaginary_unit (j.adjoint_sub_eq_smul_imaginary_unit x) = j'.adjoint_sub_eq_smul_imaginary_unit (S.d.adjoint_sub_eq_smul_imaginary_unit x)
    rw [(hj x).2, E.map_ultralimit (hj x).1, (hj' _).2]
    simp only [EquivariantSubobjectMap.map_action_1]
  · show matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit x) _ = t
    rw [(hj x).2, E.embedding_eq_constant_limit_1]; exact bounded_ultrafilter_limit E.U S.src.one (hj x).1 y h
  · show matrix_family_bilinear_form (j'.adjoint_sub_eq_smul_imaginary_unit x) _ = t
    rw [(hj' x).2, E.embedding_eq_constant_ultralimit]; exact bounded_ultrafilter_limit E.U' S.tgt.one (hj' x).1 y h
section approximation_condition
variable {ι : ℕ ↪ ℕ} {O P : ProbabilityAction K (residue_linear_subgroup p)} (i : AdmissibleActionHom O.a P.a)
  (j : AdmissibleActionHom O.a (P.a.comp (exists_reindex_transcendence_basis p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, matrix_family_bilinear_form (O.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι n) x) y = t) → matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) = t)
include h
private theorem adjoint_eq_of_eventually_eq {x y} (e : ∀ᶠ n in atTop, O.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι n) x = y) :
    j.adjoint_sub_eq_smul_imaginary_unit x = i.adjoint_sub_eq_smul_imaginary_unit y := by
  obtain ⟨n, hn⟩ := e.exists
  have hxy : matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) = matrix_family_bilinear_form y y := h x y _ (e.mono fun m hm => by rw [hm])
  have hx : matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit x) (j.adjoint_sub_eq_smul_imaginary_unit x) = matrix_family_bilinear_form y y :=
    (map_preserves_bilinear_form_1 _ _ x x).trans (hn ▸ (map_preserves_bilinear_form_1 _ _ x x).symm)
  have hy : matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit y) (i.adjoint_sub_eq_smul_imaginary_unit y) = matrix_family_bilinear_form y y := map_preserves_bilinear_form_1 _ _ y y
  simp only [matrix_family_bilinear_form, dist_self] at hx hy hxy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
private theorem equivariance_of_coordinate_restriction (X : EquivariantVectorCovectorFamily O.a) : (X.coordinate_le_of_le j).Eqv ((X.coordinate_le_of_le i).exists_residue_specialization ι) := by
  refine ⟨adjoint_eq_of_eventually_eq i j h ?_, adjoint_eq_of_eventually_eq i j h ?_⟩ <;> unfold approx
  · filter_upwards [(witt_matrix_estimate ι).choose_spec.1 (e p 0)] with n hn
    rw [X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), hn]
  · filter_upwards [(witt_matrix_estimate ι).choose_spec.2.1 _ (coordinate_functional_condition (p := p) 0)] with n hn
    rw [X.dual_equivariant _ _ (coordinate_functional_condition 0)]
    exact congrArg X.H hn
end approximation_condition
private theorem bilinear_action_eq_inverse_action {M : Fin_101.{0} K} (a : AdmissibleSubobjectAction G M) (g : G) (x y : M.F) :
    matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) y = matrix_family_bilinear_form x (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ y) := by
  conv_lhs => rw [← a.unit_action_apply y, ← mul_inv_cancel g, a.action_mul_apply_1]
  exact map_preserves_bilinear_form_1 _ _ x _
namespace CompatibleScaleExtensions
variable {ι : ℕ ↪ ℕ} {S T : ScaleStepHypotheses K (residue_linear_subgroup p)} (σ : CompatibleScaleExtensions ι S T)
theorem map_sub_sum_zsmul (X : EquivariantVectorCovectorFamily S.src.a) : (X.coordinate_le_of_le σ.E'.i).Eqv ((X.coordinate_le_of_le σ.E.i).exists_residue_specialization ι) :=
  equivariance_of_coordinate_restriction σ.E.i σ.E'.i σ.pairing_eq_of_eventually_eq X
theorem coordinate_specialization_equiv (X : EquivariantVectorCovectorFamily S.tgt.a) : (X.coordinate_le_of_le σ.E'.i').Eqv ((X.coordinate_le_of_le σ.E.i').exists_residue_specialization ι) :=
  equivariance_of_coordinate_restriction σ.E.i' σ.E'.i' σ.pairing_eq_of_eventually_eq_1 X
theorem coo_107 (X : EquivariantVectorCovectorFamily S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, indexed_coordinate_functional p n v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (X.F v) (X.H ψ) A) (v ψ)
    (wed_100 : indexed_coordinate_functional p (ι n) v = 0) (hψ : etale_chart_condition p ψ) (h' : ψ v ≠ 0) :
    Mri_100.filtration_pair_compatible_1 ((X.coordinate_le_of_le σ.E.i).F v) ((X.coordinate_le_of_le σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have zero : ∀ᶠ m in atTop, matrix_family_bilinear_form (S.src.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι m) (Mri_100.algebraic_independent_of_adjoin_eq_top A)) (X.F v) = 0 ∧
      matrix_family_bilinear_form (S.src.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι m) (Mri_100.algebraic_independent_of_adjoin_eq_top A)) (X.H ψ) = 0 := by
    unfold approx
    filter_upwards [(witt_matrix_estimate ι).choose_spec.2.1 _ (coordinate_functional_condition (p := p) n)] with m hm
    generalize (witt_matrix_estimate (p := p) ι).choose m = g at hm ⊢
    have height_cons_one_le_sum : v ≠ 0 := fun e => h' (by rw [e, map_zero])
    have hw : indexed_coordinate_functional p n ((g⁻¹ : residue_linear_subgroup p).1 v) = 0 := by
      change chart_action_reindex g (indexed_coordinate_functional p n) v = 0
      rw [hm, reindex_coordinate_functional, wed_100]
    have hw' : chart_action_reindex g⁻¹ ψ ((g⁻¹ : residue_linear_subgroup p).1 v) ≠ 0 := by
      change ψ ((g⁻¹ : residue_linear_subgroup p).1.symm ((g⁻¹ : residue_linear_subgroup p).1 v)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
    rw [bilinear_action_eq_inverse_action, bilinear_action_eq_inverse_action, X.equivariant_on_nonzero _ _ height_cons_one_le_sum, X.dual_equivariant _ _ hψ]
    exact X.character_separation_of_nonvanishing (.inr (coordinate_functional_condition n)) h hw (hψ.chart_action_reindex _) hw'
  have hA : Mri_100.algebraic_independent_of_adjoin_eq_top (σ.E'.i.hom.app Unit A) = σ.E'.i.adjoint_sub_eq_smul_imaginary_unit (Mri_100.algebraic_independent_of_adjoin_eq_top A) := (residual_independence_map _ _ A).symm
  change matrix_family_bilinear_form _ (σ.E.i.adjoint_sub_eq_smul_imaginary_unit _) + matrix_family_bilinear_form _ (σ.E.i.adjoint_sub_eq_smul_imaginary_unit _) = 0
  rw [hA, σ.pairing_eq_of_eventually_eq _ _ _ (zero.mono fun _ e => e.1),
    σ.pairing_eq_of_eventually_eq _ _ _ (zero.mono fun _ e => e.2), add_zero]
end CompatibleScaleExtensions
def AdmissibleActionHom.transfer_twist {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
    (i : AdmissibleActionHom (a.comp (local_component_lifting p)) b) : AdmissibleActionHom a (b.comp (local_component_lifting p)) where
  hom := i.hom
  eta_100 := i.eta_100
  modular_action_equivariance g ι _ S := by
    have h := i.modular_action_equivariance (local_component_lifting p g) ι S
    simp only [AdmissibleSubobjectAction.comp, conjugate_matrix_action_involutive] at h
    exact h
def Ext.transfer_twist {S T : ScaleStepHypotheses K (residue_linear_subgroup p)} (E : Ext (S.exists_residue_specialization (local_component_lifting p)) T) : Ext S (T.exists_residue_specialization (local_component_lifting p)) :=
  ⟨E.i.transfer_twist, E.i'.transfer_twist, E.comm⟩
theorem exists_invariant_compatible_subspace (O : ProbabilityAction K G) (V : O.M.F) (hV : ∀ g, O.a.adjoint_sub_eq_smul_imaginary_unit g V = V) :
    ∃ (O' : ProbabilityAction K G) (c : EquivariantSubobjectMap O.a O'.a) (V' : O'.M.F),
      Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap V V' ∧ ∀ g, O'.a.adjoint_sub_eq_smul_imaginary_unit g V' = V' :=
  MeasureWeights.exists_invariant_compatible_subspace O V hV
theorem weighted_matrix_of_compatible_pair {M N : Fin_101.{0} K} {c : Fin_101.MeasurePreservingSubmoduleMap M N} {V V'} (h : Fin_101.CompatibleMeasureSubspaces c V V')
    {x x' : M.F} (ho : Mri_100.compatible_ring_filtrations x x') (hk : Mri_100.weighted_witt_matrix_condition x x' V) : Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') ∧
      Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') (c.adjoint_sub_eq_smul_imaginary_unit V) ∧ Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') V' :=
  MeasureWeights.weighted_matrix_of_compatible_pair h ho hk
theorem exists_equivariant_scale_extension (S : ScaleStepHypotheses K G) (b b' : S.src.M.F) (h : Mri_100.compatible_ring_filtrations (S.d.adjoint_sub_eq_smul_imaginary_unit b) (S.d.adjoint_sub_eq_smul_imaginary_unit b'))
    (hb : ∀ g, S.src.a.adjoint_sub_eq_smul_imaginary_unit g b = b) (hb' : ∀ g, S.src.a.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    ∃ (T : ScaleStepHypotheses K G) (E : Ext S T) (c : EquivariantSubobjectMap S.src.a T.src.a),
      Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap b (E.i.adjoint_sub_eq_smul_imaginary_unit b') ∧ (∀ x, Mri_100.weighted_witt_matrix_condition b b' x → c.adjoint_sub_eq_smul_imaginary_unit x = E.i.adjoint_sub_eq_smul_imaginary_unit x) ∧
      ∀ x, matrix_family_bilinear_form (S.d.adjoint_sub_eq_smul_imaginary_unit x) (S.d.adjoint_sub_eq_smul_imaginary_unit b) ≤ matrix_family_bilinear_form x b → Mri_100.weighted_witt_matrix_condition (S.d.adjoint_sub_eq_smul_imaginary_unit b) (S.d.adjoint_sub_eq_smul_imaginary_unit b') (S.d.adjoint_sub_eq_smul_imaginary_unit x) →
        T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit x) = E.i'.adjoint_sub_eq_smul_imaginary_unit (S.d.adjoint_sub_eq_smul_imaginary_unit x) :=
  MeasureWeights.exists_equivariant_scale_extension S b b' h hb hb'
theorem exists_bounded_matrix_chain (O : ℕ → ProbabilityAction K G) (d : ∀ n, EquivariantSubobjectMap (O n).a (O (n + 1)).a) :
    ∃ (Ω : ProbabilityAction K G) (l : ∀ n, EquivariantSubobjectMap (O n).a Ω.a),
      (∀ n x, (l (n + 1)).adjoint_sub_eq_smul_imaginary_unit ((d n).adjoint_sub_eq_smul_imaginary_unit x) = (l n).adjoint_sub_eq_smul_imaginary_unit x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (x m) ∧ y (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (y m) ∧ matrix_family_bilinear_form (x m) (y m) = t) →
        matrix_family_bilinear_form ((l n).adjoint_sub_eq_smul_imaginary_unit (x n)) ((l n).adjoint_sub_eq_smul_imaginary_unit (y n)) = t :=
  FiniteProbabilityActions.exists_bounded_matrix_chain O d
theorem exists_compatible_limit_maps (S : ℕ → ScaleStepHypotheses K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : ScaleStepHypotheses K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  FiniteProbabilityActions.exists_compatible_limit_maps S E

end Ari_102.PrimeLocalAnalysis
