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
  pairing_eq_of_eventually_eq : ∀ x y t, (∀ᶠ n in atTop, matrix_family_bilinear_form (S.src.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι n) x) y = t) → matrix_family_bilinear_form (E'.i.adjoint_sub_eq_smul_imaginary_unit x) (E.i.adjoint_sub_eq_smul_imaginary_unit y) = t
  pairing_eq_of_eventually_eq_1 : ∀ x y t, (∀ᶠ n in atTop, matrix_family_bilinear_form (S.tgt.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι n) x) y = t) → matrix_family_bilinear_form (E'.i'.adjoint_sub_eq_smul_imaginary_unit x) (E.i'.adjoint_sub_eq_smul_imaginary_unit y) = t
private theorem approx_eventually_agrees (ι : ℕ ↪ ℕ) (v) : ∀ᶠ n in atTop, (approx p ι n).1 v = rescale_invariant_form ι v :=
  (witt_matrix_estimate ι).choose_spec.1 v
private theorem eventually_chart_action_eq_reindex (ι : ℕ ↪ ℕ) {φ} (h : etale_chart_condition p φ) : ∀ᶠ n in atTop, chart_action_reindex (approx p ι n) φ = chart_condition_reindex ι φ :=
  (witt_matrix_estimate ι).choose_spec.2.1 φ h
private theorem approx_conjugation_eventually_eq (ι : ℕ ↪ ℕ) (g) :
    ∀ᶠ n in atTop, approx p ι n * g * (approx p ι n)⁻¹ = exists_reindex_transcendence_basis p ι g := (witt_matrix_estimate ι).choose_spec.2.2.1 g
theorem exists_subset_shift_of_norm_le (ι : ℕ ↪ ℕ) (S : ScaleStepHypotheses K (residue_linear_subgroup p)) : ∃ T, Nonempty (CompatibleScaleExtensions ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (approx_conjugation_eventually_eq (p := p) ι g)
  obtain ⟨j, hj⟩ := FiniteProbabilityActions.exists_coprime_polynomial_pair ⟨E.U, E.act⟩ (approx p ι) (exists_reindex_transcendence_basis p ι) conj
  obtain ⟨j', hj'⟩ := FiniteProbabilityActions.exists_coprime_polynomial_pair ⟨E.U', E.act'⟩ (approx p ι) (exists_reindex_transcendence_basis p ι) conj
  have comm : ∀ x, T.d.adjoint_sub_eq_smul_imaginary_unit (j.adjoint_sub_eq_smul_imaginary_unit x) = j'.adjoint_sub_eq_smul_imaginary_unit (S.d.adjoint_sub_eq_smul_imaginary_unit x) := fun x => by
    rw [(hj x).2, (hj' _).2, E.map_ultralimit (hj x).1]
    exact congrArg _ (funext fun n => S.d.map_action_1 _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, E.embedding_eq_constant_limit_1]
    exact tendsto_nhds_unique (E.U.tendsto_bilinear_form_1 (fun _ => S.src.one) (hj x).1 (ultrafilter_bounded.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, E.embedding_eq_constant_ultralimit]
    exact tendsto_nhds_unique (E.U'.tendsto_bilinear_form_1 (fun _ => S.tgt.one) (hj' x).1 (ultrafilter_bounded.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
section approximation_condition
variable {ι : ℕ ↪ ℕ} {O P : ProbabilityAction K (residue_linear_subgroup p)} (i : AdmissibleActionHom O.a P.a) (j : AdmissibleActionHom O.a (P.a.comp (exists_reindex_transcendence_basis p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, matrix_family_bilinear_form (O.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι n) x) y = t) → matrix_family_bilinear_form (j.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) = t)
include h
private theorem adjoint_eq_of_eventually_eq {x y} (e : ∀ᶠ n in atTop, O.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι n) x = y) : j.adjoint_sub_eq_smul_imaginary_unit x = i.adjoint_sub_eq_smul_imaginary_unit y := by
  have prod := h x y (isi_100 y ^ 2) (e.mono fun n hn => by rw [hn, pairing_self_eq_norm_sq])
  obtain ⟨n, hn⟩ := e.exists
  have norm : isi_100 x = isi_100 y := hn ▸ (map_preserves_integral_test _ _ x).symm
  have sq := dist_sq_eq_symm_integral (j.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y)
  rw [prod, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test, map_preserves_integral_test, norm] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sq.trans (by ring)))
private theorem equivariance_of_coordinate_restriction (X : EquivariantVectorCovectorFamily O.a) : (X.coordinate_le_of_le j).Eqv ((X.coordinate_le_of_le i).exists_residue_specialization ι) := by
  constructor
  · refine adjoint_eq_of_eventually_eq i j h ((approx_eventually_agrees ι (e p 0)).mono fun n hn => ?_)
    rw [X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), hn]
  · refine adjoint_eq_of_eventually_eq i j h ((eventually_chart_action_eq_reindex ι (coordinate_functional_condition (p := p) 0)).mono fun n hn => ?_)
    exact (X.dual_equivariant _ _ (coordinate_functional_condition 0)).trans (congrArg X.H hn)
end approximation_condition
private theorem bilinear_action_eq_inverse_action {M : Fin_101.{0} K} (a : AdmissibleSubobjectAction G M) (g : G) (x y : M.F) :
    matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) y = matrix_family_bilinear_form x (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ y) := by
  conv_lhs => rw [← AdmissibleSubobjectAction.unit_action_apply (a := a) y, ← mul_inv_cancel g, AdmissibleSubobjectAction.action_mul_apply_1]
  exact map_preserves_bilinear_form_1 _ _ _ _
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
  have ne : v ≠ 0 := fun e => h' (by rw [e, map_zero])
  have zero : ∀ᶠ m in atTop, matrix_family_bilinear_form (S.src.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι m) (Mri_100.algebraic_independent_of_adjoin_eq_top A)) (X.F v) = 0 ∧
      matrix_family_bilinear_form (S.src.a.adjoint_sub_eq_smul_imaginary_unit (approx p ι m) (Mri_100.algebraic_independent_of_adjoin_eq_top A)) (X.H ψ) = 0 := by
    filter_upwards [eventually_chart_action_eq_reindex ι (coordinate_functional_condition (p := p) n)] with m hm
    rw [bilinear_action_eq_inverse_action, bilinear_action_eq_inverse_action, X.equivariant_on_nonzero _ _ ne, X.dual_equivariant _ _ hψ]
    refine X.character_separation_of_nonvanishing (.inr (coordinate_functional_condition n)) h ?_ (hψ.chart_action_reindex _) ?_
    · rw [← reindex_coordinate_functional, ← hm] at wed_100
      exact wed_100
    · exact fun e => h' ((congrArg ψ (LinearEquiv.symm_apply_apply _ v)).symm.trans e)
  rw [Mri_100.filtration_pair_compatible_1, ← residual_independence_map _ (σ.E'.i.eta_100 Unit), EquivariantVectorCovectorFamily.map_equivariant_family_apply, EquivariantVectorCovectorFamily.reindex_height_apply]
  exact (congrArg₂ (· + ·) (σ.pairing_eq_of_eventually_eq _ _ 0 (zero.mono fun _ e => e.1))
    (σ.pairing_eq_of_eventually_eq _ _ 0 (zero.mono fun _ e => e.2))).trans (add_zero 0)
end CompatibleScaleExtensions
def AdmissibleActionHom.transfer_twist {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (i : AdmissibleActionHom (a.comp (local_component_lifting p)) b) :
    AdmissibleActionHom a (b.comp (local_component_lifting p)) where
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
      Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap V V' ∧ ∀ g, O'.a.adjoint_sub_eq_smul_imaginary_unit g V' = V' := MeasureWeights.exists_invariant_compatible_subspace O V hV
theorem weighted_matrix_of_compatible_pair {M N : Fin_101.{0} K} {c : Fin_101.MeasurePreservingSubmoduleMap M N} {V V'} (h : Fin_101.CompatibleMeasureSubspaces c V V') {x x' : M.F}
    (ho : Mri_100.compatible_ring_filtrations x x') (hk : Mri_100.weighted_witt_matrix_condition x x' V) : Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') ∧
      Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') (c.adjoint_sub_eq_smul_imaginary_unit V) ∧ Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') V' := MeasureWeights.weighted_matrix_of_compatible_pair h ho hk
theorem exists_equivariant_scale_extension (S : ScaleStepHypotheses K G) (b b' : S.src.M.F) (h : Mri_100.compatible_ring_filtrations (S.d.adjoint_sub_eq_smul_imaginary_unit b) (S.d.adjoint_sub_eq_smul_imaginary_unit b'))
    (hb : ∀ g, S.src.a.adjoint_sub_eq_smul_imaginary_unit g b = b) (hb' : ∀ g, S.src.a.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    ∃ (T : ScaleStepHypotheses K G) (E : Ext S T) (c : EquivariantSubobjectMap S.src.a T.src.a), Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap b (E.i.adjoint_sub_eq_smul_imaginary_unit b') ∧
      (∀ x, Mri_100.weighted_witt_matrix_condition b b' x → c.adjoint_sub_eq_smul_imaginary_unit x = E.i.adjoint_sub_eq_smul_imaginary_unit x) ∧
      ∀ x, matrix_family_bilinear_form (S.d.adjoint_sub_eq_smul_imaginary_unit x) (S.d.adjoint_sub_eq_smul_imaginary_unit b) ≤ matrix_family_bilinear_form x b → Mri_100.weighted_witt_matrix_condition (S.d.adjoint_sub_eq_smul_imaginary_unit b) (S.d.adjoint_sub_eq_smul_imaginary_unit b') (S.d.adjoint_sub_eq_smul_imaginary_unit x) →
        T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit x) = E.i'.adjoint_sub_eq_smul_imaginary_unit (S.d.adjoint_sub_eq_smul_imaginary_unit x) := MeasureWeights.exists_equivariant_scale_extension S b b' h hb hb'
theorem exists_bounded_matrix_chain (O : ℕ → ProbabilityAction K G) (d : ∀ n, EquivariantSubobjectMap (O n).a (O (n + 1)).a) :
    ∃ (Ω : ProbabilityAction K G) (l : ∀ n, EquivariantSubobjectMap (O n).a Ω.a), (∀ n x, (l (n + 1)).adjoint_sub_eq_smul_imaginary_unit ((d n).adjoint_sub_eq_smul_imaginary_unit x) = (l n).adjoint_sub_eq_smul_imaginary_unit x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (x m) ∧ y (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (y m) ∧ matrix_family_bilinear_form (x m) (y m) = t) →
        matrix_family_bilinear_form ((l n).adjoint_sub_eq_smul_imaginary_unit (x n)) ((l n).adjoint_sub_eq_smul_imaginary_unit (y n)) = t := FiniteProbabilityActions.exists_bounded_matrix_chain O d
theorem exists_compatible_limit_maps (S : ℕ → ScaleStepHypotheses K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : ScaleStepHypotheses K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  FiniteProbabilityActions.exists_compatible_limit_maps S E

end Ari_102.PrimeLocalAnalysis
