module

public import P.Core_M84332
import P.MapPreservesBilinearForm_M69934

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K]
structure AdmissibleSubobjectAction (G : Type) [Group G] (M : Fin_101.{0} K) extends int_102.AdmissibleSubobjectAction G M.toint_102 where
  eta_100 : ∀ g ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := M) ((hom g).app ι S) = Fin_101.eta_100 S
variable {G G' : Type} [Group G] [Group G'] {M N P : Fin_101.{0} K}
def AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit (a : AdmissibleSubobjectAction G M) (g : G) (x : M.F) : M.F := Fin_101.map_mem_cone_of_maps_generators (a.hom g) (a.eta_100 g Unit) x
def AdmissibleSubobjectAction.comp (a : AdmissibleSubobjectAction G M) (ρ : G' →* G) : AdmissibleSubobjectAction G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  eta_100 g := a.eta_100 (ρ g)
@[simp] theorem AdmissibleSubobjectAction.filtration_map_comp (a : AdmissibleSubobjectAction G M) (ρ : G' →* G) (g x) : (a.comp ρ).adjoint_sub_eq_smul_imaginary_unit g x = a.adjoint_sub_eq_smul_imaginary_unit (ρ g) x := rfl

structure EquivariantSubobjectMap (a : AdmissibleSubobjectAction G M) (b : AdmissibleSubobjectAction G N) extends Fin_101.MeasurePreservingSubmoduleMap M N where
  modular_action_equivariance : ∀ g ι [Fintype ι] (S : M.Sub ι), transfer_invariant_valuation_predicate ι ((a.hom g).app ι S) = (b.hom g).app ι (transfer_invariant_valuation_predicate ι S)
structure AdmissibleActionHom (a : AdmissibleSubobjectAction G M) (b : AdmissibleSubobjectAction G N) where
  hom : M.toint_102.Hom N.toint_102
  eta_100 : ∀ ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := N) (hom.app ι S) = Fin_101.eta_100 S
  modular_action_equivariance : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : AdmissibleSubobjectAction G M} {b : AdmissibleSubobjectAction G N} {c : AdmissibleSubobjectAction G P}
def EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit (d : EquivariantSubobjectMap a b) (x : M.F) : N.F := d.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit x
def AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit (i : AdmissibleActionHom a b) (x : M.F) : N.F := Fin_101.map_mem_cone_of_maps_generators i.hom (i.eta_100 Unit) x
theorem app_sum_index_submodule (φ : M.toint_102.Hom N.toint_102) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.sum_index_submodule B) = (φ.app ι A).sum_index_submodule (φ.app κ B) := φ.map_sum_index_submodule A B
def AdmissibleActionHom.siegel_value_le_of_polynomial_map (i : AdmissibleActionHom a b) : EquivariantSubobjectMap a b where
  transfer_invariant_valuation_predicate ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  rank_transport_eq := i.eta_100
  top_valuation_decomposition ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.map_polynomial_action t A).ge
  le_comap t B := (i.hom.matrix_identity_2 t B).le
  transfer_sum_index A B := app_sum_index_submodule i.hom A B
  modular_action_equivariance := i.modular_action_equivariance
@[simp] theorem AdmissibleActionHom.induced_map_apply (i : AdmissibleActionHom a b) (x) : i.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x = i.adjoint_sub_eq_smul_imaginary_unit x := rfl
def EquivariantSubobjectMap.trans (d : EquivariantSubobjectMap a b) (d' : EquivariantSubobjectMap b c) : EquivariantSubobjectMap a c where
  transfer_invariant_valuation_predicate ι _ := (d'.transfer_invariant_valuation_predicate ι).comp (d.transfer_invariant_valuation_predicate ι)
  rank_transport_eq ι _ A := (d'.rank_transport_eq ι _).trans (d.rank_transport_eq ι A)
  top_valuation_decomposition ι _ := by simp [d.top_valuation_decomposition, d'.top_valuation_decomposition]
  map_le t A := (d'.map_le t _).trans ((d'.transfer_invariant_valuation_predicate _).mono (d.map_le t A))
  le_comap t B := ((d'.transfer_invariant_valuation_predicate _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  transfer_sum_index A B := by simp [d.transfer_sum_index, d'.transfer_sum_index]
  modular_action_equivariance g ι _ S := by simp [d.modular_action_equivariance, d'.modular_action_equivariance]
@[simp] theorem EquivariantSubobjectMap.transport_trans_apply (d : EquivariantSubobjectMap a b) (d' : EquivariantSubobjectMap b c) (x) :
    (d.trans d').adjoint_sub_eq_smul_imaginary_unit x = d'.adjoint_sub_eq_smul_imaginary_unit (d.adjoint_sub_eq_smul_imaginary_unit x) := rfl
def AdmissibleActionHom.trans (i : AdmissibleActionHom a b) (i' : AdmissibleActionHom b c) : AdmissibleActionHom a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           map_polynomial_action t A := by simp [i.hom.map_polynomial_action, i'.hom.map_polynomial_action]
           matrix_identity_2 t A := by simp [i.hom.matrix_identity_2, i'.hom.matrix_identity_2] }
  eta_100 ι _ S := (i'.eta_100 ι _).trans (i.eta_100 ι S)
  modular_action_equivariance g ι _ S := by simp [i.modular_action_equivariance, i'.modular_action_equivariance]
@[simp] theorem AdmissibleActionHom.transport_trans_apply (i : AdmissibleActionHom a b) (i' : AdmissibleActionHom b c) (x) : (i.trans i').adjoint_sub_eq_smul_imaginary_unit x = i'.adjoint_sub_eq_smul_imaginary_unit (i.adjoint_sub_eq_smul_imaginary_unit x) := rfl
def AdmissibleActionHom.exists_root_reflection_matrix (a : AdmissibleSubobjectAction G M) : AdmissibleActionHom a a where
  hom := { app ι _ := BoundedLatticeHom.id _, map_polynomial_action _ _ := rfl, matrix_identity_2 _ _ := rfl }
  eta_100 _ _ _ := rfl
  modular_action_equivariance _ _ _ _ := rfl
@[simp] theorem AdmissibleActionHom.reflection_action_apply (x) : (AdmissibleActionHom.exists_root_reflection_matrix a).adjoint_sub_eq_smul_imaginary_unit x = x := rfl
def EquivariantSubobjectMap.exists_residue_specialization (d : EquivariantSubobjectMap a b) (ρ : G' →* G) : EquivariantSubobjectMap (a.comp ρ) (b.comp ρ) :=
  { d.toMeasurePreservingSubmoduleMap with modular_action_equivariance := fun g => d.modular_action_equivariance (ρ g) }
def AdmissibleActionHom.exists_residue_specialization (i : AdmissibleActionHom a b) (ρ : G' →* G) : AdmissibleActionHom (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, eta_100 := i.eta_100, modular_action_equivariance := fun g => i.modular_action_equivariance (ρ g) }
@[simp] theorem EquivariantSubobjectMap.specialization_preserves_adjoint_difference (d : EquivariantSubobjectMap a b) (ρ : G' →* G) (x) : (d.exists_residue_specialization ρ).adjoint_sub_eq_smul_imaginary_unit x = d.adjoint_sub_eq_smul_imaginary_unit x := rfl
@[simp] theorem AdmissibleActionHom.specialization_preserves_adjoint_difference (i : AdmissibleActionHom a b) (ρ : G' →* G) (x) : (i.exists_residue_specialization ρ).adjoint_sub_eq_smul_imaginary_unit x = i.adjoint_sub_eq_smul_imaginary_unit x := rfl

theorem AdmissibleSubobjectAction.unit_action_apply (x : M.F) : a.adjoint_sub_eq_smul_imaginary_unit 1 x = x := Mri_100.ext (funext fun _ => a.one Unit _)
theorem AdmissibleSubobjectAction.action_mul_apply_1 (g h) (x : M.F) : a.adjoint_sub_eq_smul_imaginary_unit (g * h) x = a.adjoint_sub_eq_smul_imaginary_unit g (a.adjoint_sub_eq_smul_imaginary_unit h x) :=
  Mri_100.ext (funext fun _ => a.mul g h Unit _)
theorem EquivariantSubobjectMap.map_action_1 (d : EquivariantSubobjectMap a b) (g x) : d.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g x) = b.adjoint_sub_eq_smul_imaginary_unit g (d.adjoint_sub_eq_smul_imaginary_unit x) :=
  Mri_100.ext (funext fun _ => d.modular_action_equivariance g Unit _)
theorem AdmissibleActionHom.map_action_1 (i : AdmissibleActionHom a b) (g x) : i.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g x) = b.adjoint_sub_eq_smul_imaginary_unit g (i.adjoint_sub_eq_smul_imaginary_unit x) :=
  Mri_100.ext (funext fun _ => i.modular_action_equivariance g Unit _)
theorem total_mass_eq_of_measure_map (d : Fin_101.MeasurePreservingSubmoduleMap M N) : N.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal := by
  rw [Fin_101.paired_integrals_eq_diagonal, Fin_101.paired_integrals_eq_diagonal, ← d.rank_transport_eq Unit ⊤, d.top_valuation_decomposition]
section h_arg_8475
variable (φ : M.toint_102.Hom N.toint_102) (h : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
theorem induced_map_isometry : Isometry (Fin_101.map_mem_cone_of_maps_generators φ h) := Fin_101.isometry_cone_map φ h
theorem map_preserves_bilinear_form_1 (x y) : matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ h x) (Fin_101.map_mem_cone_of_maps_generators φ h y) = matrix_family_bilinear_form x y := Fin_101.map_preserves_bilinear_form_1 φ h x y
theorem map_preserves_integral_test (x) : isi_100 (Fin_101.map_mem_cone_of_maps_generators φ h x) = isi_100 x := (Mri_100.pairing_le_and_norm_eq _ _ _ x x).2
theorem map_binary_sum (x y) : Fin_101.map_mem_cone_of_maps_generators φ h (x ⊞₂ y) = Fin_101.map_mem_cone_of_maps_generators φ h x ⊞₂ Fin_101.map_mem_cone_of_maps_generators φ h y := Fin_101.map_binary_sum φ h x y
theorem map_cone_smul (t : ℝ≥0) (x) : Fin_101.map_mem_cone_of_maps_generators φ h (t • x) = t • Fin_101.map_mem_cone_of_maps_generators φ h x := Mri_100.filtration_map_smul_1 _ _ _ t x
theorem cone_map_zero : Fin_101.map_mem_cone_of_maps_generators φ h 0 = 0 := Fin_101.cone_map_zero φ h
theorem cone_map_preserves_coordinate (x) : (Fin_101.map_mem_cone_of_maps_generators φ h x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := Fin_101.cone_map_preserves_coordinate φ h x
theorem residual_independence_map (S) : Fin_101.map_mem_cone_of_maps_generators φ h (Mri_100.algebraic_independent_of_adjoin_eq_top S) = Mri_100.algebraic_independent_of_adjoin_eq_top (φ.app Unit S) := Mri_100.residual_map_apply _ _ _ S
theorem map_prime_weight (A x) : Fin_101.map_mem_cone_of_maps_generators φ h (Mri_100.prime_weight_bound_of_uniform_estimate A x) = Mri_100.prime_weight_bound_of_uniform_estimate A (Fin_101.map_mem_cone_of_maps_generators φ h x) :=
  Mri_100.transfer_smul_1 _ _ _ A x
theorem compatible_pair_map_iff {x y} : Mri_100.compatible_ring_filtrations (Fin_101.map_mem_cone_of_maps_generators φ h x) (Fin_101.map_mem_cone_of_maps_generators φ h y) ↔ Mri_100.compatible_ring_filtrations x y := Fin_101.compatible_pair_map_iff_1 φ h
theorem map_weighted_matrix_condition {x y z} :
    Mri_100.weighted_witt_matrix_condition (Fin_101.map_mem_cone_of_maps_generators φ h x) (Fin_101.map_mem_cone_of_maps_generators φ h y) (Fin_101.map_mem_cone_of_maps_generators φ h z) ↔ Mri_100.weighted_witt_matrix_condition x y z := by
  refine forall_congr' fun t => ?_
  rw [Mri_100.filtration_pair_compatible_1, Mri_100.filtration_pair_compatible_1, Fin_101.map_filtration_step_2, ← residual_independence_map φ h, map_preserves_bilinear_form_1, map_preserves_bilinear_form_1]
end h_arg_8475
section h_arg_5777
variable (d : Fin_101.MeasurePreservingSubmoduleMap M N)
theorem bilinear_form_le_map (x y) : matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) := (Mri_100.pairing_le_and_norm_eq _ _ _ x y).1
theorem norm_map_1 (x) : isi_100 (d.adjoint_sub_eq_smul_imaginary_unit x) = isi_100 x := (Mri_100.pairing_le_and_norm_eq _ _ _ x x).2
theorem adjoint_nonexpansive : LipschitzWith 1 d.adjoint_sub_eq_smul_imaginary_unit := Mri_100.lipschitz_with_one_pullback _ (d.rank_transport_eq Unit) (d.top_valuation_decomposition Unit)
theorem adjoint_map_nnreal_smul (t : ℝ≥0) (x) : d.adjoint_sub_eq_smul_imaginary_unit (t • x) = t • d.adjoint_sub_eq_smul_imaginary_unit x := Mri_100.filtration_map_smul_1 _ _ _ t x
theorem unit_preserves_projection_action (x) : (d.adjoint_sub_eq_smul_imaginary_unit x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ x
theorem theta_level_mul_imaginary_unit (x) : (d.adjoint_sub_eq_smul_imaginary_unit x).exists_computable_theta_level = x.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ x
theorem map_sum_of_pairing_le {x y} (h : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) ≤ matrix_family_bilinear_form x y) : d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ d.adjoint_sub_eq_smul_imaginary_unit y :=
  Mri_100.transfer_cone_add _ _ _ x y (h.antisymm (bilinear_form_le_map d x y))
theorem compatible_of_image {x y} (h : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y)) : Mri_100.compatible_ring_filtrations x y := by
  obtain ⟨hn, hi, -⟩ := norm_pairing_dist_of_sum_eq_zero h
  rw [norm_map_1, norm_map_1] at hn
  rw [norm_map_1] at hi
  exact sum_eq_zero_of_pairing_le_neg_sq hn (hi ▸ bilinear_form_le_map d x y)
theorem transport_weighted_condition_and_pairings {x x' z} (h : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x')) (hz : Mri_100.weighted_witt_matrix_condition x x' z) :
    Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x') (d.adjoint_sub_eq_smul_imaginary_unit z) ∧ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit z) (d.adjoint_sub_eq_smul_imaginary_unit x) = matrix_family_bilinear_form z x ∧
      matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit z) (d.adjoint_sub_eq_smul_imaginary_unit x') = matrix_family_bilinear_form z x' := by
  have h₀ := ((compatible_of_image d h).filtration_split_iff z).1 hz
  have h₁ := h.bilinear_le_adjoint_transform (d.adjoint_sub_eq_smul_imaginary_unit z)
  have h₂ := bilinear_form_le_map d z x
  have h₃ := bilinear_form_le_map d z x'
  exact ⟨(h.filtration_split_iff _).2 (by linarith), by linarith, by linarith⟩
end h_arg_5777
theorem exists_common_matrix_levels {L : Type*} [CompleteValuedLattice L] {x x' n n' : Mri_100 L} (hx : Mri_100.compatible_ring_filtrations x x') (hn : Mri_100.compatible_ring_filtrations n n')
    (h : Mri_100.weighted_witt_matrix_condition n n' x) (h' : Mri_100.weighted_witt_matrix_condition n n' x') : Mri_100.weighted_witt_matrix_condition x x' n ∧ Mri_100.weighted_witt_matrix_condition x x' n' := by
  have h₁ := (hn.filtration_split_iff x).1 h
  have h₂ := (hn.filtration_split_iff x').1 h'
  have h₃ := hx.bilinear_le_adjoint_transform n
  have h₄ := hx.bilinear_le_adjoint_transform n'
  rw [matrix_family_pairing_comm x, matrix_family_pairing_comm x] at h₁
  rw [matrix_family_pairing_comm x', matrix_family_pairing_comm x'] at h₂
  exact ⟨(hx.filtration_split_iff n).2 (by linarith), (hx.filtration_split_iff n').2 (by linarith)⟩

structure ProbabilityAction (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : Fin_101.{0} K
  a : AdmissibleSubobjectAction G M
  one : M.paired_integrals_eq_diagonal = 1
@[reducible] def ProbabilityAction.exists_residue_specialization (O : ProbabilityAction K G) (ρ : G' →* G) : ProbabilityAction K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure ScaleStepHypotheses (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : ProbabilityAction K G
  tgt : ProbabilityAction K G
  d : EquivariantSubobjectMap src.a tgt.a
@[reducible] def ScaleStepHypotheses.exists_residue_specialization (S : ScaleStepHypotheses K G) (ρ : G' →* G) : ScaleStepHypotheses K G' := ⟨S.src.exists_residue_specialization ρ, S.tgt.exists_residue_specialization ρ, S.d.exists_residue_specialization ρ⟩
@[reducible] def ProbabilityAction.exp_bound_of_based_comparison (O : ProbabilityAction K G) : ScaleStepHypotheses K G := ⟨O, O, (AdmissibleActionHom.exists_root_reflection_matrix O.a).siegel_value_le_of_polynomial_map⟩
structure Ext (S T : ScaleStepHypotheses K G) where
  i : AdmissibleActionHom S.src.a T.src.a
  i' : AdmissibleActionHom S.tgt.a T.tgt.a
  comm : ∀ x, T.d.adjoint_sub_eq_smul_imaginary_unit (i.adjoint_sub_eq_smul_imaginary_unit x) = i'.adjoint_sub_eq_smul_imaginary_unit (S.d.adjoint_sub_eq_smul_imaginary_unit x)
def Ext.exists_root_reflection_matrix (S : ScaleStepHypotheses K G) : Ext S S := ⟨AdmissibleActionHom.exists_root_reflection_matrix _, AdmissibleActionHom.exists_root_reflection_matrix _, fun _ => rfl⟩
def Ext.trans {S T U : ScaleStepHypotheses K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.exists_residue_specialization {S T : ScaleStepHypotheses K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.exists_residue_specialization ρ) (T.exists_residue_specialization ρ) :=
  ⟨E.i.exists_residue_specialization ρ, E.i'.exists_residue_specialization ρ, E.comm⟩
def CentralComplementPair (a : AdmissibleSubobjectAction G M) : Prop :=
  ∀ u : M.F, (∀ g, a.adjoint_sub_eq_smul_imaginary_unit g u = u) → ∃ (N : Fin_101.{0} K) (φ : M.toint_102.Hom N.toint_102)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := N) (φ.app ι A) = Fin_101.eta_100 A) (u' : N.F),
    Mri_100.compatible_ring_filtrations (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) u) u' ∧ ∀ x, Mri_100.weighted_witt_matrix_condition (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) u) u' (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x)

end Ari_102.PrimeLocalAnalysis
