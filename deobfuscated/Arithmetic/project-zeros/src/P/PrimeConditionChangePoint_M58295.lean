module
public import P.TrdegOfIndependentCoordinatePolynomial_M54015
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.PowUnit_M60539
public import P.AdjointSubEqSmulImaginaryUnit_M90368

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem complexity_select_cast {ι : Type} (f : κ → ι) : complexity_select_option O f = toPol_101 (complexity_select_option ℤ f) := by
  ext k i
  simp [complexity_select_option, toPol_101, Matrix.map_apply, apply_ite]

theorem iso_pow (U : B.relative_submodule_measure_3.toint_102.Sub Unit) : B.iso κ (U.pow κ) = (B.iso Unit U).pow κ := by
  rw [int_102.Sub.weighted_pow_eq_aeval, int_102.Sub.weighted_pow_eq_aeval, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, complexity_select_cast, B.integer_matrix_compat]

section Sub_100

variable {Λ : B.T.Sub Unit} (h : TrivialPolynomialReduction B.T Λ)

theorem matrix_map_pow_le_pow {Λ : B.T.Sub Unit} (t : Matrix κ' κ O) : B.iso κ' (((B.iso κ).symm (Λ.pow κ)).map t) ≤ Λ.pow κ' := by
  obtain ⟨U, rfl⟩ := (B.iso Unit).surjective Λ
  rw [← iso_pow B (κ := κ), ← iso_pow B (κ := κ'), OrderIso.symm_apply_apply, OrderIso.le_iff_le]
  exact int_102.Sub.map_pow_le_pow_1 t U

theorem continuous_reduction_average : Monotone fun S : M.Sub κ => reduce_submodule h (B.disjoint_average_norm_dist_bounds S) := fun S S' hle =>
  reduce_submodule_mono h (B.prime_congruence_1 S).1.1 (B.prime_congruence_1 S').1.1 (B.disjoint_average_norm_dist_bounds.monotone hle)

def subobject_order_map_1 : M.Sub κ →o B.T.Sub κ := ⟨fun S => reduce_submodule h (B.disjoint_average_norm_dist_bounds S), continuous_reduction_average B h⟩

theorem reduction_preserves_ratio_multiplier (S : M.Sub κ) :
    (B.T.prime_condition_change_point Λ h).PrincipalPartBasis (subobject_order_map_1 B h S) ∧ (B.T.prime_condition_change_point Λ h).exi_111 (subobject_order_map_1 B h S) = Fin_101.eta_100 S := by
  obtain ⟨h1, h2⟩ := reduced_principal_part_basis h (B.prime_congruence_1 S).1
  exact ⟨h1, h2.trans (B.prime_congruence_1 S).2⟩

theorem reduction_sum_submodule (S : M.Sub κ) (S' : M.Sub κ') :
    subobject_order_map_1 B h (S.sum_index_submodule S' : M.Sub (κ ⊕ κ')) = (subobject_order_map_1 B h S).sum_index_submodule (subobject_order_map_1 B h S') := by
  show reduce_submodule h (B.disjoint_average_norm_dist_bounds (S.sum_index_submodule S')) = (reduce_submodule h (B.disjoint_average_norm_dist_bounds S)).sum_index_submodule (reduce_submodule h (B.disjoint_average_norm_dist_bounds S'))
  rw [B.prime_comparison_eq]
  exact reduced_submodule_sum h (B.prime_congruence_1 S).1 (B.prime_congruence_1 S').1

theorem reduction_matrix_bound (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    subobject_order_map_1 B h (S ⊓ S'.exi_108 (toF t)) = subobject_order_map_1 B h S ⊓ B.iso κ (((B.iso κ').symm (subobject_order_map_1 B h S')).exi_108 t) := by
  show reduce_submodule h (B.disjoint_average_norm_dist_bounds (S ⊓ S'.exi_108 (toF t))) =
    reduce_submodule h (B.disjoint_average_norm_dist_bounds S) ⊓ B.iso κ (((B.iso κ').symm (reduce_submodule h (B.disjoint_average_norm_dist_bounds S'))).exi_108 t)
  have hC := (B.prime_congruence_1 S).1.1
  have hC' := (B.prime_congruence_1 S').1.1
  have eventually_det_norm_controls_sum : Λ.pow κ ≤ B.iso κ (((B.iso κ').symm (Λ.pow κ')).exi_108 t) := by
    rw [← OrderIso.symm_apply_le, ← int_102.Sub.map_le_iff_le_comap_2, OrderIso.le_symm_apply]
    exact matrix_map_pow_le_pow B t
  simp only [reduce_submodule]
  rw [B.local_lattice_map_eq_inf, B.matrix_action_condition _ t _ hC _ hC']
  simp only [InfHomClass.map_inf, int_102.Sub.comap_inf_1]
  apply le_antisymm
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans eventually_det_norm_controls_sum) (inf_le_right.trans inf_le_right))
  · exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

theorem map_reduction_le (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (subobject_order_map_1 B h S)).map t) ≤ subobject_order_map_1 B h (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (reduce_submodule h (B.disjoint_average_norm_dist_bounds S))).map t) ≤ reduce_submodule h (B.disjoint_average_norm_dist_bounds (S.map (toF t)))
  have hC := (B.prime_congruence_1 S).1.1
  refine le_inf ?_ ?_
  · refine le_trans ((B.iso κ').monotone (int_102.Sub.map_monomial_1 t ((B.iso κ).symm.monotone inf_le_left))) ?_
    exact matrix_map_pow_le_pow B t
  · refine le_trans ((B.iso κ').monotone (int_102.Sub.map_monomial_1 t ((B.iso κ).symm.monotone inf_le_right))) ?_
    rw [← B.iterated_derivation_mem_pow_1 _ t _ hC]
    exact (B.T.transform_le_transform_iff _ (B.matrix_class_compat t _ hC) (B.prime_congruence_1 _).1.1).mpr (B.local_subspace_map t S)

end Sub_100

def _root_.com_125.Field.PrimeIdealModel.prime_condition_change_point (B : PrimeIdealModel 𝔽 O M P 𝔓) (Λ : B.T.Sub Unit) (h : TrivialPolynomialReduction B.T Λ) :
    PrimeIdealModel 𝔽 O M P 𝔓 :=
  { B with
    T := B.T.prime_condition_change_point Λ h
    matrix_action_1 := fun t => matrix_map_pow_le_pow B t
    disjoint_average_norm_dist_bounds := subobject_order_map_1 B h
    prime_congruence_1 := reduction_preserves_ratio_multiplier B h
    prime_comparison_eq := reduction_sum_submodule B h
    local_lattice_map_eq_inf := reduction_matrix_bound B h
    local_subspace_map := map_reduction_le B h }

section Comp

variable (φ : M.toint_102.Hom M.toint_102) (hφ : Fin_101.is_measure_preserving φ)

theorem continuous_composite_average : Monotone fun S : M.Sub κ => B.disjoint_average_norm_dist_bounds (φ.app κ S) := fun _ _ hle =>
  B.disjoint_average_norm_dist_bounds.monotone (OrderHomClass.mono (φ.app κ) hle)

def subobject_order_hom : M.Sub κ →o B.T.Sub κ := ⟨fun S => B.disjoint_average_norm_dist_bounds (φ.app κ S), continuous_composite_average B φ⟩

include hφ in
theorem composite_preserves_ratio_multiplier (S : M.Sub κ) : B.T.PrincipalPartBasis (subobject_order_hom B φ S) ∧ B.T.exi_111 (subobject_order_hom B φ S) = Fin_101.eta_100 S :=
  ⟨(B.prime_congruence_1 _).1, (B.prime_congruence_1 _).2.trans (hφ κ S)⟩

theorem composite_sum_submodule (S : M.Sub κ) (S' : M.Sub κ') :
    subobject_order_hom B φ (S.sum_index_submodule S' : M.Sub (κ ⊕ κ')) = (subobject_order_hom B φ S).sum_index_submodule (subobject_order_hom B φ S') := by
  show B.disjoint_average_norm_dist_bounds (φ.app _ (S.sum_index_submodule S')) = (B.disjoint_average_norm_dist_bounds (φ.app κ S)).sum_index_submodule (B.disjoint_average_norm_dist_bounds (φ.app κ' S'))
  rw [int_102.Hom.map_sum_index_submodule]
  exact B.prime_comparison_eq _ _

theorem composite_matrix_bound (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    subobject_order_hom B φ (S ⊓ S'.exi_108 (toF t)) = subobject_order_hom B φ S ⊓ B.iso κ (((B.iso κ').symm (subobject_order_hom B φ S')).exi_108 t) := by
  show B.disjoint_average_norm_dist_bounds (φ.app κ (S ⊓ S'.exi_108 (toF t))) =
    B.disjoint_average_norm_dist_bounds (φ.app κ S) ⊓ B.iso κ (((B.iso κ').symm (B.disjoint_average_norm_dist_bounds (φ.app κ' S'))).exi_108 t)
  rw [InfHomClass.map_inf, φ.matrix_identity_2]
  exact B.local_lattice_map_eq_inf t _ _

theorem map_composite_le (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (subobject_order_hom B φ S)).map t) ≤ subobject_order_hom B φ (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (B.disjoint_average_norm_dist_bounds (φ.app κ S))).map t) ≤ B.disjoint_average_norm_dist_bounds (φ.app κ' (S.map (toF t)))
  rw [φ.map_polynomial_action]
  exact B.local_subspace_map t _

end Comp

def _root_.com_125.Field.PrimeIdealModel.comp (B : PrimeIdealModel 𝔽 O M P 𝔓) (φ : M.toint_102.Hom M.toint_102) (hφ : Fin_101.is_measure_preserving φ) :
    PrimeIdealModel 𝔽 O M P 𝔓 :=
  { B with
    disjoint_average_norm_dist_bounds := subobject_order_hom B φ
    prime_congruence_1 := composite_preserves_ratio_multiplier B φ hφ
    prime_comparison_eq := composite_sum_submodule B φ
    local_lattice_map_eq_inf := composite_matrix_bound B φ
    local_subspace_map := map_composite_le B φ }

variable (φ : M.toint_102.Hom M.toint_102) (hφ : Fin_101.is_measure_preserving φ)

theorem filtration_point_comp_of_finite_range (y : M.F) (hy : (Set.range y.step).Finite) :
    (B.comp φ hφ).exists_alg_closed_valuation_extension.filtration_point y = B.exists_alg_closed_valuation_extension.filtration_point (Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y) := by
  have hs : (Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y).step = φ.app Unit ∘ y.step :=
    funext fun a => Fin_101.map_filtration_step_2 _ _ y a
  have hy' : (Set.range (Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y).step).Finite := by
    rw [hs, Set.range_comp]
    exact hy.image _
  have h1 := (B.comp φ hφ).exists_alg_closed_valuation_extension.finite_range_condition y hy
  have h2 := B.exists_alg_closed_valuation_extension.finite_range_condition _ hy'
  simp only [hs, Function.comp_apply] at h2
  exact ProjectiveKobayashiChain.ext (Subtype.ext (h1.unique h2))

theorem filtration_point_comp (y : M.F) :
    (B.comp φ hφ).exists_alg_closed_valuation_extension.filtration_point y = B.exists_alg_closed_valuation_extension.filtration_point (Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y) := by
  have := Continuous.ext_on Mri_100.dense_finite_range_filtrations (B.comp φ hφ).exists_alg_closed_valuation_extension.continuous_val_1
    (B.exists_alg_closed_valuation_extension.continuous_val_1.comp (PrimeLocalAnalysis.induced_map_isometry φ (fun A => hφ Unit A)).continuous)
    (fun y hy => filtration_point_comp_of_finite_range B φ hφ y hy)
  exact congrFun this y

theorem valuation_comp_apply (y : M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y.exists_maximal_ideal_of_valuation = (Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y).exists_maximal_ideal_of_valuation := by
  apply Mri_100.filtration_ext_of_dense dense_univ
  intro a _
  simp [Mri_100.exists_maximal_ideal_of_valuation, PrimeLocalAnalysis.cone_map_preserves_coordinate]

theorem cone_map_preserves_fixed_point (y : M.F) : (B.comp φ hφ).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent y = B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y) := by
  show (B.comp φ hφ).exists_alg_closed_valuation_extension.filtration_point y.exists_maximal_ideal_of_valuation = B.exists_alg_closed_valuation_extension.filtration_point (Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y).exists_maximal_ideal_of_valuation
  rw [filtration_point_comp, valuation_comp_apply]

theorem map_cone_generators_apply (y : M.F) (n : B.T.toCommensurableSublatticeFamily.X) :
    (B.comp φ hφ).exists_alg_closed_valuation_extension.b y n = B.exists_alg_closed_valuation_extension.b (Fin_101.map_mem_cone_of_maps_generators φ (fun A => hφ Unit A) y) n := by
  simp only [Place_1.b, cone_map_preserves_fixed_point, Fin_101.map_cone_smul]
  rfl

end ExtendedRiemannHypothesis_1.Sub_100
