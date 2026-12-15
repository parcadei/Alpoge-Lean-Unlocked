module

public import P.CompactChartDensityGluing_M21712
public import P.Core_M09732
import P.EvalMemOfSupInfClosed_M08215

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
open int_102.Sub Closed_1 FiniteMatrix_5
universe u

structure PureSubobjectMap (M : Fin_101.{0} ℚ) (T : Closed_1) where
  disjoint_average_norm_dist_bounds : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.PrincipalPartBasis (disjoint_average_norm_dist_bounds S) ∧ T.exi_111 (disjoint_average_norm_dist_bounds S) = Fin_101.eta_100 S
  sum_index_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds (S.sum_index_submodule S' : M.Sub (ι ⊕ κ)) = (disjoint_average_norm_dist_bounds S).sum_index_submodule (disjoint_average_norm_dist_bounds S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds (S ⊓ S'.exi_108 (cast_int_matrix ℚ t)) = disjoint_average_norm_dist_bounds S ⊓ (disjoint_average_norm_dist_bounds S').exi_108 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (disjoint_average_norm_dist_bounds S).map t ≤ disjoint_average_norm_dist_bounds (S.map (cast_int_matrix ℚ t))

theorem normalized_measure_selection (M : Fin_101.{0} ℚ) (hm : M.paired_integrals_eq_diagonal = 1) (T : Closed_1) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.PrincipalPartBasis (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.exi_111 (T.exists_nsmul_mem_lattice_span (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => V (a i))) = Fin_101.eta_100 (matrix_subspace v fun i => U (a i))) :
    ∃ b : PureSubobjectMap M T, ∀ a, b.disjoint_average_norm_dist_bounds (U a) = V a := by
  obtain ⟨f, atom, h_arg_6096, h_arg_4825, map_f⟩ := generation_of_principal_parts gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (h_arg_4825 ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (cast_int_matrix ℚ t))).1 := fun t S => by
    rw [map_f]
    exact le_matrix_extension (T.matrix_mem_1 t _ (f _ S).2.1) (map_le_pow_of_le_pow t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.exi_108 (cast_int_matrix ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.exi_108 t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.eq_of_le_of_coatom (hS.subspace_correspondence_inf_matrix t hB) (le_inf (mono ι inf_le_left)
      (map_le_iff_le_comap_2.1 ((map_le t _).trans (mono κ (map_le_iff_le_comap_2.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := dimension_map_add_kernel (hS.subspace_correspondence_inf_matrix t hB) t
    have h₂ := dimension_map_add_kernel hS t
    have h₃ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) (S ⊓ B.exi_108 (cast_int_matrix ℚ t))
    have h₄ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S
    have h₅ : T.exi_111 (T.exists_nsmul_mem_lattice_span ((f ι S).1.map t)) = Fin_101.eta_100 (S.map (cast_int_matrix ℚ t) : M.Sub κ) := by
      rw [← h_arg_6096, map_f]; rfl
    have h₆ : T.exi_111 (T.exists_nsmul_mem_lattice_span ((f ι S).1.map t) ⊓ (f κ B).1) = Fin_101.eta_100 (S.map (cast_int_matrix ℚ t) ⊓ B : M.Sub κ) := by
      rw [← h_arg_6096, h_arg_4825, map_f]; rfl
    rw [map_inf_comap, inf_assoc, ← int_102.Sub.comap_inf_1, inf_bot_eq] at h₁ h₃
    rw [lattice_span_inf_1 (T.matrix_mem_1 t _ hS.1) (map_le_pow_of_le_pow t hS.2.1) hB.1 hB.2.1, invariant_iff_forall_mem hB] at h₁
    rw [h_arg_6096] at h₂ ⊢
    linarith
  have h_loc_5301 : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.eq_of_le_of_coatom principal_part_basis_pow.1 (f ι ⊤).2.2.1 (by rw [principal_part_basis_pow.2, h_arg_6096, Fin_101.rank_top_eq_card, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, h_arg_6096 _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.sum_index_submodule B)).1 = (f ι S).1.sum_index_submodule (f κ B).1
  rw [sum_index_submodule_eq_inf, ← top_inf_eq (S.exi_108 _), ← cast_int_selection_matrix (R := ℚ), ← cast_int_selection_matrix (R := ℚ), comap_f, comap_f, h_loc_5301,
    inf_assoc, ← sum_index_submodule_eq_inf, pow_sum_index, inf_eq_right.2 (sum_index_submodule_mono (f ι S).2.2.1 (f κ B).2.2.1)]

namespace PureSubobjectMap
variable {M : Fin_101.{0} ℚ} {T : Closed_1} (b : PureSubobjectMap M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem image_top_eq_power (hm : M.paired_integrals_eq_diagonal = 1) : b.disjoint_average_norm_dist_bounds (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.eq_of_le_of_coatom principal_part_basis_pow.1 (b.pure ⊤).1.2.1 (by rw [principal_part_basis_pow.2, (b.pure ⊤).2, Fin_101.rank_top_eq_card, hm, mul_one])
theorem local_image_bot : b.disjoint_average_norm_dist_bounds (⊥ : M.Sub ι) = ⊥ :=
  (bot_basis_and_rank.1.eq_of_le_of_coatom (b.pure ⊥).1 bot_le (by rw [bot_basis_and_rank.2, (b.pure ⊥).2, Fin_101.bottom_weight_eq_zero])).symm
theorem prime_map_inf (S S' : M.Sub ι) : b.disjoint_average_norm_dist_bounds (S ⊓ S') = b.disjoint_average_norm_dist_bounds S ⊓ b.disjoint_average_norm_dist_bounds S' := by
  classical
  simpa only [cast_int_matrix_one_1, comap_valuation_eq_one_iff_3] using b.comap 1 S S'
private theorem local_subspace_map (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.disjoint_average_norm_dist_bounds (S.map (cast_int_matrix ℚ t)) = T.exists_nsmul_mem_lattice_span ((b.disjoint_average_norm_dist_bounds S).map t) := by
  have hS := (b.pure S).1
  refine ((principal_part_basis_limit (T.matrix_mem_1 t _ hS.1) (map_le_pow_of_le_pow t hS.2.1)).1.eq_of_le_of_coatom (b.pure _).1
    (saturation_le_prime (T.matrix_mem_1 t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := dimension_map_add_kernel hS t
  rw [← b.local_image_bot, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S]
theorem lattice_span_sup (S S' : M.Sub ι) : b.disjoint_average_norm_dist_bounds (S ⊔ S') = T.exists_nsmul_mem_lattice_span (b.disjoint_average_norm_dist_bounds S ⊔ b.disjoint_average_norm_dist_bounds S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((principal_part_basis_limit mem (sup_le hS.2.1 hS'.2.1)).1.eq_of_le_of_coatom (b.pure _).1
    (saturation_le_prime mem (b.pure _).1 (b.disjoint_average_norm_dist_bounds.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := lattice_span_rank_add hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [invariant_iff_forall_mem hS, invariant_iff_forall_mem hS', invariant_iff_forall_mem (hS.log_quadratic_bound hS'), ← b.prime_map_inf, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [Fin_101.weight_sup_add_weight_inf S S']
theorem principal_basis_estimate (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.disjoint_average_norm_dist_bounds S) (T.exists_group_factorization φ (b.disjoint_average_norm_dist_bounds S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.principal_basis_estimate (b.pure S').1 hφ).trans_eq ?_
  rw [← b.prime_map_inf, (b.pure _).2, (b.pure _).2, ← Fin_101.relative_rank_eq_sub inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (Fin_101.rel_ne_top_of_generic_fiberwise _ _), M.rel_inf_right]

section AdmissibleSubobjectAction
variable {Γ : Type} [Group Γ] (a : int_102.AdmissibleSubobjectAction Γ M.toint_102) (a' : T.AdmissibleSubobjectAction Γ) (g : Γ)

private theorem action_commutes_with_average (hm : M.paired_integrals_eq_diagonal = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.disjoint_average_norm_dist_bounds U) = b.disjoint_average_norm_dist_bounds ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : int_102.GeneratedSublattice 𝒰 ι S) :
    a'.app g (b.disjoint_average_norm_dist_bounds S) = b.disjoint_average_norm_dist_bounds ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [int_102.Hom.app_bot, b.local_image_bot, a'.box_parametrization_bot]
  | inf _ _ e e' => rw [int_102.Hom.app_inf, b.prime_map_inf, b.prime_map_inf, a'.log_quadratic_bound g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [int_102.Hom.app_sup, b.lattice_span_sup, b.lattice_span_sup,
      a'.exists_nsmul_mem_lattice_span g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := exists_unit_smul_integer_matrix t
    rw [map_unit_smul hc, int_102.Hom.map_polynomial_action, b.local_subspace_map, b.local_subspace_map,
      a'.exists_nsmul_mem_lattice_span g (T.matrix_mem_1 t _ hA.1) (map_le_pow_of_le_pow t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := exists_unit_smul_integer_matrix t
    rw [matrix_map_unit_smul hc, int_102.Hom.matrix_identity_2, ← top_inf_eq (B.exi_108 _),
      ← top_inf_eq (((a.hom g).app _ B).exi_108 _), b.comap, b.comap, b.image_top_eq_power hm,
      a'.subspace_correspondence_inf_matrix g t _ origin_mem_unit_cone_1 _ (b.pure B).1.1, a'.o, e]
end AdmissibleSubobjectAction

theorem average_equivariant (hm : M.paired_integrals_eq_diagonal = 1) {Γ : Type} [Group Γ] (a : int_102.AdmissibleSubobjectAction Γ M.toint_102)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := M) ((a.hom g).app ι S) = Fin_101.eta_100 S) (a' : T.AdmissibleSubobjectAction Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.disjoint_average_norm_dist_bounds U) = b.disjoint_average_norm_dist_bounds ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.disjoint_average_norm_dist_bounds S) = b.disjoint_average_norm_dist_bounds ((a.hom g).app ι S) := by
  let f : M.Sub ι → matrix_index_type T ι := fun S => ⟨a'.app g (b.disjoint_average_norm_dist_bounds S), (a'.integral_factor_of_commuting_transform g (b.pure S).1).1⟩
  let f' : M.Sub ι → matrix_index_type T ι := fun S => ⟨b.disjoint_average_norm_dist_bounds ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.valuation_le_iff_inv_mul_mem_comap g (b.pure A).1.1 (b.pure B).1.1).2 (b.disjoint_average_norm_dist_bounds.mono le)
  have hf' : Monotone f' := fun A B le => b.disjoint_average_norm_dist_bounds.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (Con_101.lattice_lipschitz_estimate (s := {B | int_102.GeneratedSublattice 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (Con_101.controlled_product_le_of_monotone_val_preserving hf fun A => (a'.integral_factor_of_commuting_transform g (b.pure A).1).2.trans (b.pure A).2)
    (Con_101.controlled_product_le_of_monotone_val_preserving hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.action_commutes_with_average a a' g hm (h g) hB)) S)
end PureSubobjectMap

end Ari_102
