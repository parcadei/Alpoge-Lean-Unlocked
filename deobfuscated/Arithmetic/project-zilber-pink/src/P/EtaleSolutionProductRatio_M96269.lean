module

public import P.ExistsCountableCompatibleExtension_M76425
public import P.SmulEqLeftMulMatrix_M44585
import P.RelNeTopOfGenericFiberwise_M96151

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R] (M : Fin_101.{u} R)
abbrev Sub (ι : Type) := M.toint_102.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def eta_100 (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_lub (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := MatrixSubspaces_1.exists_lub_mem_of_bounded s
theorem exists_glb_submodules (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := MatrixSubspaces_1.exists_glb_with_val_of_directed s
theorem weight_sup_add_weight_inf (A B : M.Sub ι) : eta_100 (A ⊔ B) + eta_100 (A ⊓ B) = eta_100 A + eta_100 B :=
  MatrixSubspaces_1.rank_sup_add_rank_inf A B
theorem subspace_measure_strict_mono : StrictMono (eta_100 : M.Sub ι → ℝ) := MatrixSubspaces_1.rank_strict_mono
theorem tendsto_ratio_multiplier_1 (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => eta_100 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => eta_100 (a n)) atTop (𝓝 (eta_100 b)) :=
  MatrixSubspaces_1.exists_upper_bound_rank_tendsto a h
theorem bounded_ratio_multiplier_limit (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => eta_100 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => eta_100 (a n)) atTop (𝓝 (eta_100 b)) :=
  MatrixSubspaces_1.exists_lower_bound_rank_tendsto a h
theorem bottom_weight_eq_zero : eta_100 (⊥ : M.Sub ι) = 0 := by simp [eta_100, M.ree_100 le_rfl]
instance : CompleteValuedLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toint_102.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toint_102.Sub ι))
  sSup s := (exists_lub s).choose
  sInf s := (exists_glb_submodules s).choose
  isLUB_sSup s := (exists_lub s).choose_spec
  isGLB_sInf s := (exists_glb_submodules s).choose_spec
  val := eta_100
  sym_101 := weight_sup_add_weight_inf
  strict := subspace_measure_strict_mono
  up := tendsto_ratio_multiplier_1
  down := bounded_ratio_multiplier_limit
  val_bot := bottom_weight_eq_zero
theorem val_eq_ratio_multiplier (A : M.Sub ι) : val A = eta_100 A := rfl
def paired_integrals_eq_diagonal (M : Fin_101.{u} R) : ℝ := eta_100 (⊤ : M.Sub Unit)
theorem rank_top_eq_card : eta_100 (⊤ : M.Sub ι) = Fintype.card ι * M.paired_integrals_eq_diagonal := by
  rw [eta_100, MatrixSubspaces_1.rel_top_bot_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem weight_eq_map_add_inf_ker (t : Matrix κ ι R) (A : M.Sub ι) :
    eta_100 A = eta_100 (A.map t) + eta_100 (A ⊓ int_102.Sub.exi_108 t ⊥) :=
  MatrixSubspaces_1.rank_eq_image_add_kernel (MatrixSubspaces_1.rel_map_eq_rel_preimage M.toRelativeSubmoduleMeasure t A ⊥)
theorem measure_sum_index_submodule (A : M.Sub ι) (B : M.Sub κ) : eta_100 (A.sum_index_submodule B : M.Sub (ι ⊕ κ)) = eta_100 A + eta_100 B := by
  simp [eta_100, MatrixSubspaces_1.rank_sum_index_eq_add, ENNReal.toReal_add, MatrixSubspaces_1.rel_ne_top_of_generic_fiberwise]
abbrev F (M : Fin_101.{u} R) := Mri_100 (M.Sub Unit)
theorem rel_ne_top_of_generic_fiberwise (A B : M.Sub ι) : M.rel A B ≠ ∞ := MatrixSubspaces_1.rel_ne_top_of_generic_fiberwise A B
theorem rel_to_real_eq_sub (A B : M.Sub ι) : (M.rel A B).toReal = Con_101.rel A B :=
  eq_sub_of_add_eq (MatrixSubspaces_1.size_eq_relative_add_inf A B).symm
theorem rel_eq_of_real (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (Con_101.rel A B) := by
  rw [← rel_to_real_eq_sub, ENNReal.ofReal_toReal (rel_ne_top_of_generic_fiberwise A B)]
theorem weight_integral_eq_double_sum : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = M.paired_integrals_eq_diagonal := rfl
theorem paired_diagonal_sub_eq : Ari_102.paired_integrals_eq_diagonal (M.Sub ι) = Fintype.card ι * M.paired_integrals_eq_diagonal := rank_top_eq_card
theorem product_dimension_eq_sum {J : Type} [Fintype J] (A : J → M.Sub ι) :
    eta_100 (int_102.Sub.wei_100 A : M.Sub (ι × J)) = ∑ j, eta_100 (A j) := by
  rw [eta_100, ← int_102.Sub.weighted_product_bot, MatrixSubspaces_1.rel_product_eq_sum, ENNReal.toReal_sum fun _ _ => rel_ne_top_of_generic_fiberwise _ _]; rfl
theorem matrix_bounds_of_pow (U : M.Sub Unit) : eta_100 (U.pow ι : M.Sub ι) = Fintype.card ι * eta_100 U := by
  rw [eta_100, ← int_102.Sub.bot_pow_1, MatrixSubspaces_1.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem map_size_le (t : Matrix κ ι R) (A : M.Sub ι) : eta_100 (A.map t : M.Sub κ) ≤ eta_100 A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (weight_eq_map_add_inf_ker t A).symm
theorem submodule_measure_eq_image_add_kernel (f : M.toint_102.admissible_endomorphisms) (A : M.Sub ι) :
    eta_100 A = eta_100 (A.transform_submodule f : M.Sub ι) + eta_100 (A ⊓ int_102.Sub.transform_submodule_2 f ⊥) :=
  MatrixSubspaces_1.rank_eq_image_add_kernel (MatrixSubspaces_1.rel_transform_eq_rel_pullback M.toRelativeSubmoduleMeasure f A ⊥)
private theorem log_estimate_of_parameter_bounds {A B : M.Sub ι} {C D : M.Sub κ} (h : M.rel C D ≤ M.rel A B)
    (h' : M.rel D C ≤ M.rel B A) : Con_101.is_term_conditional_prod C D ≤ Con_101.is_term_conditional_prod A B := by
  simp only [Con_101.derivation_correction_formula, ← rel_to_real_eq_sub]
  gcongr <;> simp [rel_ne_top_of_generic_fiberwise, *]
theorem controlled_product_with_indicator_map_le_1 (t : Matrix κ ι R) (A B : M.Sub ι) :
    Con_101.is_term_conditional_prod (A.map t : M.Sub κ) (B.map t) ≤ Con_101.is_term_conditional_prod A B :=
  log_estimate_of_parameter_bounds (MatrixSubspaces_1.rel_map_le M.toRelativeSubmoduleMeasure t A B) (MatrixSubspaces_1.rel_map_le M.toRelativeSubmoduleMeasure t B A)
theorem controlled_product_map_le (t : Matrix κ ι R) (A B : M.Sub κ) :
    Con_101.is_term_conditional_prod (A.exi_108 t : M.Sub ι) (B.exi_108 t) ≤ Con_101.is_term_conditional_prod A B :=
  log_estimate_of_parameter_bounds (MatrixSubspaces_1.rel_comap_le M.toRelativeSubmoduleMeasure t A B) (MatrixSubspaces_1.rel_comap_le M.toRelativeSubmoduleMeasure t B A)
theorem map_isup {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) :=
  (int_102.Sub.map_comap_galois_connection t).l_iSup
theorem comap_finite_infimum {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).exi_108 t : M.Sub ι) = ⨅ j, ((A j).exi_108 t : M.Sub ι) :=
  (int_102.Sub.map_comap_galois_connection t).u_iInf
theorem coe_finite_isup {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  cases nonempty_fintype J
  rw [← Finset.sup_univ_eq_iSup A, int_102.Sub.finset_sup_val, Finset.sup_univ_eq_iSup]
theorem isup_column_images_eq_product_map (t : Matrix κ ι R) (U : ι → M.Sub Unit) :
    (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (U i) : M.Sub κ) =
    (int_102.Sub.wei_100 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext (by rw [coe_finite_isup]; exact MatrixSubspaces_1.isup_column_images_eq_product_map t U)
theorem power_valuation_difference_le (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp only [val_eq_ratio_multiplier, matrix_bounds_of_pow, mul_sub, le_refl]
def submodule_filtration (ι : Type) [Fintype ι] (x : M.F) : Mri_100 (M.Sub ι) :=
  Mri_100.map_filtration ⟨int_102.Sub.pow ι, fun _ _ => int_102.Sub.span_insert_one_pow_mono⟩ (Fintype.card ι) power_valuation_difference_le int_102.Sub.mul_pow_factorization
    int_102.Sub.bot_pow_1 x
@[simp] theorem pow_step (x : M.F) (a : ℝ) : (submodule_filtration ι x).step a = (x.step a).pow ι := rfl

def is_measure_preserving {M N : Fin_101.{u} R} (φ : M.toint_102.Hom N.toint_102) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), eta_100 (M := N) (φ.app ι A) = eta_100 A
namespace is_measure_preserving
variable {M N P : Fin_101.{u} R} {φ : M.toint_102.Hom N.toint_102} (h : is_measure_preserving φ)
theorem analytic_at_matrix_of (M : Fin_101.{u} R) : is_measure_preserving (int_102.Hom.analytic_at_matrix_of M.toint_102) := fun _ _ _ => by simp
include h
theorem comp {ψ : N.toint_102.Hom P.toint_102} (h' : is_measure_preserving ψ) : is_measure_preserving (ψ.comp φ) :=
  fun ι _ A => by simp [h ι A, h' ι]
theorem lattice_valuation_relation (A B : M.Sub ι) :
    Con_101.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = Con_101.rel A B := by
  simp only [Con_101.rel, ← int_102.Hom.app_inf, val_eq_ratio_multiplier, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_of_real, rel_eq_of_real, h.lattice_valuation_relation]
theorem is_term_conditional_prod (A B : M.Sub ι) : Con_101.is_term_conditional_prod (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = Con_101.is_term_conditional_prod A B := by
  rw [Con_101.derivation_correction_formula, Con_101.derivation_correction_formula, h.lattice_valuation_relation, h.lattice_valuation_relation]
theorem valuation_le_iff_inv_mul_mem_comap {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun e => Con_101.le_of_rel_nonpos ((h.lattice_valuation_relation A B).symm.trans (Con_101.ree_100 e)).le, (φ.mono ·)⟩
theorem fin_cast_injective : Function.Injective (φ.app ι) :=
  fun _ _ e => le_antisymm (h.valuation_le_iff_inv_mul_mem_comap.1 e.le) (h.valuation_le_iff_inv_mul_mem_comap.1 e.ge)
theorem paired_integrals_eq_diagonal : N.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal := by simpa [Fin_101.paired_integrals_eq_diagonal] using h Unit ⊤
theorem app_finite_sup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  MatrixSubspaces_1.map_indexed_sup (φ.app ι) (fun A => h ι A) A
theorem map_indexed_infimum {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  MatrixSubspaces_1.map_indexed_inf (φ.app ι) (fun A => h ι A) A
end is_measure_preserving
theorem measure_preserving_of_rel_eq {M N : Fin_101.{u} R} {φ : M.toint_102.Hom N.toint_102}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : is_measure_preserving φ :=
  fun ι _ A => by simpa [eta_100] using congrArg ENNReal.toReal (h ι A ⊥)
def map_mem_cone_of_maps_generators {M N : Fin_101.{u} R} (φ : M.toint_102.Hom N.toint_102)
    (h : ∀ A : M.Sub Unit, eta_100 (M := N) (φ.app Unit A) = eta_100 A) (x : M.F) : N.F :=
  Mri_100.ultraproduct_order_hom_transfer (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h
    (φ.app Unit).map_top' x
end Fin_101

end Ari_102
