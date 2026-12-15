module

public import P.ConfigurationConditionTransform_M24852
import P.ConfigurationPermutationComparison_M85820
import P.PathSubspaceLeSup_M27840
import P.SpanInsertOnePowMono_M94065

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open MetricCone
variable {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)}

theorem configuration_constraint_local_ideal_expansion (I : Finset indexed_three_by_three_matrix) : configuration_constraint I configuration_space.exists_bounded_local_ideal_expansion := FiniteMeasureMatrices.configuration_constraint_local_ideal_expansion I
theorem configuration_constraint.configuration_condition_transform {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) (y : ℝ) : configuration_constraint I (configuration_condition_transform x y) := FiniteMeasureMatrices.configuration_transform h y
theorem configuration_constraint.add {I I' : Finset indexed_three_by_three_matrix} {x x' : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) (h' : configuration_constraint I' x') : configuration_constraint (I ∪ I') (x.add x') :=
  FiniteMeasureMatrices.configuration_constraint_add h h'
theorem configuration_constraint.mono {I J : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) (blo_104 : I ⊆ J) : configuration_constraint J x := FiniteMeasureMatrices.configuration_constraint_mono h blo_104
theorem configuration_constraint.move {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) :
    configuration_constraint I (x.move g) := FiniteMeasureMatrices.configuration_constraint_move h hg
theorem add_zero_and_zero_add (x : configuration_space indexed_three_by_three_matrix) : x.add configuration_space.exists_bounded_local_ideal_expansion = x ∧ configuration_space.exists_bounded_local_ideal_expansion.add x = x := FiniteMeasureMatrices.configuration_add_identity x
theorem configuration_transform_add_left (x x' : configuration_space indexed_three_by_three_matrix) (y : ℝ) : configuration_condition_transform (x.add x') y = (configuration_condition_transform x y).add (configuration_condition_transform x' y) := FiniteMeasureMatrices.configuration_transform_add_left x x' y
theorem configuration_constraint.configuration_agree_self {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) : configuration_space.agree_on_finset I x x := FiniteMeasureMatrices.agree_on_finset_refl h.2
theorem configuration_pairing_nonnegative (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : 0 ≤ configuration_space.pairing_eq_weighted_sum I x x :=
  FiniteMeasureMatrices.configuration_pairing_nonnegative I x

namespace MatrixMoveCompatibility
variable (h : MatrixMoveCompatibility r) (ρ : MonotoneSubspacePair r)
include h

private theorem parametrization_of_codim_one {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) :
    regular_function_pairing r (fun _ : Bool => configuration_condition_transform x) (fun _ => configuration_condition_transform x) fun _ _ => configuration_space.pairing_eq_weighted_sum I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.configuration_agree_self

theorem nonempty_configuration_quotient : Nonempty (ConfigurationQuotientModel ρ) := by
  classical
  obtain ⟨W⟩ := exists_prime_rich_interval ρ.M _ _ le_sup_right
    ((FiniteMeasureMatrices.relative_join_eq_one (h.parametrization_of_codim_one (configuration_constraint_local_ideal_expansion ∅)) (fun _ => FiniteMeasureMatrices.configuration_initial_value _) (fun _ => FiniteMeasureMatrices.configuration_initial_value _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have step_is_complete_filtration : ∀ x : configuration_space indexed_three_by_three_matrix, x.ProjectiveKobayashiChain → IsCompleteFiltration fun b => W.read Unit (configuration_subspace ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    FiniteMeasureMatrices.truncated_filtration (h.parametrization_of_codim_one ⟨hx, on⟩) (fun _ => FiniteMeasureMatrices.configuration_initial_value _) (fun _ => FiniteMeasureMatrices.configuration_initial_value _) W true
  exact ⟨⟨W, fun x => if hx : x.ProjectiveKobayashiChain then .reindex_bounded_family _ (step_is_complete_filtration x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : ConfigurationQuotientModel ρ)

theorem paired_integrals_eq_diagonal : m.W.N.paired_integrals_eq_diagonal = 1 :=
  FiniteMeasureMatrices.unit_subobject_integral_eq_one (h.parametrization_of_codim_one (configuration_constraint_local_ideal_expansion ∅)) (fun _ => FiniteMeasureMatrices.configuration_initial_value _) (fun _ => FiniteMeasureMatrices.configuration_initial_value _) m.W true

theorem matrix_subspace_ratio_bound {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → configuration_space indexed_three_by_three_matrix) (a : κ → ℝ)
    (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)) (hx : ∀ i, (x i).ProjectiveKobayashiChain) (hg : admissible_permutation g) :
    Fin_101.eta_100 (matrix_subspace v fun i => (m.F ((x i).move g)).step (a i)) =
      Fin_101.eta_100 (matrix_subspace v fun i => (m.F (x i)).step (a i)) := by
  have exists_full_root_presentation : ∀ i, ((x i).move g).ProjectiveKobayashiChain := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((configuration_constraint.mono ⟨hx i, on⟩ subset_union_left).move (coefficient_order_condition.renaming_mono hg subset_union_right)).1
  have read : ∀ y : κ → configuration_space indexed_three_by_three_matrix, (∀ i, (y i).ProjectiveKobayashiChain) → Fin_101.eta_100 (matrix_subspace v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact MatrixIntegration_1.test_column_relative_measure_eq m.W le_sup_right v (fun i => FiniteMeasureMatrices.equivariant_factor_comparison ρ _ _ _ _)
        fun i => FiniteMeasureMatrices.path_subspace_le_sup ρ _ (FiniteMeasureMatrices.configuration_initial_value _) _ _
  rw [read _ exists_full_root_presentation, read x hx, FiniteMeasureMatrices.configuration_permutation_comparison h ρ _ hx a hg]

theorem exists_invertible_matrix_of_composition : configuration_function_condition configuration_space.ProjectiveKobayashiChain m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact FiniteMeasureMatrices.finite_rank_ratio_estimate_1 (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => FiniteMeasureMatrices.configuration_initial_value _)
    (fun _ => FiniteMeasureMatrices.configuration_initial_value _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset indexed_three_by_three_matrix) (x x' : configuration_space indexed_three_by_three_matrix) (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (hI : x.FiniteLeftContinuousFiltration I)
    (hI' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (configuration_constraint.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = configuration_space.pairing_eq_weighted_sum I x x := ⟨_, Real.sq_sqrt (configuration_pairing_nonnegative I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = configuration_space.pairing_eq_weighted_sum I' x' x' := ⟨_, Real.sq_sqrt (configuration_pairing_nonnegative I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @FiniteMeasureMatrices.cone_pairing_eq_gram_entry _ _ _ _ _ _ _ _ _ _ frame (fun _ => FiniteMeasureMatrices.configuration_initial_value _) (fun _ => FiniteMeasureMatrices.configuration_initial_value _) m.W
  have indexed_univariate_polynomial : matrix_family_bilinear_form (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have h_loc_2221 : matrix_family_bilinear_form (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have h_loc_20737 : matrix_family_bilinear_form (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : matrix_family_bilinear_form (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have h_loc_4088 : matrix_family_bilinear_form (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have adjoint_conjugate_bracket_coordinates : matrix_family_bilinear_form (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : isi_100 (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, indexed_univariate_polynomial, h_loc_2221, h_loc_20737, mul_zero, add_zero]
  refine add_of_eventual_residue_model ?_ ?_
  · rw [← sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _), norm, ← pairing_self_eq_norm_sq, adjoint_conjugate_bracket_coordinates]
  · rw [norm, matrix_family_pairing_comm, xz, matrix_family_pairing_comm, h_loc_4088]

end MatrixMoveCompatibility
end Ari_102.FiniteConfigurations
