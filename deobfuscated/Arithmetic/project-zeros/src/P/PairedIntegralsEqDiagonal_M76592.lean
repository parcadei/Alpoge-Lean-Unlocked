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

theorem configuration_constraint.configuration_condition_transform {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) (y : ℝ) : configuration_constraint I (configuration_condition_transform x y) :=
  FiniteMeasureMatrices.configuration_transform h y

theorem configuration_constraint.add {I I' : Finset indexed_three_by_three_matrix} {x x' : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) (h' : configuration_constraint I' x') :
    configuration_constraint (I ∪ I') (x.add x') := FiniteMeasureMatrices.configuration_constraint_add h h'

theorem configuration_constraint.mono {I J : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) (blo_104 : I ⊆ J) : configuration_constraint J x :=
  FiniteMeasureMatrices.configuration_constraint_mono h blo_104

theorem configuration_constraint.move {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)}
    (hg : Renaming g I) : configuration_constraint I (x.move g) := FiniteMeasureMatrices.configuration_constraint_move h hg

theorem add_zero_and_zero_add (x : configuration_space indexed_three_by_three_matrix) : x.add configuration_space.exists_bounded_local_ideal_expansion = x ∧ configuration_space.exists_bounded_local_ideal_expansion.add x = x :=
  FiniteMeasureMatrices.configuration_add_identity x

theorem configuration_transform_add_left (x x' : configuration_space indexed_three_by_three_matrix) (y : ℝ) : configuration_condition_transform (x.add x') y = (configuration_condition_transform x y).add (configuration_condition_transform x' y) :=
  FiniteMeasureMatrices.configuration_transform_add_left x x' y

theorem configuration_constraint.configuration_agree_self {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (h : configuration_constraint I x) : configuration_space.agree_on_finset I x x :=
  FiniteMeasureMatrices.agree_on_finset_refl h.2

theorem configuration_pairing_nonnegative (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : 0 ≤ configuration_space.pairing_eq_weighted_sum I x x :=
  FiniteMeasureMatrices.configuration_pairing_nonnegative I x

private theorem dependent_pair_germ_bound {J : Type} {x : J → configuration_space indexed_three_by_three_matrix} : ∀ j, configuration_condition_transform (x j) 0 = configuration_space.exists_bounded_local_ideal_expansion :=
  fun _ => FiniteMeasureMatrices.configuration_initial_value _

namespace MatrixMoveCompatibility
variable (h : MatrixMoveCompatibility r) (ρ : MonotoneSubspacePair r)
include h

private theorem parametrization_of_codim_one {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) :
    regular_function_pairing r (fun _ : Bool => configuration_condition_transform x) (fun _ => configuration_condition_transform x) fun _ _ => configuration_space.pairing_eq_weighted_sum I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.configuration_agree_self

theorem nonempty_configuration_quotient : Nonempty (ConfigurationQuotientModel ρ) := by
  have h0 := parametrization_of_codim_one h (configuration_constraint_local_ideal_expansion ∅)
  obtain ⟨W⟩ := exists_prime_rich_interval ρ.M _ _ le_sup_right
    (by rw [FiniteMeasureMatrices.relative_join_eq_one h0 dependent_pair_germ_bound dependent_pair_germ_bound ρ true]; simp)
  classical
  let F : configuration_space indexed_three_by_three_matrix → W.N.F := fun x => if hx : x.ProjectiveKobayashiChain then
    Mri_100.reindex_bounded_family _ (FiniteMeasureMatrices.truncated_filtration (parametrization_of_codim_one h ⟨hx, hx.1.choose_spec⟩) dependent_pair_germ_bound dependent_pair_germ_bound W true) else 0
  exact ⟨⟨W, F, fun x hx b => by simp [F, hx]⟩⟩

variable {ρ} (m : ConfigurationQuotientModel ρ)

theorem paired_integrals_eq_diagonal : m.W.N.paired_integrals_eq_diagonal = 1 := FiniteMeasureMatrices.unit_subobject_integral_eq_one (parametrization_of_codim_one h (configuration_constraint_local_ideal_expansion ∅)) dependent_pair_germ_bound dependent_pair_germ_bound m.W true

theorem matrix_subspace_ratio_bound {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → configuration_space indexed_three_by_three_matrix)
    (a : κ → ℝ) (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)) (hx : ∀ i, (x i).ProjectiveKobayashiChain) (hg : admissible_permutation g) :
    Fin_101.eta_100 (matrix_subspace v fun i => (m.F ((x i).move g)).step (a i)) =
      Fin_101.eta_100 (matrix_subspace v fun i => (m.F (x i)).step (a i)) := by
  have hc : ∀ i, ((x i).move g).ProjectiveKobayashiChain := fun i => by
    obtain ⟨I, hI⟩ := (hx i).1
    obtain ⟨J, blo_104⟩ := hg
    exact ((configuration_constraint.mono ⟨hx i, hI⟩ subset_union_left).move
      (coefficient_order_condition.renaming_mono blo_104 subset_union_right)).1
  have read := fun y : κ → configuration_space indexed_three_by_three_matrix => MatrixIntegration_1.test_column_relative_measure_eq m.W le_sup_right v
    (fun i => FiniteMeasureMatrices.equivariant_factor_comparison ρ _ (configuration_condition_transform (y i)) 0 (a i))
    (fun i => FiniteMeasureMatrices.path_subspace_le_sup ρ _ (FiniteMeasureMatrices.configuration_initial_value (y i)) 0 (a i))
  simp only [m.step _ (hc _), m.step _ (hx _)]
  rw [read, read, FiniteMeasureMatrices.configuration_permutation_comparison h ρ _ hx a hg]

theorem exists_invertible_matrix_of_composition : configuration_function_condition configuration_space.ProjectiveKobayashiChain m.F := by
  intro I x x' hx hx' hI p q s hp hq hs a b
  rw [m.step x hx, m.step x' hx']
  have hF := h.chain I (fun j => cond j x' x) (fun j => by cases j <;> assumption) hI
  exact FiniteMeasureMatrices.finite_rank_ratio_estimate_1 hF dependent_pair_germ_bound dependent_pair_germ_bound m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset indexed_three_by_three_matrix) (x x' : configuration_space indexed_three_by_three_matrix) (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (hI : x.FiniteLeftContinuousFiltration I)
    (hI' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have hF := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hc : ∀ j, (![x, x', x.add x'] j).ProjectiveKobayashiChain := by
    have := (configuration_constraint.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
    intro j; fin_cases j <;> assumption
  have g := fun j j' p q s hp hq hs => FiniteMeasureMatrices.cone_pairing_eq_gram_entry hF dependent_pair_germ_bound dependent_pair_germ_bound m.W (j := j) (j' := j')
    (p := p) (q := q) (s := s) hp hq hs (m.step _ (hc j)) (m.step _ (hc j'))
  have h0 := configuration_pairing_nonnegative I x
  have h1 := configuration_pairing_nonnegative I' x'
  have h2 := add_nonneg h0 h1
  set u := configuration_space.pairing_eq_weighted_sum I x x
  set w := configuration_space.pairing_eq_weighted_sum I' x' x'
  have indexed_univariate_polynomial : matrix_family_bilinear_form (m.F x) (m.F x) = u := g 0 0 (√u) (√u) 0 (by simp [h0]) (by simp [h0]) (by simp [h0])
  have analytic_jet_coordinates : matrix_family_bilinear_form (m.F x') (m.F x') = w := g 1 1 (√w) (√w) 0 (by simp [h1]) (by simp [h1])
    (by simp [h1])
  have binary_component : matrix_family_bilinear_form (m.F x) (m.F x') = 0 := g 0 1 (√u) 0 (√w) (by simp [h0]) (by simp) (by simp [h1])
  have xz : matrix_family_bilinear_form (m.F x) (m.F (x.add x')) = u := g 0 2 (√u) (√u) (√w) (by simp [h0]) (by simp [h0])
    (by simp [h0, h1])
  have yz : matrix_family_bilinear_form (m.F x') (m.F (x.add x')) = w := g 1 2 (√w) (√w) (√u) (by simp [h1])
    (by simp [h1]) (by simp [h0, h1, add_comm])
  have adjoint_conjugate_bracket_coordinates : matrix_family_bilinear_form (m.F (x.add x')) (m.F (x.add x')) = u + w := g 2 2 (√(u + w)) (√(u + w)) 0
    (by simp [h2]) (by simp [h2]) (by simp [h2])
  have hb : isi_100 (m.F x ⊞₂ m.F x') ^ 2 = u + w := by
    rw [norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, indexed_univariate_polynomial, analytic_jet_coordinates, binary_component]; ring
  refine add_of_eventual_residue_model ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 ?_) ?_
  · rw [hb, ← pairing_self_eq_norm_sq, adjoint_conjugate_bracket_coordinates]
  · rw [hb, matrix_family_pairing_comm _ (m.F x), matrix_family_pairing_comm _ (m.F x'), xz, yz]

end MatrixMoveCompatibility
end Ari_102.FiniteConfigurations
