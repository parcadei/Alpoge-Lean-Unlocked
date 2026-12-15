module
public import P.ExistsUniformValuationBoundOfIsAlgebra_M85083

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem sum_mem_finset_sup {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [DecidableEq κ]
    (p : κ → Submodule R W) (g : κ → W) (h : ∀ i, g i ∈ p i) (s : Finset κ) : ∑ i ∈ s, g i ∈ s.sup p := by
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sup_insert]
  exact Submodule.add_mem_sup (h i) ih

def basis_column (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) : Matrix κ Unit R :=
  Matrix.of fun k _ => if k = i then 1 else 0

theorem coordinate_projection_decomposition {R : Type} [CommRing R] {M : int_102.{0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : M.Sub κ) :
    A ≤ Finset.univ.sup fun i : κ => (A.map (complexity_select_option R fun _ : Unit => i)).map (basis_column R i) := by
  rw [int_102.Sub.le_iff_pointwise, int_102.Sub.finset_sup_val]
  intro x hx
  have hx' : x = ∑ i, arithmeticAction_1 M.W (basis_column R i) (arithmeticAction_1 M.W (complexity_select_option R fun _ : Unit => i) x) := by
    funext k
    simp [arithmeticAction_1, basis_column, action_select_eq_comp, Finset.sum_apply, ite_smul, complexity_select_option]
  rw [hx']
  refine sum_mem_finset_sup _ _ (fun i => ?_) _
  simp only [int_102.Sub.coe_map_eq_map_arithmetic_action]
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)

namespace SubmoduleRankComparison
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} (h_ne_99 : SubmoduleRankComparison T ω f)

theorem map_finset_sup_1 {κ : Type} [Fintype κ] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (A : ι → h_ne_99.Q.toint_102.Sub κ) : h_ne_99.J κ (s.sup A) = s.sup fun i => h_ne_99.J κ (A i) := by
  refine Finset.induction_on s (by simp [h_ne_99.indexed_image_bot]) ?_
  intro i s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, h_ne_99.matrix_subspace_map_sup, ih]

def is_unit_of_not_dvd_1 (B : PairedPrincipalPartBases T ω f) : h_ne_99.Q.toint_102.Sub Unit := h_ne_99.project_submodule (B.u Unit)

theorem unit_subspace_reconstruction (B : PairedPrincipalPartBases T ω f) : h_ne_99.J Unit (h_ne_99.is_unit_of_not_dvd_1 B) = B.u Unit :=
  h_ne_99.expand_contract_indexed_submodule (B.der_100 Unit)

theorem basis_power_image (B : PairedPrincipalPartBases T ω f) (κ : Type) [Fintype κ] :
    h_ne_99.J κ ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) = B.u κ := by
  classical
  apply le_antisymm
  · calc h_ne_99.J κ ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ) ≤ h_ne_99.J κ (Finset.univ.sup fun i : κ =>
          (((h_ne_99.is_unit_of_not_dvd_1 B).pow κ).map (complexity_select_option ℤ fun _ : Unit => i)).map (basis_column ℤ i)) :=
          (h_ne_99.J κ).monotone (coordinate_projection_decomposition _)
      _ ≤ B.u κ := by
        rw [h_ne_99.map_finset_sup_1]
        refine Finset.sup_le fun i _ => ?_
        rw [h_ne_99.map_symplectic_matrix_1]
        have h1 : h_ne_99.J Unit (((h_ne_99.is_unit_of_not_dvd_1 B).pow κ).map (complexity_select_option ℤ fun _ : Unit => i)) ≤ B.u Unit := by
          rw [← h_ne_99.unit_subspace_reconstruction B]
          refine (h_ne_99.J Unit).monotone ?_
          rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.weighted_pow_eq_aeval]
          exact Finset.inf_le (Finset.mem_univ i)
        exact (int_102.Sub.map_monomial_1 _ h1 : block_matrix_image T ω _ _ ≤ block_matrix_image T ω _ _).trans (B.op _)
  · have hX := h_ne_99.expand_contract_indexed_submodule (B.der_100 κ)
    rw [← hX]
    refine (h_ne_99.J κ).monotone ?_
    rw [int_102.Sub.weighted_pow_eq_aeval]
    refine Finset.le_inf fun i _ => ?_
    rw [← int_102.Sub.map_le_iff_le_comap_2, ← (h_ne_99.J Unit).le_iff_le, h_ne_99.map_symplectic_matrix_1, hX, h_ne_99.unit_subspace_reconstruction]
    exact B.op _

end SubmoduleRankComparison

end com_125.Field
