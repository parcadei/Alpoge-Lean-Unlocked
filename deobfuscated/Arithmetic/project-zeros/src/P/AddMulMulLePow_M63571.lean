module
public import P.IsUnitOfNotDvd_M91173

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem matrix_image_of_right_inverse {R : Type} [CommRing R] {M : int_102.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (A : M.Sub ι) :
    A.exi_108 s = (A ⊓ (⊥ : M.Sub ι).exi_108 (1 - s * t)).map t := by
  ext y
  simp only [int_102.Sub.transformed_submodule_carrier_eq_comap, int_102.Sub.coe_map_eq_map_arithmetic_action, int_102.Sub.inf_val, int_102.Sub.bot_val, Submodule.mem_comap,
    Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · intro hy
    refine ⟨arithmeticAction_1 M.W s y, ⟨hy, ?_⟩, ?_⟩
    · rw [matrix_action_sub, one_matrix_action, ← matrix_action_comp_1, matrix_action_comp_1 t s, h, one_matrix_action, sub_self]
    · rw [matrix_action_comp_1, h, one_matrix_action]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [matrix_action_sub, one_matrix_action, sub_eq_zero] at hx0
    rw [matrix_action_comp_1, ← hx0]
    exact hx

theorem PairedPrincipalPartBases.rel_ne_top_of_generated {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} (B : PairedPrincipalPartBases T ω f) {κ : Type}
    [Fintype κ] {X : T.Sub (κ × D)} (h : B.GeneratedFunctionAlgebra X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, h_le_170⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h2 : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) (B.u κ) ≠ ∞ := by
    have e := Closed_1.rel_transform_eq φ (T.iterate_mem_ratio_closure (-φ) _ (B.mem_adjoin_and_derivation (κ := κ))) (B.mem_adjoin_and_derivation (κ := κ))
    rw [← Closed_1.matrix_pow_prod_add_single _ _ B.mem_adjoin_and_derivation, add_neg_cancel, Closed_1.zero_stage_eq_self B.mem_adjoin_and_derivation] at e
    rw [← e, (B.pure κ).rel_transform_eq h_le_170]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, h2⟩) (T.rel_triangle_1 _ _ _)

namespace SubmoduleMeasure
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} (h_ne_99 : SubmoduleRankComparison T ω f) (B : PairedPrincipalPartBases T ω f)

def coordinate_sublattice_2 (κ : Type) [Fintype κ] : Sublattice (h_ne_99.Q.toint_102.Sub κ) where
  carrier := {A | h_ne_99.J κ A ∈ T.C (κ × D) ∧ B.GeneratedFunctionAlgebra (h_ne_99.J κ A)}
  supClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [h_ne_99.matrix_subspace_map_sup]
    exacts [(T.C _).sup_mem hA.1 hA'.1, PairedPrincipalPartBases.GeneratedFunctionAlgebra.ana_100 B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [h_ne_99.matrix_operator_inf]
    exacts [(T.C _).inf_mem hA.1 hA'.1, PairedPrincipalPartBases.GeneratedFunctionAlgebra.mono B hA.2 inf_le_left]

def coordinate_sublattice_1 (κ : Type) [Fintype κ] : Sublattice (h_ne_99.Q.toint_102.Sub κ) where
  carrier := {A | A ∈ coordinate_sublattice_2 h_ne_99 B κ ∧ T.rel (B.u κ) (h_ne_99.J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' => by
    refine ⟨(coordinate_sublattice_2 h_ne_99 B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [h_ne_99.matrix_subspace_map_sup]
    exact ne_top_of_le_ne_top hA.2 (rel_antitone_right _ le_sup_left)
  infClosed' := fun A hA A' hA' => by
    refine ⟨(coordinate_sublattice_2 h_ne_99 B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [h_ne_99.matrix_operator_inf]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (rel_inf_le _ _ _)

def add_mul_mul_le_pow (r : ℝ) {κ : Type} [Fintype κ] (A : h_ne_99.Q.toint_102.Sub κ) : h_ne_99.Q.toint_102.Sub κ := h_ne_99.project_submodule (T.exists_uniform_valuation_bound_of_is_algebraic r (h_ne_99.J κ A))

variable {h_ne_99 B}

theorem submodule_invariant_scale {κ : Type} [Fintype κ] {A : h_ne_99.Q.toint_102.Sub κ} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B κ) (r : ℝ) :
    h_ne_99.J κ (add_mul_mul_le_pow h_ne_99 r A) = T.exists_uniform_valuation_bound_of_is_algebraic r (h_ne_99.J κ A) := by
  classical
  exact h_ne_99.expand_contract_indexed_submodule (indexed_submodule_condition_scale hA.1 (h_ne_99.indexed_submodule_image_1 A) r)

theorem scaled_matrix_mem {κ : Type} [Fintype κ] {A : h_ne_99.Q.toint_102.Sub κ} (hA : A ∈ coordinate_sublattice_2 h_ne_99 B κ) (r : ℝ) :
    add_mul_mul_le_pow h_ne_99 r A ∈ coordinate_sublattice_2 h_ne_99 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [submodule_invariant_scale hA]
  exacts [T.iterate_mem_ratio_closure _ _ hA.1, PairedPrincipalPartBases.GeneratedFunctionAlgebra.exists_uniform_valuation_bound_of_is_algebraic B hA.1 hA.2 r]

theorem unit_pow_mem_coordinate_sublattice (κ : Type) [Fintype κ] : (h_ne_99.is_unit_of_not_dvd_1 B).pow κ ∈ coordinate_sublattice_2 h_ne_99 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [h_ne_99.basis_power_image]
  exacts [B.mem_adjoin_and_derivation, PairedPrincipalPartBases.generated_function_algebra_universal B]

theorem unit_pow_mem_sublattice (κ : Type) [Fintype κ] : (h_ne_99.is_unit_of_not_dvd_1 B).pow κ ∈ coordinate_sublattice_1 h_ne_99 B κ :=
  ⟨unit_pow_mem_coordinate_sublattice κ, by rw [h_ne_99.basis_power_image, T.ree_100 le_rfl]; exact ENNReal.zero_ne_top⟩

theorem shift_unit_pow (κ : Type) [Fintype κ] (r : ℝ) :
    h_ne_99.J κ (add_mul_mul_le_pow h_ne_99 r ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ)) = T.exists_uniform_valuation_bound_of_is_algebraic r (B.u κ) := by
  rw [submodule_invariant_scale (unit_pow_mem_coordinate_sublattice κ), h_ne_99.basis_power_image]

end SubmoduleMeasure

end com_125.Field
