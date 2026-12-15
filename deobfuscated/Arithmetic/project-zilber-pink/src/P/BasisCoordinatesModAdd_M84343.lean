module

public import P.BasisCoordinatesMod_M45971
public import P.ExistsLipschitzRemainder_M12605
public import P.ExistsColumnChoiceForDetProduct_M70893

@[expose] public section


noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace ResidueSet

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def combine_coordinate_families_1 (h n : ι → ℕ) (V₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α ^ 2)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α)) :
    characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α * h α ^ 2) :=
  fun ω α j => (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

def combine_coordinates_at_product_modulus (h n : ι → ℕ) (H : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α)) (L : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α))
    (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α)) : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α * n α) :=
  fun ω α j => (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

def combine_residue_coordinates_of_basis (b : Module.Basis D ℤ O) (q exponents h n : ι → ℕ) (π : ι → O) (X : characteristic_locus → ∀ α, mem_of_coordinate_extension D (q α))
    (U : characteristic_locus → ∀ α, mem_of_coordinate_extension D (exponents α)) (upper_half_plane_quadruple : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α * h α ^ 2)) : characteristic_locus → ∀ α, mem_of_coordinate_extension D (q α) :=
  fun ω α => X ω α + basis_coordinates_mod b (q α) (π α * exists_uniform_adjoint_residual_bound b (upper_half_plane_quadruple ω α)) - basis_coordinates_mod b (q α) (exists_uniform_adjoint_residual_bound b (U ω α))

def residue_coordinate_transform (b : Module.Basis D ℤ O) (q exponents h n : ι → ℕ) (π : ι → O) (Z : characteristic_locus → ∀ α, mem_of_coordinate_extension D (q α))
    (U : characteristic_locus → ∀ α, mem_of_coordinate_extension D (exponents α)) (V₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α ^ 2)) : characteristic_locus → ∀ α, mem_of_coordinate_extension D (q α) :=
  fun ω α => Z ω α + basis_coordinates_mod b (q α) (exists_uniform_adjoint_residual_bound b (U ω α)) - basis_coordinates_mod b (q α) (π α * (n α • exists_uniform_adjoint_residual_bound b (V₀ ω α)))

def combine_residue_coordinates_mod_n_mul_h_sq (h n : ι → ℕ) (upper_half_plane_quadruple : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α * h α ^ 2)) (W : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α * n α)) :
    characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α * h α ^ 2) :=
  fun ω α j => upper_half_plane_quadruple ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

theorem combine_coordinates_val (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α ^ 2)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α)) (ω : characteristic_locus) (α : ι) (j : D) :
    (combine_coordinate_families_1 h n V₀ Y₀ ω α j).val = (V₀ ω α j).val * n α + (Y₀ ω α j).val := by
  unfold combine_coordinate_families_1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := ZMod.val_lt (V₀ ω α j)
  have h2 := ZMod.val_lt (Y₀ ω α j)
  have h3 : (V₀ ω α j).val + 1 ≤ h α ^ 2 := h1
  calc (V₀ ω α j).val * n α + (Y₀ ω α j).val < (V₀ ω α j).val * n α + n α := by omega
    _ = ((V₀ ω α j).val + 1) * n α := by ring
    _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
    _ = n α * h α ^ 2 := by ring

theorem combined_residual_formula (b : Module.Basis D ℤ O) (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α ^ 2)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α)) (ω : characteristic_locus) (α : ι) :
    exists_uniform_adjoint_residual_bound b (combine_coordinate_families_1 h n V₀ Y₀ ω α) = n α • exists_uniform_adjoint_residual_bound b (V₀ ω α) + exists_uniform_adjoint_residual_bound b (Y₀ ω α) := by
  unfold exists_uniform_adjoint_residual_bound
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [combine_coordinates_val]
  push_cast
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul]

theorem basis_coordinates_mod_add (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) : basis_coordinates_mod b q (s + t) = basis_coordinates_mod b q s + basis_coordinates_mod b q t := by
  funext j
  simp [basis_coordinates_mod, map_add]

def combine_residue_data (h n : ι → ℕ) {exponents : ι → ℕ}
    (p : ((∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ α, mem_of_coordinate_extension D (h α ^ 2)) × (∀ α, mem_of_coordinate_extension D (h α)) × (∀ α, mem_of_coordinate_extension D (n α))) ×
      (∀ α, mem_of_coordinate_extension D (n α))) :
    (∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ α, mem_of_coordinate_extension D (n α * h α ^ 2)) × (∀ α, mem_of_coordinate_extension D (h α * n α)) :=
  (p.1.1, fun α j => (((p.1.2.1 α j).val * n α + (p.2 α j).val : ℕ) : ZMod (n α * h α ^ 2)),
    fun α j => (((p.1.2.2.1 α j).val * n α + (p.1.2.2.2 α j).val : ℕ) : ZMod (h α * n α)) -
      (((p.2 α j).val : ℕ) : ZMod (h α * n α)))

theorem combine_coordinates_bijective (h n : ι → ℕ) (exponents : ι → ℕ) [∀ α, NeZero (exponents α)] [∀ α, NeZero (h α)]
    [∀ α, NeZero (n α)] : Function.Bijective (combine_residue_data (D := D) h n (exponents := exponents)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨u, v, hh, l⟩, y⟩ ⟨⟨u', v', hh', l'⟩, y'⟩ heq
    simp only [combine_residue_data, Prod.mk.injEq] at heq
    obtain ⟨hu, hyv, hw⟩ := heq
    have key : ∀ α j, v α j = v' α j ∧ y α j = y' α j := by
      intro α j
      have e := congrArg ZMod.val (congrFun (congrFun hyv α) j)
      have blm_100 := ZMod.val_lt (y α j)
      have h_loc_12487 := ZMod.val_lt (y' α j)
      have lt : ∀ (a : ZMod (h α ^ 2)) (c : ZMod (n α)), a.val * n α + c.val < n α * h α ^ 2 := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α ^ 2 := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
          _ = n α * h α ^ 2 := by ring
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have specialize_coefficients : (y α j).val = (y' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt blm_100,
          Nat.mod_eq_of_lt h_loc_12487] using this
      have ev : (v α j).val = (v' α j).val := by
        rw [specialize_coefficients] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ ev, ZMod.val_injective _ specialize_coefficients⟩
    have wed_100 : v = v' := funext fun α => funext fun j => (key α j).1
    have hy : y = y' := funext fun α => funext fun j => (key α j).2
    subst wed_100 hy
    have grading_compatibility_of_conjugation : ∀ α j, hh α j = hh' α j ∧ l α j = l' α j := by
      intro α j
      have e0 := congrFun (congrFun hw α) j
      have e := congrArg ZMod.val (sub_left_injective e0)
      have lt : ∀ (a : ZMod (h α)) (c : ZMod (n α)), a.val * n α + c.val < h α * n α := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α * n α := Nat.mul_le_mul_right _ h3
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have blm_100 := ZMod.val_lt (l α j)
      have h_loc_12487 := ZMod.val_lt (l' α j)
      have el : (l α j).val = (l' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt blm_100,
          Nat.mod_eq_of_lt h_loc_12487] using this
      have common_divisor_coordinates : (hh α j).val = (hh' α j).val := by
        rw [el] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ common_divisor_coordinates, ZMod.val_injective _ el⟩
    have h_loc_110 : hh = hh' := funext fun α => funext fun j => (grading_compatibility_of_conjugation α j).1
    have exc_100 : l = l' := funext fun α => funext fun j => (grading_compatibility_of_conjugation α j).2
    subst hu h_loc_110 exc_100
    rfl
  · simp only [mem_of_coordinate_extension, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    ring

end ResidueSet

open ResidueSet in
theorem indexed_residue_ring_estimate {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q exponents h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (exponents α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : characteristic_locus → ∀ α, mem_of_coordinate_extension D (q α)) (Rx : characteristic_locus → ∀ α, Γ α) (U : characteristic_locus → ∀ α, mem_of_coordinate_extension D (exponents α))
    (V₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α ^ 2)) (H : characteristic_locus → ∀ α, mem_of_coordinate_extension D (h α)) (L : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α))
    (hU : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 U (exi_114 V₀ (exi_114 H L))))) :
    ∃ Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α),
      siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀)) ∧
      siegel_uniformization_1 (exi_114 (combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀)) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀)) ∧
      siegel_uniformization_1 (exi_114 (combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀))
        (exi_114 U (exi_114 (combine_coordinate_families_1 h n V₀ Y₀) (combine_coordinates_at_product_modulus h n H L Y₀)))) ∧
      observable_relation U (exi_114 U (exi_114 V₀ (exi_114 H L))) ∧
      observable_relation (combine_coordinate_families_1 h n V₀ Y₀) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀) ∧
      observable_relation (combine_coordinates_at_product_modulus h n H L Y₀) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀) ∧
      (∀ ω α, X ω α = combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀) ω α + basis_coordinates_mod b (q α) (exists_uniform_adjoint_residual_bound b (U ω α)) -
        basis_coordinates_mod b (q α) (π α * exists_uniform_adjoint_residual_bound b (combine_coordinate_families_1 h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = residue_coordinate_transform b q exponents h n π (combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀)) U V₀ ω α -
        basis_coordinates_mod b (q α) (π α * exists_uniform_adjoint_residual_bound b (Y₀ ω α))) ∧
      siegel_uniformization_1 (exi_114 (fun ω α => ((residue_coordinate_transform b q exponents h n π (combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (exi_114 U (exi_114 V₀ (exi_114 H L)))) ∧
      ∃ σ : residue_coordinate_space, prime_power_lift_condition_reindex σ (combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀)) =
          combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀) ∧
        prime_power_lift_condition_reindex σ U = U ∧ prime_power_lift_condition_reindex σ (combine_coordinates_at_product_modulus h n H L Y₀) = combine_coordinates_at_product_modulus h n H L Y₀ ∧
        prime_power_lift_condition_reindex σ (combine_coordinate_families_1 h n V₀ Y₀) = combine_residue_coordinates_mod_n_mul_h_sq h n (combine_coordinate_families_1 h n V₀ Y₀) (combine_coordinates_at_product_modulus h n H L Y₀) := by
  classical
  obtain ⟨Y₀, h_mem_2286, h_arg_7274⟩ := exists_independent_subset_rank_bound (∀ α, mem_of_coordinate_extension D (n α)) hU.1
  have projective_residue_value_3 : siegel_uniformization_1 (exi_114 (exi_114 (exi_114 X Rx) (exi_114 U (exi_114 V₀ (exi_114 H L)))) Y₀) :=
    uniform_pair_iff.2 ⟨hU, h_mem_2286, h_arg_7274.symm⟩
  have c1 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv projective_residue_value_3 (Equiv.prodAssoc _ _ _)
  have h_loc_7735 : siegel_uniformization_1 (exi_114 X (exi_114 Rx (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀))) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv c1 (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, h_arg_9063, h_loc_9825⟩ := uniform_pair_iff.1 h_loc_7735
  obtain ⟨h_loc_15028, h_loc_23661, -⟩ := uniform_pair_iff.1 h_arg_9063
  let e : ((∀ α, Γ α) × (((∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ α, mem_of_coordinate_extension D (h α ^ 2)) × (∀ α, mem_of_coordinate_extension D (h α)) ×
      (∀ α, mem_of_coordinate_extension D (n α))) × (∀ α, mem_of_coordinate_extension D (n α)))) → ((∀ α, mem_of_coordinate_extension D (q α)) ≃ (∀ α, mem_of_coordinate_extension D (q α))) := fun p =>
    Equiv.addRight (fun α => basis_coordinates_mod b (q α) (π α * exists_uniform_adjoint_residual_bound b (fun j =>
      ((((p.2.1.2.1 α j).val * n α + (p.2.2 α j).val : ℕ) : ZMod (n α * h α ^ 2))))) -
      basis_coordinates_mod b (q α) (exists_uniform_adjoint_residual_bound b (p.2.1.1 α)))
  obtain ⟨h_loc_8499, h_loc_5685⟩ := Indep.finite_polynomial_system_estimate hX h_loc_9825 e
  have h_loc_625 : (fun ω => e (exi_114 Rx (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀) ω) (X ω)) =
      combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀) := by
    funext ω α
    simp only [e, Equiv.coe_addRight, Pi.add_apply, combine_residue_coordinates_of_basis, combine_coordinate_families_1]
    exact (add_sub_assoc _ _ _).symm
  rw [h_loc_625] at h_loc_8499 h_loc_5685
  set complex_valuation_condition := combine_residue_coordinates_of_basis b q exponents h n π X U (combine_coordinate_families_1 h n V₀ Y₀) with h_loc_6922
  have c2 : siegel_uniformization_1 (exi_114 complex_valuation_condition (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀)) :=
    uniform_pair_iff.2 ⟨h_loc_8499, h_loc_23661, h_loc_5685.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.coordinate_pair_relation _ _)⟩
  have h_loc_3584 : siegel_uniformization_1 (exi_114 U (exi_114 (combine_coordinate_families_1 h n V₀ Y₀) (combine_coordinates_at_product_modulus h n H L Y₀))) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_23661 (Equiv.ofBijective _ (combine_coordinates_bijective (D := D) h n exponents))
  have h_loc_23165 : observable_relation (exi_114 U (exi_114 (combine_coordinate_families_1 h n V₀ Y₀) (combine_coordinates_at_product_modulus h n H L Y₀)))
      (exi_114 Rx (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀)) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨-, ⟨hu, wed_100, hh, hl⟩, hy⟩ := hω
    show (U ω, combine_coordinate_families_1 h n V₀ Y₀ ω, combine_coordinates_at_product_modulus h n H L Y₀ ω) = (U ω', combine_coordinate_families_1 h n V₀ Y₀ ω', combine_coordinates_at_product_modulus h n H L Y₀ ω')
    unfold combine_coordinate_families_1 combine_coordinates_at_product_modulus
    rw [hu, wed_100, hh, hl, hy]
  have curve_point_vanishing_of_fiber_hypotheses : siegel_uniformization_1 (exi_114 complex_valuation_condition (exi_114 U (exi_114 (combine_coordinate_families_1 h n V₀ Y₀) (combine_coordinates_at_product_modulus h n H L Y₀)))) :=
    uniform_pair_iff.2 ⟨h_loc_8499, h_loc_3584, h_loc_5685.mono (FiniteMeasureModels.random_variable_relation_refl _) h_loc_23165⟩
  have f1 : observable_relation U (exi_114 U (exi_114 V₀ (exi_114 H L))) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have f2 : observable_relation (combine_coordinate_families_1 h n V₀ Y₀) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, wed_100, -, -⟩, hy⟩ := hω
    show combine_coordinate_families_1 h n V₀ Y₀ ω = combine_coordinate_families_1 h n V₀ Y₀ ω'
    unfold combine_coordinate_families_1
    rw [wed_100, hy]
  have map_ring_bifiltration_exp_mul_exp : observable_relation (combine_coordinates_at_product_modulus h n H L Y₀) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, -, hh, hl⟩, hy⟩ := hω
    show combine_coordinates_at_product_modulus h n H L Y₀ ω = combine_coordinates_at_product_modulus h n H L Y₀ ω'
    unfold combine_coordinates_at_product_modulus
    rw [hh, hl, hy]
  have ist_101 : ∀ ω α, X ω α = complex_valuation_condition ω α + basis_coordinates_mod b (q α) (exists_uniform_adjoint_residual_bound b (U ω α)) -
      basis_coordinates_mod b (q α) (π α * exists_uniform_adjoint_residual_bound b (combine_coordinate_families_1 h n V₀ Y₀ ω α)) := by
    intro ω α
    simp only [h_loc_6922, combine_residue_coordinates_of_basis]
    abel
  have ite_101 : ∀ ω α, X ω α = residue_coordinate_transform b q exponents h n π complex_valuation_condition U V₀ ω α - basis_coordinates_mod b (q α) (π α * exists_uniform_adjoint_residual_bound b (Y₀ ω α)) := by
    intro ω α
    simp only [h_loc_6922, residue_coordinate_transform, combine_residue_coordinates_of_basis]
    rw [combined_residual_formula, mul_add, basis_coordinates_mod_add]
    abel
  let e2 : ((∀ α, Γ α) × (((∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ α, mem_of_coordinate_extension D (h α ^ 2)) × (∀ α, mem_of_coordinate_extension D (h α)) ×
      (∀ α, mem_of_coordinate_extension D (n α))) × (∀ α, mem_of_coordinate_extension D (n α)))) → ((∀ α, mem_of_coordinate_extension D (q α)) ≃ (∀ α, mem_of_coordinate_extension D (q α))) := fun p =>
    Equiv.addRight (fun α => basis_coordinates_mod b (q α) (π α * exists_uniform_adjoint_residual_bound b (p.2.2 α)))
  obtain ⟨h_loc_19617, h_arg_12523⟩ := Indep.finite_polynomial_system_estimate hX h_loc_9825 e2
  have h_loc_19338 : (fun ω => e2 (exi_114 Rx (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀) ω) (X ω)) =
      residue_coordinate_transform b q exponents h n π complex_valuation_condition U V₀ := by
    funext ω α
    simp only [e2, Equiv.coe_addRight, Pi.add_apply]
    rw [ite_101 ω α]
    exact sub_add_cancel _ _
  rw [h_loc_19338] at h_loc_19617 h_arg_12523
  have h_loc_325 : siegel_uniformization_1 (exi_114 (residue_coordinate_transform b q exponents h n π complex_valuation_condition U V₀) (exi_114 Rx (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀))) :=
    uniform_pair_iff.2 ⟨h_loc_19617, h_arg_9063, h_arg_12523⟩
  let spe_100 : ((∀ α, mem_of_coordinate_extension D (q α)) × (∀ α, Γ α) × (((∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ α, mem_of_coordinate_extension D (h α ^ 2)) ×
      (∀ α, mem_of_coordinate_extension D (h α)) × (∀ α, mem_of_coordinate_extension D (n α))) × (∀ α, mem_of_coordinate_extension D (n α)))) ≃
      ((∀ α, (mem_of_coordinate_extension D (q α) × mem_of_coordinate_extension D (n α)) × Γ α) × ((∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ α, mem_of_coordinate_extension D (h α ^ 2)) ×
      (∀ α, mem_of_coordinate_extension D (h α)) × (∀ α, mem_of_coordinate_extension D (n α)))) :=
    { toFun := fun p => (fun α => ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1)
      invFun := fun p => (fun α => (p.1 α).1.1, fun α => (p.1 α).2, p.2, fun α => (p.1 α).1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have polynomial_elimination_of_local_criteria := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_325 spe_100
  have hF : siegel_uniformization_1 (exi_114 complex_valuation_condition (exi_114 U (exi_114 (combine_coordinates_at_product_modulus h n H L Y₀) (combine_coordinate_families_1 h n V₀ Y₀)))) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv curve_point_vanishing_of_fiber_hypotheses (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm _ _)))
  let φ : ((∀ α, mem_of_coordinate_extension D (q α)) × (∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ α, mem_of_coordinate_extension D (h α * n α)) ×
      (∀ α, mem_of_coordinate_extension D (n α * h α ^ 2))) ≃
      ((∀ α, mem_of_coordinate_extension D (q α)) × (∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ α, mem_of_coordinate_extension D (h α * n α)) ×
      (∀ α, mem_of_coordinate_extension D (n α * h α ^ 2))) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      invFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j - (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      left_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp
      right_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp }
  have hF' : siegel_uniformization_1 (exi_114 complex_valuation_condition (exi_114 U (exi_114 (combine_coordinates_at_product_modulus h n H L Y₀)
      (combine_residue_coordinates_mod_n_mul_h_sq h n (combine_coordinate_families_1 h n V₀ Y₀) (combine_coordinates_at_product_modulus h n H L Y₀))))) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hF φ
  obtain ⟨g, hg⟩ := conj' hF.1 hF'.1 (FiniteMeasureModels.uniformizations_equivalent hF hF')
  refine ⟨Y₀, c1, c2, curve_point_vanishing_of_fiber_hypotheses, f1, f2, map_ring_bifiltration_exp_mul_exp, ist_101, ite_101, polynomial_elimination_of_local_criteria, g, ?_, ?_, ?_, ?_⟩
  · funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.2) (congrFun hg ω)

end com_125.Field
