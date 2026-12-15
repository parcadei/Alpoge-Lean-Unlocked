module

public import P.BasisCoordinatesModAdd_M84343
public import P.MixedRadixLt_M24918

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.FiniteResidueOperators
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ResidueSet

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem mixed_radix_coordinates_injective {h N : ℕ} [NeZero h] [NeZero N] {v v' : mem_of_coordinate_extension D (h ^ 2)} {y y' : mem_of_coordinate_extension D N}
    (he : (fun j => (((v j).val * N + (y j).val : ℕ) : ZMod (N * h ^ 2))) =
      fun j => (((v' j).val * N + (y' j).val : ℕ) : ZMod (N * h ^ 2))) : v = v' ∧ y = y' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have k : ∀ j, v j = v' j ∧ y j = y' j := fun j => by
    have e := congrFun he j
    have := ModularMeasure_12.nat_eq_of_zmod_cast_eq (ModularMeasure_12.mixed_radix_lt (ZMod.val_lt (v j)) (y j).val_lt)
      (ModularMeasure_12.mixed_radix_lt (ZMod.val_lt (v' j)) (y' j).val_lt) e
    obtain ⟨h1, h2⟩ := ModularMeasure_12.eq_of_coordinate_data hN (y j).val_lt (y' j).val_lt this
    exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩
  exact ⟨funext fun j => (k j).1, funext fun j => (k j).2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q exponents n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (exponents α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

theorem galois_residue_approximation (X : characteristic_locus → ∀ α, mem_of_coordinate_extension D (q α)) (Rx : characteristic_locus → ∀ α, Γ α)
    (U : characteristic_locus → ∀ α, mem_of_coordinate_extension D (exponents α)) (V₀ : characteristic_locus → ∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)) (H : characteristic_locus → ∀ _ : ι, mem_of_coordinate_extension D h)
    (Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α))
    (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H Lt))) Y₀))) :
    siegel_uniformization_1 (fun ω α => (X ω α, combine_coordinate_families_1 (fun _ => h) n V₀ Y₀ ω α)) := by
  let integer_constraint_entry : ∀ α, mem_of_coordinate_extension D (h ^ 2) → mem_of_coordinate_extension D (n α) → mem_of_coordinate_extension D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, mem_of_coordinate_extension D (q α)) × (∀ α, Γ α)) × (((∀ α, mem_of_coordinate_extension D (exponents α)) × ((∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)) ×
      ((∀ _ : ι, mem_of_coordinate_extension D h) × (∀ α, mem_of_coordinate_extension D (n α))))) × (∀ α, mem_of_coordinate_extension D (n α))) →
      (∀ α, mem_of_coordinate_extension D (q α) × mem_of_coordinate_extension D (n α * h ^ 2)) × ((∀ α, Γ α) × ((∀ α, mem_of_coordinate_extension D (exponents α)) ×
        ((∀ _ : ι, mem_of_coordinate_extension D h) × (∀ α, mem_of_coordinate_extension D (n α))))) := fun p =>
    (fun α => (p.1.1 α, integer_constraint_entry α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, elliptic_quotient_parameter, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_arg_7175, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_loc_110, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ elliptic_quotient_parameter α = h_arg_7175 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := mixed_radix_coordinates_injective e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_loc_23247 : elliptic_quotient_parameter = h_arg_7175 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu h_loc_110 hl hx h_loc_23247 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv wed_100 (Equiv.ofBijective f hf))

theorem galois_approximation_residue_bound (b : Module.Basis D ℤ O) (π : O) (X : characteristic_locus → ∀ α, mem_of_coordinate_extension D (q α)) (Rx : characteristic_locus → ∀ α, Γ α)
    (U : characteristic_locus → ∀ α, mem_of_coordinate_extension D (exponents α)) (V₀ : characteristic_locus → ∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)) (H : characteristic_locus → ∀ _ : ι, mem_of_coordinate_extension D h)
    (Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α))
    (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H Lt))) Y₀))) :
    siegel_uniformization_1 (fun ω α => (combine_residue_coordinates_of_basis b q exponents (fun _ => h) n (fun _ => π) X U (combine_coordinate_families_1 (fun _ => h) n V₀ Y₀) ω α,
      U ω α - basis_coordinates_mod b (exponents α) (π * exists_uniform_adjoint_residual_bound b (combine_coordinate_families_1 (fun _ => h) n V₀ Y₀ ω α)),
      combine_coordinate_families_1 (fun _ => h) n V₀ Y₀ ω α)) := by
  let integer_constraint_entry : ∀ α, mem_of_coordinate_extension D (h ^ 2) → mem_of_coordinate_extension D (n α) → mem_of_coordinate_extension D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, mem_of_coordinate_extension D (q α)) × (∀ α, Γ α)) × (((∀ α, mem_of_coordinate_extension D (exponents α)) × ((∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)) ×
      ((∀ _ : ι, mem_of_coordinate_extension D h) × (∀ α, mem_of_coordinate_extension D (n α))))) × (∀ α, mem_of_coordinate_extension D (n α))) →
      (∀ α, mem_of_coordinate_extension D (q α) × mem_of_coordinate_extension D (exponents α) × mem_of_coordinate_extension D (n α * h ^ 2)) × ((∀ α, Γ α) ×
        ((∀ _ : ι, mem_of_coordinate_extension D h) × (∀ α, mem_of_coordinate_extension D (n α)))) := fun p =>
    (fun α => (p.1.1 α + basis_coordinates_mod b (q α) (π * exists_uniform_adjoint_residual_bound b (integer_constraint_entry α (p.2.1.2.1 α) (p.2.2 α))) -
        basis_coordinates_mod b (q α) (exists_uniform_adjoint_residual_bound b (p.2.1.1 α)),
      p.2.1.1 α - basis_coordinates_mod b (exponents α) (π * exists_uniform_adjoint_residual_bound b (integer_constraint_entry α (p.2.1.2.1 α) (p.2.2 α))),
      integer_constraint_entry α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, elliptic_quotient_parameter, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_arg_7175, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, h_loc_110, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ elliptic_quotient_parameter α = h_arg_7175 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, log_104, split_variable_equiv⟩ := e
        obtain ⟨e1, e2⟩ := mixed_radix_coordinates_injective split_variable_equiv
        rw [e1, e2] at eZ log_104
        have map_partial_sum := sub_left_inj.1 log_104
        rw [map_partial_sum] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), map_partial_sum, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have h_loc_23247 : elliptic_quotient_parameter = h_arg_7175 := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr h_loc_110 hl hx hu h_loc_23247 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv wed_100 (Equiv.ofBijective f hf))

end com_125.Field.FiniteResidueOperators
