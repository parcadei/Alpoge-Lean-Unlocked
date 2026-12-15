module
public import P.MatrixBoundsOfEntrywiseApprox_M48802
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open w_arith.AbelianHeights_1.RelativeForm_1 w_arith.AbelianHeights_1.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace w_arith.AbelianHeights_1.RelativeForm_1.IntermediateFieldCoordinates

variable [Algebra base_field ℂ]

theorem exists_factorial_multiple_mem_span (L : Ground_1) [NumberField L] : ∃ Z : Finset ℂ,
    (∀ z ∈ Z, ∃ q : base_field, z = algebraMap base_field ℂ q) ∧
      ∀ N : Subfield ℂ, (∀ z ∈ Z, z ∈ N) → ∀ c, exists_valuation_adapted_coordinates L c ∈ N := by
  classical
  let b := Module.finBasis ℚ L
  refine ⟨Finset.univ.image fun k => exists_valuation_adapted_coordinates L (b k), ?_, ?_⟩
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(b k : base_field), rfl⟩
  · intro N hN c
    rw [← b.sum_repr c, map_sum]
    refine Subfield.sum_mem N fun k _ => ?_
    rw [map_rat_smul, Rat.smul_def]
    exact N.mul_mem (SubfieldClass.ratCast_mem N _)
      (hN _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))

theorem fixed_aeval_of_coeff_mem {L : Ground_1} {G : ℕ} {ρ : ℂ ≃+* ℂ} (hρ : preserves_edge_data ρ L) {u : Fin G → ℂ}
    (hu : ∀ i, ρ (u i) = u i) {l : MvPolynomial (Fin G) base_field} (hl : ground_polynomial_condition L l) :
    ρ (MvPolynomial.aeval u l) = MvPolynomial.aeval u l := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact hρ ⟨l.coeff d, (hl d).1⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

def ground_field_stabilizer (L : Ground_1) : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | preserves_edge_data σ L}
  one_mem' := fun _ => rfl
  mul_mem' := fun {σ τ} hσ hτ c => by
    change σ (τ (exists_valuation_adapted_coordinates L c)) = exists_valuation_adapted_coordinates L c
    rw [hτ c, hσ c]
  inv_mem' := fun {σ} hσ c => by
    change σ.symm (exists_valuation_adapted_coordinates L c) = exists_valuation_adapted_coordinates L c
    rw [RingEquiv.symm_apply_eq, hσ c]

theorem exists_edge_representatives (I : Subgroup (ℂ ≃+* ℂ)) (L : Ground_1) [NumberField L] : ∃ (R : Type) (_ : Fintype R)
    (τ : Option R → ℂ ≃+* ℂ), τ none = 1 ∧ (∀ r, τ r ∈ I) ∧
      (∀ r r', preserves_edge_data ((τ r')⁻¹ * τ r) L → r = r') ∧
      ∀ σ ∈ I, ∃ π : Option R ≃ Option R, ∀ r, preserves_edge_data ((τ (π r))⁻¹ * (σ * τ r)) L := by
  classical
  let H : Subgroup I := (ground_field_stabilizer L).subgroupOf I
  have uniform_intermediate_valuation_condition_1 : ∀ a b : I, (QuotientGroup.mk a : I ⧸ H) = QuotientGroup.mk b ↔
      preserves_edge_data ((a : ℂ ≃+* ℂ)⁻¹ * b) L := fun a b => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    rfl
  have hinj : Function.Injective fun q : I ⧸ H => ((q.out : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp (exists_valuation_adapted_coordinates L) := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', uniform_intermediate_valuation_condition_1]
    intro c
    have := congrArg (fun f : L →+* ℂ => (q.out : ℂ ≃+* ℂ).symm (f c)) h
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      RingEquiv.symm_apply_apply] at this
    change (q.out : ℂ ≃+* ℂ).symm ((q'.out : ℂ ≃+* ℂ) (exists_valuation_adapted_coordinates L c)) = exists_valuation_adapted_coordinates L c
    exact this.symm
  have : Finite (I ⧸ H) := Finite.of_injective _ hinj
  let R := {q : I ⧸ H // q ≠ QuotientGroup.mk 1}
  let e : Option R ≃ I ⧸ H := Equiv.optionSubtypeNe _
  let h_loc_14627 : Option R → I := fun r => r.elim 1 fun q => q.1.out
  have he : ∀ r, (QuotientGroup.mk (h_loc_14627 r) : I ⧸ H) = e r := by
    rintro (_ | q)
    · rfl
    · exact QuotientGroup.out_eq' q.1
  refine ⟨R, Fintype.ofFinite R, fun r => h_loc_14627 r, rfl, fun r => (h_loc_14627 r).2, ?_, ?_⟩
  · intro r r' h
    rw [← uniform_intermediate_valuation_condition_1, he, he] at h
    exact (e.injective h).symm
  · intro σ hσ
    refine ⟨(e.trans (MulAction.toPerm (⟨σ, hσ⟩ : I))).trans e.symm, fun r => ?_⟩
    have key : (QuotientGroup.mk (h_loc_14627 ((e.trans (MulAction.toPerm (⟨σ, hσ⟩ : I))).trans e.symm r)) :
        I ⧸ H) = QuotientGroup.mk (⟨σ, hσ⟩ * h_loc_14627 r) := by
      rw [he, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
        MulAction.toPerm_apply, ← he]
      rfl
    exact (uniform_intermediate_valuation_condition_1 _ _).mp key

end w_arith.AbelianHeights_1.RelativeForm_1.IntermediateFieldCoordinates
