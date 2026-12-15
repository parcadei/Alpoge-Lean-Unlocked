module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.equivariant_family_dedekind_prime_condition
open CategoryTheory AlgebraicGeometry NumberField

def generic_point_lift_range_condition : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety_1 L)
  (𝒩 : SmoothSeparatedModel A R) (O : Type) [CommRing O] [IsLocalRing O] (ι : O →+* A.coordinate_field_of_two_families)
  (h : Spec (.of O) ⟶ 𝒩.left), Spec.map (CommRingCat.ofHom ι) ≫ h =
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top → ∃ z, 𝒩.localRing_1 z ⊆ Set.range ι

def exists_generic_point_lift_to_valuation_ring : Prop := ∀ (L : Type) [Field L] (A : AbelianVariety_1 L) (O : ValuationSubring A.coordinate_field_of_two_families),
  (∀ c : L, algebraMap L A.coordinate_field_of_two_families c ∈ O) → ∃ h : Spec (.of O) ⟶ A.toOver.left,
    Spec.map (CommRingCat.ofHom O.subtype) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _)

def exists_smooth_algebra_mapping_into_valuation_ring : Prop := ∀ (L R K : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R]
  [Algebra R L] [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] [Field K] [Algebra L K]
  (O : Subalgebra (𝓞 L) K), IsSmoothPlace_1 L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
  (∃ c : L, algebraMap L K c ∉ O) → ∀ F : Finset K,
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (ι : B →+* K), Algebra.Smooth R B ∧ Function.Injective ι ∧
    (∀ r : R, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) ∧ (∀ b, ι b ∈ O) ∧
    ∀ x ∈ F, ∃ c : L, c ≠ 0 ∧ ∃ b, algebraMap L K c * x = ι b

def number_field_valuation_transfer : Prop := ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L]
  [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AbelianVariety_1 L)
  (𝒩 : SmoothSeparatedModel A R), 𝒩.lang_silverman_conjecture → ∀ O : Subalgebra (𝓞 L) A.coordinate_field_of_two_families, IsSmoothPlace_1 L O →
    (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → (∃ c : L, algebraMap L A.coordinate_field_of_two_families c ∉ O) →
    ∃ h : Spec (.of O) ⟶ 𝒩.left,
      Spec.map (CommRingCat.ofHom O.val.toRingHom) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top

def number_field_valuation_condition_78 : Prop := exists_smooth_algebra_mapping_into_valuation_ring → number_field_valuation_transfer

theorem local_ring_of_smooth_place {L K : Type} [Field L] [Field K] [Algebra L K] {O : Subalgebra (𝓞 L) K}
    (hO : IsSmoothPlace_1 L O) : IsLocalRing O :=
  inferInstanceAs (IsLocalRing ({ O.toSubring with mem_or_inv_mem' := hO.1 } : ValuationSubring K))

theorem directional_valuation_bound_of_top (hc : generic_point_lift_range_condition) (hk : exists_generic_point_lift_to_valuation_ring) (wed_100 : number_field_valuation_transfer) : Neron_1.equivariant_family_dedekind_prime_condition := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 hN O hO hR
  by_cases hL : ∀ c : L, algebraMap L A.coordinate_field_of_two_families c ∈ O
  · let O' : ValuationSubring A.coordinate_field_of_two_families := { O.toSubring with mem_or_inv_mem' := hO.1 }
    obtain ⟨h, hh⟩ := hk L A O' hL
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O' O'.subtype (h ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top) (by rw [← Category.assoc, hh])
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩
  · push_neg at hL
    obtain ⟨h, hh⟩ := wed_100 L R S A 𝒩 hN O hO hR hL
    haveI := local_ring_of_smooth_place hO
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O O.val.toRingHom h hh
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end w_arith.AbelianHeights_1.Neron_1.equivariant_family_dedekind_prime_condition
