import P.IntegralMatrixHypotheses_M67406
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.ValuedMatrixCriterion_M03370

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuedDifferentialSubspaces
open Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds pair_indexed_matrix valuation_extension_condition_holds_3)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (mem_residue_image_iff_2 residue_prod)
open ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension (algebra_map_transport exists_bounded_representative_2 map_finset_prod eventually_prime fg_prod_submodule residue_action_one)
open DynamicalSetting_1 (base_field)
theorem weierstrass_invariants_and_torsion_mem {K : Type} [Field K] [Algebra base_field K] (h : extension_valuation_condition base_field K) : BoundedProductRing base_field K :=
  { prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field K with
    fg := h
    reg := fun a p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem exists_fraction_of_adjoin_eq {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : OrthogonalTripotentDecomposition z D) : DifferentialGeneratingSystem z D :=
  ⟨h.dual, h.tb.1, h.fin, h.coefficient_property_of_finite_expansion⟩
theorem hypersurface_bound_of_jacobian {S : Type} [CommSemiring S] (M B K : S) (m q A j : ℕ) : (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * (M ^ (1 + A * m) * K * B ^ (q * (m + 2) * A)) =
    B ^ (q * ((m + 2) * (j + A))) * (M ^ ((m + 1) * j + (1 + A * m)) * K) := by ring
section
variable {k Ω R L I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L)
abbrev pm (F : Submodule Ω R) : Submodule Ω L := ∏ i, F.map (ι i).toLinearMap
theorem pm_pow_mul (F K : Submodule Ω R) (n : ℕ) : pm ι (F ^ n * K) = pm ι F ^ n * pm ι K := by
  simp only [pm, Submodule.map_mul, Submodule.map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
theorem eq_span_products (F : Submodule Ω R) : pm ι F = span Ω {a | ∃ f : I → R, (∀ i, f i ∈ F) ∧ a = ∏ i, ι i (f i)} := by
  have : pm ι F = ∏ i, span Ω (ι i '' F) := Finset.prod_congr rfl fun i _ => (span_eq (F.map (ι i).toLinearMap)).symm
  rw [this, Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨f, p, e⟩ => ?_, fun ⟨f, p, e⟩ => ⟨_, fun i => ⟨_, p i, rfl⟩, e.symm⟩⟩
  choose c q r using p
  exact ⟨c, q, e.symm.trans (Finset.prod_congr rfl fun i _ => (r i).symm)⟩
variable [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L]
variable (k Ω L) in
def ex : Submodule k L →* Submodule Ω L where
  toFun A := span Ω A
  map_one' := by
    show span Ω ((1 : Submodule k L) : Set L) = 1
    rw [one_eq_span (R := k), span_span_of_tower, one_eq_span]
  map_mul' A B := by
    show span Ω ((A * B : Submodule k L) : Set L) = span Ω A * span Ω B
    rw [mul_eq_span_mul_set A B, span_span_of_tower, span_mul_span]
variable (Ω) in
theorem span_pow_mul (M K : Submodule k L) (n : ℕ) : span Ω ((M ^ n * K : Submodule k L) : Set L) = span Ω (M : Set L) ^ n * span Ω (K : Set L) :=
  ((ex k Ω L).map_mul _ _).trans (congrArg (· * ex k Ω L K) ((ex k Ω L).map_pow _ _))
theorem exists_quartic_duplication_matrix {τ : Type} (t : τ → Ω) {M 𝒦 : Submodule k L} {V K : Submodule Ω R} (hM : span Ω (M : Set L) ≤ pm ι V) (hK : span Ω (𝒦 : Set L) = pm ι K) {e n : ℕ} {g : L}
    (h : g ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * (M ^ n * 𝒦)) : g ∈ pm ι (V ^ n * K) := by
  have a : g ∈ span Ω _ := subset_span h
  have b : span Ω (insert 1 (range (algebraMap Ω L ∘ t))) ≤ 1 := span_le.2 (by
    rintro _ (rfl | ⟨a, rfl⟩)
    exacts [Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem _])
  have c := mul_le_mul' (pow_le_pow_left' b e) (mul_le_mul' (pow_le_pow_left' hM n) hK.le)
  rw [one_pow, one_mul, ← pm_pow_mul] at c
  refine c ?_
  have d := (span_pow_mul Ω _ _ e).le a
  rwa [span_span_of_tower, span_pow_mul] at d
variable {A : ValuationSubring k} {B : ValuationSubring Ω} {S : ValuationSubring R} {T : ValuationSubring L}
variable (A B T) in
theorem exists_ring_maps_with_nilpotent_images [LocalAutomorphismCompatibility A B] [LocalAutomorphismCompatibility B T] [LocalAutomorphismCompatibility A T] : IsScalarTower (RationalSymplecticTransport A) (RationalSymplecticTransport B) (RationalSymplecticTransport T) := .of_algebraMap_eq fun c => by
  obtain ⟨c, rfl⟩ := exists_bounded_representative_2 _ c
  rw [algebra_map_transport, algebra_map_transport, algebra_map_transport, ← IsScalarTower.algebraMap_apply]
theorem local_subspace_map [LocalAutomorphismCompatibility B S] [LocalAutomorphismCompatibility B T] {j : R →ₐ[Ω] L} {j' : RationalSymplecticTransport S →ₐ[RationalSymplecticTransport B] RationalSymplecticTransport T} (h : ∀ g, j' (derivation_residue_set _ g) = derivation_residue_set _ (j g)) (E : Submodule Ω R) :
    (disjoint_average_norm_dist_bounds B S E).map j'.toLinearMap = disjoint_average_norm_dist_bounds B T (E.map j.toLinearMap) := by
  rw [disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, Submodule.map_span, Submodule.map_coe, image_image, image_image]
  exact congrArg _ (image_congr fun g _ => h g)
end
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [Algebra Ω L] [Algebra base_field L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] {W : CompatibleLieCongruences base_field} {ι : I → R →ₐ[Ω] L}
theorem residue_set_embedding_bound {p : ℕ} [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Ω p) (W L p)] {ι' : I → RationalSymplecticTransport (W R p) →ₐ[RationalSymplecticTransport (W Ω p)] RationalSymplecticTransport (W L p)} (h : ∀ i g, ι' i (derivation_residue_set _ g) = derivation_residue_set _ (ι i g))
    (h' : ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p) {V : Submodule Ω R} {F : Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p))} (l : F ≤ disjoint_average_norm_dist_bounds _ _ V) :
    span (RationalSymplecticTransport (W Ω p)) {a | ∃ g : I → R, (∀ i, g i ∈ exists_finite_iterate_representatives W V p F) ∧ a = derivation_residue_set (W L p) (∏ i, ι i (g i))} = pm ι' F := by
  rw [eq_span_products]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => derivation_residue_set _ (g i), fun i => (q i).2.2, ?_⟩, fun ⟨f, q, e⟩ => ?_⟩
  · rw [e, residue_prod _ fun i => h' i _ (q i).2.1]
    exact Finset.prod_congr rfl fun i _ => (h i _).symm
  · choose g a1 a2 a3 using fun i => mem_residue_image_iff_2.1 (l (q i))
    refine ⟨g, fun i => ⟨a1 i, a2 i, show derivation_residue_set _ (g i) ∈ F by rw [a3]; exact q i⟩, ?_⟩
    rw [e, residue_prod _ fun i => h' i _ (a2 i)]
    exact Finset.prod_congr rfl fun i _ => by rw [← h, a3]
variable [IsScalarTower base_field Ω R] [IsScalarTower base_field Ω L] [BoundedProductRing base_field Ω] [BoundedProductRing base_field R] [BoundedProductRing base_field L]
variable (Ω R L) in
theorem exists_local_automorphism_compatibility (hW : CompatibleValuationFamily W) : ∀ᶠ p in InseparableResidueComparison, Nonempty (LocalAutomorphismCompatibility (W base_field p) (W Ω p)) ∧ Nonempty (LocalAutomorphismCompatibility (W base_field p) (W R p)) ∧ Nonempty (LocalAutomorphismCompatibility (W base_field p) (W L p)) ∧
    Nonempty (LocalAutomorphismCompatibility (W Ω p) (W R p)) ∧ Nonempty (LocalAutomorphismCompatibility (W Ω p) (W L p)) := by
  filter_upwards [(exists_map_of_projective_relations W hW base_field Ω).1, (exists_map_of_projective_relations W hW base_field R).1, (exists_map_of_projective_relations W hW base_field L).1, (exists_map_of_projective_relations W hW Ω R).1, (exists_map_of_projective_relations W hW Ω L).1] with p a b c d e using ⟨a.1, b.1, c.1, d.1, e.1⟩
variable (ι) in
theorem hom (hW : CompatibleValuationFamily W) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Ω p) (W L p)], ∃ ι' : I → RationalSymplecticTransport (W R p) →ₐ[RationalSymplecticTransport (W Ω p)] RationalSymplecticTransport (W L p),
    (∀ i g, ι' i (derivation_residue_set _ g) = derivation_residue_set _ (ι i g)) ∧ ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p := by
  have hι : ∀ i, ∀ᶠ p in InseparableResidueComparison, ∃ β, pair_indexed_matrix (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower base_field R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars base_field).commutes c).symm
    exact (exists_map_of_projective_relations W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.bounded_rename_monomial_mul_var⟩
  filter_upwards [eventually_all.2 hι] with p hβ _ _
  choose β hβ using hβ
  exact ⟨fun i => ⟨β i, fun c => by
    obtain ⟨c, rfl⟩ := exists_bounded_representative_2 _ c
    rw [algebra_map_transport, algebra_map_transport]
    exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2, fun i g m => ValuationSubring.mem_comap.1 ((hβ i).1.ge m)⟩
theorem average_distance_pow (hW : CompatibleValuationFamily W) {U : Submodule base_field L} (f : U.FG) (j : ℕ) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W base_field p) (W L p)], disjoint_average_norm_dist_bounds (W base_field p) (W L p) (U ^ j) = disjoint_average_norm_dist_bounds _ _ U ^ j := by
  filter_upwards [map_finset_prod exists_map_of_projective_relations hW (Finset.range j) fun _ => f] with p a _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
variable (Ω) in
theorem symplectic_transport_compatible (hW : CompatibleValuationFamily W) {U : Submodule base_field L} (f : U.FG) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W base_field p) (W Ω p)] [LocalAutomorphismCompatibility (W base_field p) (W L p)] [LocalAutomorphismCompatibility (W Ω p) (W L p)],
    span (RationalSymplecticTransport (W Ω p)) (disjoint_average_norm_dist_bounds (W base_field p) (W L p) U : Set (RationalSymplecticTransport (W L p))) = disjoint_average_norm_dist_bounds _ _ (span Ω (U : Set L)) := by
  obtain ⟨s, rfl⟩ := f
  filter_upwards [(exists_map_of_projective_relations W hW base_field L).2.2.1 s s.finite_toSet, (exists_map_of_projective_relations W hW Ω L).2.2.1 s s.finite_toSet] with p a b _ _ _
  have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W L p)
  rw [a.1, span_span_of_tower, span_span_of_tower, b.1]
variable (ι) in
theorem eventually_exists_residue_embeddings (hW : CompatibleValuationFamily W) {V : Submodule Ω R} (f : V.FG) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Ω p) (W L p)] (ι' : I → RationalSymplecticTransport (W R p) →ₐ[RationalSymplecticTransport (W Ω p)] RationalSymplecticTransport (W L p)),
    (∀ i g, ι' i (derivation_residue_set _ g) = derivation_residue_set _ (ι i g)) → disjoint_average_norm_dist_bounds (W Ω p) (W L p) (pm ι V) = pm ι' (disjoint_average_norm_dist_bounds _ _ V) := by
  filter_upwards [map_finset_prod exists_map_of_projective_relations hW Finset.univ fun i => f.map (ι i).toLinearMap] with p a _ _ ι' h
  exact Eq.trans a (Finset.prod_congr rfl fun i _ => (local_subspace_map (h i) V).symm)
theorem operator_relations_of_anticommutation [DecidableEq I] (uniform_valuation_descent_condition : valuation_descent_condition_21) (hW : CompatibleValuationFamily W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : OrthogonalTripotentDecomposition (k := base_field) t D₀) (f₁ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : OrthogonalTripotentDecomposition (k := base_field) (Z t y ι) D₂) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W base_field p) (W Ω p)] [LocalAutomorphismCompatibility (W base_field p) (W R p)] [LocalAutomorphismCompatibility (W base_field p) (W L p)] [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Ω p) (W L p)],
    (∃ C, CartierOperatorData p (derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C) ∧ (∃ C', CartierOperatorData p (derivation_residue_set (W L p) ∘ Z t y ι) C') ∧ ∀ (ι' : I → RationalSymplecticTransport (W R p) →ₐ[RationalSymplecticTransport (W Ω p)] RationalSymplecticTransport (W L p)),
      (∀ i g, ι' i (derivation_residue_set _ g) = derivation_residue_set _ (ι i g)) → ∀ C C', CartierOperatorData p (derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → CartierOperatorData p (derivation_residue_set (W L p) ∘ Z t y ι) C' →
        ∀ Θ F : Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)), (∀ g ∈ Θ, C g ∈ F) → (∀ g ∈ pm ι' Θ, C' g ∈ pm ι' F) ∧ ∀ G : Submodule (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W L p)),
          polynomial_variable_condition_1 p (derivation_residue_set _ ∘ y) C Θ F → span (RationalSymplecticTransport (W Ω p)) (G : Set (RationalSymplecticTransport (W L p))) = pm ι' Θ → span (RationalSymplecticTransport (W Ω p)) (C' '' (span (RationalSymplecticTransport (W base_field p))
            (insert 1 (range (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p)) ∘ derivation_residue_set _ ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = pm ι' F := by
  filter_upwards [(valuation_lifting_condition_holds_1 W hW Ω Ω).2 _ _ D₀ (exists_fraction_of_adjoin_eq f₀), (valuation_lifting_condition_holds_1 W hW R R).2 _ _ D₁ (exists_fraction_of_adjoin_eq f₁), (valuation_lifting_condition_holds_1 W hW L L).2 _ _ D₂ (exists_fraction_of_adjoin_eq f₂), (exists_map_of_projective_relations W hW base_field L).1, eventually_prime] with p a b c o pp _ _ _ _ _
  obtain ⟨-, _, _⟩ := o
  obtain ⟨E₀, g₀, -⟩ := a
  obtain ⟨E₁, g₁, -⟩ := b
  obtain ⟨E₂, g₂, -⟩ := c
  refine ⟨valuation_extension_condition_holds_3 p (RationalSymplecticTransport (W base_field p)) _ _ _ E₁ pp g₁, valuation_extension_condition_holds_3 p (RationalSymplecticTransport (W base_field p)) _ _ _ E₂ pp g₂, fun ι' h C C' hC hC' Θ F cl => ?_⟩
  have e1 : derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set _ ∘ t) (derivation_residue_set _ ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(algebra_map_transport _ _).symm, rfl]
  have e2 : derivation_residue_set (W L p) ∘ Z t y ι = Z (derivation_residue_set _ ∘ t) (derivation_residue_set _ ∘ y) ι' := funext fun i => by
    rcases i with i | i
    exacts [(algebra_map_transport _ _).symm, (h _ _).symm]
  have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W R p)
  have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W L p)
  rw [e1] at g₁ hC
  rw [e2] at hC'
  exact uniform_valuation_descent_condition p (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) τ κ (derivation_residue_set _ ∘ t) (derivation_residue_set _ ∘ y) E₀ E₁ C pp g₀ g₁ hC Θ F cl (RationalSymplecticTransport (W L p)) I ι' C' hC'
end
end UniformBounds_1.ValuedDifferentialSubspaces
