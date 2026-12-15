import P.ShafarevichFinitenessOfRadicalDerivati_M91112
import P.IntegralPoints_M52826
import P.DerivationEmbeddingInvariance_M29818

set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace
open IntermediateField E291425 ValuedFieldExtensions_6 UniformBounds_1 GT Set
open Classical in
def exists_bounded_conjugate_cocharacter (Ω : Type) {R ι : Type} [Field Ω] [Field R] [Algebra Ω R] (J : Set ι) (x : ι → R) : filtered_power_submodule Ω R := fun _ _ _ _ e O => if ∀ i, uniform_polynomial_criterion J O.valuation (e i ∘ x) then 1 else 0
def bounded_product_principle (q : ∀ (Ω R ι : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι], Set ι → (ι → R) → Prop) : Prop :=
  lie_valuation_induction fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → coordinate_subset_condition Ω J x → q Ω R ι J x
def intermediate_field_valuation_condition_32 : Prop := representation_family_condition fun Ω R _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), ∀ m > 0, ∀ g, Log_1 D J x m ![1] g ↔ ConvexEquivariantParametrization D (exists_bounded_conjugate_cocharacter Ω J x).tendsto_of_flat_valuation_transfer m (fun _ => 1) g
def intermediate_field_valuation_condition_9 : Prop := bounded_product_principle fun Ω R _ _ _ _ _ J x => ∀ n y (D : Fin n → Derivation Ω R R), uniform_derivation_property y D → TorsionUniformization_1 D (exists_bounded_conjugate_cocharacter Ω J x).tendsto_of_flat_valuation_transfer
def valuation_units_for_representation_family : Prop := representation_family_condition fun Ω R _ _ _ n _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → ∀ m > 0, ∀ g, ConvexEquivariantParametrization D (exists_bounded_conjugate_cocharacter Ω J x).tendsto_of_flat_valuation_transfer m (fun _ => 1) g → derivation_order_condition D m g →
  ∃ (U : Finset (Fin n → R)) (T : Finset Ω), ∀ O : ValuationSubring R, ∃ u ∈ U, O.valuation g ≤ UniformBounds_1.ht (fun c : T => algebraMap Ω R c) O * O.valuation (eval_coordinate_pair D u) ^ m ∧
    ((∀ c ∈ T, algebraMap Ω R c ∈ O) → uniform_polynomial_criterion J O.valuation x → ∀ j, O.valuation (u j) = 1)
def valuative_matrix_condition_2 : Prop := bounded_product_principle fun Ω R _ _ _ _ _ J x => ∀ [Algebra DynamicalSetting_1.base_field Ω] [Algebra DynamicalSetting_1.base_field R] [IsScalarTower DynamicalSetting_1.base_field Ω R] q (t : Fin q → Ω) n y (D : Fin n → Derivation Ω R R),
  extension_valuation_condition DynamicalSetting_1.base_field Ω → IsTranscendenceBasis DynamicalSetting_1.base_field t → uniform_derivation_property y D → GeometricReductionHypotheses Ω R → DerivationEmbeddingInvariance DynamicalSetting_1.base_field (exists_bounded_conjugate_cocharacter Ω J x) t y D
def valuation_extension_hypothesis_19 : Prop := bounded_product_principle fun Ω R ι _ _ _ _ J x => ∀ [Algebra DynamicalSetting_1.base_field Ω], GeometricReductionHypotheses Ω R → ∀ S : Finset Ω, ∃ (Ω₀ R₀ : Type) (_ : Field Ω₀) (_ : Field R₀) (_ : Algebra DynamicalSetting_1.base_field Ω₀)
  (_ : Algebra Ω₀ Ω) (_ : Algebra Ω₀ R₀) (_ : Algebra Ω₀ R) (_ : IsScalarTower DynamicalSetting_1.base_field Ω₀ Ω) (_ : IsScalarTower Ω₀ Ω R) (j : R₀ →ₐ[Ω₀] R) (x₀ : ι → R₀),
    extension_valuation_condition DynamicalSetting_1.base_field Ω₀ ∧ (S : Set Ω) ⊆ range (algebraMap Ω₀ Ω) ∧ IndependentTriple Ω j ∧ GeometricReductionHypotheses Ω₀ R₀ ∧ j ∘ x₀ = x ∧ coordinate_subset_condition Ω₀ J x₀
def intermediate_field_reduction_condition : Prop := bounded_product_principle fun Ω R _ _ _ _ _ J x => Nonempty (DynamicalSetting_1.base_field →+* Ω) → GeometricReductionHypotheses Ω R → ∀ S : Finset Ω, ∃ (r : ℕ) (ψ : Fin r → R) (m c : ℕ) (T : Finset Ω), embedding_family_condition_1 Ω ψ ∧
  ∀ (Λ L : Type) [Fintype Λ] [Field L] [Algebra Ω L] (e : Λ × Fin r → R →ₐ[Ω] L), DerivationEmbeddingFamily e → affine_embedding_principle fun F M _ _ _ => ∀ α : L →+* M, (∃ s ∈ S, Transcendental F (α (algebraMap Ω L s))) →
    (∀ v : Place_1 F M, (∀ s ∈ S, v.domain_vector_condition (α (algebraMap Ω L s)) 0) → ∀ i, uniform_polynomial_criterion J v.val (α ∘ e i ∘ x)) → ∃ g ≠ (0 : M), ∀ (π : Equiv.Perm (Λ × Fin r)) (v : Place_1 F M),
      v.domain_vector_condition (g * α (exists_integral_commutator_expansion ψ (e ∘ π))) (m * v.exists_derivation_prescribed_orders (aev_100 F M) + c * ∑ t ∈ T, min (v.valuation_pow_degree_le_of_total_degree_le (α (algebraMap Ω L t))) 0)
def valuation_specialization_hypothesis : Prop := affine_embedding_principle fun k E _ _ _ => affine_embedding_principle fun F M _ _ _ => ∀ j : E →+* M, (∀ c, j (algebraMap k E c) ∈ range (algebraMap F M)) → adjoin F (range j) = ⊤ →
  prime_matrix_condition_of_siegel_geometry F M ≤ prime_matrix_condition_of_siegel_geometry k E ∧ ∀ a, finrank_adjoin_le_card_of_galois_labels F (j a) ≤ finrank_adjoin_le_card_of_galois_labels k a
def valuation_extension_assumption : Prop := lie_valuation_induction fun k Ω _ _ _ => IsAlgClosed k → extension_valuation_condition k Ω → ∃ (q : ℕ) (t : Fin q → Ω) (N : Fin q → Set Ω), (⋂ i, N i) ⊆ range (algebraMap k Ω) ∧ ∀ i,
  ∃ (F E : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field E) (_ : Algebra F E) (_ : IsCurveFunctionField F E) (_ : Algebra Ω E),
    Transcendental F (algebraMap Ω E (t i)) ∧ range (algebraMap k Ω) ⊆ N i ∧ N i = algebraMap Ω E ⁻¹' range (algebraMap F E)
def ValuationOperatorBounds {k E ι : Type} [Field k] [Field E] [Algebra k E] [Fintype ι] (U : Submodule k E) (J : Set ι) (y : ι → E) : Prop :=
  ∀ i, ∃ a : ι → E, (∀ j, a j ∈ U ∧ (j ∉ J → a j = 0)) ∧ y i = ∑ j, a j * y j
def cocharacter_valuation_extension_condition : Prop := affine_embedding_principle fun k E _ _ _ => ∀ (Y : Finset E) (C : ℕ), (∃ t ∈ Y, Transcendental k t) → ∃ U : Submodule k E, U.FG ∧ (∀ a ∈ U, IsIntegral (Algebra.adjoin k (Y : Set E)) a) ∧
  (∀ w, finrank_adjoin_le_card_of_galois_labels k w ≤ C → cartier_image_condition U w) ∧ ∀ (ι : Type) [Fintype ι] (J : Set ι) (y : ι → E), E291425.ht k y ≤ C → (∃ j ∈ J, y j ≠ 0) →
    (∀ v : Place_1 k E, (∀ t ∈ Y, v.domain_vector_condition t 0) → uniform_polynomial_criterion J v.val y) → ValuationOperatorBounds U J y
def valued_subfield_condition_1 : Prop := affine_embedding_principle fun k E _ _ _ => ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] [Algebra Ω E] (Y : Finset L) (U : Submodule k E) (p : Finset L → L → E),
  adjoin Ω (Y : Set L) = ⊤ → U.FG → (∀ G, WittCoordinateLift Ω G (p G) ∧ ∀ y ∈ Y, cartier_image_condition U (p G y)) → ∃ (F M : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field M) (_ : Algebra F M)
    (_ : IsCurveFunctionField F M) (j : E →+* M) (α : L →+* M), j ⁻¹' range (algebraMap F M) = range (algebraMap k E) ∧ adjoin F (range j) = ⊤ ∧ (∀ c, α (algebraMap Ω L c) = j (algebraMap Ω E c)) ∧
      (∀ a, α a ∈ range (algebraMap F M) → ∃ G, p G a ∈ range (algebraMap k E)) ∧
      ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → L), (∀ G, ValuationOperatorBounds U J (p G ∘ x)) → ValuationOperatorBounds (Submodule.span F (j '' U)) J (α ∘ x)
def LieGeneratingWeights (Ω : Type) {R κ : Type} [Field Ω] [Field R] [Algebra Ω R] (y : κ → R) (Q : (κ → Ω) → Prop) : Prop := ∀ G : Finset R, ∃ p : R → Ω, WittCoordinateLift Ω G p ∧ Q (p ∘ y)
def intermediate_field_valuation_condition_22 : Prop := derivation_bound_principle fun Ω R L I _ _ _ _ _ _ _ e => ∀ (κ : Type) [Fintype κ] (y : κ → R) Q, LieGeneratingWeights Ω y Q → ∀ (G' : Finset L) (z : I), ∃ (q : I → R → Ω) (G : Finset R),
  (∀ i, Q (q i ∘ y)) ∧ ∀ p, WittCoordinateLift Ω G p → ∃ p' : L → Ω, WittCoordinateLift Ω G' p' ∧ ∀ i n, p' (e i (y n)) = Function.update q z p i (y n)
def tower_specialization_condition (k Ω : Type) {R ι : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (x : ι → R) (Q : (ι → Ω) → Prop) : Prop :=
  ∃ (r : ℕ) (ψ : Fin r → R), embedding_family_condition_1 Ω ψ ∧ embedding_family_condition k Ω R (Fin 4 × Fin r) fun L _ _ _ _ e => ∀ π : Equiv.Perm (Fin 4 × Fin r), ∃ G : Finset L,
    ∀ p : L → Ω, WittCoordinateLift Ω G p → (∀ i, Q (p ∘ e i ∘ x)) → p (exists_integral_commutator_expansion ψ (e ∘ π) / exists_integral_commutator_expansion ψ e) ∈ range (algebraMap k Ω)
def distribution_condition : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → extension_valuation_condition k Ω → GeometricReductionHypotheses Ω R → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
  (∃ j ∈ J, x j ≠ 0) → coordinate_subset_condition Ω J x → tower_specialization_condition k Ω x (Integral k b J)
def piecewise_vanishing_card_bound : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => extension_valuation_condition Ω R → ∀ (ι : Type) [Fintype ι] (x : ι → R) Q, LieGeneratingWeights Ω x Q → GeometricReductionHypotheses Ω R ∧ (tower_specialization_condition k Ω x Q → ∃ K : IntermediateField k R,
  K.FG ∧ IndependentTriple Ω K.val ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, WittCoordinateLift Ω G p → Q (p ∘ x) → p a ∈ range (algebraMap k Ω))
theorem geometrically_integral_of_dominant_1 (real_coordinates : distribution_condition) (algebraic_relation_of_cofinite_specializations : piecewise_vanishing_card_bound) : IntegralPoints_1 := fun k Ω R _ _ _ _ _ _ _ _ c f ι β _ _ J x b h l d => by
  obtain ⟨g, H⟩ := algebraic_relation_of_cofinite_specializations k Ω R (let ⟨_, _, _, _, _, a, _⟩ := l; a.1) ι x _ d
  obtain ⟨K, a, e, q⟩ := H (real_coordinates k Ω R c f g ι β J x b h l)
  exact ⟨K, a, by simpa using e.1, e.2, q⟩
end root_coordinate_subspace
