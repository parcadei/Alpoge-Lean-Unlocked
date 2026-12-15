import P.UniformizationKernelComparison_M48344
import P.InvariantPairApproximation_M50620
import P.MemOfFieldGenerators_M30183
import P.RelativeDifferentialAnnulusBound_M31445
import P.MatrixComplexityEqFinrank_M23831
import P.PrimitiveRootIffExistsEmbedding_M02113

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

variable {s n g k q d : ℕ} {f : Fin (s + 1) → ℤ} {φ : GradedCoefficientSystem f →+* base_field} {K : faltings_data}

def ValuedLinearData.PolynomialBaseCompatibility (φ : GradedCoefficientSystem f →+* base_field) (β : Module.Basis (Fin n) ℚ K) (x : ValuedLinearData n g k f)
    (c : The_100 g k x.1) : Prop :=
  c.origin = φ ∘ x.2.1.1 ∧ (∀ i, c.value i = φ ∘ x.2.1.2 i) ∧ ∀ A : AbelianVariety_2 K, c.Isw_100 A →
    CompatiblePolynomialPresentation (x.2.2.relative_differential_annulus_bound β) A

private theorem rank_ne_iff_separating_vector (h : Function.Injective φ) {α β : Type} [Fintype α] [Fintype β]
    (w : β → GradedCoefficientSystem f)
    (A : α → β → GradedCoefficientSystem f) : matrix_complexity_1 (fun z : Option α => z.elim w A) ≠ matrix_complexity_1 A ↔
      ∃ v : β → base_field, v ⬝ᵥ φ ∘ w ≠ 0 ∧ ∀ a, v ⬝ᵥ φ ∘ A a = 0 := by
  rw [matrix_complexity_eq_finrank h, matrix_complexity_eq_finrank h, Option.range_eq, ← not_iff_not,
    not_not]
  refine .trans (b := φ ∘ w ∈ Submodule.span base_field (Set.range fun a => φ ∘ A a)) ⟨fun e => ?_,
    fun m => ?_⟩ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) e.symm).ge
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact congrArg (fun W : Submodule base_field _ =>
      Module.finrank base_field W) (Submodule.span_insert_eq_span m)
  · simp only [mem_span_iff_orthogonal, Set.forall_mem_range, not_exists, not_and', not_not]

private theorem theta_table_origin_compatibility (h : Function.Injective φ) {m m' : ℕ} {o : Fin m → GradedCoefficientSystem f}
    {v : Fin m → coordinate_index_type_1 g k → GradedCoefficientSystem f} {v' : Fin m' → coordinate_index_type_1 g k →
      GradedCoefficientSystem f} {c : The_100 g k m}
    {c' : The_100 g k m'} (ho : c.origin = φ ∘ o) (wed_100 : ∀ i, c.value i = φ ∘ v i) (hv' : ∀ i,
      c'.value i = φ ∘ v' i)
    (S : Finset (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) : graded_pair_condition q d o v v' S ↔ c.graded_pair_condition c' q d S := by
  refine and_congr (by simp only [congruent_iff_exists_smul, zero_add, Finset.mem_coe]) ?_
  simp only [rank_ne_iff_separating_vector h]
  rw [exists_comm]
  refine (Equiv.curry _ _ _).exists_congr fun G =>
    exists_and_right.trans (and_congr (exists_congr fun i => ?_) ?_)
  · simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ho]
  · simp only [Prod.forall (α := S), Subtype.forall, Prod.forall (α := Fin m'), Finset.mem_coe]
    refine forall₄_congr fun p _ i j => ?_
    simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, wed_100, hv', mul_sub, sub_eq_zero,
      Finset.sum_mul, mul_assoc]

private theorem galois_period_equivariance (h : Function.Injective φ) {m : ℕ} {v : Fin m → coordinate_index_type_1 g k →
    GradedCoefficientSystem f}
    {c : The_100 g k m} (wed_100 : ∀ i, c.value i = φ ∘ v i) {r : GradedCoefficientSystem f} {γ : RingAut base_field}
    (hγ : ∀ x, γ (φ x) = φ (equivariant_period_action r x)) (l l' : coordinate_index_type_1 g k) :
      PrescribedLocalFactors r v l l' ↔ c.PrescribedLocalFactors γ l l' := by
  simp only [PrescribedLocalFactors, The_100.PrescribedLocalFactors, wed_100, Function.comp_apply, hγ, ← map_mul, h.eq_iff]

theorem GaloisRestrictionWitness.paired_index_apply {Z : Finset (GradedCoefficientSystem f)} (h : GaloisRestrictionWitness Z φ)
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → GradedCoefficientSystem f} (hκ : ∀ i, φ (κ i) = β i) {x y : ValuedLinearData n g k f} {c c'}
      (hx : x.PolynomialBaseCompatibility φ β c) (hy : y.PolynomialBaseCompatibility φ β c') :
    specialization_criterion Z κ q d x y ↔ c.ValuationExtensionAxioms c' K q d := by
  have double (a b : (Fin g → ℤ) × (Fin g → ℤ)) : SubmodulePreorder (16 * k * extension_degree_bound g k) a (2 • b) ↔
      ∃ t, a = 2 • (b + (8 * k * extension_degree_bound g k) • t) := by
    simp only [congruent_iff_exists_smul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul]
  have swap (S : Finset (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) :
      (S.image Prod.swap : Set (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) = Prod.swap ⁻¹'
        (SetLike.coe S) := by
    rw [Finset.coe_image, Set.image_swap_eq_preimage_swap]
  have der_100 (S : Finset (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) :
    (∀ r ∈ Z, (∀ i, equivariant_period_action r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, PrescribedLocalFactors r x.2.1.2 p.1 p'.1 ∧ PrescribedLocalFactors r y.2.1.2 p.2 p'.2) ↔
        ∀ γ : faltings_field_data K, ∀ p ∈ S, ∃ p' ∈ S, c.PrescribedLocalFactors γ.1 p.1 p'.1 ∧
          c'.PrescribedLocalFactors γ.1 p.2 p'.2 := by
    refine ⟨fun H γ => ?_, fun H r hr fix => ?_⟩
    · obtain ⟨r, hr, hγ⟩ := h.restrict γ.1
      simpa only [galois_period_equivariance h.injective hx.2.1 hγ, galois_period_equivariance h.injective hy.2.1 hγ] using
        H r hr fun i => h.injective (by rw [← hγ, hκ, γ.2 _ (β i).2])
    · obtain ⟨-, γ, hγ⟩ := h.extend r hr
      simp only [galois_period_equivariance h.injective hx.2.1 hγ, galois_period_equivariance h.injective hy.2.1 hγ]
      exact H ⟨γ, mem_of_field_generators β (AlgHom.equalizer γ.toRingHom.toRatAlgHom (.id ℚ base_field)) fun i =>
        show γ (β i) = β i by rw [← hκ, hγ, fix]⟩
  simp only [specialization_criterion, double, der_100, theta_table_origin_compatibility h.injective hx.1 hx.2.1 hy.2.1,
    theta_table_origin_compatibility h.injective hy.1 hy.2.1 hx.2.1, swap]
  refine ⟨fun ⟨S, a, b, c, d, e⟩ => ⟨S, a, b, c, d, e⟩, fun ⟨S, l⟩ => ?_⟩
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨S, l.zero, l.double, l.der_100, l.forward, l.backward⟩

theorem ExplicitConstantsForm_1.basis_coordinates_injective : Function.Injective (ExplicitConstantsForm_1.basis_coordinates_to_algebraic (n := n)) := by
  intro x y e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Encodable.encode_injective e)
  exact Prod.ext (List.ofFn_injective.list_map a)
    ((List.ofFn_injective.prodMap Function.injective_id).list_map.list_map b)

theorem flatten_form_family_mem {S : Finset (Finset (ExplicitConstantsForm_1 n))} (h : S.Nonempty) : flatten_form_family S ∈ S := by
  obtain ⟨o, ho, least⟩ := S.exists_min_image (fun o => ∑ x ∈ o, 2 ^ x.basis_coordinates_to_algebraic) h
  have sum (a : Finset (ExplicitConstantsForm_1 n)) : ∑ i ∈ a.image ExplicitConstantsForm_1.basis_coordinates_to_algebraic, 2 ^ i = ∑ x ∈ a, 2 ^ x.basis_coordinates_to_algebraic :=
    Finset.sum_image ExplicitConstantsForm_1.basis_coordinates_injective.injOn
  rwa [flatten_form_family, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ho, least⟩, fun a ha =>
    ?_⟩,
    Finset.singleton_biUnion]
  rw [Finset.mem_filter] at ha
  exact Finset.image_injective ExplicitConstantsForm_1.basis_coordinates_injective (Finset.geomSum_injective le_rfl
    ((sum a).trans (((ha.2 o ho).antisymm (least a ha.1)).trans (sum o).symm)))

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
