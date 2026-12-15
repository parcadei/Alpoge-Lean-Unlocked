import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.FieldRangeLeOfRatiosGenerate_M32617

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationRestriction_4
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set
open DynamicalSetting_1 (base_field)
section
variable {k Ω R L B Λ S I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field B] [Algebra Ω R] [Algebra Ω L] [Algebra Ω B] {r : ℕ} (ψ : Fin r → R)
theorem derivation_embedding_family_comp_equiv [Fintype I] [Fintype I'] {ι : I → R →ₐ[Ω] L} (h : DerivationEmbeddingFamily ι) (e : I' ≃ I) : DerivationEmbeddingFamily (ι ∘ e) :=
  ⟨(e.iSup_comp (g := fun i => (ι i).fieldRange)).trans h.1, by rw [Fintype.card_congr e]; exact h.2⟩
variable [Fintype Λ]
theorem commutator_expansion_eq_prod [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) : exists_integral_commutator_expansion ψ ι = ∏ l, exists_integral_commutator_expansion ψ (ι ∘ loc_100 l) := Fintype.prod_prod_type _
theorem integral_commutator_reindex [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) (π : Λ → Equiv.Perm (S × Fin r)) : exists_integral_commutator_expansion ψ (ι ∘ bounded_pow π) = ∏ l, exists_integral_commutator_expansion ψ ((ι ∘ loc_100 l) ∘ π l) :=
  (commutator_expansion_eq_prod ψ _).trans (Finset.prod_congr rfl fun l _ => congrArg (exists_integral_commutator_expansion ψ) (local_evaluation_comp_equivariant π ι l))
theorem scaled_comparison_le_one (F : Type) [Field F] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (ι : Λ × Fin r → R →ₐ[Ω] L) : ∀ x ∈ Φ k ψ ι, x ∈ Φ F ψ ι :=
  show Φ k ψ ι ≤ (Φ F ψ ι).restrictScalars k from adjoin_le_iff.2 (subset_adjoin F _)
variable [Algebra k B] [Algebra k L] (α : B →ₐ[k] L) {j : Λ × Fin r → R →ₐ[Ω] B} {j' : Λ × Fin r → R →ₐ[Ω] L}
theorem map_commutator_expansion (h : ∀ i a, α (j i a) = j' i a) : α (exists_integral_commutator_expansion ψ j) = exists_integral_commutator_expansion ψ j' :=
  map_prod_det (α : B →+* L) (fun l a b => j (l, a) (ψ b)) (fun l a b => j' (l, a) (ψ b)) fun l a b => h (l, a) (ψ b)
theorem commutator_expansion_quotient (h : ∀ i a, α (j i a) = j' i a) (π : Equiv.Perm (Λ × Fin r)) : α (exists_integral_commutator_expansion ψ (j ∘ π) / exists_integral_commutator_expansion ψ j) = exists_integral_commutator_expansion ψ (j' ∘ π) / exists_integral_commutator_expansion ψ j' := by
  rw [map_div₀, map_commutator_expansion ψ α h, map_commutator_expansion ψ α (j := j ∘ π) (j' := j' ∘ π) fun i => h (π i)]
theorem bounded_eval_map_mul_denominator (h : ∀ i a, α (j i a) = j' i a) : ∀ x ∈ Φ k ψ j, α x ∈ Φ k ψ j' :=
  show Φ k ψ j ≤ (Φ k ψ j').comap α from adjoin_le_iff.2 (range_subset_iff.2 fun π =>
    show α (exists_integral_commutator_expansion ψ (j ∘ π) / exists_integral_commutator_expansion ψ j) ∈ Φ k ψ j' from subset_adjoin _ _ ⟨π, (commutator_expansion_quotient ψ α h π).symm⟩)
end

theorem g_of_lefschetz_and_symmetric_operators {F L B σ Λ P Q T : Type} [Field F] [Field L] [Field B] [Algebra F L] [Algebra F B] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] [Fintype T]
    {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ} (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) (w₀ : T → B)
    (w : Λ ⊕ Fin (c * C + c) → T → L) (weighted_idempotent_presentation : ∀ l a, w l a = α l (w₀ a)) {f : B} (hf : f ∈ Submodule.span F (range ρ) ^ C) (hw : ∀ a, f * w₀ a ∈ Submodule.span F (range ρ) ^ C)
    {G : L} {h : O.ValueGroup} (g1 : EtaleSolution D O m G (h ^ c)) (g2 : ∀ q, EtaleSolution D O m (G * x q) (h ^ c)) (lift_compatibility_of_intertwining : ∀ π : _ → P, EtaleSolution D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ ht (w l) O) : EtaleSolution D O (C * m + m) (G ^ C * (∏ l, α l f) * G) (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹ := by
  obtain ⟨u, hu, u0, map_partial_sum⟩ := exists_valuation_eq_height x O
  choose v wed_100 v0 ev using fun l => exists_valuation_eq_height (w l) O
  have h1 : EtaleSolution D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  have h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = α l f * v l := fun l => by
    rcases wed_100 l with e | ⟨a, e⟩
    · exact ⟨f, hf, by rw [e, mul_one]⟩
    · exact ⟨_, hw a, by rw [map_mul, ← e, weighted_idempotent_presentation]⟩
  choose f' hf' lie_generators_eq_smul using h2
  have h3 : EtaleSolution D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := pow_le_scaled_submodule (o := o) le_rfl C (eval_sum_elim_eq_algebra_map_mul α ρ G (valuation_subspace D m (h ^ c) F o) lift_compatibility_of_intertwining C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, map_partial_sum, Finset.prod_congr rfl fun l _ => ev l, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine valuation_aeval_le_pow ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (dot_one_pos_of_nonneg _ _).ne')
    have := Finset.pow_card_le_prod Finset.univ (fun l => ht (w (.inr l)) O) _ fun l _ => hb (.inr l)
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => lie_generators_eq_smul l, cancel_inverse_product _ _ _ u0 v0] at h4

section
variable {F Ω R B L Λ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Field L] [Algebra F Ω] [Algebra Ω R] [Algebra F R] [IsScalarTower F Ω R]
  [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L] [Fintype Λ] {r s : ℕ} {ψ : Fin r → R}
theorem gen (hC : prime_power_valuation_comparison) (definable_relation_of_terms : extension_valuation_condition Ω R) (ge : GeometricReductionHypotheses Ω R) (bi : embedding_family_condition_1 Ω ψ) (hs : 4 ≤ s) {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (h_loc_9164 : DerivationEmbeddingFamily ι) (l : Λ)
    (E₀ : IntermediateField (Φ F ψ ι) L) (h : ∀ i a, ι (loc_100 l i) a ∈ E₀) : E₀ = ⊤ := by
  obtain ⟨-, -, cr⟩ := hC F Ω R definable_relation_of_terms ge r ψ bi _ L ι h_loc_9164
  obtain ⟨e⟩ := exists_map_of_aeval_eq_zero_iff (s := s) (by omega) bi.1
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField Ω L, ∀ x, x ∈ E ↔ x ∈ E₀ := ⟨E₀.toSubfield.toIntermediateField fun a => by
    rw [← (ι (loc_100 l (e none))).commutes a]; exact h _ _, fun _ => Iff.rfl⟩
  have cd : 4 ≤ Fintype.card (Λ × Fin s) := hs.trans ((Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective (Prod.mk l) (Prod.mk_right_injective l)))
  obtain ⟨A, -, hA, hz⟩ := cr cd (e.trans (loc_100 l))
  have h1 : ⨆ i, (ι ((e.trans (loc_100 l)) i)).fieldRange ≤ E := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact (hE _).2 (h (e i) a)
  have h2 : ⊤ ≤ E := h_loc_9164.1.ge.trans (iSup_le fun p => by
    obtain ⟨c', ν, hν, h⟩ := hz p
    exact field_range_le_of_ratios_generate bi.2.2 E (ι p) A (fun a b => h1 (hA a b)) c' ν (fun a => (hE _).2 (E₀.algebraMap_mem ⟨ν a, hν a⟩)) h)
  exact eq_top_iff.2 fun x _ => (hE x).1 (h2 trivial)

theorem exists_map_of_embedding_families (hP : differential_span_height_comparison) (hC : prime_power_valuation_comparison) (definable_relation_of_terms : extension_valuation_condition Ω R) (ge : GeometricReductionHypotheses Ω R) (bi : embedding_family_condition_1 Ω ψ) {j : Fin s × Fin r → R →ₐ[Ω] B} (pj : DerivationEmbeddingFamily j)
    {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (h_loc_9164 : DerivationEmbeddingFamily ι) (l : Λ) : ∃ (α : B →ₐ[F] L) (β : Φ F ψ j →+* Φ F ψ ι), (∀ i a, α (j i a) = (ι ∘ loc_100 l) i a) ∧
      (∀ a, α (algebraMap Ω B a) = algebraMap Ω L a) ∧ ∀ a, algebraMap _ L (β a) = (α : B →+* L) (algebraMap _ B a) := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero F Ω
  obtain ⟨-, -, -, -, -, -, pB⟩ := hP.2 Ω R definable_relation_of_terms ge B _ j pj
  obtain ⟨-, le, -⟩ := hC F Ω R definable_relation_of_terms ge r ψ bi _ L ι h_loc_9164
  obtain ⟨α, hα⟩ := pB L _ ι (loc_100 l) h_loc_9164
  exact ⟨α.restrictScalars F, ((α : B →+* L).comp (algebraMap (Φ F ψ j) B)).codRestrict _ fun a =>
    le _ (loc_100 l) (bounded_eval_map_mul_denominator ψ (α.restrictScalars F) (j' := ι ∘ loc_100 l) hα a a.2), hα, α.commutes, fun _ => rfl⟩

omit [CharZero F] [Algebra F Ω] [Algebra F R] [IsScalarTower F Ω R] [IsScalarTower F Ω B] [IsScalarTower F Ω L] in
theorem prod_map_permuted_ratio {j : Fin s × Fin r → R →ₐ[Ω] B} {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (α : Λ → B →ₐ[F] L) (hα : ∀ l i a, α l (j i a) = (ι ∘ loc_100 l) i a)
    (π : Λ → Equiv.Perm (Fin s × Fin r)) : ∏ l, α l (exists_integral_commutator_expansion ψ (j ∘ π l) / exists_integral_commutator_expansion ψ j) = exists_integral_commutator_expansion ψ (ι ∘ bounded_pow π) / exists_integral_commutator_expansion ψ ι := by
  rw [Finset.prod_congr rfl fun l _ => commutator_expansion_quotient ψ (α l) (hα l) (π l), Finset.prod_div_distrib, integral_commutator_reindex, commutator_expansion_eq_prod ψ ι]
end

theorem algebraic_of_monic_generator {K L : Type} [Field K] [Field L] [Algebra K L] {θ : L} {χ : Polynomial K} (h : adjoin K {θ} = ⊤) (m : χ.Monic) (e : Polynomial.aeval θ χ = 0) :
    Algebra.IsAlgebraic K L := ⟨fun x => is_algebraic_map_of_adjoin (F := K) (RingHom.id L) (S := {θ}) (fun a => isAlgebraic_algebraMap a) (by
    rintro _ rfl
    exact ⟨_, m.ne_zero, e⟩) ((is_algebraic_of_adjoin_eq_top h).isAlgebraic x)⟩

set_option maxHeartbeats 400000 in
theorem prime_specialization_of_uniformizer (hP : differential_span_height_comparison) (hD : scalar_extension_hypothesis) (hC : prime_power_valuation_comparison) {F Ω R B : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] (h_loc_11233 : extension_valuation_condition F Ω) (definable_relation_of_terms : extension_valuation_condition Ω R) (ge : GeometricReductionHypotheses Ω R) {r : ℕ} {ψ : Fin r → R} (bi : embedding_family_condition_1 Ω ψ)
    {m l s : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : DerivationEmbeddingFamily j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) :
    ∃ M M' : ℕ, 0 < M ∧ embedding_family_condition F Ω R (((Fin M ⊕ Fin M') × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → OrthogonalTripotentDecomposition z D → (∀ π : Equiv.Perm (((Fin M ⊕ Fin M') × Fin s) × Fin r), PairedRepresentationBounds D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • exists_integral_commutator_expansion ψ (ι ∘ π))) →
      GeneralType_1 F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero F Ω
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero F (Φ F ψ j)
  obtain ⟨spec_sup_to_inverse, -⟩ := hP.2 Ω R definable_relation_of_terms ge B _ j pj
  obtain ⟨eventually_eq_of_equal_invariants, -⟩ := hC F Ω R definable_relation_of_terms ge r ψ bi _ B j pj
  have : FiniteDimensional (Φ F ψ j) B := extension_valuation_condition.fin (extension_valuation_condition.top (Φ F ψ j) (extension_valuation_condition.trans h_loc_11233 spec_sup_to_inverse))
  obtain ⟨θ, χ, T, hT⟩ := exists_polynomial_relations_of_integral (K := Φ F ψ j) (algebraMap Ω B ∘ b)
  obtain ⟨C, f, pair_eq_code_of_equality, hf, hw⟩ := den (F := F) (fun π : Equiv.Perm (Fin s × Fin r) => exists_integral_commutator_expansion ψ (j ∘ π) / exists_integral_commutator_expansion ψ j)
    ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self eventually_eq_of_equal_invariants]⟩ (fun a : T => algebraMap _ B a.1) fun a => a.1.2
  have pos : 0 < C * m + m := Nat.add_pos_right _ hm
  refine ⟨C * m + m, c * C + c, pos, fun L _ _ _ _ ι h_loc_9164 σ _ _ z D g symmetric_shear_conjugation exists_valuation_comparison_family hg => ?_⟩
  obtain ⟨exi_122, -⟩ := hC F Ω R definable_relation_of_terms ge r ψ bi _ L ι h_loc_9164
  choose α β hα cα hβ using exists_map_of_embedding_families (F := F) hP hC definable_relation_of_terms ge bi pj h_loc_9164
  choose l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr using fun l => hT (Φ F ψ ι) L (β l) (α l) (hβ l)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC definable_relation_of_terms ge bi hs h_loc_9164 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp (l1 l (j i a))
  have weighted_ring_hom := algebraic_of_monic_generator (top (.inl ⟨0, pos⟩)) (exists_square_decomposition_of_quartic _) (exi_119 _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin (C * m + m) ⊕ Fin (c * C + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = exists_integral_commutator_expansion ψ (ι ∘ π) / exists_integral_commutator_expansion ψ ι :=
    ⟨fun π => ⟨exists_integral_commutator_expansion ψ (ι ∘ π) / exists_integral_commutator_expansion ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have matrix_lattice_of_coprime_level : adjoin F (range x) = ⊤ := adjoin_range_eq_top_of_subset (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  have period_function_space : g • exists_integral_commutator_expansion ψ ι ≠ 0 := smul_ne_zero symmetric_shear_conjugation exi_122
  have extend_with_witnesses : (g • exists_integral_commutator_expansion ψ ι) ^ C * (∏ l, α l f) * (g • exists_integral_commutator_expansion ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ period_function_space) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 pair_eq_code_of_equality)) period_function_space
  have exists_unique_adic_variable_lift : ∀ l, ∃ (θ : L) (χ : Polynomial (Φ F ψ ι)), adjoin (Φ F ψ ι) {θ} = ⊤ ∧ ∀ O, Over F O → (∀ a : T, algebraMap _ L (β l a) ∈ O) → SplitInvariantFrame O θ χ :=
    fun l => ⟨_, _, top l, fun O _ h => ⟨exists_square_decomposition_of_quartic l, exi_119 l, (exists_affine_fourth_power_repr l O).2 h⟩⟩
  refine ⟨hD F (Φ F ψ ι) L σ T _ z D x _ (fun l a => β (.inl l) a) _ exists_valuation_comparison_family (is_algebraic_of_adjoin_eq_top matrix_lattice_of_coprime_level) weighted_ring_hom pos extend_with_witnesses (fun l => exists_unique_adic_variable_lift (.inl l)) fun O o => ?_, weighted_ring_hom⟩
  have h0 : ∀ π : Equiv.Perm _, EtaleSolution D O m (g • exists_integral_commutator_expansion ψ ι * (exists_integral_commutator_expansion ψ (ι ∘ π) / exists_integral_commutator_expansion ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ exi_122]
    exact hg π O o
  have h1 : EtaleSolution D O m (g • exists_integral_commutator_expansion ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  exact g_of_lefschetz_and_symmetric_operators o.2 α _ (algebraMap _ L ∘ x) _ (fun l => algebraMap _ L ∘ fun a : T => β l a) (fun l a => hβ l a) hf hw h1
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [prod_map_permuted_ratio α hα π]; exact h0 _) fun l => pointed_extension_bound (one_le_height _ _) fun i =>
      (congrArg O.valuation (cα l (b i))).ge.trans ((exists_affine_fourth_power_repr l O).1 _ (one_le_height _ O) (log_height_le_of_comparison (algebraMap _ L ∘ fun a : T => β l a) O) i)

theorem uniform_points_of_dehomogenization_3 : UniformBounds_1.number_field_polynomial_height_condition_6 := by
  intro hF _ hR hP hD hN hC hU hB Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb exists_valuation_comparison_family ge gt
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := hB Ω R τ κ t y D h_loc_11233 tb exists_valuation_comparison_family ge gt
  let p : Set τ → Prop := fun A => ∀ (Λ : Type) [Fintype Λ], embedding_family_condition base_field Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ base_field ψ ι) (algebraMap Ω L ∘ t) A
  obtain ⟨A, -, homogeneous_relation_matrix⟩ := Finite.exists_le_maximal (p := p) (a := ∅) fun Λ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  obtain ⟨F, n, s, e, hs, top, transcendence_basis_tower, h_loc_25147⟩ := mat_100 tb A
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field F
  have is_term_binary_apply : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have eigenspace_inf_finrank_bound : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := is_term_binary_apply L i hi
    exact mem_regular_away_iff (ha ▸ E.algebraMap_mem a)
  have ev : ∀ i, ∃ s₀, ∀ s ≥ s₀, ∀ (L : Type) [Field L] [Algebra Ω L] (ι : Fin s × Fin r → R →ₐ[Ω] L), DerivationEmbeddingFamily ι → IsAlgebraic (Φ F ψ ι) (algebraMap Ω L (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact ⟨0, fun s _ L _ _ ι _ => eigenspace_inf_finrank_bound L _ i hi⟩
    by_contra q
    refine hi (homogeneous_relation_matrix.2 (y := insert i A) (fun Λ _ L _ _ _ _ ι h_loc_9164 => by_contra fun nd => q ⟨Fintype.card Λ, fun s hs L' _ _ ι' h_arg_13463 => ?_⟩) (subset_insert _ _) (mem_insert _ _))
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin s]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, local_property_of_uniform_presentations⟩ := hP.2 Ω R exists_valuation_comparison_family.fg ge L _ ι h_loc_9164
    obtain ⟨α, hα⟩ := local_property_of_uniform_presentations L' _ ι' ε h_arg_13463
    obtain ⟨-, le, -⟩ := hC F Ω R exists_valuation_comparison_family.fg ge r ψ bi (Fin s) L' ι' h_arg_13463
    have n1 : IsAlgebraic (adjoin (Φ base_field ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨homogeneous_relation_matrix.1 Λ L ι h_loc_9164, h⟩))
    have a1 : ∀ a : Φ base_field ψ ι, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') (algebraMap _ L a)) := fun a =>
      mem_regular_away_iff (le Λ ε (bounded_eval_map_mul_denominator ψ (α.restrictScalars F) (j' := ι' ∘ ε) hα a (scaled_comparison_le_one ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i'))).mpr (eigenspace_inf_finrank_bound L' _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i))).mp (is_algebraic_map_of_adjoin (α : L →+* L') a1 a2 n1)
  choose s₀ h₀ using ev
  obtain ⟨s₁, h₁⟩ := hU F Ω R exists_valuation_comparison_family.fg ge r ψ bi gt
  obtain ⟨N, h4, h5, abv_100⟩ : ∃ N, 4 ≤ N ∧ s₁ ≤ N ∧ ∀ i, s₀ i ≤ N :=
    ⟨4 + s₁ + Finset.univ.sup s₀, by omega, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R exists_valuation_comparison_family.fg (Fin N × Fin r)
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : base_field, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap base_field Ω d)) := fun d => mem_regular_away_iff ((Φ F ψ j).algebraMap_mem (algebraMap base_field F d))
    have a2 : ∀ a ∈ range t, IsAlgebraic (Φ F ψ j) (algebraMap Ω B a) := forall_mem_range.2 fun i => h₀ i N (abv_100 i) B j pj
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => is_algebraic_map_of_adjoin (algebraMap Ω B) a1 a2 (tb.isAlgebraic_field.isAlgebraic a)
    have le_one_sub_inv_mul : Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B := h₁ N h5 B j pj
    exact ⟨fun x => is_algebraic_map_of_adjoin (RingHom.id B) a3 (fun x hx => mem_regular_away_iff hx) (le_one_sub_inv_mul.isAlgebraic x)⟩
  obtain ⟨M, M', hM, exi_136⟩ := prime_specialization_of_uniformizer hP hD hC (extension_valuation_condition.top F h_loc_11233) exists_valuation_comparison_family.fg ge bi c hm b h4 j pj al
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := hb ((Fin M ⊕ Fin M') × Fin N)
  refine ⟨Fintype.card (((Fin M ⊕ Fin M') × Fin N) × Fin r), Fintype.card_pos_iff.2 ⟨((.inl ⟨0, hM⟩, ⟨0, by omega⟩), ⟨0, bi.1⟩)⟩, fun L _ _ _ _ ι₀ p₀ => ?_⟩
  obtain ⟨ι, h_loc_9164⟩ : ∃ ι : ((Fin M ⊕ Fin M') × Fin N) × Fin r → R →ₐ[Ω] L, DerivationEmbeddingFamily ι := ⟨_, derivation_embedding_family_comp_equiv p₀ (Fintype.equivFin _)⟩
  obtain ⟨fL, -, -, h_loc_24011, -⟩ := hP.2 Ω R exists_valuation_comparison_family.fg ge L _ ι h_loc_9164
  have jet_eval : extension_valuation_condition base_field L := extension_valuation_condition.trans h_loc_11233 fL
  obtain ⟨D', h_arg_9045, -⟩ := (hF F L (extension_valuation_condition.top F jet_eval) _ (Z (fun i : ↥Aᶜ => t i) y ι) (is_transcendence_basis_tower h_loc_25147 (h_loc_24011 κ y exists_valuation_comparison_family.tb))).1
  obtain ⟨g1, g2⟩ := exi_136 L ι h_loc_9164 _ _ D' g symmetric_shear_conjugation h_arg_9045 fun π O o => by
    obtain ⟨-, -, -, h_loc_13174, -⟩ := hP.2 Ω R exists_valuation_comparison_family.fg ge L _ (ι ∘ π) (derivation_embedding_family_comp_equiv h_loc_9164 π)
    obtain ⟨D₁, f₁, -⟩ := (hF base_field L jet_eval _ (Z t y (ι ∘ π)) (is_transcendence_basis_tower tb (h_loc_13174 κ y exists_valuation_comparison_family.tb))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact is_term_binary_apply L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR base_field F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact h_arg_9045) e2).2 O o _ _ _).1 (hg L _ (derivation_embedding_family_comp_equiv h_loc_9164 π) D₁ f₁ O o.exists_prime_le_of_derivative_det_not_mem)
  have definable_formula_forall_of_reindex : AlgebraicIndependent (Φ base_field ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (homogeneous_relation_matrix.1 _ L ι h_loc_9164) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := exists_embedding_transcendental_image (W := Φ base_field ψ ι) (E := Φ F ψ ι) rfl rfl transcendence_basis_tower definable_formula_forall_of_reindex
  refine ⟨Φ base_field ψ ι, hN base_field F (Φ F ψ ι) (Φ base_field ψ ι) φ n s transcendence_basis_tower.1 top (fg_top_of_finite_adjoin (E := Φ base_field ψ ι) rfl) ⟨h_loc_3617, h_mem_2215⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ base_field ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => mem_regular_away_iff (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => exists_integral_commutator_expansion ψ (ι ∘ π) / exists_integral_commutator_expansion ψ ι, IsAlgebraic (adjoin Ω (Φ base_field ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => mem_regular_away_iff (subset_adjoin Ω _ (subset_adjoin base_field _ h))
  exact is_algebraic_map_of_adjoin (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end UniformBounds_1.ValuationRestriction_4
