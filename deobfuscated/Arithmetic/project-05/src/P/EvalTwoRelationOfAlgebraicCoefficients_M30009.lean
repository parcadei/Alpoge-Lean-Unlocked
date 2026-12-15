module
public import P.AevalMapSubring_M19582

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def eval_two_relation_of_algebraic_coefficients (I : Mat_100 dep) : height_parameter_space p dep K N := (lcoeff K I).comp (uniform_projective_property p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem expansion_eq_div_coeff (I : Mat_100 dep) (Q : uniform_projective_property p dep K N) : eval_two_relation_of_algebraic_coefficients p K N I Q = (Q : Pol_101 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mem_annihilator_iff_1 {M : Submodule K (Pol_101 K dep)} {φ : height_parameter_space p dep K N} :
    φ ∈ exists_bounded_integral_polynomial p dep K N M ↔ ∀ Q : uniform_projective_property p dep K N, (Q : Pol_101 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_projective_space {I : Mat_100 dep} (hI : finrank_adjoin_le_card_of_galois_labels p 1 I < N) : (monomial I 1 : Pol_101 K dep) ∈ uniform_projective_property p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem finite_bounded_adjoint_span_1 (N : ℝ) : {I : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 I < N}.Finite :=
  (finite_bounded_adjoint_span (p := p) N).subset fun a (h : finrank_adjoin_le_card_of_galois_labels p 1 a < N) => (h.le : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ N)

omit [DecidableEq ι] in
theorem height_parameter_expansion (φ : height_parameter_space p dep K N) :
    φ = ∑ I ∈ (finite_bounded_adjoint_span_1 (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_mem_projective_space ((finite_bounded_adjoint_span_1 N).mem_toFinset.1 I.2)⟩ • eval_two_relation_of_algebraic_coefficients p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (finite_bounded_adjoint_span_1 (p := p) (dep := dep) N).toFinset.attach,
      (Q : Pol_101 K dep).coeff I.1 • (⟨monomial I.1 1, monomial_mem_projective_space ((finite_bounded_adjoint_span_1 N).mem_toFinset.1 I.2)⟩ :
        uniform_projective_property p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : Pol_101 K dep).coeff I) : Pol_101 K dep)]
    conv_lhs => rw [(Q : Pol_101 K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (mem_weighted_submodule_iff_support.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, expansion_eq_div_coeff, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem restrict_support_kernel (U : Set (Mat_100 dep)) :
    exists_bounded_integral_polynomial p dep K N (restrictSupport K U) = Submodule.span K (eval_two_relation_of_algebraic_coefficients p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [height_parameter_expansion φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [mem_annihilator_iff_1.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine mem_annihilator_iff_1.2 fun Q hQ => ?_
    rw [expansion_eq_div_coeff]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem image_weight_filtration_eq_bot : exists_bounded_integral_polynomial p dep K N (weight_filtration p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => mem_annihilator_iff_1.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem image_weighted_submodule_eq_top : exists_bounded_integral_polynomial p dep K N (weighted_polynomial_submodule_1 p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine mem_annihilator_iff_1.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (mem_weighted_submodule_iff_support.1 Q.2 a ha) (not_lt.2 (mem_filtration_iff_support.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem polynomial_image_comparison {u u' : Module.End K (uniform_projective_property p dep K N)} {g : Pol_101 K dep →ₗ[K] Pol_101 K dep}
    (hu : ∀ Q, (u Q : Pol_101 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (Pol_101 K dep)) :
    (exists_bounded_integral_polynomial p dep K N M).map u.dualMap = exists_bounded_integral_polynomial p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine mem_annihilator_iff_1.2 fun Q hQ => mem_annihilator_iff_1.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, mem_annihilator_iff_1.2 fun Q hQ => mem_annihilator_iff_1.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def exists_valuation_between_finsets (p : ℕ) (a : Mat_100 dep) : ι → ℕ := exists_ring_maps_with_nilpotent_images p (a.mapDomain aeval_map_subring)

variable (p dep) in
def vector_weight_1 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem label_weight_eq_vector_weight (ω : ι → ℝ) (a : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p ω a = vector_weight_1 p dep ω (exists_ring_maps_with_nilpotent_images p a) := adjoint_weight_one_eq_sum ω a

omit [Fintype ι] [DecidableEq ι] in
theorem multiindex_map_domain_formula (a : Mat_100 dep) : (a.mapDomain (aeval_map_subring (dep := dep))).mapDomain aeval_map_subring = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (aeval_map_subring ∘ aeval_map_subring : RelationTerm dep → RelationTerm dep) = id := funext aeval_map_subring_involutive
  rw [this, Finsupp.mapDomain_id]

theorem weighted_span_eq_vector_weight (ω : ι → ℝ) (a : Mat_100 dep) : weighted_span_value p ω a = vector_weight_1 p dep ω (exists_valuation_between_finsets p a) := by
  rw [exists_valuation_between_finsets, ← label_weight_eq_vector_weight, ← weighted_value_map_domain, multiindex_map_domain_formula]

omit [Fact p.Prime] [Fintype ι] in
theorem refinement_add (a b : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (a + b) = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem compatible_level_operator_bound : exists_ring_maps_with_nilpotent_images p (0 : Mat_100 dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem relation_weight_single (v : RelationTerm dep) (s : ℕ) : exists_ring_maps_with_nilpotent_images p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem valuation_index_add (a b : Mat_100 dep) : exists_valuation_between_finsets p (a + b) = exists_valuation_between_finsets p a + exists_valuation_between_finsets p b := by
  rw [exists_valuation_between_finsets, Finsupp.mapDomain_add, refinement_add, exists_valuation_between_finsets, exists_valuation_between_finsets]

omit [Fact p.Prime] [Fintype ι] in
theorem valuation_index_zero : exists_valuation_between_finsets p (0 : Mat_100 dep) = 0 := by
  rw [exists_valuation_between_finsets, Finsupp.mapDomain_zero, compatible_level_operator_bound]

omit [Fact p.Prime] [Fintype ι] in
theorem valuation_index_single (v : RelationTerm dep) (s : ℕ) :
    exists_valuation_between_finsets p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (aeval_map_subring v).1.2 * s) := by
  rw [exists_valuation_between_finsets, Finsupp.mapDomain_single, relation_weight_single]
  rfl

omit [DecidableEq ι] in
theorem finite_weight_sublevel (N : ℝ) : {a : Mat_100 dep | weighted_span_value p 1 a < N}.Finite := by
  refine ((finite_bounded_adjoint_span_1 (p := p) (dep := dep) N).image (Finsupp.mapDomain aeval_map_subring)).subset fun a ha => ?_
  refine ⟨a.mapDomain aeval_map_subring, ?_, multiindex_map_domain_formula a⟩
  rwa [Set.mem_ofPred_eq, ← weighted_value_map_domain, multiindex_map_domain_formula]

omit [DecidableEq ι] in
theorem finite_weighted_submodule (N : ℝ) : Module.Finite K (weighted_polynomial_space_1 p dep K 1 N) :=
  have := (finite_weight_sublevel (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_eq_height_parameter_space (N : ℝ) : Module.finrank K (weighted_polynomial_space_1 p dep K 1 N) = Module.finrank K (height_parameter_space p dep K N) := by
  rw [relation_card_eq_witness_card]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem ker_eq_weight_filtration (π : Pol_101 K dep →ₗ[K] height_parameter_space p dep K N) (hlt : (weighted_polynomial_space_1 p dep K 1 N).map π = ⊤)
    (has_independent_restrictions : (weight_filtration_submodule_1 p dep K 1 N).map π = ⊥) : LinearMap.ker π = weight_filtration_submodule_1 p dep K 1 N := by
  classical
  have hle : weight_filtration_submodule_1 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 has_independent_restrictions
  refine le_antisymm (fun φ hφ => ?_) hle
  have := finite_weighted_submodule (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (weighted_polynomial_space_1 p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq_height_parameter_space N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : weighted_polynomial_space_1 p dep K 1 N ⊔ weight_filtration_submodule_1 p dep K 1 N = ⊤ := by
    rw [weighted_polynomial_space_1, weight_filtration_submodule_1, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : weighted_polynomial_space_1 p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
