module
public import P.AevalMapSubring_M19582

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def eval_two_relation_of_algebraic_coefficients (I : Mat_100 dep) : height_parameter_space p dep K N := (lcoeff K I).comp (uniform_projective_property p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem expansion_eq_div_coeff (I : Mat_100 dep) (Q : uniform_projective_property p dep K N) : eval_two_relation_of_algebraic_coefficients p K N I Q = (Q : Pol_101 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mem_annihilator_iff_1 {M : Submodule K (Pol_101 K dep)} {φ : height_parameter_space p dep K N} :
    φ ∈ exists_bounded_integral_polynomial p dep K N M ↔ ∀ Q : uniform_projective_property p dep K N, (Q : Pol_101 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_projective_space {I : Mat_100 dep} (hI : finrank_adjoin_le_card_of_galois_labels p 1 I < N) :
    (monomial I 1 : Pol_101 K dep) ∈ uniform_projective_property p dep K N := by
  simp [weight_filtration, hI]

omit [DecidableEq ι] in
theorem finite_bounded_adjoint_span_1 (N : ℝ) : {I : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 I < N}.Finite :=
  (finite_bounded_adjoint_span (p := p) N).subset (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem restrict_support_monomial (s : Set (Mat_100 dep)) (J : s) :
    ((basisRestrictSupport K s J : restrictSupport K s) : Pol_101 K dep) = monomial J.1 1 := by
  classical
  rw [← Module.Basis.repr_symm_single_one, basisRestrictSupport]
  ext m
  change (AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (M := K) (R := K) s).symm
    (Finsupp.single J 1) : Mat_100 dep →₀ K)).coeff m = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rw [coeff_monomial, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem height_parameter_expansion (φ : height_parameter_space p dep K N) :
    φ = ∑ I ∈ (finite_bounded_adjoint_span_1 (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_mem_projective_space ((finite_bounded_adjoint_span_1 N).mem_toFinset.1 I.2)⟩ •
        eval_two_relation_of_algebraic_coefficients p K N I.1 := by
  classical
  let b : Module.Basis {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N} K (uniform_projective_property p dep K N) :=
    basisRestrictSupport K _
  refine b.ext fun J => ?_
  have blo_104 : b J = ⟨monomial J.1 1, monomial_mem_projective_space J.2⟩ :=
    Subtype.ext (restrict_support_monomial _ J)
  rw [blo_104]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⟨J.1, (finite_bounded_adjoint_span_1 N).mem_toFinset.2 J.2⟩
    (Finset.mem_attach _ _)]
  · simp [expansion_eq_div_coeff]
  · intro I _ hI
    simp [expansion_eq_div_coeff, coeff_monomial, show ¬(J : Mat_100 dep) = I.1 from fun h => hI (Subtype.ext h.symm)]

omit [DecidableEq ι] in
theorem restrict_support_kernel (U : Set (Mat_100 dep)) :
    exists_bounded_integral_polynomial p dep K N (restrictSupport K U) = Submodule.span K (eval_two_relation_of_algebraic_coefficients p K N '' Uᶜ) := by
  refine le_antisymm (fun φ hφ => ?_) (Submodule.span_le.2 ?_)
  · rw [height_parameter_expansion φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · simp [mem_annihilator_iff_1.1 hφ ⟨monomial I.1 1, monomial_mem_projective_space ((finite_bounded_adjoint_span_1 N).mem_toFinset.1 I.2)⟩
        ((monomial_mem_restrictSupport K).2 (Or.inl hI))]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rintro _ ⟨I, hI, rfl⟩
    exact mem_annihilator_iff_1.2 fun Q hQ => not_not.1 fun h => hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem image_weight_filtration_eq_bot : exists_bounded_integral_polynomial p dep K N (weight_filtration p dep K 1 N) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ => LinearMap.ext fun Q => mem_annihilator_iff_1.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem image_weighted_submodule_eq_top : exists_bounded_integral_polynomial p dep K N (weighted_polynomial_submodule_1 p dep K 1 N) = ⊤ := by
  refine eq_top_iff.2 fun _ _ => mem_annihilator_iff_1.2 fun Q hQ => ?_
  have h0 : (Q : Pol_101 K dep) = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
    fun a ha => not_le.2 (mem_weighted_submodule_iff_support.1 Q.2 a ha) (mem_filtration_iff_support.1 hQ a ha)
  rw [show Q = 0 from Submodule.coe_eq_zero.1 h0, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem polynomial_image_comparison {u u' : Module.End K (uniform_projective_property p dep K N)} {g : Pol_101 K dep →ₗ[K] Pol_101 K dep}
    (hu : ∀ Q, (u Q : Pol_101 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q)
    (M : Submodule K (Pol_101 K dep)) :
    (exists_bounded_integral_polynomial p dep K N M).map u.dualMap = exists_bounded_integral_polynomial p dep K N (M.comap g) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ => Submodule.mem_comap.2 <|
    mem_annihilator_iff_1.2 fun Q hQ => mem_annihilator_iff_1.1 hφ (u Q) (by rwa [hu])) fun ψ hψ => ?_
  refine ⟨ψ.comp u', mem_annihilator_iff_1.2 fun Q hQ => mem_annihilator_iff_1.1 hψ _ ?_,
    LinearMap.ext fun Q => congrArg ψ (h' Q)⟩
  rwa [Submodule.mem_comap, ← hu, h]

def exists_valuation_between_finsets (p : ℕ) (a : Mat_100 dep) : ι → ℕ := exists_ring_maps_with_nilpotent_images p (a.mapDomain aeval_map_subring)

variable (p dep) in
def vector_weight_1 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem label_weight_eq_vector_weight (ω : ι → ℝ) (a : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p ω a = vector_weight_1 p dep ω (exists_ring_maps_with_nilpotent_images p a) := adjoint_weight_one_eq_sum ω a

omit [Fintype ι] [DecidableEq ι] in
theorem multiindex_map_domain_formula (a : Mat_100 dep) : (a.mapDomain (aeval_map_subring (dep := dep))).mapDomain aeval_map_subring = a := by
  rw [← Finsupp.mapDomain_comp, show (aeval_map_subring ∘ aeval_map_subring : RelationTerm dep → RelationTerm dep) = id from funext aeval_map_subring_involutive,
    Finsupp.mapDomain_id]

theorem weighted_span_eq_vector_weight (ω : ι → ℝ) (a : Mat_100 dep) : weighted_span_value p ω a = vector_weight_1 p dep ω (exists_valuation_between_finsets p a) :=
  (congrArg (weighted_span_value p ω) (multiindex_map_domain_formula a)).symm.trans
    ((weighted_value_map_domain ω _).trans (label_weight_eq_vector_weight ω _))

omit [Fact p.Prime] [Fintype ι] in
theorem refinement_add (a b : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (a + b) = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p b :=
  funext fun _ => map_add (Finsupp.weight _) a b

omit [Fact p.Prime] [Fintype ι] in
theorem compatible_level_operator_bound : exists_ring_maps_with_nilpotent_images p (0 : Mat_100 dep) = 0 := funext fun _ => map_zero (Finsupp.weight _)

omit [Fact p.Prime] [Fintype ι] in
theorem relation_weight_single (v : RelationTerm dep) (s : ℕ) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Pi.single_apply, eq_comm (a := l), smul_eq_mul]
  split_ifs <;> ring

omit [Fact p.Prime] [Fintype ι] in
theorem valuation_index_add (a b : Mat_100 dep) : exists_valuation_between_finsets p (a + b) = exists_valuation_between_finsets p a + exists_valuation_between_finsets p b := by
  simp only [exists_valuation_between_finsets, Finsupp.mapDomain_add, refinement_add]

omit [Fact p.Prime] [Fintype ι] in
theorem valuation_index_zero : exists_valuation_between_finsets p (0 : Mat_100 dep) = 0 := by
  simp only [exists_valuation_between_finsets, Finsupp.mapDomain_zero, compatible_level_operator_bound]

omit [Fact p.Prime] [Fintype ι] in
theorem valuation_index_single (v : RelationTerm dep) (s : ℕ) :
    exists_valuation_between_finsets p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (aeval_map_subring v).1.2 * s) :=
  (congrArg (exists_ring_maps_with_nilpotent_images p) (Finsupp.mapDomain_single (f := aeval_map_subring))).trans (relation_weight_single _ _)

omit [DecidableEq ι] in
theorem finite_weight_sublevel (N : ℝ) : {a : Mat_100 dep | weighted_span_value p 1 a < N}.Finite := by
  have hinj : Function.Injective (Finsupp.mapDomain (aeval_map_subring (dep := dep)) : Mat_100 dep → Mat_100 dep) :=
    Function.LeftInverse.injective (g := Finsupp.mapDomain aeval_map_subring) multiindex_map_domain_formula
  refine ((finite_bounded_adjoint_span_1 (p := p) (dep := dep) N).preimage hinj.injOn).subset fun a ha => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← weighted_value_map_domain, multiindex_map_domain_formula]
  exact ha

omit [DecidableEq ι] in
theorem finite_weighted_submodule (N : ℝ) : Module.Finite K (weighted_polynomial_space_1 p dep K 1 N) := by
  rw [weighted_polynomial_space_1, restrictSupport_eq_span]
  exact Module.Finite.span_of_finite K ((finite_weight_sublevel N).image _)

theorem finrank_eq_height_parameter_space (N : ℝ) :
    Module.finrank K (weighted_polynomial_space_1 p dep K 1 N) = Module.finrank K (height_parameter_space p dep K N) := by
  rw [relation_card_eq_witness_card]
  exact (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)).trans (Nat.card_coe_set_eq _)

theorem ker_eq_weight_filtration (π : Pol_101 K dep →ₗ[K] height_parameter_space p dep K N) (hlt : (weighted_polynomial_space_1 p dep K 1 N).map π = ⊤)
    (has_independent_restrictions : (weight_filtration_submodule_1 p dep K 1 N).map π = ⊥) : LinearMap.ker π = weight_filtration_submodule_1 p dep K 1 N := by
  classical
  have := finite_weighted_submodule (p := p) (dep := dep) (K := K) N
  have hle : weight_filtration_submodule_1 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 has_independent_restrictions
  have hinj : Function.Injective (π.domRestrict (weighted_polynomial_space_1 p dep K 1 N)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq_height_parameter_space N)).2 <|
      LinearMap.range_eq_top.1 (by rw [LinearMap.range_domRestrict, hlt])
  have hdis : weighted_polynomial_space_1 p dep K 1 N ⊓ LinearMap.ker π = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ =>
    congrArg Subtype.val (hinj (a₁ := ⟨φ, (Submodule.mem_inf.1 hφ).1⟩) (a₂ := 0)
      (by simpa using (Submodule.mem_inf.1 hφ).2))
  have htop : weight_filtration_submodule_1 p dep K 1 N ⊔ weighted_polynomial_space_1 p dep K 1 N = ⊤ := eq_top_iff.2 fun Q _ => by
    rw [Q.as_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases lt_or_ge (weighted_span_value p 1 a) N with ha | ha
    · exact Submodule.mem_sup_right (by simp [weighted_polynomial_space_1, ha])
    · exact Submodule.mem_sup_left (by simp [weight_filtration_submodule_1, ha])
  rw [← top_inf_eq (LinearMap.ker π), ← htop, sup_inf_assoc_of_le _ hle, hdis, sup_bot_eq]

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
