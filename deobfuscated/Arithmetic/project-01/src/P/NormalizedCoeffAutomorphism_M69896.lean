import P.SeparatedBasisData_M52151
import P.ExistsNonzeroRelationOfCardLt_M46185
import P.ExistsCommonFieldOfDefinition_M96542
import P.MemRangeOfFixedByAut_M50096

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

namespace IntermediateNumberField

section Kernel
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ)

def kernel (n : ℕ) : Subgroup Γ where
  carrier := {σ | ∀ y, n • y = 0 → X.action σ y = y}
  one_mem' y _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb y hy := by
    calc X.action (a * b) y = X.action a (X.action b y) := by rw [map_mul]; rfl
      _ = y := by rw [hb y hy, ha y hy]
  inv_mem' {a} ha y hy := by
    calc X.action a⁻¹ y = X.action a⁻¹ (X.action a y) := by rw [ha y hy]
      _ = X.action (a⁻¹ * a) y := by rw [map_mul]; rfl
      _ = y := by rw [inv_mul_cancel, map_one]; rfl

end Kernel

variable {K : Equ_100} {e : Alg_100 →+* ℂ}

def nor_100 (e : Alg_100 →+* ℂ) (H : Subgroup (Eff_100.bou_100 (e '' K))) : Equ_100 where
  carrier := {x | ∀ σ ∈ H, σ.1 (e x) = e x}
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := by rw [map_one, map_one]
  add_mem' {a b} ha hb σ hσ := by rw [map_add, map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := by rw [map_zero, map_zero]
  algebraMap_mem' q σ _ := by rw [eq_ratCast (algebraMap ℚ Alg_100) q, map_ratCast, map_ratCast]
  inv_mem' a ha σ hσ := by rw [map_inv₀, map_inv₀, ha σ hσ]

theorem mem_stabilizer_image_iff {S : Set Alg_100} {σ : RingAut ℂ} : σ ∈ Eff_100.bou_100 (e '' S) ↔ ∀ x ∈ S, σ (e x) = e x :=
  Set.forall_mem_image

theorem exists_invariant_representative {H : Subgroup (Eff_100.bou_100 (e '' K))} {N : Equ_100} (hKN : K ≤ N)
    (hN : ∀ σ : Eff_100.bou_100 (e '' K), (∀ x ∈ N, σ.1 (e x) = e x) → σ ∈ H) {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) :
    ∃ x ∈ N, e x = z := by
  obtain ⟨n, hn⟩ := mem_range_of_fixed_by_aut_1 1 (N.toSubfield.map e) (x := z) fun σ hσ => by
    have hσ' : ∀ x ∈ N, σ (e x) = e x := fun x hx => hσ _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
    exact hz ⟨σ, mem_stabilizer_image_iff.2 fun x hx => hσ' x (hKN hx)⟩ (hN _ hσ')
  rw [one_pow, pow_one] at hn
  obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hn
  exact ⟨x, hx, rfl⟩

theorem exists_descended_action (N : Equ_100) [Normal ℚ N] (σ : RingAut ℂ) : ∃ s : N ≃ₐ[ℚ] N, ∀ x : N, σ (e x) = e (s x) := by
  let : Algebra N ℂ := (e.comp (algebraMap N Alg_100)).toAlgebra
  have : IsScalarTower ℚ N ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, eq_ratCast (algebraMap ℚ ℂ), eq_ratCast (algebraMap ℚ N),
      map_ratCast, map_ratCast]
  let ϕ : Alg_100 →ₐ[ℚ] ℂ := ((σ : ℂ →+* ℂ).comp e).toRatAlgHom
  exact ⟨ϕ.restrictNormal' N, fun x => (ϕ.restrictNormal_commutes N x).symm⟩

theorem normalized_automorphism_action {H : Subgroup (Eff_100.bou_100 (e '' K))} {N : Equ_100} [Normal ℚ N] [FiniteDimensional ℚ N]
    (hN : ∀ τ : Eff_100.bou_100 (e '' K), (∀ x ∈ N, τ.1 (e x) = e x) → τ ∈ H) {σ : Eff_100.bou_100 (e '' K)}
    (hσ : ∀ x ∈ nor_100 e H, σ.1 (e x) = e x) : σ ∈ H := by
  let finite_feature_condition : Subgroup (N ≃ₐ[ℚ] N) :=
    { carrier := {s | ∃ τ ∈ H, ∀ x : N, τ.1 (e x) = e (s x)}
      one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩
        exact ⟨τ₁ * τ₂, H.mul_mem h₁ h₂, fun x => by
          change τ₁.1 (τ₂.1 (e x)) = e (s₁ (s₂ x))
          rw [e₂, e₁]⟩
      inv_mem' := by
        rintro s ⟨τ, h, h_loc_8968⟩
        refine ⟨τ⁻¹, H.inv_mem h, fun x => ?_⟩
        change τ.1.symm (e x) = e (s.symm x)
        rw [RingEquiv.symm_apply_eq, h_loc_8968, AlgEquiv.apply_symm_apply] }
  obtain ⟨s, hs⟩ := exists_descended_action (e := e) N σ.1
  have exists_finite_fixed_set (x : N) (hx : x ∈ IntermediateField.fixedField finite_feature_condition) : (x : Alg_100) ∈ nor_100 e H := fun τ hτ => by
    obtain ⟨t, ht⟩ := exists_descended_action (e := e) N τ.1
    rw [ht, (IntermediateField.mem_fixedField_iff _ _).1 hx t ⟨τ, hτ, ht⟩]
  have qua_113 : s ∈ finite_feature_condition := by
    rw [← IntermediateField.fixingSubgroup_fixedField finite_feature_condition, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    apply e.injective
    rw [← hs]
    exact hσ _ (exists_finite_fixed_set x hx)
  obtain ⟨τ, hτ, h_loc_8968⟩ := qua_113
  have hρ : τ⁻¹ * σ ∈ H := hN _ fun x hx => by
    change τ.1.symm (σ.1 (e x)) = e x
    rw [RingEquiv.symm_apply_eq]
    exact (hs ⟨x, hx⟩).trans (h_loc_8968 ⟨x, hx⟩).symm
  simpa using H.mul_mem hτ hρ

theorem finrank_span_le_of_generic_relations [NumberField K] {H : Subgroup (Eff_100.bou_100 (e '' K))} (H₀ : H.index ≠ 0) (hKL : K ≤ nor_100 e H)
    [FiniteDimensional ℚ (nor_100 e H)] : finrank ℚ (nor_100 e H) ≤ finrank ℚ K * H.index := by
  have : Finite (Eff_100.bou_100 (e '' K) ⧸ H) := Nat.finite_of_card_ne_zero H₀
  have : Countable (nor_100 e H) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  choose h_loc_16526 h_loc_13210 using fun φ : nor_100 e H →ₐ[ℚ] ℂ => exists_action_comp_embedding (e.comp (algebraMap (nor_100 e H) Alg_100)) (φ : _ →+* ℂ)
  choose h_loc_6927 h_loc_20373 using fun ψ : K →ₐ[ℚ] ℂ => exists_action_comp_embedding (e.comp (algebraMap K Alg_100)) (ψ : K →+* ℂ)
  let γ (φ : nor_100 e H →ₐ[ℚ] ℂ) : Eff_100.bou_100 (e '' K) :=
    ⟨(h_loc_6927 (φ.comp (IntermediateField.inclusion hKL)))⁻¹ * h_loc_16526 φ, mem_stabilizer_image_iff.2 fun x hx => by
      change (h_loc_6927 (φ.comp (IntermediateField.inclusion hKL))).symm (h_loc_16526 φ (e x)) = e x
      rw [RingEquiv.symm_apply_eq]
      exact (h_loc_13210 φ ⟨x, hKL hx⟩).trans (h_loc_20373 (φ.comp (IntermediateField.inclusion hKL)) ⟨x, hx⟩).symm⟩
  have inj : Function.Injective fun φ : nor_100 e H →ₐ[ℚ] ℂ =>
      (φ.comp (IntermediateField.inclusion hKL), (γ φ : Eff_100.bou_100 (e '' K) ⧸ H)) := by
    intro φ φ' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [QuotientGroup.eq] at h₂
    have e₁ : ((γ φ)⁻¹ * γ φ').1 = (h_loc_16526 φ)⁻¹ * h_loc_16526 φ' := by
      simp only [γ, Subgroup.coe_mul, Subgroup.coe_inv, h₁]
      group
    ext x
    have hx := x.2 _ h₂
    rw [e₁] at hx
    change (h_loc_16526 φ).symm (h_loc_16526 φ' (e x)) = e x at hx
    rw [RingEquiv.symm_apply_eq] at hx
    exact (h_loc_13210 φ x).symm.trans (hx.symm.trans (h_loc_13210 φ' x))
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K →ₐ[ℚ] ℂ), AlgHom.card,
    AlgHom.card] at c


section Theta
variable {g M : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g 1 Γ}

theorem kernel_fixes_ex (g₀ : g ≠ 0) (M₀ : M ≠ 0) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    σ.1 (ex (1 / M ^ 2)) = ex (1 / M ^ 2) := by
  have M₁ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  let u : Fin g → ℚ := (M : ℚ)⁻¹ • Pi.single i 1
  have exists_kernel_vector_or_bounded_multiplier (m : ℕ) (c : auxiliary_index_type (Fin g)) (h : m • c ∈ NondegenerateAdjointRepresentation (Fin g)) : m • c ∈ X.lattice := by
    simpa using X.exponent _ h
  have int (m : ℕ) (j : Fin g) : ∃ z : ℤ, m * (M : ℚ) * u j = z := by
    by_cases h : j = i
    · exact ⟨m, by simp [u, h, M₁]⟩
    · exact ⟨0, by simp [u, h]⟩
  have ha : M • ((u, 0) : auxiliary_index_type (Fin g)) ∈ X.lattice := exists_kernel_vector_or_bounded_multiplier _ _ (PolynomialSystems.pow_mul_mem_of_span_mul_le.2
    ⟨fun j => (int 1 j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩)
  have hb : M • ((0, u) : auxiliary_index_type (Fin g)) ∈ X.lattice := exists_kernel_vector_or_bounded_multiplier _ _ (PolynomialSystems.pow_mul_mem_of_span_mul_le.2
    ⟨fun _ => ⟨0, by simp⟩, fun j => (int 1 j).imp fun z hz => by simpa using hz⟩)
  have mv (c : auxiliary_index_type (Fin g)) (hc : M ^ 3 • c ∈ NondegenerateAdjointRepresentation (Fin g)) : TranslatedFrame (X.action σ) (2 * M) c c := by
    refine hσ _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    convert exists_kernel_vector_or_bounded_multiplier _ _ hc using 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    field_simp
  have hu (j : Fin g) : ∃ z : ℤ, ((M ^ 3 : ℕ) : ℚ) * u j = z := (int (M ^ 2) j).imp fun z hz => by
    rw [← hz]; push_cast; ring
  have p := ex_auxiliary_substitution_congr (X := X) (σ := σ) M₀ ha hb
    (mv _ (PolynomialSystems.pow_mul_mem_of_span_mul_le.2 ⟨fun j => (hu j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩))
    (mv _ (PolynomialSystems.pow_mul_mem_of_span_mul_le.2 ⟨fun _ => ⟨0, by simp⟩, fun j => (hu j).imp fun z hz => by simpa using hz⟩))
  have s : ((auxiliary_polynomial_substitution_1 ((u, 0) : auxiliary_index_type (Fin g)) (0, u) : ℚ) : ℂ) = 1 / M ^ 2 := by
    simp [auxiliary_polynomial_substitution_1, u, i]
    ring
  rwa [s] at p

theorem theta_coefficient_eigenvector (M₀ : M ≠ 0) (hM : Even M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    ∃ μ : ℂ, ∀ b, σ.1 (theta_coefficient M X.Ω b) = μ * theta_coefficient M X.Ω b := by
  obtain ⟨d, -, hd⟩ := even_torsion_translate_relation (X := X) (σ := σ) M₀ hM fun y hy => hσ y (by
    rwa [show 2 * (M ^ 2 * 1 ^ 2) ^ 2 = 2 * M ^ 4 by ring] at hy)
  refine ⟨d, fun b => ?_⟩
  obtain ⟨n, -, hn⟩ := hd _ (polarized_period_relations.torsion_slice_mem_lattice M₀ b) 0
  have h := hn 0 (by simp [TranslatedFrame])
  have e₀ : exists_torsion_scalar_translate X.Ω M (exists_coordinate_slice_degree_lt_three b) (chain_of_injective_reindexing 0) = theta_coefficient M X.Ω b := by
    rw [← polarized_period_relations.theta_eq_torsion_translate (X := X)]
    simp [theta_series_summand, chain_of_injective_reindexing, generic_point_eq_orbit_eval X.exi_130, trdeg_of_independent_coordinate_polynomials, theta_coefficient, ← Pi.zero_def, Prod.mk_zero_zero, sym_zero_1, AdjointGeneratingTriple.ex_zero_2]
  rw [← e₀]
  simpa using h

theorem kernel_theta_weight (hM : 4 ∣ M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) : X.weighted_witt_matrix_condition σ (theta_series_summand 4 X.Ω) := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨d, d₀, hd⟩ := even_torsion_translate_relation (X := X) (σ := σ) (r := 4) (by norm_num) ⟨2, rfl⟩
    fun y hy => hσ y (by rw [show 2 * (4 * m) ^ 4 = m ^ 4 * (2 * (4 ^ 2 * 1 ^ 2) ^ 2) by ring, mul_smul, hy, smul_zero])
  exact ⟨d, d₀, fun b => by rw [polarized_period_relations.theta_eq_torsion_translate (X := X)]; exact hd _ (polarized_period_relations.torsion_slice_mem_lattice (by norm_num) b)⟩

end Theta

end IntermediateNumberField

open IntermediateNumberField in
theorem derivation_constants_2 : arithmetic_geometry_condition_30 := by
  intro K _ e G M W G₀ M₀ hM hW
  set H := kernel W (2 * M ^ 4)
  obtain ⟨H₁, h_arg_7726, h_arg_10084, h_arg_11257⟩ := polarized_period_relations.exists_nonzero_relation_of_card_lt W (n := 2 * M ^ 4) (by positivity)
  have le₁ : H₁ ≤ H := fun σ hσ => h_arg_11257 σ hσ
  have H₀ : H.index ≠ 0 := ne_zero_of_dvd_ne_zero h_arg_7726 (Subgroup.index_dvd_of_le le₁)
  have bound : H.index ≤ integral_degree_bound_7 G 1 M := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero h_arg_7726) (Subgroup.index_dvd_of_le le₁)).trans (h_arg_10084.trans_eq ?_)
    unfold integral_degree_bound_7
    congr 3
    ring
  obtain ⟨Z, int_109⟩ := hW (2 * M ^ 4) (by positivity)
  let F : Equ_100 := K ⊔ IntermediateField.adjoin ℚ (Z : Set Alg_100)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Z : Set Alg_100)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  let N : Equ_100 := IntermediateField.normalClosure ℚ F Alg_100
  have adjoint_lie_word_functional : F ≤ N := IntermediateField.le_normalClosure F
  have ring_filtration_prime_polynomial_condition : K ≤ N := le_sup_left.trans adjoint_lie_word_functional
  have hN (σ : Eff_100.bou_100 (e '' K)) (hσ : ∀ x ∈ N, σ.1 (e x) = e x) : σ ∈ H :=
    int_109 σ fun z hz => hσ z (adjoint_lie_word_functional (le_sup_right (a := K) (IntermediateField.subset_adjoin ℚ _ hz)))
  set L := nor_100 e H
  have FiniteEnumeration_3 : K ≤ L := fun x hx σ _ => mem_stabilizer_image_iff.1 σ.2 x hx
  have ideal_polynomial_condition : L ≤ N := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := exists_invariant_representative ring_filtration_prime_polynomial_condition hN (z := e x) hx
    exact e.injective hyx ▸ hy
  have : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion ideal_polynomial_condition).toLinearMap (IntermediateField.inclusion ideal_polynomial_condition).injective
  have : NumberField L := {}
  have aut_fixes_algebra_map {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) : z ∈ (e.comp (algebraMap L Alg_100)).range := by
    obtain ⟨x, -, rfl⟩ := exists_invariant_representative ring_filtration_prime_polynomial_condition hN hz
    exact ⟨⟨x, hz⟩, rfl⟩
  obtain ⟨ζ, hζ⟩ := aut_fixes_algebra_map fun σ hσ => kernel_fixes_ex G₀ M₀ hσ
  have hM₂ : Even M := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hM)
  obtain ⟨y, hy⟩ := operator_matrix_transport_and_adjoint.exists_etale_presentation_of_eigenvector (H.map (Eff_100.bou_100 (e '' K)).subtype) (e.comp (algebraMap L Alg_100))
    (fun z hz => aut_fixes_algebra_map fun σ hσ => hz _ (Subgroup.mem_map_of_mem _ hσ)) (theta_coefficient M W.Ω) fun σ hσ => by
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ
      exact theta_coefficient_eigenvector M₀ hM₂ hτ
  refine ⟨L, ‹_›, ⟨W.Ω, e.comp (algebraMap L Alg_100), y, W.exi_130, ⟨ζ, hζ⟩, hy⟩, FiniteEnumeration_3,
    (finrank_span_le_of_generic_relations H₀ FiniteEnumeration_3).trans (Nat.mul_le_mul_left _ bound), rfl, rfl, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact kernel_theta_weight hM (normalized_automorphism_action hN (mem_stabilizer_image_iff.1 hσ))
  · exact mem_stabilizer_image_iff.2 fun x hx => hx σ hσ


end NumberFieldEmbeddings_1.RelativeForm_1
