import P.BoundedLatticePairsOfMem_M14448

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve_1 TopologicalSpace
open scoped TensorProduct

namespace integer_integral_property
open IntermediateField

variable {E : Type} [Field E] [NumberField E] {C : SmoothCurve_1 E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {d : Derivation E C.field C.field} {t : C.field}

theorem bijective_smul_differential_pow (exists_map_of_projective_relations : NormalLevelSubgroup) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • exists_joint_modular_model E m (D E _ t) := by
  have hf : IsFunctionField_1 E C.field := (exists_map_of_projective_relations.differential_membership_iff E C).1
  have : FiniteDimensional E⟮t⟯ C.field := (exists_map_of_projective_relations.valuation_growth_of_transcendental E C.field hf.1).1 t ht
  exact (exists_map_of_projective_relations.powers E C.field hf.1 t m ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩).1

omit [NumberField E] in
theorem tensor_power_smul (m : ℕ) (c : C.field) (ω : Ω[C.field⁄E]) : exists_joint_modular_model E m (c • ω) = c ^ m • exists_joint_modular_model E m ω := by
  simpa [exists_joint_modular_model] using (PiTensorProduct.tprod C.field).map_smul_univ (fun _ : Fin m => c) fun _ => ω

theorem tangent_finrank_eq_trdeg_of_adjoin_eq_top (hI : Integral) (hM : IntegralProjectiveFamily C f i) {U : 𝒳.Opens} {y : 𝒳} (hy : y ∈ U) :
    genericPoint C.X ∈ i ⁻¹ᵁ U := by
  obtain ⟨_, e, hg, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
  change i (genericPoint C.X) ∈ U
  rw [hg]
  exact ((genericPoint_spec 𝒳).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩

theorem exists_chart_for_parameter_fiber (hP : FinitePadicDifferentialData) (hM : IntegralProjectiveFamily C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U δ} (h)
    (hU : AnalyticGroupCoordinatesAtOne f U δ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (exists_algebraically_closed_lift C i U h) ∧ ReducedFiberModel d B θ ∧ ∀ ϑ : Ω[C.field⁄E],
        (∀ a, D E C.field (exists_algebraically_closed_lift C i U h a) = exists_algebraically_closed_lift C i U h (δ a) • ϑ) ↔ ϑ = θ • D E _ t := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨B, θ, hB, hp, hθ⟩ := hP E (𝓞 E) C 𝒳 f i hM d hd U δ h hU
  refine ⟨B, θ, hB, hp, fun ϑ => ⟨fun theta_pos_1 => ?_, ?_⟩⟩
  · obtain ⟨z, hz, h_loc_8439, -⟩ := hp.gen ⊤ (fun _ => trivial) fun _ _ => trivial
    have hz' : z ∈ (B : Set C.field) := hz
    rw [hB] at hz'
    obtain ⟨a, rfl⟩ := hz'
    have h2 := theta_pos_1 a
    rw [hθ] at h_loc_8439
    rw [hD, hθ, mul_smul] at h2
    exact (smul_right_injective _ (left_ne_zero_of_mul h_loc_8439) h2).symm
  · rintro rfl a
    rw [hD, hθ, mul_smul]

theorem tangent_minor_polynomial (hP : FinitePadicDifferentialData) (hM : IntegralProjectiveFamily C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U h ϑ}
    (hU : relative_derivation_pair_condition C f i U h ϑ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (exists_algebraically_closed_lift C i U h) ∧ ReducedFiberModel d B θ ∧ ϑ = θ • D E _ t := by
  obtain ⟨δ, hδ, theta_pos_1⟩ := hU
  obtain ⟨B, θ, hB, hp, hθ⟩ := exists_chart_for_parameter_fiber hP hM h1 hD h hδ
  exact ⟨B, θ, hB, hp, (hθ ϑ).mp theta_pos_1⟩

theorem prime_ideal_of_principal_kernel (hI : Integral) (hP : FinitePadicDifferentialData) (hM : IntegralProjectiveFamily C f i) (h1 : d t = 1)
    (hD : ∀ u, D E _ u = d u • D E _ t) (y : 𝒳) : ∃ U h ϑ, y ∈ U ∧ relative_derivation_pair_condition C f i U h ϑ := by
  obtain ⟨U, δ, hy, hU⟩ := hM.nodes y
  obtain ⟨B, θ, -, -, hθ⟩ := exists_chart_for_parameter_fiber hP hM h1 hD (tangent_finrank_eq_trdeg_of_adjoin_eq_top hI hM hy) hU
  exact ⟨U, _, _, hy, δ, hU, (hθ _).mpr rfl⟩

theorem valuation_base_change_of_order_one (hP : FinitePadicDifferentialData) (hM : IntegralProjectiveFamily C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) (m : ℕ) (ω) :
    ω ∈ integral_differential_tensor_lattice C f i m ↔ ∀ U h ϑ, relative_derivation_pair_condition C f i U h ϑ → ∃ a, ω = exists_algebraically_closed_lift C i U h a • exists_joint_modular_model E m ϑ := by
  simp only [integral_differential_tensor_lattice, Submodule.mem_iInf]
  refine forall₄_congr fun U h ϑ hU => ⟨fun hω => ?_, ?_⟩
  · obtain ⟨B, θ, hB, -⟩ := tangent_minor_polynomial hP hM h1 hD hU
    induction hω using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨a, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [map_add, add_smul]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : exists_algebraically_closed_lift C i U h a ∈ (B : Set C.field) := hB ▸ ⟨a, rfl⟩
      have hc : c • exists_algebraically_closed_lift C i U h a ∈ (B : Set C.field) := B.smul_mem ha c
      rw [hB] at hc
      obtain ⟨b, hb⟩ := hc
      exact ⟨b, by rw [hb, smul_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩

theorem valuation_cover_of_finite_family (hP : FinitePadicDifferentialData) (hC : SeparatingFormFamily) (hM : IntegralProjectiveFamily C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t)
    (U : 𝒳 → 𝒳.Opens) (h : ∀ y, genericPoint C.X ∈ i ⁻¹ᵁ U y) (ϑ : 𝒳 → Ω[C.field⁄E]) (hy : ∀ y, y ∈ U y)
    (hU : ∀ y, relative_derivation_pair_condition C f i (U y) (h y) (ϑ y)) : ∃ (n : ℕ) (y : Fin n → 𝒳)
      (B : Fin n → Subalgebra (𝓞 E) C.field) (θ : Fin n → C.field), SmoothValuationAtlas d B θ ∧
        ∀ j, (B j : Set C.field) = .range (exists_algebraically_closed_lift C i _ (h (y j))) ∧ ϑ (y j) = θ j • D E _ t := by
  choose B θ hB hp hθ using fun y => tangent_minor_polynomial hP hM h1 hD (hU y)
  obtain ⟨n, y, hn⟩ := hC E (𝓞 E) C 𝒳 f i hM U hy
  refine ⟨n, y, fun j => B (y j), fun j => θ (y j), ⟨fun j => hp _, fun W hW => ?_⟩, fun j => ⟨hB _, hθ _⟩⟩
  obtain ⟨j, hj⟩ := hn W hW
  refine ⟨j, ?_⟩
  rw [hB]
  rintro _ ⟨a, rfl⟩
  exact hj _ a

theorem curve_derivation_estimate (exists_map_of_projective_relations : NormalLevelSubgroup) (hP : FinitePadicDifferentialData) (hC : SeparatingFormFamily) (hS : affine_chart_data) (hM : IntegralProjectiveFamily C f i)
    (ht : Transcendental E t) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {m : ℕ} (hm : 0 < m) (φ : C.field)
    (H : ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ relative_derivation_pair_condition C f i U h ϑ ∧
      φ • exists_joint_modular_model E m (D E _ t) = exists_algebraically_closed_lift C i U h a • exists_joint_modular_model E m ϑ) : φ ∈ dis_101 d m := by
  choose U h ϑ a hy hU ha using H
  obtain ⟨n, y, B, θ, hA, hB⟩ := valuation_cover_of_finite_family hP hC hM h1 hD U h ϑ hy hU
  refine (hS E C.field (exists_map_of_projective_relations.differential_membership_iff E C).1 d t m ht h1 hD hm φ).1 n B θ hA fun j => ?_
  have h2 := ha (y j)
  rw [(hB j).2, tensor_power_smul, smul_smul] at h2
  have h3 : φ = _ := (bijective_smul_differential_pow exists_map_of_projective_relations ht m).1 h2
  rw [h3, mul_div_cancel_right₀ _ (pow_ne_zero m (hA.1 j).ne)]
  change _ ∈ (B j : Set C.field)
  rw [(hB j).1]
  exact ⟨_, rfl⟩

end integer_integral_property

open integer_integral_property in
theorem integer_integral_property : number_field_place_condition_17 := by
  intro exists_map_of_projective_relations hI hP hC hS E _ _ C 𝒳 f i m hM hm d t ht h1 hD
  choose U h ϑ hy hU using prime_ideal_of_principal_kernel hI hP hM h1 hD
  obtain ⟨n, y, B, θ, hA, -⟩ := valuation_cover_of_finite_family hP hC hM h1 hD U h ϑ hy hU
  refine ⟨⟨n, B, θ, hA⟩, fun φ => ?_⟩
  rw [valuation_base_change_of_order_one hP hM h1 hD]
  constructor
  · intro H
    refine curve_derivation_estimate exists_map_of_projective_relations hP hC hS hM ht h1 hD hm φ fun y => ?_
    obtain ⟨a, ha⟩ := H _ _ _ (hU y)
    exact ⟨_, _, _, a, hy y, hU y, ha⟩
  · intro H U h ϑ hU
    obtain ⟨B, θ, hB, hp, rfl⟩ := tangent_minor_polynomial hP hM h1 hD hU
    have h2 : _ ∈ (B : Set C.field) := (hS E C.field (exists_map_of_projective_relations.differential_membership_iff E C).1 d t m ht h1 hD hm φ).2 B θ hp H
    rw [hB] at h2
    obtain ⟨a, ha⟩ := h2
    exact ⟨a, by rw [ha, tensor_power_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero m hp.ne)]⟩

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
