import P.FinitePolynomialSystemEstimate_M23736
import P.StableUnderBaseChangedEndomorphism_M02850

noncomputable section
namespace w_arith.AbelianHeights_1.WeierstrassModelHeights
open NumberField Neron_1 Module w_arith.AbelianHeights_1.Dual intermediate_field_valuation_condition_39 w_arith.NatBounds w_arith.NatBounds.NaturalBounds w_arith.NatBounds.RingArithmetic

theorem model_height_estimate {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField L] {A : AbelianVariety_1 L} {g : ℕ}
    (hg : A.dim = g) (m : AffineFunctionFieldModel L A.coordinate_field_of_two_families g) (hm : m.Regular_1) {𝒢 𝒩 : SmoothSeparatedModel A (𝓞 L)}
    (h : smooth_model_condition_1 𝒢) (hN : 𝒩.lang_silverman_conjecture ∨ 𝒩 = 𝒢) (H : ℝ) :
    model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form L A.coordinate_field_of_two_families)) H ↔ affine_model_height_bound m H := by
  subst hg
  obtain hN | rfl := hN
  swap
  · exact lang_silverman_bound L A m 𝒩 hm (.inl h) H
  obtain ⟨F, _, _, ψ, hψ, local_orbit_comparison, bound⟩ := exists_compatible_model_field_map L A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 L)) (𝓞 L) := IsLocalization.self bot_le
  obtain ⟨B, -⟩ := prime_abs_value_condition.exists_basis_of_algebraic_adjoin _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have rank : finrank A.coordinate_field_of_two_families Ω[A.coordinate_field_of_two_families⁄L] = A.dim := by
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  rw [ArithmeticEstimates.exists_scalar_transform_of_homogeneous L (𝓞 L) ⊥ A 𝒩 (.inl hN) _ rank]
  have ne := valuation_number_field L _ F _ ψ hψ _ m local_orbit_comparison
  refine ⟨number_field_ideal_estimate_holds_1 _ L _ m _ H (dual_has_class_group_bound L _ F _ ψ hψ _ m local_orbit_comparison) ne subset_rfl, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers_1 L (𝓞 L) (m.base_change_volume_form L A.coordinate_field_of_two_families)
      zero_mem' := fun _ _ _ => by rw [map_zero, zero_smul]; exact dedekind_ideal_estimate.regular_on_zero _
      add_mem' := fun ha hb O s r => by
        rw [map_add, add_smul]; exact dedekind_ideal_estimate.regular_on_add (ha O s r) (hb O s r)
      smul_mem' := fun r c hc O s hR => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact dedekind_ideal_estimate.regular_on_smul (fun _ hx _ hy => O.mul_mem hx hy) (hR r) (hc O s hR) }
  refine valuation_dedekind L _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ne)
    (fun c hc => bound 𝒢 (.inl h) c fun z => ?_) st
  obtain ⟨O, hO, e, hR⟩ := dedekind_ideal_condition_holds_1 L (𝓞 L) ⊥ A 𝒢 z
  rw [e]
  exact regular_on_of_regular_at_smooth_places L _ _ O _ rank hO fun O' h_loc_12522 le => hc O' h_loc_12522 fun r => le (hR r)

theorem affine_height_conjecture_of_height_conjecture (q : height_conjecture) : affine_height_conjecture := by
  intro K L _ _ A m b A' _ hm hC 𝒢 𝒩 hG hN
  let _ : Algebra K L := b.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨-, m₀, hm₀, -⟩ := height_bound_conjecture_holds L A'
  obtain ⟨F, _, _, ψ, hψ, -⟩ := exists_compatible_model_field_map L A' m₀ hm₀
  set φ := algebraMap A.coordinate_field_of_two_families A'.coordinate_field_of_two_families with hφ
  have low := dual_integral_subgroup_condition K _ F _ _ (equivariant_family_dedekind_ideal_bound.compositum_comp hC hψ) _ m.coeff fun j => m.coord j
  have high := dual_integral_subgroup_condition L _ F _ ψ hψ _ (φ m.coeff) fun j => φ (m.coord j)
  obtain ⟨augmented_witt_coordinate, h_loc_19056⟩ := (dual_additive_lattice_condition K _ _).1 m
  have bL := high.1.2 (low.1.1 augmented_witt_coordinate)
  have c₀ : (m.coeff : A.coordinate_field_of_two_families) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have c₁ := (map_ne_zero φ).2 c₀
  obtain ⟨m', hf, hx⟩ := ((dual_additive_lattice_condition L _ _).2 _ _ bL c₁).1
  have hs (s : L →+* ℂ) : m'.archimedean_contribution s = m.archimedean_contribution (s.comp b) := by
    let _ := s.toAlgebra
    obtain ⟨σ, e⟩ : ∃ σ : AlgebraicClosure ℚ →+* ℂ, σ.comp (algebraMap L _) = s :=
      ⟨_, (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[L] ℂ).comp_algebraMap⟩
    rw [← h_loc_19056, ← ((dual_additive_lattice_condition L _ _).1 m').2, hf, funext hx, ← e]
    exact (high.2 bL c₁ σ).symm.trans (low.2 augmented_witt_coordinate c₀ σ)
  have form (L' E : Type) [Field L'] [Field E] [Algebra L' E] [Algebra A.coordinate_field_of_two_families E] [Algebra A'.coordinate_field_of_two_families E]
      (h : ∀ x, algebraMap _ E (φ x) = algebraMap _ E x) : m'.base_change_volume_form L' E = m.base_change_volume_form L' E := by
    simp only [AffineFunctionFieldModel.base_change_volume_form, hf, hx, h]
  have deg (L' : Type) [Field L'] [NumberField L'] (s : Set L') (H : ℝ) : model_height_condition m' s H ↔ model_height_condition m s H := by
    unfold model_height_condition
    simp only [hs]
    rw [← equivariant_family_dedekind_ideal_bound.embedding_average_eq (L := L) fun t => Real.log (m.archimedean_contribution t).toReal / 2]
    rfl
  have dim : A'.dim = A.dim := by simpa using m₀.isTranscendenceBasis.cardinalMk_eq m'.isTranscendenceBasis
  have key (H : ℝ) : model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form L A'.coordinate_field_of_two_families)) H ↔ affine_model_height_bound m H := by
    rw [← deg, ← form L _ fun _ => rfl, model_height_estimate dim m' (fun s => hs s ▸ hm _) (q L A' 𝒢 hG) hN]
    refine ⟨(dedekind_log_bound_1 _ K L _ _ φ m m' hC hx hf hs).2 H, fun ⟨L₁, _, _, a, h⟩ => ?_⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := equivariant_family_dedekind_ideal_bound.exists_common_number_field_extension (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, fun L' E _ _ _ _ _ c hc => ?_⟩
    let _ : Algebra A.coordinate_field_of_two_families E := ((algebraMap A'.coordinate_field_of_two_families E).comp φ).toAlgebra
    have := equivariant_family_dedekind_ideal_bound.compositum_comp hC hc
    rw [RingHom.comp_assoc, show i.comp b = _ from hi, ← RingHom.comp_assoc] at this
    exact (deg _ _ _).2 (form L' E (fun _ => rfl) ▸ h L' E (c.comp i₁) this)
  obtain ⟨S, hS⟩ := (height_bound_conjecture_holds K A).1
  obtain ⟨I, I₀, hI, -⟩ := (key _).2 (arithmetic_bound_condition_ackermann 0 K A S hS m hm)
  have ici : ∃ d, ∀ H, model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form L A'.coordinate_field_of_two_families)) H ↔ d ≤ H :=
    ⟨_, fun H => ⟨fun ⟨_, _, e, h⟩ => SetLike.coe_injective (e.trans hI.symm) ▸ h, fun h => ⟨I, I₀, hI, h⟩⟩⟩
  obtain ⟨d, hd⟩ := ici
  have : function_field_height m = d := (congrArg sInf (Set.ext fun H => (key H).symm.trans (hd H))).trans csInf_Ici
  exact this ▸ hd

theorem ackermann_dedekind_bound : height_conjecture_bound fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm =>
  have h := arithmetic_bound_condition_ackermann n K A S hS m hm
  have analytic_matrix_criterion_1 : IsGLB (absolute_value_extension_estimate m) _ := isGLB_csInf ⟨_, h⟩ ((field_descent K A m hm).imp fun _ h => h.2)
  ⟨analytic_matrix_criterion_1, analytic_matrix_criterion_1.1 h⟩

end w_arith.AbelianHeights_1.WeierstrassModelHeights
