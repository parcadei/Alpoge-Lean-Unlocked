import P.RationalBoxApproximation_M64158
set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.prime_valuation_condition_2
open Matrix SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev ψ : upper_half_plane_relation g ℚ →+* upper_half_plane_relation g ℝ := (Rat.castHom ℝ).mapMatrix
theorem representation_injective : Function.Injective (ψ (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
theorem map_algebraic_smul (q : ℚ) (a : upper_half_plane_relation g ℚ) : ψ (q • a) = q • ψ a := by ext i j; simp [Rat.smul_def]

theorem algebraic_adjoin_of_dimension_gap {𝔥 : Lie g} {u v : upper_half_plane_relation g ℝ} (u1 : u * v = 1) (h : NormalizedWeightCoordinates 𝔥 u) (h' : NormalizedWeightCoordinates 𝔥 v) :
    ∃ φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥, ∀ A : 𝔥, u * ψ A.1 * v = ψ (φ A).1 := by
  have mem_subfield_of_algebraic_sequence := mul_eq_one_comm.1 u1
  choose B hB e using fun A : 𝔥 => h A.1 A.2
  have e' : ∀ A, ψ (B A) = u * ψ A.1 * v := fun A => by rw [show u * ψ A.1 = ψ (B A) * u from e A, mul_assoc, u1, mul_one]
  let f : 𝔥 →ₗ⁅ℚ⁆ 𝔥 :=
    { toFun := fun A => ⟨B A, hB A⟩
      map_add' := fun a b => Subtype.ext (representation_injective (by
        change ψ (B (a + b)) = ψ (B a + B b)
        rw [map_add, e', e', e', ← add_mul, ← mul_add, ← map_add]; rfl))
      map_smul' := fun q a => Subtype.ext (representation_injective (by
        change ψ (B (q • a)) = ψ (q • B a)
        rw [map_algebraic_smul, e', e', ← smul_mul_assoc, ← mul_smul_comm, ← map_algebraic_smul]; rfl))
      map_lie' := fun {a b} => Subtype.ext (representation_injective (by
        change ψ (B ⁅a, b⁆) = ψ (B a * B b - B b * B a)
        rw [e', show (⁅a, b⁆ : 𝔥).1 = a.1 * b.1 - b.1 * a.1 from rfl, map_sub, map_sub, map_mul, map_mul, map_mul,
          map_mul, e', e']
        linear_combination (norm := noncomm_ring) u * ψ b.1 * mem_subfield_of_algebraic_sequence * ψ a.1 * v - u * ψ a.1 * mem_subfield_of_algebraic_sequence * ψ b.1 * v)) }
  refine ⟨LieEquiv.ofBijective f ⟨fun a b hab => Subtype.ext (representation_injective ?_), fun a => ?_⟩, fun A => (e' A).symm⟩
  · have : u * ψ a.1 * v = u * ψ b.1 * v := (e' a).symm.trans ((congrArg (fun x : 𝔥 => ψ x.1) hab).trans (e' b))
    linear_combination (norm := noncomm_ring) v * this * u - mem_subfield_of_algebraic_sequence * (ψ a.1 - ψ b.1) * (v * u) - (ψ a.1 - ψ b.1) * mem_subfield_of_algebraic_sequence
  · obtain ⟨b, hb, e⟩ := h' a.1 a.2
    refine ⟨⟨b, hb⟩, Subtype.ext (representation_injective ((e' _).trans ?_))⟩
    rw [mul_assoc, ← show v * ψ a.1 = ψ b * v from e, ← mul_assoc, u1, one_mul]

theorem statement_proved_2 (l1 : coefficientNorm_1) : matrix_norm_condition_4 := by
  classical
  rintro act h_arg_10983 g 𝔥 Γ commuting_matrix_polynomial_relation eva_108 hn ⟨F, hF⟩ ⟨N₀, is_compatible_lie_extension, hN⟩
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := act g
  have h_loc_3463 : ∀ τ ∈ exi_130 g, ∀ A, is_compatible_complex_structure_1 τ A ↔ A = complex_of_rooted_direction_system τ := fun τ hτ => ((l1 g).1 τ hτ).2.2.2.2
  have m768693 : ∀ u : Γ, u.1.1 * u⁻¹.1.1 = 1 := fun u => congrArg (fun x : Γ => x.1.1) (mul_inv_cancel u)
  have rat : ∀ u : Γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (θ : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ), (∀ A : 𝔥, θ (ψ A.1) = ψ (φ A).1) ∧
      ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ∀ Y, is_compatible_complex_structure_1 τ Y → is_compatible_complex_structure_1 (siegel_transform_1 u.1.1 τ) (θ Y) := fun u => by
    obtain ⟨φ, hφ⟩ := algebraic_adjoin_of_dimension_gap (m768693 u) (hn _ u.2) (hn _ u⁻¹.2)
    refine ⟨φ, LinearMap.mulLeftRight ℝ (u.1.1, u⁻¹.1.1), hφ, fun τ hτ Y hY => ?_⟩
    obtain ⟨evr_100, blm_100, -⟩ := (le_one_sub_inv_mul _ u.1.2).2.2 τ hτ.1
    rw [h_loc_3463 _ evr_100, blm_100, (h_loc_3463 τ hτ.1 Y).1 hY, inv_eq_right_inv (m768693 u)]
    rfl
  let ι : GermExpressionBound g →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨graph_coordinates δ, a2 δ⟩) fun _ _ =>
    Subtype.ext (Matrix.map_mul (f := Int.castRingHom ℝ))
  let H : Subgroup Γ := ι.range.comap Γ.subtype
  have hH : ∀ (u : Γ) (δ : GermExpressionBound g), u.1.1 = graph_coordinates δ → u ∈ H := fun u δ e => ⟨δ, Subtype.ext e.symm⟩
  have rep : ∀ (u : Γ) (δ : GermExpressionBound g), u.1.1 = graph_coordinates δ →
      SubmoduleLimitModel 𝔥 (fun u : Γ => siegel_transform_1 u.1.1) (fun u τ => (witt_lift_upper_half_plane_transform u.1.1 τ).det) 1 u δ := fun u δ e τ _ => by
    dsimp only
    rw [e, (a1 δ τ).1, (a1 δ τ).2, pow_one]
    exact ⟨rfl, rfl⟩
  haveI : Finite (Γ ⧸ H) := Finite.of_surjective (fun v : F => ((v.1⁻¹ : Γ) : Γ ⧸ H)) fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, wed_100, δ, e⟩ := hF u⁻¹
    exact ⟨⟨v, wed_100⟩, (QuotientGroup.eq.2 (hH _ δ e)).symm⟩
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨τ₀, t1, Y, t2, matrix_submodule_bound_combined⟩ := id eva_108
  choose n n0 hc using fun v : Γ => h_arg_10983 g 𝔥 τ₀ ⟨t1, commuting_matrix_polynomial_relation, (h_loc_3463 τ₀ t1 Y).1 matrix_submodule_bound_combined ▸ t2⟩ v.1.1 v.1.2 (hn _ v.2)
  refine ⟨commuting_matrix_polynomial_relation, eva_108, one_pos, fun τ hτ => ⟨a3 τ, fun γ => ⟨⟨((le_one_sub_inv_mul _ γ.1.2).2.2 τ hτ.1).1, ?_⟩, fun δ => ?_⟩⟩,
    fun γ => ⟨(le_one_sub_inv_mul _ γ.1.2).1.mono fun _ h => h.1, fun p q => ((le_one_sub_inv_mul _ γ.1.2).2.1 p q).mono fun _ h => h.1⟩, rat,
    fun γ τ hτ => ?_, H.normalCore, N₀ * ∏ v ∈ F, n v, inferInstance, inferInstance,
    mul_pos is_compatible_lie_extension (Finset.prod_pos fun v _ => n0 v), fun γ hγ => ?_, fun δ hδ h_le_1979 => ?_⟩
  · obtain ⟨φ, θ, h1, h2⟩ := rat γ
    obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := hτ.2
    refine ⟨θ Y, (Submodule.span_le (p := (derivation_residue_set 𝔥).comap θ)).2 ?_ mixed_anticommutator_eq_scaled_delta, h2 τ hτ Y y2⟩
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.subset_span ⟨_, (φ ⟨A, hA⟩).2, (h1 ⟨A, hA⟩).symm⟩
  · obtain ⟨evr_100, blm_100⟩ := ((le_one_sub_inv_mul _ γ.1.2).2.2 τ hτ.1).2.2.2 _ δ.1.2
    exact ⟨evr_100, (congrArg det blm_100).trans (det_mul _ _)⟩
  · rw [pow_one, pow_one]
    exact ((le_one_sub_inv_mul _ γ.1.2).2.2 τ hτ.1).2.2.1
  · obtain ⟨δ, e⟩ := H.normalCore_le hγ
    exact ⟨δ, rep γ δ (congrArg Subtype.val e).symm⟩
  · obtain ⟨γ, e⟩ := hN δ (fun p q => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (hδ p q)) h_le_1979
    refine ⟨γ, fun b => ?_, rep γ δ e⟩
    obtain ⟨v, wed_100, ε, e1⟩ := hF b
    obtain ⟨δ', e2⟩ := hc v δ (fun p q => (Int.natCast_dvd_natCast.2
      ((Finset.dvd_prod_of_mem n wed_100).mul_left _)).trans (hδ p q)) h_le_1979
    have m1 := hH _ ε e1
    have dot_product_singleton_words := hH (v * γ * v⁻¹) δ' (by
      change v.1.1 * γ.1.1 * v⁻¹.1.1 = _
      rw [show γ.1.1 = graph_coordinates δ from e, e2, mul_assoc, m768693, mul_one])
    convert H.mul_mem (H.mul_mem m1 dot_product_singleton_words) (H.inv_mem m1) using 1
    group
end differential_continuity_condition.prime_valuation_condition_2
