module
public import P.TorsionCongruenceTransport_M91382
public import P.RootRelationSubgroupCyclic_M06348
public import P.ScalarOfCommutingWithConjugateSquares_M46269
public import P.GaloisCompatibilityOfCurveMap_M94491
public import P.GaloisCompatibilityOfCurveMap_M22607
public import P.MemRangeOfFixedAutomorphisms_M41587
public import P.EmbeddingMemAlgebraicClosure_M63585
public import P.ExistsPointHomOfLatticeMap_M77296

@[expose] public section

namespace Corollaries_1

open scoped MatrixGroups

section Helpers

variable {W W' : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} {e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point}

private lemma torsion_map_matrix_eq (lie_bracket_eq_zero_of_ne : torsion_basis_condition W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ v, f (e v) = e' (M.mulVec v)) : torsion_map_matrix e e' f = M := by
  ext i j
  have := congrFun (lie_bracket_eq_zero_of_ne.1 ((torsion_map_matrix_apply (e₁ := e) lie_bracket_eq_zero_of_ne f (Pi.single j 1)).trans (h _))) i
  simpa [Matrix.mulVec_single] using this

private lemma torsion_map_matrix_neg (lie_bracket_eq_zero_of_ne : torsion_basis_condition W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) :
    torsion_map_matrix e e' (-f) = -torsion_map_matrix e e' f := by
  refine torsion_map_matrix_eq lie_bracket_eq_zero_of_ne _ _ fun v ↦ ?_
  rw [Matrix.neg_mulVec, map_neg, torsion_map_matrix_apply lie_bracket_eq_zero_of_ne, AddMonoidHom.neg_apply]

end Helpers

theorem torsion_comparison_of_congruence (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_loc_5479 : W₂.Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) (hcong : embedded_tuple_valuation_approximation W₁ W₂ p) (σ : F →+* ℂ)
    {L₁ L₂ : PeriodPair} (hL₁ : is_period_pair (W₁.map σ) L₁) (hL₂ : is_period_pair (W₂.map σ) L₂)
    {α : ℂ} (hα : α ∈ root_relation_subgroup L₁ L₂) (hα0 : α ≠ 0) (commute_adjoin_of_commute_pow : complex_curve_condition W₁ σ)
    (h_loc_15676 : mod_prime_surjectivity W₁ p) : weierstrass_curve_relation W₁ W₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨β₀, hβ₀, h_arg_8225, hgen⟩ := root_relation_subgroup_cyclic (commute_adjoin_of_commute_pow L₁ hL₁) hα hα0
  have hfix : ∀ (W : WeierstrassCurve F) (τ : ℂ ≃+* ℂ), (τ : ℂ →+* ℂ).comp σ = σ →
      (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W τ hτ ↦ by
    rw [WeierstrassCurve.map_map, hτ]
  have h_loc_25190 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ ∨ τ β₀ = -β₀ := by
    intro τ hτ
    have hτ' : ((τ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
      ext x
      have := RingHom.congr_fun hτ x
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this ⊢
      rw [RingEquiv.symm_apply_eq]
      exact this.symm
    obtain ⟨m, hm⟩ := hgen (τ β₀)
      (lattice_map_galois_stable τ hF (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ hβ₀)
    obtain ⟨m', hm'⟩ := hgen (τ.symm β₀)
      (lattice_map_galois_stable τ.symm hF (hfix W₁ τ.symm hτ') (hfix W₂ τ.symm hτ') hL₁ hL₂ hβ₀)
    have e := congrArg τ.symm hm
    rw [RingEquiv.symm_apply_apply, map_mul, map_intCast, hm'] at e
    have h1 : ((m * m' : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h_arg_8225 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * m' = 1) with rfl | rfl
    · left
      simpa using hm
    · right
      simpa using hm
  obtain ⟨e₁, e₂, he₁, he₂, hcon⟩ := exists_torsion_bases hU hF W₁ W₂ hΔ₁ h_loc_5479 σ hp hcong
  obtain ⟨Ψ, hΨ⟩ := exists_point_hom_of_lattice_map hF hL₁ hL₂ hβ₀
  have hu0 : torsion_map_matrix e₁ e₂ Ψ ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hgen _ ((vanishes_on_basis_iff_period_ratio hF hL₁ hL₂ he₁ hΨ).1
      ((torsion_matrix_eq_zero_iff he₂ Ψ).1 h0))
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e : β₀ = (n * p) * β₀ := by
      rw [show (n : ℂ) * p * β₀ = n * β₀ * p by ring, ← hn, div_mul_cancel₀ _ hp0]
    have h1 : (((p : ℤ) * n : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h_arg_8225 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : (p : ℤ) * n = 1) with h | h
      <;> omega
  have hrel : ∀ (τ : ℂ ≃+* ℂ) (hτ : (τ : ℂ →+* ℂ).comp σ = σ),
      (τ β₀ = β₀ → torsion_map_matrix e₁ e₂ Ψ * torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          torsion_map_matrix e₁ e₂ Ψ) ∧
      (τ β₀ = -β₀ → -torsion_map_matrix e₁ e₂ Ψ * torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          torsion_map_matrix e₁ e₂ Ψ) := by
    intro τ hτ
    have h_loc_13229 := hcon τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hτ
    constructor
    · intro h
      have h_loc_20096 : ∀ z, Ψ (weierstrass_uniformization_point (W₁.map σ) L₁ z) = weierstrass_uniformization_point (W₂.map σ) L₂ (τ β₀ * z) :=
        fun z ↦ by rw [h]; exact hΨ z
      exact torsion_congruence_transport hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ h_loc_13229 hβ₀ hΨ h_loc_20096
    · intro h
      have h_loc_20096 : ∀ z, (-Ψ) (weierstrass_uniformization_point (W₁.map σ) L₁ z) =
          weierstrass_uniformization_point (W₂.map σ) L₂ (τ β₀ * z) := fun z ↦ by
        rw [h, AddMonoidHom.neg_apply, hΨ, neg_mul]
        exact (map_neg (uniformization_hom hF hL₂) (β₀ * z)).symm
      have := torsion_congruence_transport hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ h_loc_13229 hβ₀ hΨ h_loc_20096
      rwa [torsion_map_matrix_neg he₂] at this
  obtain ⟨e, he, h_arg_1181⟩ := exists_torsion_basis_of_surjectivity hU hF W₁ hΔ₁ σ hp h_loc_15676
  have hQP :
      torsion_map_matrix e₁ e (AddMonoidHom.id _) * torsion_map_matrix e e₁ (AddMonoidHom.id _) = 1 := by
    rw [← torsion_matrix_comp he₁ he]
    exact torsion_map_matrix_eq he _ 1 fun v ↦ by simp
  have hcomm : ∀ g : SL(2, ZMod p), Commute (torsion_map_matrix e₁ e₂ Ψ)
      ((torsion_map_matrix e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        torsion_map_matrix e₁ e (AddMonoidHom.id _)) ^ 2) := by
    intro g
    obtain ⟨τ, tau_le, h_loc_21455, hact⟩ := h_arg_1181 g
    have hR : torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) (hfix W₁ τ h_loc_21455)) =
        torsion_map_matrix e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          torsion_map_matrix e₁ e (AddMonoidHom.id _) := by
      have h1 : map_affine_points_1 (τ : ℂ →+* ℂ) (hfix W₁ τ h_loc_21455) = (AddMonoidHom.id _).comp
          ((map_affine_points_1 (τ : ℂ →+* ℂ) tau_le).comp (AddMonoidHom.id _)) := rfl
      rw [h1, torsion_matrix_comp he he₁, torsion_matrix_comp he he,
        torsion_map_matrix_eq he _ _ hact, Matrix.mul_assoc]
    rw [← hR]
    set R := torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) (hfix W₁ τ h_loc_21455))
    set u := torsion_map_matrix e₁ e₂ Ψ
    change u * R ^ 2 = R ^ 2 * u
    rcases h_loc_25190 τ h_loc_21455 with h | h
    · have h' := (hrel τ h_loc_21455).1 h
      rw [sq, ← mul_assoc, h', mul_assoc, h', mul_assoc]
    · have h' : u * R = -(R * u) := by rw [← (hrel τ h_loc_21455).2 h, neg_mul, neg_neg]
      calc u * R ^ 2 = u * R * R := by rw [sq, mul_assoc]
        _ = -(R * u) * R := by rw [h']
        _ = -(R * (u * R)) := by rw [neg_mul, mul_assoc]
        _ = -(R * -(R * u)) := by rw [h']
        _ = R ^ 2 * u := by rw [mul_neg, neg_neg, sq, mul_assoc]
  obtain ⟨c, hc⟩ := scalar_of_commuting_with_conjugate_squares hp2 hQP hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hc, zero_smul])
  have h_le_6587 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos hd
    omega
  have h_loc_4722 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ := by
    intro τ hτ
    rcases h_loc_25190 τ hτ with h | h
    · exact h
    exfalso
    have h2 := (hrel τ hτ).2 h
    set R := torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ))
    rw [hc, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h2
    have h_loc_3341 : (2 * c) • R = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    have hlo_118 : R = 0 := (smul_eq_zero.1 h_loc_3341).resolve_left (mul_ne_zero h_le_6587 hc0)
    have exists_det_difference_representation := (torsion_matrix_eq_zero_iff he₁ _).1 hlo_118 (Pi.single 0 1)
    have exists_ad_nilpotent_eigenvector_of_row_pairings : e₁ (Pi.single 0 1) = e₁ 0 := by
      rw [map_zero]
      exact map_affine_points_injective (τ : ℂ →+* ℂ) (hfix W₁ τ hτ) (by rw [exists_det_difference_representation, map_zero])
    have := congrFun (he₁.1 exists_ad_nilpotent_eigenvector_of_row_pairings) 0
    simp at this
  have halg := parameter_algebraicity_of_szpiro hU hF F W₁ W₂ σ β₀ hΔ₁ h_loc_5479 ⟨L₁, L₂, hL₁, hL₂, hβ₀⟩
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (mem_range_of_fixed_automorphisms σ halg h_loc_4722)
  refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, ?_⟩
  · rintro rfl
    exact h_arg_8225 (by rw [← ha, map_zero])
  · rw [ha]
    exact hβ₀

end Corollaries_1
