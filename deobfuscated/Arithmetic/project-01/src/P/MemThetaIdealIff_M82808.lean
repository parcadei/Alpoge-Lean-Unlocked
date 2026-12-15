module
public import P.NumberFieldDifferentialCondition_M52630

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem mem_theta_ideal_iff {g : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (Der_100 g M) L) :
    P ∈ period_relation_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => the_102 M τ z c) P = 0 := by
  unfold period_relation_ideal
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := by
    ext a; rfl
  rw [hc] at h
  simp only [coe_eval₂Hom, Pi.zero_apply]
  exact iff_of_eq (congrArg (fun x => x = 0) h)

private theorem eval_scaled_permutation {g M : ℕ} (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (P : MvPolynomial (Der_100 g M) ℂ)
    (v : Der_100 g M → ℂ) :
    eval v (aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval (fun c' => (ε (σ.symm c'))⁻¹ * v (σ.symm c')) P := by
  rw [aeval_def, algebraMap_eq]
  show eval v (eval₂ C _ P) = _
  rw [show eval v (eval₂ C (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval₂ ((eval v).comp C) ((eval v) ∘ fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P from
    MvPolynomial.eval₂_comp_left _ _ _ _]
  have hc : (eval v).comp C = RingHom.id ℂ := by ext a; simp
  rw [hc]
  congr 1
  funext c'
  simp

theorem polynomial_transformation_criterion_1 : coordinate_derivation_of_period_compatibility := by
  intro g M L _ i s φ τ τ' σ ε hε h_loc_2392 h_loc_20176 hiff hclosed F _ _ ρ hcone p hp exists_det_difference_representation
  set p' : Der_100 g M → ℂ := fun c' => p (σ.symm c') / ε (σ.symm c') with h_arg_8972
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    funext c
    have := congrFun h0 (σ c)
    simp only [h_arg_8972, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hε c)
  have h_surj_15 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext h_loc_2392
  have h_le_549 : ∀ P ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ' M, eval p' P = 0 := by
    intro P hP
    rw [mem_theta_ideal_iff] at hP
    set P₁ := aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P with hP₁
    have h_loc_7163 : ∀ z, eval (twisted_theta_coordinates M τ' σ ε z) P₁ = 0 := by
      intro z
      rw [hP₁, eval_scaled_permutation]
      have wed_100 : (fun c' => (ε (σ.symm c'))⁻¹ * twisted_theta_coordinates M τ' σ ε z (σ.symm c')) =
          fun c' => the_102 M τ' z c' := by
        funext c'
        simp only [twisted_theta_coordinates, Equiv.apply_symm_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (hε _), one_mul]
      rw [wed_100]
      exact hP z
    have h_loc_2097 : eval p P₁ = eval p' P := by
      rw [hP₁, eval_scaled_permutation]
      have wed_100 : (fun c' => (ε (σ.symm c'))⁻¹ * p (σ.symm c')) = p' := by
        funext c'
        simp only [h_arg_8972, div_eq_mul_inv, mul_comm]
      rw [wed_100]
    set P₂ := P₁.map (φ.symm : ℂ →+* ℂ) with hP₂
    have h_loc_13609 : P₂.map (φ : ℂ →+* ℂ) = P₁ := by
      rw [hP₂, MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
        ext x; simp
      rw [this, map_id]
    have h_mem_201 : P₂ ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ M := by
      rw [mem_theta_ideal_iff]
      have := (hiff P₂).mpr (by rw [h_loc_13609]; exact h_loc_7163)
      intro z
      exact this z
    rw [← h_loc_20176] at h_mem_201
    have h_mem_554 : P₁ ∈ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (period_relation_ideal L i τ M)) := by
      rw [← h_loc_13609]
      exact Ideal.mem_map_of_mem _ h_mem_201
    have hle : Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (period_relation_ideal L i τ M)) ≤
          RingHom.ker (eval p) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro Q hQ
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [MvPolynomial.map_map, h_surj_15, eval_map]
      exact exists_det_difference_representation Q (hcone ▸ hQ)
    have := hle h_mem_554
    rw [RingHom.mem_ker, h_loc_2097] at this
    exact this
  obtain ⟨z, κ, hκ, hz⟩ := hclosed p' hp' h_le_549
  refine ⟨z, κ, hκ, ?_⟩
  funext c
  have h := hz (σ c)
  simp only [h_arg_8972, Equiv.symm_apply_apply] at h
  rw [div_eq_iff (hε c)] at h
  simp only [Pi.smul_apply, smul_eq_mul, twisted_theta_coordinates]
  rw [h]
  ring

end w_arith.AbelianHeights_1
