import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.Sub
open Matrix
variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem comp {L L₁ : DerivationEmbeddingInvariance Γ ι} {T a : Matrix ι ι ℤ} (hT : T ∈ Hom L₁ L ⊤) (ha : a ∈ Hom L L₁ ⊤) :
    T * a ∈ Hom L L ⊤ := by
  refine ⟨?_, fun s _ => ?_⟩
  · rw [local_parameter_mul, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hT.1, Matrix.mul_assoc]
  · rw [local_parameter_mul, Matrix.mul_assoc, ha.2 s trivial, ← Matrix.mul_assoc, hT.2 s trivial, Matrix.mul_assoc]

theorem commute_local_parameter_pow {a a' : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : a' * a = δ • 1) : a * a' = δ • 1 := by
  rw [← Nat.cast_smul_eq_nsmul ℤ] at h ⊢
  have hd : a.det ≠ 0 := by
    intro h0
    have e := congrArg Matrix.det h
    rw [det_mul, h0, mul_zero, det_smul, det_one, mul_one] at e
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hδ.ne') e.symm
  have hX : (a * a' - (δ : ℤ) • 1) * a = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      sub_self]
  have h2 : a.det • (a * a' - (δ : ℤ) • 1) = 0 := by
    calc a.det • (a * a' - (δ : ℤ) • 1) = (a * a' - (δ : ℤ) • 1) * (a * a.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hX, Matrix.zero_mul]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hd)

theorem dist_le_of_rare_residue_error {n : ℕ+} (u : Matrix ι ι ℤ) (m : ι → ℤ) :
    local_parameter (ZMod n) u *ᵥ (fun i => (m i : ZMod n)) = fun i => ((u *ᵥ m) i : ZMod n) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom (ZMod n)) u m i).symm

end TorsionPoints_1.P.Sub

open TorsionPoints_1 TorsionPoints_1.P.Sub Matrix in
theorem TorsionPoints_1.P.fg_adjoin_and_is_transcendence_basis (modular_matrix_condition_of_polynomial_condition : TorsionPoints_1.modular_matrix_condition_6) : TorsionPoints_1.parabolic_automorphism_condition := by
  intro Γ ι _ _ _ L X hX n H hH
  obtain ⟨L₁, T, hT, T', hT', h1, h2, h_le_7456⟩ := modular_matrix_condition_of_polynomial_condition Γ ι L n H hH
  obtain ⟨a, ha, δ, h_le_8209, hδ, a', idempotent_1⟩ := hX L₁ ⟨rfl, T, hT, n, n.pos, T', h1⟩ ⟨T', hT', n, n.pos, T, h2⟩
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have lift : ∀ (p : ι → ZMod n) i, ((((p i).val : ℤ)) : ZMod n) = p i := fun p i => by simp
  refine ⟨δ, T * a, comp hT ha, hδ, h_le_8209, fun p => ?_, fun p hp => ?_⟩
  · have e := (h_le_7456 ((T * a) *ᵥ fun i => ((p i).val : ℤ))).2 ⟨a *ᵥ fun i => ((p i).val : ℤ), (mulVec_mulVec _ _ _).symm⟩
    rw [← dist_le_of_rare_residue_error] at e
    simpa only [lift] using e
  · obtain ⟨q0, tan_101⟩ := (h_le_7456 fun i => ((p i).val : ℤ)).1 (by simp only [lift]; exact hp)
    refine ⟨fun i => ((a' *ᵥ q0) i : ZMod n), ?_⟩
    have e : (T * a) *ᵥ (a' *ᵥ q0) = δ • fun i => ((p i).val : ℤ) := by
      rw [mulVec_mulVec, Matrix.mul_assoc, commute_local_parameter_pow hδ idempotent_1, tan_101, Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
    rw [dist_le_of_rare_residue_error, e]
    funext i
    simp [lift]
