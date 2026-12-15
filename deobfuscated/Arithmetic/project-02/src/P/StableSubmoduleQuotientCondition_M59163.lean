import P.ModelLiftingPrinciples_M83199

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.LinearSubspace

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]

private def mul_on_invariant_subspace (W : Submodule K L) (A : Subalgebra K L) (h_le_4083 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W)
    (f : A) : W →ₗ[K] W where
  toFun q := ⟨f * q, h_le_4083 f f.2 q q.2⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_smul_comm]

theorem stable_submodule_quotient_condition (W Z : Submodule K L) (A : Subalgebra K L) (B : Set L) (hB : B.Finite)
    (h_mem_1894 : B ⊆ W) (hW : W ≤ Z ⊔ Submodule.span K B) (hZW : Z ≤ W)
    (h_le_4083 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W) (h_le_1240 : ∀ f ∈ A, ∀ q ∈ Z, f * q ∈ Z)
    (h_loc_462 : ∀ f ∈ A, f ≠ 0 → ∀ q ∈ W, ∃ q' ∈ W, f * q' - q ∈ Z) (hA : ¬ Module.Finite K A) :
    W ≤ Z := by
  set Z' : Submodule K W := Z.comap W.subtype
  set AnalyticParametrization : Set W := {x | (x : L) ∈ B}
  have hBs : AnalyticParametrization.Finite := hB.preimage (Subtype.val_injective.injOn)
  have hlo_136 : Submodule.span K (Z'.mkQ '' AnalyticParametrization) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x⟩ -
    obtain ⟨z, hz, y, hy, hxy⟩ := Submodule.mem_sup.mp (hW x.2)
    have hyx : y = (x : L) - z := by rw [← hxy]; ring
    have h_loc_1835 : y ∈ W := hyx ▸ W.sub_mem x.2 (hZW hz)
    have h_loc_2541 : W.subtype '' AnalyticParametrization = B := by
      ext b
      exact ⟨fun ⟨c, hc, hcb⟩ => hcb ▸ hc, fun hb => ⟨⟨b, h_mem_1894 hb⟩, hb, rfl⟩⟩
    have hy' : y ∈ (Submodule.span K AnalyticParametrization).map W.subtype := by
      rw [← Submodule.span_image, h_loc_2541]; exact hy
    obtain ⟨y', h_arg_12998, h_arg_12735⟩ := hy'
    have hx : Z'.mkQ x = Z'.mkQ y' := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show ((x - y' : W) : L) ∈ Z
      have : ((x - y' : W) : L) = z := by
        simp only [Submodule.coe_sub]; rw [show (y' : L) = y from h_arg_12735, hyx]; ring
      rw [this]; exact hz
    change Z'.mkQ x ∈ _
    rw [hx, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem h_arg_12998
  have : Module.Finite K (W ⧸ Z') := by
    rw [Module.finite_def, ← hlo_136]
    exact Submodule.fg_span (hBs.image _)
  let Ψ : A →ₗ[K] Module.End K (W ⧸ Z') :=
    { toFun := fun f => Z'.mapQ Z' (mul_on_invariant_subspace W A h_le_4083 f) (fun q hq => h_le_1240 f f.2 q hq)
      map_add' := fun f g => by
        ext q
        simp [mul_on_invariant_subspace, add_mul]
        rfl
      map_smul' := fun c f => by
        ext q
        simp [mul_on_invariant_subspace]
        rfl }
  have exists_det_difference_representation : LinearMap.ker Ψ ≠ ⊥ := by
    intro h
    exact hA (Module.Finite.of_injective Ψ (LinearMap.ker_eq_bot.mp h))
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral⟩ := Submodule.exists_mem_ne_zero_of_ne_bot exists_det_difference_representation
  intro q hq
  obtain ⟨q', h_loc_2066, hq'⟩ := h_loc_462 f f.2 (by simpa using eq_zero_of_rat_mul_integral) q hq
  have h0 : Ψ f (Z'.mkQ ⟨q', h_loc_2066⟩) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
  have hfq : f * q' ∈ Z := by
    have := (Submodule.Quotient.mk_eq_zero Z').mp h0
    simpa [Z', Submodule.mem_comap, mul_on_invariant_subspace] using this
  simpa using Z.sub_mem hfq hq'

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.LinearSubspace
