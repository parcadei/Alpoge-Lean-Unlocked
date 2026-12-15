module
public import P.TorsionTransformValuation_M46543
public import P.EventuallyLeValuationEvalTruncatedBiva_M58566
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
import P.ModularDiscriminantEqJInv_M29589
import P.ExpansionConstMul_M10997
import P.MonicSpecializationBound_M45958

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma has_sum_prod_mul {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun q : ℕ × ℕ => f q.1 * g q.2) (a * b) := by
  have h1 : Summable fun k => ‖f k‖ := summable_norm_iff.2 hf.summable
  have h2 : Summable fun k => ‖g k‖ := summable_norm_iff.2 hg.summable
  have h3 : Summable fun q : ℕ × ℕ => f q.1 * g q.2 := summable_mul_of_summable_norm h1 h2
  exact hf.mul hg h3

private lemma CompatibleReductionLift.kernel_matrix_expansion {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (τ σ : ℍ) :
    HasSum (fun q : ℕ × ℕ => ((∑ i, ∑ i', m ψ i i' * β i q.1 * β i' q.2 : prime_complex_subring p) : ℂ) *
      Function.Periodic.qParam p τ ^ q.1 * Function.Periodic.qParam p σ ^ q.2)
      (Function.Periodic.qParam p τ ^ A * Function.Periodic.qParam p σ ^ A * (n * R ψ τ σ)) := by
  set T : ℂ := Function.Periodic.qParam p τ
  set U : ℂ := Function.Periodic.qParam p σ
  have h_ne_zero_1195 : ∀ i i', HasSum
      (fun q : ℕ × ℕ => ((β i q.1 : ℂ) * T ^ q.1) * ((β i' q.2 : ℂ) * U ^ q.2))
      ((T ^ A * b i τ) * (U ^ A * b i' σ)) := by
    intro i i'
    have hF : HasSum (fun k => (β i k : ℂ) * T ^ k) (T ^ A * b i τ) := (hR.expansion i).2 τ
    have hG : HasSum (fun k => (β i' k : ℂ) * U ^ k) (U ^ A * b i' σ) := (hR.expansion i').2 σ
    have h := has_sum_prod_mul hF hG
    simpa only using h
  convert hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun i' _ =>
    (h_ne_zero_1195 i i').mul_left (m ψ i i' : ℂ) using 1
  · funext q
    push_cast
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [hR.tensor ψ τ σ hψ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open ModularValuations in
theorem large_prime_torsion_comparison (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (blo_104 : modular_value_eq_discriminant)
    (h_le_3344 : dedekind_domain_and_field_condition) {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_loc_5479 : W₂.Δ ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P₁ : WeierstrassLevelStructure F L W₁ p ι ζ)
    (P₂ : WeierstrassLevelStructure F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v)
    (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (h₁ : 0 < -finite_place_order v (jInv_1 W₁) ∧ -finite_place_order v (jInv_1 W₁) < p)
    (h₂ : 0 < -finite_place_order v (jInv_1 W₂) ∧ -finite_place_order v (jInv_1 W₂) < p)
    {Ω : Type} [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((finite_place_order w y : ℝ) : WithTop ℝ))
    (κ : prime_complex_subring p →+* L) (hκ : ∀ z, ι (κ z) = z) {c : ℕ → ℤ}
    (hc : fourier_expansion_condition 1 1 modular_discriminant fun i => (c i : ℂ)) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ x₁ x₂ : Ω,
      ν x₁ = (((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W₁) : ℤ) / p : ℝ) : WithTop ℝ) →
      ν x₂ = (((prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v (jInv_1 W₂) : ℤ) / p : ℝ) : WithTop ℝ) →
      (∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ' : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (jInv_1 W₁)) * x₁ ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₁ ^ (p * i))) →
      (∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ' : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (jInv_1 W₂)) * x₂ ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₂ ^ (p * i))) →
      ∃ h₁ h₂ : SL(2, ℤ), torsion_transform_valuation P₁.e ν κ x₁ h₁ Λ ∧ torsion_transform_valuation P₂.e ν κ x₂ h₂ Λ ∧
        ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
          ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
            eval_truncated_bivariate ((algebraMap L Ω).comp κ) (fun a a' => ∑ i, ∑ i',
              m (h₂.1.map ((↑) : ℤ → ZMod p) * ψ * (h₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
                β i a * β i' a') x₁ x₂ D) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let red : SL(2, ℤ) →* SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have h_loc_10644 : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = (red γ).1 := fun γ => rfl
  have hmul : ∀ M M' : SL(2, ZMod p), M.1 * M'.1 = (M * M').1 := fun _ _ => rfl
  have hinv : ∀ M : SL(2, ZMod p), M.1⁻¹ = M⁻¹.1 := fun M =>
    Matrix.inv_eq_left_inv (by rw [hmul, inv_mul_cancel]; rfl)
  have dif_105 : ∀ M M' : SL(2, ZMod p), (M.1 * ψ * M'.1).det = t := fun M M' => by
    rw [Matrix.det_mul, Matrix.det_mul, M.2, M'.2, hψ, one_mul, mul_one]
  have eva_108 : ∀ (M : SL(2, ZMod p)) {a : Fin 2 → ZMod p}, a ≠ 0 → M.1 *ᵥ a ≠ 0 := fun M a ha h => by
    have h' := congrArg (M⁻¹.1 *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, hmul, inv_mul_cancel, Matrix.mulVec_zero] at h'
    exact ha ((Matrix.one_mulVec a).symm.trans h')
  have hW : ∀ k (γ : SL(2, ℤ)) (M : SL(2, ZMod p)) a τ, modular_torsion_coordinate k p (M.1 *ᵥ a) (γ • τ) =
      modular_torsion_coordinate k p (((red γ)⁻¹ * M).1 *ᵥ a) τ := fun k γ M a τ => by
    rw [← h_mem_374 k p γ _ τ, h_loc_10644, Matrix.mulVec_mulVec, hmul, mul_inv_cancel_left]
  have h_loc_4634 : ∀ (γ δ : SL(2, ℤ)) (M₁ M₂ : SL(2, ZMod p)) τ σ,
      R (M₂.1 * ψ * M₁⁻¹.1) (γ • τ) (δ • σ) =
        R (((red δ)⁻¹ * M₂).1 * ψ * ((red γ)⁻¹ * M₁)⁻¹.1) τ σ := fun γ δ M₁ M₂ τ σ => by
    rw [(hR.filtration_transport_of_isometry _ γ 1 τ _ (dif_105 _ _)).2, ← (hR.filtration_transport_of_isometry _ 1 δ τ σ (dif_105 _ _)).1, h_loc_10644,
      h_loc_10644, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, mul_inv_cancel_left, _root_.mul_inv_rev,
      inv_inv, ← hmul, ← Matrix.mul_assoc]
  have hω : ∀ (k : Fin 3) (a : Fin 2 → ZMod p), ∃ ω : ℕ → prime_complex_subring p, a ≠ 0 →
      fourier_expansion_condition p p (fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p a τ) fun i => ω i := by
    intro k a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    · obtain ⟨ω, hω, h⟩ := h_le_3977 k p a ha
      exact ⟨fun i => ⟨ω i, hω i⟩, fun _ => h⟩
  choose ω hω using hω
  have huniq : ∀ k a (β' : ℕ → prime_complex_subring p), a ≠ 0 →
      fourier_expansion_condition p p (fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p a τ) (fun i => β' i) →
        β' = ω k a := fun k a β' ha h => funext fun i => Subtype.ext <| sub_eq_zero.1 <|
    ModularForm.q_expansion_coeff_eq_zero hp0 (d := fun i => (β' i : ℂ) - ω k a i)
      (fun τ => by simpa only [sub_mul, sub_self] using (h.2 τ).sub ((hω k a ha).2 τ)) i
  have hj : ∀ {W : WeierstrassCurve F}, W.Δ ≠ 0 → ∀ P : WeierstrassLevelStructure F L W p ι ζ,
      ι (algebraMap F L (jInv_1 W)) = modular_discriminant P.τ := fun {W} hΔ P => by
    obtain ⟨Λ₀, h_le_7423, hτ, -⟩ := P.lattice
    rw [modular_discriminant_eq_j_inv blo_104 _ (by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ) Λ₀ h_le_7423 P.τ hτ]
    simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hℓ : ∀ {j : F}, 0 < -finite_place_order v j →
      0 < (prime_ideal_index_1 (F := F) w : ℝ) * (-finite_place_order v j : ℤ) / p := fun hj =>
    div_pos (mul_pos (Nat.cast_pos.2 (Ideal.ramificationIdx_pos _ _)) (Int.cast_pos.2 hj))
      (Nat.cast_pos.2 hp0)
  let V := Fin 3 × {a : Fin 2 → ZMod p // a ≠ 0}
  let Φ : red.range × red.range → Option (V ⊕ V) → ℍ → ℍ → ℂ := fun e a τ σ =>
    match a with
    | none => n * R (e.2.1.1 * ψ * e.1.1⁻¹.1) τ σ
    | some (.inl a) => valuation_exponent_1 a.1 p * modular_torsion_coordinate a.1 p (e.1.1.1 *ᵥ a.2.1) τ
    | some (.inr a) => valuation_exponent_1 a.1 p * modular_torsion_coordinate a.1 p (e.2.1.1 *ᵥ a.2.1) σ
  let s : red.range × red.range → Option (V ⊕ V) → ℕ × ℕ → prime_complex_subring p := fun e a q =>
    match a with
    | none => ∑ i, ∑ i', m (e.2.1.1 * ψ * e.1.1⁻¹.1) i i' * β i q.1 * β i' q.2
    | some (.inl a) => if q.2 = 0 then ω a.1 (e.1.1.1 *ᵥ a.2.1) q.1 else 0
    | some (.inr a) => if q.1 = 0 then ω a.1 (e.2.1.1 *ᵥ a.2.1) q.2 else 0
  let y : Option (V ⊕ V) → L := fun a =>
    match a with
    | none => n * ρ
    | some (.inl a) => valuation_exponent_1 a.1 p * torsion_point_coordinate P₁.e a.1 a.2.1
    | some (.inr a) => valuation_exponent_1 a.1 p * torsion_point_coordinate P₂.e a.1 a.2.1
  obtain ⟨Λ', h_loc_20888⟩ := modular_discriminant_embedding_comparison ν h_le_3344 hp0 ι hc (hj hΔ₁ P₁) (hj h_loc_5479 P₂) Φ
    (fun a => a.elim A (Sum.elim (fun _ => p) fun _ => 0))
    (fun a => a.elim A (Sum.elim (fun _ => 0) fun _ => p)) (fun e a q => κ (s e a q))
    (fun e a q => prime_subring_valuation_nonneg ν hκ _)
    (fun e a τ σ => by
      simp only [hκ]
      rcases a with _ | a | a
      · exact hR.kernel_matrix_expansion (dif_105 _ _) τ σ
      · simpa [s, Φ, apply_ite Subtype.val] using
          (has_sum_axis_extensions ((hω a.1 _ (eva_108 e.1.1 a.2.2)).2 τ) _).1
      · simpa [s, Φ, apply_ite Subtype.val] using
          (has_sum_axis_extensions ((hω a.1 _ (eva_108 e.2.1 a.2.2)).2 σ) _).2)
    (fun γ δ => ⟨Equiv.prodCongr (Equiv.mulLeft ⟨red γ, γ, rfl⟩⁻¹)
      (Equiv.mulLeft ⟨red δ, δ, rfl⟩⁻¹), fun e a τ σ => by
        rcases a with _ | a | a
        · exact congrArg (_ * ·) (h_loc_4634 γ δ _ _ τ σ)
        · exact congrArg (_ * ·) (hW _ γ _ _ τ)
        · exact congrArg (_ * ·) (hW _ δ _ _ σ)⟩)
    (e₀ := 1) (y := y) (fun a => by
      rcases a with _ | a | a
      · simp [y, Φ, hρ]
      · simp only [y, Φ, map_mul, map_natCast, map_torsion_coordinate_1 hΔ₁ P₁ a.1 a.2.2]
        exact congrArg (_ * modular_torsion_coordinate _ p · _) (Matrix.one_mulVec _).symm
      · simp only [y, Φ, map_mul, map_natCast, map_torsion_coordinate_1 h_loc_5479 P₂ a.1 a.2.2]
        exact congrArg (_ * modular_torsion_coordinate _ p · _) (Matrix.one_mulVec _).symm) (hℓ h₁.1) (hℓ h₂.1) Λ
  refine ⟨Λ', fun x₁ x₂ hx₁ hx₂ hj₁ hj₂ => ?_⟩
  obtain ⟨⟨⟨_, g₁, rfl⟩, ⟨_, g₂, rfl⟩⟩, D₀, hD⟩ := h_loc_20888 x₁ x₂ hx₁ hx₂ hj₁ hj₂
  refine ⟨g₁, g₂, fun k a β' ha hβ' => ⟨D₀, fun D h_loc_8654 => ?_⟩,
    fun k a β' ha hβ' => ⟨D₀, fun D h_loc_8654 => ?_⟩, D₀, fun D h_loc_8654 => ?_⟩
  · rw [huniq k _ β' (eva_108 (red g₁) ha) hβ']
    convert hD (some (.inl (k, ⟨a, ha⟩))) D h_loc_8654 using 3
    · simp [y]
    · simp [large_parameter_bound_add, bounded_multiindices_1, Finset.sum_product, s, apply_ite κ, apply_ite (algebraMap L Ω)]
  · rw [huniq k _ β' (eva_108 (red g₂) ha) hβ']
    convert hD (some (.inr (k, ⟨a, ha⟩))) D h_loc_8654 using 3
    · simp [y]
    · simp [large_parameter_bound_add, bounded_multiindices_1, Finset.sum_product_right, s, apply_ite κ,
        apply_ite (algebraMap L Ω)]
  · have h := hD none D h_loc_8654
    rw [large_parameter_bound_add, bounded_multiindices_1, Finset.sum_product] at h
    rw [h_loc_10644, h_loc_10644, hinv]
    exact h

end Corollaries_1
