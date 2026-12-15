import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section

namespace SiegelGeometry.DifferentialMatrices

open Matrix Complex

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

private theorem differentiable_on_finset_prod_1 {ι : Type*} (u : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem differentiable_on_det {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => (M x).det) s := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (differentiable_on_finset_prod_1 _ fun i _ => hM _ _)

omit [DecidableEq n] in
private theorem differentiable_on_matrix_mul_entry {M N : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s)
    (hN : ∀ i j, DifferentiableOn ℂ (fun x => N x i j) s) (i j : n) :
    DifferentiableOn ℂ (fun x => (M x * N x) i j) s := by
  simp_rw [mul_apply]
  exact DifferentiableOn.fun_sum fun l _ => (hM i l).mul (hN l j)

private theorem differentiable_on_inverse_entry {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) (hd : ∀ x ∈ s, (M x).det ≠ 0)
    (i j : n) : DifferentiableOn ℂ (fun x => (M x)⁻¹ i j) s := by
  have hinv : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [hinv]
  refine ((differentiable_on_det hM).inv hd).mul (differentiable_on_det fun a b => ?_)
  by_cases hab : a = j
  · simp [updateRow_apply, hab]
  · simpa [updateRow_apply, hab] using hM a b

end Calculus

variable {g : ℕ}

private theorem differentiable_on_affine_matrix_entry_1 (P Q : WittCoordinateLift g) (S : Set (Fin g → Fin g → ℂ))
    (i j : Fin g) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (P * of τ + Q) i j) S := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Differentiable.differentiableOn (by fun_prop)

section Action

variable (hL : nondegenerate_matrix_conditions)
include hL

private theorem matrix_action_mem_of_maps_le (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem matrix_mul_action_eq_comp_apply (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  have hm : exists_derivation_over_algebraic_extension (δ * γ).1 = exists_derivation_over_algebraic_extension δ.1 * exists_derivation_over_algebraic_extension γ.1 := by
    simpa [exists_derivation_over_algebraic_extension] using Matrix.map_mul (f := Int.castRingHom ℚ) (L := δ.1) (M := γ.1)
  simp only [(hL g).1]
  rw [hm]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).2.2 _ ((hL g).2.1 δ).1

private theorem den_det_ne_zero (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : (den γ.1 τ).det ≠ 0 :=
  (((hL g).2.1 γ).2 τ hτ).1

private theorem det_den_mul_1 (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    den (δ * γ).1 τ = den δ.1 (arithmeticAction_1 γ.1 τ) * den γ.1 τ :=
  (((hL g).2.1 γ).2 τ hτ).2 δ

end Action

private def exists_lift_with_translated_zeros (k : ℕ) (h : WittCoordinateLift g → ℂ) (γ : GermExpressionBound g) (τ : WittCoordinateLift g) : ℂ :=
  h (arithmeticAction_1 γ.1 τ) / (den γ.1 τ).det ^ k

section h_arg_11517

variable (hL : nondegenerate_matrix_conditions) {k : ℕ} {h : WittCoordinateLift g → ℂ}
include hL

private theorem slash_action_mul (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    exists_lift_with_translated_zeros k h γ (arithmeticAction_1 δ.1 τ) = (den δ.1 τ).det ^ k * exists_lift_with_translated_zeros k h (γ * δ) τ := by
  have h₁ := den_det_ne_zero hL δ hτ
  have h₂ := den_det_ne_zero hL γ (matrix_action_mem_of_maps_le hL δ hτ)
  rw [exists_lift_with_translated_zeros, exists_lift_with_translated_zeros, matrix_mul_action_eq_comp_apply hL γ δ hτ, det_den_mul_1 hL γ δ hτ, det_mul, mul_pow]
  field_simp

private theorem slash_action_left_invariant {Γ' : Subgroup (GermExpressionBound g)} (hh : IsForm_1 Γ' k h) {η : GermExpressionBound g} (hη : η ∈ Γ')
    (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : exists_lift_with_translated_zeros k h (η * γ) τ = exists_lift_with_translated_zeros k h γ τ := by
  have h₁ := den_det_ne_zero hL γ hτ
  have h₂ := den_det_ne_zero hL η (matrix_action_mem_of_maps_le hL γ hτ)
  rw [exists_lift_with_translated_zeros, exists_lift_with_translated_zeros, matrix_mul_action_eq_comp_apply hL η γ hτ, hh.inv η hη _ (matrix_action_mem_of_maps_le hL γ hτ), det_den_mul_1 hL η γ hτ,
    det_mul, mul_pow]
  field_simp

private theorem translated_form_eq_zero_iff {γ : GermExpressionBound g} {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    exists_lift_with_translated_zeros k h γ τ = 0 ↔ h (arithmeticAction_1 γ.1 τ) = 0 := by
  simp [exists_lift_with_translated_zeros, den_det_ne_zero hL γ hτ]

private theorem differentiable_on_slash_action {Γ' : Subgroup (GermExpressionBound g)} (hh : IsForm_1 Γ' k h) (γ : GermExpressionBound g) :
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => exists_lift_with_translated_zeros k h γ (of τ))
      {τ | of τ ∈ exi_130 g} := by
  have hd : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | of τ ∈ exi_130 g}, (den γ.1 (of τ)).det ≠ 0 :=
    fun τ hτ => den_det_ne_zero hL γ hτ
  have hden : ∀ i j, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => den γ.1 (of τ) i j)
      {τ | of τ ∈ exi_130 g} := fun i j => differentiable_on_affine_matrix_entry_1 _ _ _ i j
  have hact : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i j => arithmeticAction_1 γ.1 (of τ) i j)
      {τ | of τ ∈ exi_130 g} := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiable_on_matrix_mul_entry (fun a b => differentiable_on_affine_matrix_entry_1 _ _ _ a b)
      (differentiable_on_inverse_entry hden hd) i j
  have hcomp : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => h (arithmeticAction_1 γ.1 (of τ)))
      {τ | of τ ∈ exi_130 g} :=
    hh.holo.comp hact fun τ hτ => matrix_action_mem_of_maps_le hL γ hτ
  have ten_101 : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (den γ.1 (of τ)).det ^ k)
      {τ | of τ ∈ exi_130 g} := (differentiable_on_det hden).pow k
  simp_rw [exists_lift_with_translated_zeros, div_eq_mul_inv]
  exact hcomp.mul (ten_101.inv fun τ hτ => pow_ne_zero _ (hd τ hτ))

private theorem slash_action_norm_le {Γ' : Subgroup (GermExpressionBound g)} (hh : IsForm_1 Γ' k h) (γ γ₀ : GermExpressionBound g) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, ∀ τ ∈ exi_130 g,
      (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
        ‖exists_lift_with_translated_zeros k h γ (arithmeticAction_1 γ₀.1 τ)‖ ≤ C * ‖(den γ₀.1 τ).det‖ ^ k := by
  obtain ⟨C, hC⟩ := hh.bdd (γ * γ₀) c hc
  refine ⟨C, fun τ hτ hy => ?_⟩
  have h₁ := hC τ hτ hy
  rw [det_den_mul_1 hL γ γ₀ hτ, det_mul, norm_mul, mul_pow, matrix_mul_action_eq_comp_apply hL γ γ₀ hτ] at h₁
  have hpos : 0 < ‖(den γ.1 (arithmeticAction_1 γ₀.1 τ)).det‖ ^ k :=
    pow_pos (norm_pos_iff.2 (den_det_ne_zero hL γ (matrix_action_mem_of_maps_le hL γ₀ hτ))) k
  rw [exists_lift_with_translated_zeros, norm_div, norm_pow, div_le_iff₀ hpos]
  linarith

end h_arg_11517

end SiegelGeometry.DifferentialMatrices

open SiegelGeometry SiegelGeometry.DifferentialMatrices Complex in
theorem SiegelGeometry.DifferentialMatrices.polynomial_property_of_regularity : SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.uniform_polynomial_bound_2 := by
  intro hL g Γ Γ' k h hfin hh
  classical
  have := hfin
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  let rep : Γ ⧸ Γ'.subgroupOf Γ → GermExpressionBound g := fun q => ((Quotient.out q : Γ) : GermExpressionBound g)⁻¹
  have key : ∀ (x : Γ) (τ : WittCoordinateLift g), τ ∈ exi_130 g →
      exists_lift_with_translated_zeros k h (rep (x : Γ ⧸ Γ'.subgroupOf Γ)) τ = exists_lift_with_translated_zeros k h (x : GermExpressionBound g)⁻¹ τ := by
    intro x τ hτ
    obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) x
    have complex_coordinates : ((η : Γ) : GermExpressionBound g)⁻¹ ∈ Γ' := Γ'.inv_mem (Subgroup.mem_subgroupOf.1 η.2)
    simp only [rep]
    rw [hη, Subgroup.coe_mul, mul_inv_rev]
    exact slash_action_left_invariant hL hh complex_coordinates _ hτ
  refine ⟨fun τ => ∏ q, exists_lift_with_translated_zeros k h (rep q) τ, ⟨k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ), ?_, ?_, ?_⟩, ?_⟩
  · exact differentiable_on_finset_prod_1 _ fun q _ => differentiable_on_slash_action hL hh (rep q)
  · intro δ hδ τ hτ
    let d : Γ := ⟨δ, hδ⟩
    calc ∏ q, exists_lift_with_translated_zeros k h (rep q) (arithmeticAction_1 δ.1 τ)
        = ∏ q, (den δ.1 τ).det ^ k * exists_lift_with_translated_zeros k h (rep (d⁻¹ • q)) τ := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [slash_action_mul hL (rep q) δ hτ]
          have hq : d⁻¹ • q = ((d⁻¹ * Quotient.out q : Γ) : Γ ⧸ Γ'.subgroupOf Γ) := by
            conv_lhs => rw [← QuotientGroup.out_eq' q]
            exact MulAction.Quotient.smul_mk _ _ _
          rw [hq, key _ τ hτ]
          congr 2
          simp [rep, d]
      _ = (den δ.1 τ).det ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) *
            ∏ q, exists_lift_with_translated_zeros k h (rep q) τ := by
          have h_le_562 : ∏ q, exists_lift_with_translated_zeros k h (rep (d⁻¹ • q)) τ = ∏ q, exists_lift_with_translated_zeros k h (rep q) τ :=
            Fintype.prod_equiv (MulAction.toPerm d⁻¹) _ _ fun q => rfl
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, h_le_562]
  · intro γ₀ c hc
    choose C hC using fun q => slash_action_norm_le hL hh (rep q) γ₀ hc
    refine ⟨∏ q, C q, fun τ hτ hy => ?_⟩
    rw [norm_prod]
    calc ∏ q, ‖exists_lift_with_translated_zeros k h (rep q) (arithmeticAction_1 γ₀.1 τ)‖
        ≤ ∏ q, (C q * ‖(den γ₀.1 τ).det‖ ^ k) :=
          Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => hC q τ hτ hy
      _ = (∏ q, C q) * ‖(den γ₀.1 τ).det‖ ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · intro τ hτ
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨rep q, Γ.inv_mem (Quotient.out q).2, (translated_form_eq_zero_iff hL hτ).1 hq⟩
    · rintro ⟨γ, hγ, h₀⟩
      refine ⟨(((⟨γ, hγ⟩ : Γ)⁻¹ : Γ) : Γ ⧸ Γ'.subgroupOf Γ), ?_⟩
      rw [key _ τ hτ, translated_form_eq_zero_iff hL hτ]
      simpa using h₀
