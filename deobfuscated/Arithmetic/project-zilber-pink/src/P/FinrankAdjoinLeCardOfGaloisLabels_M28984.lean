import Mathlib
import P.PeriodUniformization_M39459
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def tensor_power_pairing (R : Type) [Field R] : is_projective_tensor_power g r R →ₗ[R] is_projective_tensor_power g r R →ₗ[R] IteratedIdealBounds r R := LinearMap.mk₂ R bilinear_operation_bound
  (fun a b c => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem tensor_power_pairing_eq {R : Type} [Field R] (x y : is_projective_tensor_power g r R) : tensor_power_pairing R x y = bilinear_operation_bound x y := rfl
theorem bilinear_operation_skew {R : Type} [Field R] (x y : is_projective_tensor_power g r R) : bilinear_operation_bound x y = -bilinear_operation_bound y x := (neg_sub _ _).symm
theorem bilinear_self_eq_zero {R : Type} [Field R] (x : is_projective_tensor_power g r R) : bilinear_operation_bound x x = 0 := sub_self _
theorem integral_matrix_mul (R : Type) [CommRing R] (γ δ : GermExpressionBound g) : integral_matrix_over_ring R (γ * δ) = integral_matrix_over_ring R γ * integral_matrix_over_ring R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem integral_matrix_one (R : Type) [CommRing R] : integral_matrix_over_ring R (1 : GermExpressionBound g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem linear_map_eq_sum_matrix_units {K m n V : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [AddCommGroup V]
    [Module K V] (μ : Matrix m n K →ₗ[K] V) (x : Matrix m n K) :
    μ x = ∑ a : m × n, x a.1 a.2 • μ (single a.1 a.2 1) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [Fintype.sum_prod_type, map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem bounded_lie_equations {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ ∀ x ∈ W, P x = x := by
  obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨W.subtype ∘ₗ f, fun x => (f x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, hx⟩)⟩

section
variable {Γ : Type} [Group Γ] {π : Γ →* GermExpressionBound g}

omit [Group Γ] in
theorem pointwise_sum_mem {S ι : Type} [Fintype ι] [SetLike S (Γ → ℚ)] [AddSubmonoidClass S (Γ → ℚ)] {A : S} {f : ι → Γ → ℚ}
    (h : ∀ i, f i ∈ A) : (fun γ => ∑ i, f i γ) ∈ A := by
  have h1 := sum_mem (S := A) (t := Finset.univ) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem constant_mem_expansion (a : ℚ) : (fun _ => a) ∈ exists_nonzero_coeff_expansion π := (exists_nonzero_coeff_expansion π).algebraMap_mem a
theorem coeff_expansion_mul_mem {f f' : Γ → ℚ} (h : f ∈ exists_nonzero_coeff_expansion π) (h' : f' ∈ exists_nonzero_coeff_expansion π) : (fun γ => f γ * f' γ) ∈ exists_nonzero_coeff_expansion π := mul_mem h h'
theorem add_mem_coefficient_space {f f' : Γ → ℚ} (h : f ∈ exists_nonzero_coeff_expansion π) (h' : f' ∈ exists_nonzero_coeff_expansion π) : (fun γ => f γ + f' γ) ∈ exists_nonzero_coeff_expansion π := add_mem h h'
theorem expansion_mem_sub {f f' : Γ → ℚ} (h : f ∈ exists_nonzero_coeff_expansion π) (h' : f' ∈ exists_nonzero_coeff_expansion π) : (fun γ => f γ - f' γ) ∈ exists_nonzero_coeff_expansion π := sub_mem h h'
theorem deriv_variable_eq_neg_sum {S : Type} [SetLike S (Γ → ℚ)] {A : S} {f f' : Γ → ℚ} (h : f ∈ A) (e : ∀ γ, f' γ = f γ) : f' ∈ A :=
  (funext e : f' = f) ▸ h
def ChainMatrixConditions (π : Γ →* GermExpressionBound g) {m n : Type} (x : Γ → Matrix m n ℚ) : Prop := ∀ i j, (fun γ => x γ i j) ∈ exists_nonzero_coeff_expansion π
theorem chain_matrix_representation : ChainMatrixConditions π fun γ => integral_matrix_over_ring ℚ (π γ) := fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩
theorem chain_matrix_const {m n : Type} (x : Matrix m n ℚ) : ChainMatrixConditions π fun _ => x := fun _ _ => constant_mem_expansion _
theorem ChainMatrixConditions.mul {m n k : Type} [Fintype n] {x : Γ → Matrix m n ℚ} {y : Γ → Matrix n k ℚ} (h : ChainMatrixConditions π x) (h' : ChainMatrixConditions π y) :
    ChainMatrixConditions π fun γ => x γ * y γ := fun i j => pointwise_sum_mem fun l => coeff_expansion_mul_mem (h i l) (h' l j)
theorem ChainMatrixConditions.pro_100 {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : ChainMatrixConditions π x)
    {μ : Γ → Matrix m n ℚ →ₗ[ℚ] ℚ} (hμ : ∀ y, (fun γ => μ γ y) ∈ exists_nonzero_coeff_expansion π) : (fun γ => μ γ (x γ)) ∈ exists_nonzero_coeff_expansion π := by
  classical
  exact deriv_variable_eq_neg_sum (pointwise_sum_mem fun a : m × n => coeff_expansion_mul_mem (h a.1 a.2) (hμ (single a.1 a.2 1))) fun γ => linear_map_eq_sum_matrix_units _ _
theorem ChainMatrixConditions.polynomial_expression_bound_map_of_monomials {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : ChainMatrixConditions π x)
    (μ : Matrix m n ℚ →ₗ[ℚ] ℚ) : (fun γ => μ (x γ)) ∈ exists_nonzero_coeff_expansion π := h.pro_100 (μ := fun _ => μ) fun _ => constant_mem_expansion _

theorem exists_matrix_coefficient_expansion {f : Γ → ℚ} (hf : f ∈ exists_nonzero_coeff_expansion π) : ∃ (ι : Type) (_ : Fintype ι) (u w : ι → Γ → ℚ),
    (∀ k, u k ∈ exists_nonzero_coeff_expansion π ∧ w k ∈ exists_nonzero_coeff_expansion π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨coordinate_linear_map_2 g, inferInstance, fun k γ => integral_matrix_over_ring ℚ (π γ) a.1 k, fun k γ => integral_matrix_over_ring ℚ (π γ) k a.2,
      fun k => ⟨chain_matrix_representation _ _, chain_matrix_representation _ _⟩, fun γ δ => by
        rw [← Matrix.mul_apply, ← integral_matrix_mul, ← map_mul]; rfl⟩
  | algebraMap a =>
    exact ⟨Unit, inferInstance, fun _ _ => a, fun _ _ => 1, fun _ => ⟨constant_mem_expansion _, constant_mem_expansion _⟩, fun γ δ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h_loc_21736, h2'⟩ := hy
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim u u', Sum.elim w w', ?_, fun γ δ => ?_⟩
    · rintro (k | k)
      exacts [h1 k, h_loc_21736 k]
    · rw [Fintype.sum_sum_type, Pi.add_apply, h2, h2']; rfl
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h_loc_21736, h2'⟩ := hy
    refine ⟨ι × ι', inferInstance, fun k γ => u k.1 γ * u' k.2 γ, fun k γ => w k.1 γ * w' k.2 γ,
      fun k => ⟨coeff_expansion_mul_mem (h1 _).1 (h_loc_21736 _).1, coeff_expansion_mul_mem (h1 _).2 (h_loc_21736 _).2⟩, fun γ δ => ?_⟩
    rw [Fintype.sum_prod_type, Pi.mul_apply, h2, h2', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem right_translate_mem_expansion {f : Γ → ℚ} (hf : f ∈ exists_nonzero_coeff_expansion π) (δ : Γ) : (fun γ => f (γ * δ)) ∈ exists_nonzero_coeff_expansion π :=
  let ⟨_, _, _, _, h1, h2⟩ := exists_matrix_coefficient_expansion hf
  deriv_variable_eq_neg_sum (pointwise_sum_mem fun k => coeff_expansion_mul_mem (h1 k).1 (constant_mem_expansion _)) fun γ => h2 γ δ
theorem coefficient_space_left_translate {f : Γ → ℚ} (hf : f ∈ exists_nonzero_coeff_expansion π) (δ : Γ) : (fun γ => f (δ * γ)) ∈ exists_nonzero_coeff_expansion π :=
  let ⟨_, _, _, _, h1, h2⟩ := exists_matrix_coefficient_expansion hf
  deriv_variable_eq_neg_sum (pointwise_sum_mem fun k => coeff_expansion_mul_mem (constant_mem_expansion _) (h1 k).2) fun γ => h2 δ γ
theorem inv_comp_mem_coefficient_space {f : Γ → ℚ} (hf : f ∈ exists_nonzero_coeff_expansion π) : (fun γ => f γ⁻¹) ∈ exists_nonzero_coeff_expansion π := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have h : ChainMatrixConditions π fun γ => (-J (Fin g) ℤ).map (Int.castRingHom ℚ) * (integral_matrix_over_ring ℚ (π γ))ᵀ *
        (J (Fin g) ℤ).map (Int.castRingHom ℚ) :=
      ((chain_matrix_const _).mul fun i j => chain_matrix_representation j i).mul (chain_matrix_const _)
    refine deriv_variable_eq_neg_sum (h a.1 a.2) fun γ => ?_
    have e : (integral_matrix_over_ring ℚ (π γ))ᵀ = ((π γ).1ᵀ).map (Int.castRingHom ℚ) := rfl
    beta_reduce
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, ← SymplecticGroup.coe_inv, ← map_inv]
    rfl
  | algebraMap a => exact constant_mem_expansion a
  | add x y _ _ hx hy => exact add_mem_coefficient_space hx hy
  | mul x y _ _ hx hy => exact coeff_expansion_mul_mem hx hy
end

theorem co : TorsionPoints_1 := fun _ _ _ _ f hf => by
  refine ⟨inv_comp_mem_coefficient_space hf, fun δ δ' => coefficient_space_left_translate (right_translate_mem_expansion hf δ') δ, ?_⟩
  obtain ⟨ι, _, u, w, h1, h2⟩ := exists_matrix_coefficient_expansion hf
  exact ⟨_, u ∘ (Fintype.equivFin ι).symm, w ∘ (Fintype.equivFin ι).symm, fun k => h1 _, fun γ δ => by
    rw [h2, ← Equiv.sum_comp (Fintype.equivFin ι).symm]; rfl⟩

theorem sum_mem_of_right_translation_stability : analytic_polynomial_condition_37 := by
  intro g Γ _ π 𝒩 ι _ m t hmul hR hm hs δ₀
  classical
  choose κ _ u w h1 h2 using fun a => exists_matrix_coefficient_expansion (hm a).1
  let Φ : ((Σ a, κ a) → ℚ) →ₗ[ℚ] Γ → ℚ := Fintype.linearCombination ℚ fun i γ => u i.1 i.2 γ * t i.1 γ
  have hΦ : ∀ δ γ, Φ (fun i => w i.1 i.2 δ) γ = ∑ a, m a (γ * δ) * t a γ := fun δ γ => by
    simp only [Φ, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_mul,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨P, hP1, hP2⟩ := bounded_lie_equations (𝒩.comap Φ)
  have hw : ∀ δ, (fun i : Σ a, κ a => w i.1 i.2 δ) ∈ 𝒩.comap Φ := fun δ =>
    deriv_variable_eq_neg_sum (A := 𝒩) (𝒩.sub_mem (hR _ hs δ) (pointwise_sum_mem fun a => hmul _ (right_translate_mem_expansion (hm a).1 δ) _ ((hm a).2 δ))) fun γ => by
      rw [hΦ, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  refine deriv_variable_eq_neg_sum (pointwise_sum_mem fun i : Σ a, κ a => hmul _ (inv_comp_mem_coefficient_space (right_translate_mem_expansion (h1 i.1 i.2).2 δ₀)) _
    (hP1 (Pi.single i 1))) fun γ => ?_
  have h3 := hΦ (γ⁻¹ * δ₀) γ
  rw [mul_inv_cancel_left, ← hP2 _ (hw _), pi_eq_sum_univ' (fun i : Σ a, κ a => w i.1 i.2 (γ⁻¹ * δ₀))] at h3
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  exact h3.symm

theorem triangle_defect : polynomial_comparison_conclusion := by
  intro g r Γ _ π b K hM hb h
  obtain ⟨P, hP1, hP2⟩ := bounded_lie_equations K
  obtain ⟨s, t, ht, hs⟩ := hM (Set.range fun (a : power_series_order_ideal g × Fin r) γ => (b γ - P (b γ)) a.1 a.2) (Set.finite_range _) (by
    rintro _ ⟨a, rfl⟩
    exact h (entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ (LinearMap.id - P)) fun x hx => by simp [hP2 x hx])
  refine ⟨∑ δ ∈ s, t δ • b δ, fun γ => ?_⟩
  have e1 : b γ + integral_matrix_over_ring ℚ (π γ) * ∑ δ ∈ s, t δ • b δ = ∑ δ ∈ s, t δ • b (γ * δ) := by
    simp only [hb, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul, Matrix.mul_sum, Matrix.mul_smul]
  have e2 : ∑ δ ∈ s, t δ • (b (γ * δ) - P (b (γ * δ))) = ∑ δ ∈ s, t δ • (b δ - P (b δ)) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hs _ ⟨(i, j), rfl⟩ γ
  simp only [smul_sub, Finset.sum_sub_distrib] at e2
  rw [e1, sub_eq_sub_iff_sub_eq_sub.1 e2]
  exact K.sub_mem (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _)) (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _))

section
variable {Γ : Type} [Group Γ] {π : Γ →* GermExpressionBound g} {b : Γ → is_projective_tensor_power g r ℚ} {c : Γ → IteratedIdealBounds r ℚ} {B : Submodule ℚ (is_projective_tensor_power g r ℚ)}
  {L : Sub r}

theorem functional_vanishes_on_subspace (A : StableRepresentationConditions π b c B L) {μ : Γ → is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ} (hμ : ∀ x, (fun γ => μ γ x) ∈ exists_nonzero_coeff_expansion π)
    (h : (fun γ => μ γ (b γ)) ∈ exists_nonzero_coeff_expansion π) (δ : Γ) : ∀ x ∈ B, μ δ x = 0 := by
  have e : ∀ γ δ, μ δ (b γ) = ∑ a : power_series_order_ideal g × Fin r, μ δ (single a.1 a.2 1) * b γ a.1 a.2 := fun γ δ => by
    rw [linear_map_eq_sum_matrix_units]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine A.comparison_of_bifiltration _ (deriv_variable_eq_neg_sum (A := Subalgebra.toSubmodule (exists_nonzero_coeff_expansion π)) (sum_mem_of_right_translation_stability g Γ π _ (power_series_order_ideal g × Fin r)
    (fun a γ => μ γ (single a.1 a.2 1)) (fun a γ => b γ a.1 a.2) (fun f hf n hn => (exists_nonzero_coeff_expansion π).mul_mem hf hn)
    (fun n hn δ => right_translate_mem_expansion hn δ) (fun a => ⟨hμ _, fun δ => ?_⟩) (deriv_variable_eq_neg_sum h fun γ => (e γ γ).symm) δ) fun γ => e γ δ)
  exact deriv_variable_eq_neg_sum ((chain_matrix_representation.mul (chain_matrix_const (b δ))) a.1 a.2) fun γ => by rw [A.automorphy_factor_action.matrix_bound_mul_1, Matrix.add_apply, add_sub_cancel_left]

theorem differential_height_of_unit_implication (A : StableRepresentationConditions π b c B L) (l : IteratedIdealBounds r ℚ →ₗ[ℚ] ℚ) (q : is_projective_tensor_power g r ℚ →ₗ[ℚ] is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ)
    {ν : Γ → is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ} {n : Γ → ℚ} (hν : ∀ x, (fun γ => ν γ x) ∈ exists_nonzero_coeff_expansion π) (hn : n ∈ exists_nonzero_coeff_expansion π)
    (h : ∀ γ, l (c γ) + q (b γ) (b γ) = ν γ (b γ) + n γ) : (∀ S ∈ L, l S = 0) ∧ ∀ x ∈ B, q x x = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : is_projective_tensor_power g r ℚ →ₗ[ℚ] is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ, ∀ x y, β x y = 2⁻¹ * l (bilinear_operation_bound x y) + q x y + q y x :=
    ⟨(2⁻¹ : ℚ) • (tensor_power_pairing ℚ).compr₂ l + q + q.flip, fun _ _ => rfl⟩
  have hy : ∀ δ, ChainMatrixConditions π fun γ => integral_matrix_over_ring ℚ (π γ) * b δ := fun δ => chain_matrix_representation.mul (chain_matrix_const _)
  have h1 : ∀ δ, ∀ x ∈ B, β x (b δ) = ν δ x - ν 1 x := by
    intro δ x hx
    have h2 := functional_vanishes_on_subspace A (μ := fun γ => β.flip (integral_matrix_over_ring ℚ (π γ) * b δ) - ν (γ * δ) + ν γ)
      (fun x => add_mem_coefficient_space (expansion_mem_sub ((hy δ).polynomial_expression_bound_map_of_monomials (β x)) (right_translate_mem_expansion (hν x) δ)) (hν x))
      (deriv_variable_eq_neg_sum (expansion_mem_sub (expansion_mem_sub (add_mem_coefficient_space ((hy δ).pro_100 (μ := fun γ => ν (γ * δ)) fun x => right_translate_mem_expansion (hν x) δ)
        (expansion_mem_sub (right_translate_mem_expansion hn δ) hn)) (constant_mem_expansion (l (c δ))))
        ((hy δ).pro_100 (μ := fun γ => q (integral_matrix_over_ring ℚ (π γ) * b δ)) fun x => (hy δ).polynomial_expression_bound_map_of_monomials (q.flip x))) fun γ => by
        have e1 := h (γ * δ)
        have e2 := h γ
        rw [A.automorphy_factor_action.coeff_mul_sub_extremes_mem, A.automorphy_factor_action.matrix_bound_mul_1] at e1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, hβ,
          smul_eq_mul] at e1 ⊢
        linarith) 1 x hx
    simp only [map_one, integral_matrix_one, Matrix.one_mul, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply] at h2
    linarith
  have h2 : ∀ x ∈ B, ∀ y ∈ B, β x y = 0 := fun x hx =>
    A.comparison_of_bifiltration _ (deriv_variable_eq_neg_sum (expansion_mem_sub (hν x) (constant_mem_expansion (ν 1 x))) fun δ => h1 δ x hx)
  have h3 : ∀ x ∈ B, q x x = 0 := fun x hx => by
    have := h2 x hx x hx
    rw [hβ, bilinear_self_eq_zero, map_zero] at this
    linarith
  have h4 : ∀ x ∈ B, ∀ y ∈ B, l (bilinear_operation_bound x y) = 0 := fun x hx y hy => by
    have e1 := h2 x hx y hy
    have e2 := h2 y hy x hx
    rw [hβ] at e1 e2
    rw [bilinear_operation_skew y x, map_neg] at e2
    linarith
  have h5 : ∀ γ, l (c γ) = ν 1 (b γ) + n γ := fun γ => by
    have e1 := h γ
    have e2 := h1 γ _ (A.mem γ).1
    rw [h2 _ (A.mem γ).1 _ (A.mem γ).1] at e2
    rw [h3 _ (A.mem γ).1] at e1
    linarith
  have abv_100 : ∀ γ δ, ν 1 (integral_matrix_over_ring ℚ (π γ) * b δ) - ν 1 (b δ) = n γ + n δ - n (γ * δ) := fun γ δ => by
    have e1 := h5 (γ * δ)
    rw [A.automorphy_factor_action.coeff_mul_sub_extremes_mem, A.automorphy_factor_action.matrix_bound_mul_1, map_add, map_add, map_add, map_smul, h4 _ (A.mem γ).1 _ (A.trace_span_of_paired_scalars γ _ (A.mem δ).1),
      smul_zero, h5, h5] at e1
    linarith
  have h7 : ∀ γ δ, n (γ * δ) = n γ + n δ := fun γ δ => by
    have e1 : ν 1 (integral_matrix_over_ring ℚ (π γ) * b δ) - ν 1 (b δ) = 0 :=
      A.comparison_of_bifiltration (ν 1 ∘ₗ mulLeftLinearMap (Fin r) ℚ (integral_matrix_over_ring ℚ (π γ)) - ν 1)
        (deriv_variable_eq_neg_sum (expansion_mem_sub (add_mem_coefficient_space (constant_mem_expansion (n γ)) hn) (coefficient_space_left_translate hn γ)) fun δ => abv_100 γ δ) _ (A.mem δ).1
    linarith [abv_100 γ δ]
  obtain ⟨s, t, ht, hs⟩ := A.mean {n} (Set.finite_singleton _) (Set.singleton_subset_iff.2 hn)
  refine ⟨A.finite_bound_of_embedding_weights l (-ν 1) h4 fun γ => ?_, h3⟩
  have e1 := hs n rfl γ
  simp only [h7, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht] at e1
  rw [h5, LinearMap.neg_apply]
  linarith

def exists_symplectic_action_with_shift (π : Γ →* GermExpressionBound g) (b : Γ → is_projective_tensor_power g r ℚ) : Submodule ℚ (Γ → ℚ) where
  carrier := {f | ∃ ν : Γ → is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ, (∀ x, (fun γ => ν γ x) ∈ exists_nonzero_coeff_expansion π) ∧
    ∃ n ∈ exists_nonzero_coeff_expansion π, ∀ γ, f γ = ν γ (b γ) + n γ}
  zero_mem' := ⟨0, fun _ => constant_mem_expansion 0, 0, zero_mem _, fun _ => by simp⟩
  add_mem' := fun ⟨ν, h1, n, h2, h3⟩ ⟨ν', h_loc_21736, n', h2', h_loc_24669⟩ =>
    ⟨ν + ν', fun x => add_mem_coefficient_space (h1 x) (h_loc_21736 x), n + n', add_mem h2 h2', fun γ => by
      simp only [Pi.add_apply, LinearMap.add_apply, h3, h_loc_24669]; ring⟩
  smul_mem' := fun a _ ⟨ν, h1, n, h2, h3⟩ =>
    ⟨a • ν, fun x => coeff_expansion_mul_mem (constant_mem_expansion a) (h1 x), a • n, (exists_nonzero_coeff_expansion π).smul_mem h2 a, fun γ => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, h3, smul_add]⟩
end

theorem finrank_adjoin_le_card_of_galois_labels : height_bound_condition_3 := by
  intro g r Γ _ π b c B L A l q μ m hl hq hμ hm h
  have hy : ∀ δ, ChainMatrixConditions π fun γ => integral_matrix_over_ring ℚ (π γ) * b δ := fun δ => chain_matrix_representation.mul (chain_matrix_const _)
  let mm : (Fin r × Fin r) ⊕ (power_series_order_ideal g × Fin r) × (power_series_order_ideal g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => l γ (single a.1 a.2 1)) fun a γ => q γ (single a.1.1 a.1.2 1) (single a.2.1 a.2.2 1)
  let tt : (Fin r × Fin r) ⊕ (power_series_order_ideal g × Fin r) × (power_series_order_ideal g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => c γ a.1 a.2) fun a γ => b γ a.1.1 a.1.2 * b γ a.2.1 a.2.2
  have e : ∀ γ δ, ∑ a, mm a δ * tt a γ = l δ (c γ) + q δ (b γ) (b γ) := fun γ δ => by
    rw [Fintype.sum_sum_type, linear_map_eq_sum_matrix_units (l δ), linear_map_eq_sum_matrix_units (q δ), LinearMap.sum_apply,
      Fintype.sum_prod_type (α₁ := power_series_order_ideal g × Fin r)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [LinearMap.smul_apply, linear_map_eq_sum_matrix_units (q δ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => by simp only [mm, tt, Sum.elim_inr, smul_eq_mul]; ring
  have k : ∀ δ, (∀ S ∈ L, l δ S = 0) ∧ ∀ x ∈ B, q δ x x = 0 := by
    intro δ
    obtain ⟨ν, h1, n, h2, h3⟩ := sum_mem_of_right_translation_stability g Γ π (exists_symplectic_action_with_shift π b) _ mm tt
      (fun f hf _ ⟨ν, h1, n, h2, h3⟩ => ⟨fun γ => f γ • ν γ, fun x => coeff_expansion_mul_mem hf (h1 x), f * n, mul_mem hf h2,
        fun γ => by simp only [Pi.mul_apply, LinearMap.smul_apply, h3, smul_eq_mul, mul_add]⟩)
      (fun _ ⟨ν, h1, n, h2, h3⟩ δ => ⟨fun γ => ν (γ * δ), fun x => right_translate_mem_expansion (h1 x) δ, _,
        add_mem_coefficient_space ((hy δ).pro_100 (μ := fun γ => ν (γ * δ)) fun x => right_translate_mem_expansion (h1 x) δ) (right_translate_mem_expansion h2 δ), fun γ => by
          simp only [h3, A.automorphy_factor_action.matrix_bound_mul_1, map_add, add_assoc]⟩)
      (by
        rintro (a | a)
        · refine ⟨hl _, fun δ => ⟨fun γ => (2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ
            (tensor_power_pairing ℚ).flip (integral_matrix_over_ring ℚ (π γ) * b δ), fun x => (hy δ).polynomial_expression_bound_map_of_monomials ((2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ tensor_power_pairing ℚ x),
            _, constant_mem_expansion (c δ a.1 a.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inl, A.automorphy_factor_action.coeff_mul_sub_extremes_mem, Matrix.add_apply, Matrix.smul_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, tensor_power_pairing_eq, entryLinearMap_apply]
          ring
        · refine ⟨hq _ _, fun δ => ⟨fun γ => (integral_matrix_over_ring ℚ (π γ) * b δ) a.2.1 a.2.2 • entryLinearMap ℚ ℚ a.1.1 a.1.2 +
            (integral_matrix_over_ring ℚ (π γ) * b δ) a.1.1 a.1.2 • entryLinearMap ℚ ℚ a.2.1 a.2.2,
            fun x => add_mem_coefficient_space (coeff_expansion_mul_mem (hy δ _ _) (constant_mem_expansion _)) (coeff_expansion_mul_mem (hy δ _ _) (constant_mem_expansion _)),
            _, coeff_expansion_mul_mem (hy δ a.1.1 a.1.2) (hy δ a.2.1 a.2.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inr, A.automorphy_factor_action.matrix_bound_mul_1, Matrix.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
            entryLinearMap_apply, smul_eq_mul]
          ring)
      ⟨-μ, fun x => neg_mem (hμ x), -m, neg_mem hm, fun γ => by
        simp only [e, Pi.neg_apply, LinearMap.neg_apply]; linarith [h γ]⟩ δ
    exact differential_height_of_unit_implication A _ _ h1 h2 fun γ => by rw [← e, ← h3]
  have h1 : ∀ γ, μ γ (b γ) = -m γ := fun γ => by
    have := h γ
    rw [(k γ).1 _ (A.mem γ).2, (k γ).2 _ (A.mem γ).1] at this
    linarith
  have h2 := functional_vanishes_on_subspace A hμ (deriv_variable_eq_neg_sum (neg_mem hm) h1)
  exact fun γ => ⟨(k γ).1, fun x hx => ⟨(k γ).2 x hx, h2 γ x hx⟩, by
    rw [← neg_eq_zero, ← h1, h2 γ _ (A.mem γ).1]⟩

theorem analytic_submodule_criterion : analytic_polynomial_of_torsion_points := fun _ => sum_mem_of_right_translation_stability
theorem ideal_degree_of_height_bound : height_bound_of_valuation_bound := fun _ _ => finrank_adjoin_le_card_of_galois_labels

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
