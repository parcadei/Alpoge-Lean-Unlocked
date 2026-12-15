import P.RationalBoxApproximation_M64158

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.matrix_descent_1
open Matrix Complex differential_continuity_condition.OrthogonalCoordinateConditions
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation Lie is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → WittCoordinateLift g → WittCoordinateLift g} {j : G → WittCoordinateLift g → ℂ} {w k : ℕ} {f : WittCoordinateLift g → ℂ}

theorem symplectic_transform_formula (Y : upper_half_plane_relation g ℝ) : (Yᵀ * Y).trace = ∑ x : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g), Y x.1 x.2 ^ 2 := by
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, sq]

theorem trace_transpose_mul_nonneg (Y : upper_half_plane_relation g ℝ) : 0 ≤ (Yᵀ * Y).trace := symplectic_transform_formula Y ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem valuation_comparison_of_local_agreement (ψ : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ) : ∃ C : ℝ, ∀ Y, 1 + ((ψ Y)ᵀ * ψ Y).trace ≤ C * (1 + (Yᵀ * Y).trace) := by
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ Y, ((ψ Y)ᵀ * ψ Y).trace ≤ (Yᵀ * Y).trace * c := by
    refine ⟨∑ y : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g), ∑ x : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g),
      ψ (single x.1 x.2 1) y.1 y.2 ^ 2, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, fun Y => ?_⟩
    rw [symplectic_transform_formula, symplectic_transform_formula, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => le_trans (le_of_eq ?_) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have h1 : Y = ∑ x : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g), Y x.1 x.2 • single x.1 x.2 (1 : ℝ) := by
      rw [Fintype.sum_prod_type]
      simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single Y
    conv_lhs => rw [h1, map_sum, Matrix.sum_apply]
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨1 + c, fun Y => ?_⟩
  nlinarith [hc Y, trace_transpose_mul_nonneg Y]

theorem det_im_pos {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : 0 < (τ.map im).det := PosDef.det_pos h.1.2

theorem cocycle_eval_ne_zero (D : ApproximateRootTranslations 𝔥 a j w) (γ : G) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : j γ τ ≠ 0 := fun h0 => by
  have := D.exists_universal_support_polynomial γ τ h
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact (pow_pos (det_im_pos h) w).ne this

def height_estimate_of_quartic_duplication (a : G → WittCoordinateLift g → WittCoordinateLift g) (j : G → WittCoordinateLift g → ℂ) (k : ℕ) (f : WittCoordinateLift g → ℂ) (γ : G) (τ : WittCoordinateLift g) : ℂ := f (a γ τ) / j γ τ ^ k

def GradedFractionGenerators (𝔥 : Lie g) (e : ℕ) (f : WittCoordinateLift g → ℂ) : Prop := DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ∀ Y,
  is_compatible_complex_structure_1 τ Y → ‖f τ‖ ^ 2 * (τ.map im).det ^ e ≤ C * (1 + (Yᵀ * Y).trace) ^ n

theorem graded_fraction_generators_prod {ι : Type} {e : ℕ} (F : ι → WittCoordinateLift g → ℂ) (h : ∀ i, GradedFractionGenerators 𝔥 e (F i)) (s : Finset ι) :
    GradedFractionGenerators 𝔥 (e * s.card) fun τ => ∏ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨differentiableOn_const 1, 1, 0, fun τ _ Y _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨h1, C, n, h2⟩ := h i
    obtain ⟨h3, C', n', h4⟩ := ih
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨DifferentiableOn.mul h1 h3, C * C', n + n', fun τ hτ Y hY => ?_⟩
    have p := det_im_pos hτ
    rw [norm_mul, mul_pow, mul_add_one, add_comm _ e, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
    exact mul_le_mul (h2 τ hτ Y hY) (h4 τ hτ Y hY) (by positivity) (le_trans (by positivity) (h2 τ hτ Y hY))

theorem translate_preserves_graded_generators (D : ApproximateRootTranslations 𝔥 a j w) (h : GradedFractionGenerators 𝔥 (w * k) f) (γ : G) : GradedFractionGenerators 𝔥 (w * k) (height_estimate_of_quartic_duplication a j k f γ) := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := valuation_comparison_of_local_agreement ψ
  have a1 := DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.integral_of_derivation_valuation_bounds γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1
  have a2 := (DifferentiableOn.pow (D.integral_of_derivation_valuation_bounds γ).1 k).inv fun τ hτ => pow_ne_zero k (cocycle_eval_ne_zero D γ hτ)
  refine ⟨(a1.mul a2).congr fun τ _ => div_eq_mul_inv _ _, |C| * C' ^ n, n, fun τ hτ Y hY => ?_⟩
  have h5 := h2 _ ((D.mul τ hτ).2 γ).1 _ (h3 τ hτ Y hY)
  have abv_100 : 0 ≤ 1 + ((ψ Y)ᵀ * ψ Y).trace := add_nonneg zero_le_one (trace_transpose_mul_nonneg _)
  have h7 : ‖j γ τ‖ ≠ 0 := norm_ne_zero_iff.2 (cocycle_eval_ne_zero D γ hτ)
  rw [height_estimate_of_quartic_duplication, norm_div, norm_pow, pow_mul, ← D.exists_universal_support_polynomial γ τ hτ, mul_pow, div_pow, pow_right_comm _ k 2, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ h7)), ← pow_mul, mul_assoc, ← mul_pow]
  exact h5.trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ abv_100 (h4 Y) n) (pow_nonneg abv_100 n) (abs_nonneg C))

theorem slash_action_transform (D : ApproximateRootTranslations 𝔥 a j w) (γ δ : G) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) :
    height_estimate_of_quartic_duplication a j k f γ (a δ τ) = j δ τ ^ k * height_estimate_of_quartic_duplication a j k f (γ * δ) τ := by
  obtain ⟨h1, h2⟩ := ((D.mul τ h).2 δ).2 γ
  rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, h1, h2, mul_pow, ← mul_div_assoc, mul_comm, mul_div_mul_right _ _ (pow_ne_zero _ (cocycle_eval_ne_zero D δ h))]

theorem slash_action_eq_of_coset (D : ApproximateRootTranslations 𝔥 a j w) {Λ : Subgroup G} (hf : IsForm_1 𝔥 a j w Λ k f) {γ δ : G} (hγ : γ * δ⁻¹ ∈ Λ)
    {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : height_estimate_of_quartic_duplication a j k f γ τ = height_estimate_of_quartic_duplication a j k f δ τ := by
  obtain ⟨h0, h3⟩ := (D.mul τ h).2 δ
  obtain ⟨h1, h2⟩ := h3 (γ * δ⁻¹)
  rw [inv_mul_cancel_right] at h1 h2
  rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, h1, h2, hf.inv _ hγ _ h0, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (cocycle_eval_ne_zero D _ h0))]

theorem specialization_ne_of_nonzero (D : ApproximateRootTranslations 𝔥 a j w) (γ : G) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : height_estimate_of_quartic_duplication a j k f γ τ = 0 ↔ f (a γ τ) = 0 := by
  rw [height_estimate_of_quartic_duplication, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (cocycle_eval_ne_zero D γ h))]

theorem isi_100 : matrix_descent_1 := by
  intro g 𝔥 G _ a j w D Λ f ⟨k, hf⟩
  have h0 := fun γ => translate_preserves_graded_generators D ⟨hf.holo, hf.scaled_span_pow_mul_mem⟩ γ
  refine ⟨fun hN γ => ⟨_, ⟨k, (h0 γ).1, fun δ hδ τ hτ => ?_, (h0 γ).2⟩, fun τ hτ => specialization_ne_of_nonzero D γ hτ⟩, fun hI Γ => ?_⟩
  · rw [slash_action_transform D _ _ hτ, slash_action_eq_of_coset D hf (hN.conj_mem δ hδ γ) hτ]
  haveI := Fintype.ofFinite (Γ ⧸ Λ.subgroupOf Γ)
  have h1 : ∀ (x : Γ) (q : Γ ⧸ Λ.subgroupOf Γ), (x : Γ ⧸ Λ.subgroupOf Γ) = q → ∀ τ ∈ exists_uniform_specialization_bounds 𝔥,
      height_estimate_of_quartic_duplication a j k f x.1⁻¹ τ = height_estimate_of_quartic_duplication a j k f q.out.1⁻¹ τ := fun x q e τ hτ => slash_action_eq_of_coset D hf (by
    rw [inv_inv]
    exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (e.trans q.out_eq.symm))) hτ
  have h2 := graded_fraction_generators_prod (fun q : Γ ⧸ Λ.subgroupOf Γ => height_estimate_of_quartic_duplication a j k f q.out.1⁻¹) (fun q => h0 _) Finset.univ
  rw [mul_assoc] at h2
  refine ⟨_, ⟨_, h2.1, fun δ hδ τ hτ => ?_, h2.2⟩, fun τ hτ => ?_⟩
  · rw [pow_mul, ← Finset.prod_const, ← Equiv.prod_comp (MulAction.toPerm (⟨δ, hδ⟩ : Γ)⁻¹)
      fun q : Γ ⧸ Λ.subgroupOf Γ => height_estimate_of_quartic_duplication a j k f q.out.1⁻¹ τ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [slash_action_transform D _ _ hτ, MulAction.toPerm_apply, ← h1 ((⟨δ, hδ⟩ : Γ)⁻¹ * q.out) _
      (MulAction.Quotient.coe_smul_out _ (⟨δ, hδ⟩ : Γ)⁻¹ q) τ hτ]
    simp
  · rw [Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨q, _, h⟩ => ⟨_, inv_mem q.out.2, (specialization_ne_of_nonzero D _ hτ).1 h⟩, fun ⟨γ, hγ, h⟩ =>
      ⟨_, Finset.mem_univ _, (h1 (⟨γ, hγ⟩ : Γ)⁻¹ _ rfl τ hτ).symm.trans ((specialization_ne_of_nonzero D _ hτ).2 ?_)⟩⟩
    simpa using h

end differential_continuity_condition.matrix_descent_1
