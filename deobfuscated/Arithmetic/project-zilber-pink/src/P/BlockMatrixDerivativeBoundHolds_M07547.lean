import Mathlib
import P.ProjCompSmulAdd_M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

variable {g : ℕ}

private lemma exists_sym_entry_index (i j : Fin g) : ∃ p : right_index_finset g, ∀ w : invariant_forms_submodule g, sym w i j = w p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun w => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun w => by simp [sym, h]⟩

private lemma is_open_pos_def_locus {X : Type} [TopologicalSpace X] {n : Type} [Fintype n]
    (M : X → Matrix n n ℝ) (hM : Continuous M) (hS : ∀ x, (M x).IsHermitian) :
    IsOpen {x | (M x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hc : Continuous fun z : X × (n → ℝ) => z.2 ⬝ᵥ (M z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have exi_115 : ∀ᶠ x in 𝓝 x0, ∀ y ∈ sphere (0 : n → ℝ) 1, 0 < y ⬝ᵥ (M x *ᵥ y) := by
    apply (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hpos : 0 < y ⬝ᵥ (M x0 *ᵥ y) := by
      simpa using hx0.dotProduct_mulVec_pos hy0
    exact (hc.tendsto (x0, y)).eventually (lt_mem_nhds hpos)
  filter_upwards [exi_115] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hS x) fun y hy => ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  simp only [star_trivial]
  by_contra hq
  replace hq := not_lt.mp hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hi).le hq]

private lemma analytic_matrix_block_operations {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {l m n o : Type} {A : E → Matrix n l 𝕜} {B : E → Matrix n m 𝕜}
    {C : E → Matrix o l 𝕜} {D : E → Matrix o m 𝕜} (hA : matrix_analytic_on 𝕜 A s) (hB : matrix_analytic_on 𝕜 B s)
    (hC : matrix_analytic_on 𝕜 C s) (hD : matrix_analytic_on 𝕜 D s) :
    matrix_analytic_on 𝕜 (fun x => fromBlocks (A x) (B x) (C x) (D x)) s := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

private lemma matrix_analytic_on_neg {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A : E → Matrix m n 𝕜} (hA : matrix_analytic_on 𝕜 A s) :
    matrix_analytic_on 𝕜 (fun x => -A x) s := fun i j => fun x hx => (hA i j x hx).neg

private lemma matrix_analytic_on_add {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A B : E → Matrix m n 𝕜} (hA : matrix_analytic_on 𝕜 A s)
    (hB : matrix_analytic_on 𝕜 B s) : matrix_analytic_on 𝕜 (fun x => A x + B x) s := fun i j =>
  fun x hx => (hA i j x hx).add (hB i j x hx)

private lemma matrix_analytic_on_const_1 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} (A : Matrix m n 𝕜) : matrix_analytic_on 𝕜 (fun _ : E => A) s :=
  fun _ _ => analyticOnNhd_const

private lemma matrix_analytic_on_sym (s : Set (invariant_forms_submodule g)) : matrix_analytic_on ℂ (fun v : invariant_forms_submodule g => sym v) s := by
  intro i j
  obtain ⟨p, hp⟩ := exists_sym_entry_index (g := g) i j
  simp only [hp]
  exact (ContinuousLinearMap.proj (R := ℂ) p).analyticOnNhd s

private lemma analytic_real_imaginary_symmetric_parts (s : Set (invariant_forms_submodule g)) :
    matrix_analytic_on ℝ (fun v : invariant_forms_submodule g => (sym v).map re) s ∧ matrix_analytic_on ℝ (fun v : invariant_forms_submodule g => (sym v).map im) s := by
  constructor <;>
  · intro i j
    obtain ⟨p, hp⟩ := exists_sym_entry_index (g := g) i j
    simp only [map_apply, hp]
    first
    | exact (reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s
    | exact (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s

private lemma mem_weight_iff_im_pos_def (hJ2 : mutual_dependence_and_separation_1) (v : invariant_forms_submodule g) :
    v ∈ weight_submonoid g ↔ ((sym v).map im).PosDef := by
  have hs := ((hJ2 g).2.1 v).2
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma complexification_conjugation_eq (γ : GermExpressionBound g) (b : upper_half_plane_relation g ℝ) :
    (period_relation_action ℝ γ b).map ofReal = integral_matrix_over_ring ℂ γ * b.map ofReal * integral_matrix_over_ring ℂ γ⁻¹ := by
  have commuting_matrix_polynomial_relation : ∀ δ : GermExpressionBound g, (integral_matrix_over_ring ℝ δ).map ofReal = integral_matrix_over_ring ℂ δ := fun δ => by
    ext i j
    simp [integral_matrix_over_ring]
  have hm : ∀ M N : upper_half_plane_relation g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  simp only [period_relation_action, hm, commuting_matrix_polynomial_relation]

private lemma integral_matrix_inv_mul_1 (γ : GermExpressionBound g) : integral_matrix_over_ring ℂ γ⁻¹ * integral_matrix_over_ring ℂ γ = 1 := by
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : integral_matrix_over_ring ℂ γ⁻¹ * integral_matrix_over_ring ℂ γ = ((γ⁻¹).1 * γ.1).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [h2, h1]
  simp

theorem block_matrix_derivative_bound_holds : derivative_bound_of_block_matrix := by
  intro dedekind_valuation hJ1 hJ2 g
  refine ⟨?_, ?_, fun γ => ⟨?_, fun v wed_100 => ?_⟩⟩
  ·
    have h_loc_4613 : weight_submonoid g = {v : invariant_forms_submodule g | ((sym v).map im).PosDef} :=
      Set.ext fun v => mem_weight_iff_im_pos_def hJ2 v
    rw [h_loc_4613]
    refine is_open_pos_def_locus _ ?_ fun v => ?_
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p, hp⟩ := exists_sym_entry_index (g := g) i j
      simp only [map_apply, hp]
      exact continuous_im.comp (continuous_apply p)
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, map_apply]
      rw [((hJ2 g).2.1 v).2.apply i j]
  ·
    obtain ⟨hmul, -, hinv⟩ := dedekind_valuation ℝ (invariant_forms_submodule g) (weight_submonoid g)
    obtain ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ := analytic_real_imaginary_symmetric_parts (g := g) (weight_submonoid g)
    have hY : matrix_analytic_on ℝ (fun v : invariant_forms_submodule g => ((sym v).map im)⁻¹) (weight_submonoid g) :=
      (hinv _ _ has_fderiv_at_im_of_has_deriv_at).2.2 fun v wed_100 => ((mem_weight_iff_im_pos_def hJ2 v).1 wed_100).det_pos.ne'
    have hXY := (hmul _ _ _ _ _ twisted_real_part_cosine_bound hY).1
    have h_loc_23029 := (hmul _ _ _ _ _ hXY twisted_real_part_cosine_bound).1
    have hYX := (hmul _ _ _ _ _ hY twisted_real_part_cosine_bound).1
    exact analytic_matrix_block_operations hXY (matrix_analytic_on_neg (matrix_analytic_on_add has_fderiv_at_im_of_has_deriv_at h_loc_23029)) hY (matrix_analytic_on_neg hYX)
  ·
    obtain ⟨hmul, -, hinv⟩ := dedekind_valuation ℂ (invariant_forms_submodule g) (weight_submonoid g)
    have hs := matrix_analytic_on_sym (g := g) (weight_submonoid g)
    have hden : matrix_analytic_on ℂ (fun v : invariant_forms_submodule g => den γ.1 (sym v)) (weight_submonoid g) :=
      matrix_analytic_on_add (hmul _ _ _ _ _ (matrix_analytic_on_const_1 _) hs).1 (matrix_analytic_on_const_1 _)
    have h_loc_4709 : matrix_analytic_on ℂ (fun v : invariant_forms_submodule g => (den γ.1 (sym v))⁻¹) (weight_submonoid g) :=
      (hinv _ _ hden).2.2 fun v wed_100 => ((hJ2 g).2.2.2 γ v wed_100).1
    have hnum : matrix_analytic_on ℂ (fun v : invariant_forms_submodule g =>
        (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (weight_submonoid g) :=
      matrix_analytic_on_add (hmul _ _ _ _ _ (matrix_analytic_on_const_1 _) hs).1 (matrix_analytic_on_const_1 _)
    have hact := (hmul _ _ _ _ _ hnum h_loc_4709).1
    exact AnalyticOnNhd.pi fun p => hact p.1.1 p.1.2
  ·
    obtain ⟨hd, hmem, heq, -⟩ := (hJ2 g).2.2.2 γ v wed_100
    have hτ : sym v ∈ exi_130 g := wed_100
    have hτ' : sym (act_on_analytic_coordinates γ v) ∈ exi_130 g := hmem
    have hcx := (hJ1 g _ hτ).1
    obtain ⟨h_loc_22048, -, hinj⟩ := hJ1 g _ hτ'
    set P := fromRows (sym v) (1 : WittCoordinateLift g)
    set P' := fromRows (sym (act_on_analytic_coordinates γ v)) (1 : WittCoordinateLift g)
    set d := den γ.1 (sym v)
    have h_diff_20 : d * d⁻¹ = 1 := mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)
    have hP' : P' = integral_matrix_over_ring ℂ γ * P * d⁻¹ := by
      rw [heq, Matrix.mul_assoc, h_diff_20, Matrix.mul_one]
    have valuation_test_element : (period_relation_action ℝ γ (lift_paired_indices v)).map ofReal * P' = I • P' := by
      rw [complexification_conjugation_eq, hP']
      calc integral_matrix_over_ring ℂ γ * (lift_paired_indices v).map ofReal * integral_matrix_over_ring ℂ γ⁻¹ * (integral_matrix_over_ring ℂ γ * P * d⁻¹)
          = integral_matrix_over_ring ℂ γ * ((coordinate_relation_set (sym v)).map ofReal * P) * d⁻¹ := by
            simp only [lift_paired_indices, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (integral_matrix_over_ring ℂ γ⁻¹), integral_matrix_inv_mul_1, Matrix.one_mul]
        _ = I • (integral_matrix_over_ring ℂ γ * P * d⁻¹) := by
            rw [hcx, Matrix.mul_smul, Matrix.smul_mul]
    symm
    rw [← sub_eq_zero]
    apply hinj
    have h_loc_7118 : (lift_paired_indices (act_on_analytic_coordinates γ v)).map ofReal * P' = I • P' := h_loc_22048
    rw [Matrix.map_sub, Matrix.sub_mul, valuation_test_element, h_loc_7118, sub_self]
    exact fun a b => ofReal_sub a b

end SiegelGeometry.holds_for_admissible_forms
