module
public import P.LocalHeightFamilyBound_M14741
public import P.ExistsJumpBound_M84430
public import P.EllipticRelationDescent_M34673

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {Γ : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ}

theorem LocalHeightFamily.UniformBasisBound.separated_basis_coordinate_bound (hΓ : polynomial_system_local_height_estimate Γ) (hs : s.SeparatedBasisData) (hb : s.UniformBasisBound b) (hd : d ≤ b)
    {V : LocalHeightFamily hT s d Unit} (hV : V.UniformBasisBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (blo_104 : (jump_1^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (two_mul_sub_one_mul_pred s.σ.g (4 * (8 * s.σ.g - 8)))) :
    Real.exp (-((m : ℝ)⁻¹ * V.J ())) ≤ V.lam () ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, a⟩ := by
  have hG := hΓ.1
  set H := jump_1^[7] Γ
  have hH : Num_100 H := hG.prime_power_window_iterate_jump_1 7
  have log_height_le_of_size_bound : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).one_le_prod_max_abs_1
  by_contra hlt
  obtain ⟨R, A, hR, hA, aev_102⟩ := hV.exists_jump_bound hG hb hd hm hmb
  have hJ1 : ((jump_1 Γ b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ log_height_le_of_size_bound) blo_104
    exact_mod_cast hG.le_jump_iterate_of_le (k := 1) le_rfl (by norm_num)
  obtain ⟨U, q, hU⟩ := aev_102 () hJ1
  have root : Fin s.β.r := ⟨0, by have := (V.C ()).two_le; omega⟩
  obtain ⟨τ, hτ, ⟨F⟩⟩ := hU.perfect_field_injective_family hT (not_le.1 hlt).le root
  have h_mem_1670 : b ≤ H b := (hH.weight_lt_of_boundary_bound b).le
  have hb2 : b ≤ H^[2] b := hH.le_iterate_of_growth 2 b
  have h_loc_1282 : R ≤ H b := hG.le_jump_iterate_of_le (k := 1) hR (by norm_num)
  have h_le_1613 : A ≤ H b := hG.le_jump_iterate_of_le (k := 1) hA (by norm_num)
  have h_le_8393 : s.UniformBasisBound (H b) := hb.mono h_mem_1670
  have height_linear_forms_le : ∀ {x : ℕ}, x ≤ jump_1 Γ (H b) → x ≤ H^[2] b := fun {x} hx => by
    have h := hG.le_iterate_jump_succ (k := 1) (l := 7) (i := 1) (x := x) (b := b) (by norm_num)
      (by rw [Function.iterate_one, Function.iterate_one]; exact hx)
    exact h
  have hlt' := F.local_height_family_bound hΓ hs (hb.mono hb2) (hd.trans hb2) (hV.mono hb2) hm (hmb.trans hb2)
    (height_linear_forms_le (τ.card_le_jump_of_uniform_basis_bound hG h_le_8393)) (height_linear_forms_le (τ.fiber_card_mul_image_card_le hG h_le_8393 h_loc_1282))
    ((τ.uniform_basis_bound_chart hG h_le_8393 h_loc_1282 h_le_1613 hτ).mono (height_linear_forms_le le_rfl)) rfl (fun _ => rfl)
  have h_le_909 : H^[100] (H^[2] b) ≤ jump_1^[8] Γ b := by
    rw [← Function.iterate_add_apply]
    exact hG.le_jump_succ_of_le_iterate (k := 7) (by norm_num) le_rfl
  have : ((H^[100] (H^[2] b) : ℕ) : ℝ) * (V.X ()).size ≤ V.J () :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_909) log_height_le_of_size_bound) blo_104
  exact absurd hlt' (not_lt.2 this)

end w_arith.scalar_extension_condition_1
