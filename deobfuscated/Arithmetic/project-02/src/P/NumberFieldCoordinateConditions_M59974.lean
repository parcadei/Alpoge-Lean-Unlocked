import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace valuation_property_of_algebra
open KaehlerDifferential

variable {E K : Type} [Field E] [Field K] [Algebra E K]

def Num_100 (R : Subring K) (κ : K) (ϑ : Ω[K⁄E]) (g : K) : Prop :=
  ∃ e ∈ R, D E K g = (e * κ) • ϑ

theorem prime_power_window_mul {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g h : K} (hg : g ∈ R) (hh : h ∈ R)
    (hg' : Num_100 R κ ϑ g) (hh' : Num_100 R κ ϑ h) : Num_100 R κ ϑ (g * h) := by
  obtain ⟨e₁, he₁, h₁⟩ := hg'
  obtain ⟨e₂, he₂, h₂⟩ := hh'
  refine ⟨g * e₂ + h * e₁, add_mem (mul_mem hg he₂) (mul_mem hh he₁), ?_⟩
  rw [Derivation.leibniz, h₁, h₂, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem prime_power_window_inv {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g : K} (hg : g⁻¹ ∈ R)
    (hg' : Num_100 R κ ϑ g) : Num_100 R κ ϑ g⁻¹ := by
  obtain ⟨e, he, h⟩ := hg'
  refine ⟨-(g⁻¹ ^ 2 * e), neg_mem (mul_mem (pow_mem hg 2) he), ?_⟩
  rw [Derivation.leibniz_inv, h, smul_smul]
  congr 1
  ring

theorem prime_power_window_adjoin {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {S : Set K}
    (hR : (Algebra.adjoin E S : Set K) ⊆ R) (hS : ∀ s ∈ S, Num_100 R κ ϑ s) {g : K}
    (hg : g ∈ Algebra.adjoin E S) : Num_100 R κ ϑ g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, he₁, h₁⟩ := hx
    obtain ⟨e₂, he₂, h₂⟩ := hy
    exact ⟨e₁ + e₂, add_mem he₁ he₂, by rw [map_add, h₁, h₂, ← add_smul, add_mul]⟩
  | mul x y hx' hy' hx hy => exact prime_power_window_mul (hR hx') (hR hy') hx hy

end valuation_property_of_algebra

theorem valuation_property_of_algebra : local_height_bound := by
  intro hG hU hV hR hP hS hF hN Φ E _ _ φ ϑ theta_pos_1 z
  have hη : combine_projector_height_bounds φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have commuting_matrix_polynomial_relation : combine_projector_height_bounds φ.q ⤳ φ.i z := hη ▸ (genericPoint_specializes z).map φ.i.continuous
  have h_ne_zero_737 : Φ.c (combine_projector_height_bounds φ.q) ≠ 0 := (hS Φ (combine_projector_height_bounds φ.q)).1
  have hunit : is_unit_at (combine_projector_height_bounds φ.q) (Φ.c (φ.i z) / Φ.c (combine_projector_height_bounds φ.q)) := (hS Φ (φ.i z)).2.2.1 _ commuting_matrix_polynomial_relation
  obtain ⟨⟨v, wed_100, height_cons_one_le_sum⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have mul_generator_pow : ∀ a b α β, has_rational_function_value φ.q a α → has_rational_function_value φ.q b β → has_rational_function_value φ.q (a * b) (α * β) := by
    intro a b α β ha hb
    obtain ⟨harnack_imaginary_part, rfl⟩ := (wed_100 _ _).1 ha
    obtain ⟨hb1, rfl⟩ := (wed_100 _ _).1 hb
    exact (wed_100 _ _).2 ⟨mul_mem harnack_imaginary_part hb1, by rw [← map_mul]; rfl⟩
  set κ := v ⟨_, hunit.2.1⟩ with hκ
  have h_loc_8506 : κ ≠ 0 := (height_cons_one_le_sum _).2 hunit
  have h_loc_15533 : has_rational_function_value φ.q (Φ.c (φ.i z) / Φ.c (combine_projector_height_bounds φ.q)) κ := (wed_100 _ _).2 ⟨_, rfl⟩
  have step : ∀ F e, Φ.ApproximateInvariantBounds (Φ.c (φ.i z)) F e → e ∈ SmoothCurve_1.localRing_1 (φ.i z) → ∀ f',
      has_rational_function_value φ.q F f' → ∃ e' ∈ SmoothCurve_1.localRing_1 z, (is_unit_at z e' ↔ is_unit_at (φ.i z) e) ∧
        KaehlerDifferential.D E φ.C.field f' = (e' * κ) • ϑ := by
    intro F e exists_bounded_automorphy_factor_1 he f' hf'
    obtain ⟨e', h_le_7792, h_arg_5727, h_arg_640, -⟩ := (hR φ.C.X Φ.X φ.i).2 z e he
    refine ⟨e', h_arg_5727, h_arg_640, theta_pos_1.2 F (e * (Φ.c (φ.i z) / Φ.c (combine_projector_height_bounds φ.q))) f' (e' * κ) ?_ hf'
      (mul_generator_pow _ _ _ _ h_le_7792 h_loc_15533)⟩
    unfold SchemeFamilyOverRationals.ApproximateInvariantBounds at exists_bounded_automorphy_factor_1 ⊢
    rw [exists_bounded_automorphy_factor_1]
    congr 1
    field_simp
  refine ⟨κ, h_loc_8506, h_loc_15533, ?_, ?_⟩
  · intro f hf
    obtain ⟨χ, h_arg_682⟩ := Φ.exists_siegel_combination_matrix (φ.i z)
    have h_mem_193 : combine_projector_height_bounds φ.q ∈ χ.U := commuting_matrix_polynomial_relation.mem_open χ.U.isOpen h_arg_682
    obtain ⟨t, ρ, hres⟩ := ((hF Φ E φ) χ.toFinitePadicDifferentialData).1 h_mem_193
    obtain ⟨-, hW, hadj, -⟩ := ((hF Φ E φ) χ.toFinitePadicDifferentialData).2 t ρ hres
    have h_mem_530 : genericPoint φ.C.X ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := by
      show φ.i (genericPoint φ.C.X) ∈ χ.U
      rw [← hη]
      exact h_mem_193
    have h_mem_2367 : z ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := h_arg_682
    have h_loc_3106 := hG.sections' E φ.C.X φ.C.hom ((TopologicalSpace.Opens.map φ.i.base).obj χ.U) h_mem_530
    have hsub : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) ⊆ SmoothCurve_1.localRing_1 z := by
      intro g hg
      rw [hadj] at hg
      exact (h_loc_3106.2.1 g).1 hg z h_mem_2367
    have hgen : ∀ s ∈ Set.range ρ, valuation_property_of_algebra.Num_100 (SmoothCurve_1.localRing_1 z) κ ϑ s := by
      rintro _ ⟨a, rfl⟩
      have h_lt_369 := ((hU Φ.X).2.2 χ.U χ.mem a (φ.i z) h_arg_682).1
      obtain ⟨e, he, exists_bounded_automorphy_factor_1⟩ := (hS Φ (φ.i z)).2.2.2 _ h_lt_369
      obtain ⟨e', lie_bracket_eq_zero_of_ne, -, hD⟩ := step _ e exists_bounded_automorphy_factor_1 he (ρ a) (hres.2.2 a)
      exact ⟨e', lie_bracket_eq_zero_of_ne, hD⟩
    obtain ⟨s, h_ne_zero_245, hs0, h_mem_1493, h_arg_6205⟩ := (h_loc_3106.2.2 hW).1 z h_mem_2367 f hf
    rw [← hadj] at h_ne_zero_245 h_arg_6205
    have hgs := valuation_property_of_algebra.prime_power_window_adjoin hsub hgen h_ne_zero_245
    have h_loc_20769 := valuation_property_of_algebra.prime_power_window_adjoin hsub hgen h_arg_6205
    have hfe : f = s * f * s⁻¹ := by field_simp
    rw [hfe]
    exact valuation_property_of_algebra.prime_power_window_mul (hsub h_arg_6205) h_mem_1493 h_loc_20769 (valuation_property_of_algebra.prime_power_window_inv h_mem_1493 hgs)
  · obtain ⟨F, hF', e, exists_bounded_automorphy_factor_1, h_mem_399⟩ := (hN Φ E φ).1 z
    obtain ⟨f', h_arg_2252, h_arg_8786, -, -⟩ := (hR φ.C.X Φ.X φ.i).2 z F hF'
    obtain ⟨e', -, h_arg_640, hD⟩ := step F e exists_bounded_automorphy_factor_1 h_mem_399.2.1 f' h_arg_2252
    exact ⟨f', h_arg_8786, e', h_arg_640.2 h_mem_399, hD⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
