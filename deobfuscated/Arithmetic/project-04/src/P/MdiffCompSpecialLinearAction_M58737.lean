module
public import P.AnalyticAtDet_M43195
public import P.FourierExpansionOfHasSum_M32915

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open scoped Manifold Topology in
private theorem eq_of_eq_off_zeros {D f g : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (hfg : ∀ τ, D τ ≠ 0 → f τ = g τ) : f = g := by
  obtain ⟨τ₀, h_loc_6163⟩ := hD0
  have exi_115 : ∀ᶠ z in 𝓝 τ₀, (f - g) z = 0 :=
    (hD.continuous.continuousAt.eventually_ne h_loc_6163).mono fun z hz =>
      sub_eq_zero.2 (hfg z hz)
  have h0 := UpperHalfPlane.eq_zero_of_frequently (hf.sub hg)
    (exi_115.filter_mono nhdsWithin_le_nhds).frequently
  exact sub_eq_zero.1 h0

open scoped Manifold in
private theorem mdiff_comp_special_linear_action {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ => f (γ • τ) := by
  have h := hf.slash 0 (γ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ModularForm.SL_slash_def] at h
  simpa using h
theorem discriminant_fourier_large_prime (hL : matrix_fourier_inversion_and_hyperplane_sum) (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hR : modular_torsion_square_and_cube) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (hO : valuation_bound_condition_7) (hp : 1000 ≤ p) {a : ℕ → ℤ} (ha : fourier_expansion_condition 1 1 modular_discriminant (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) :
    ∃ G, modular_expansion_condition G (modular_functional_value lam) := by
  obtain ⟨D, G, hD, hD0, h_loc_9608, h_mem_2232, h_loc_10976, h_le_6322, h_loc_5913, h_loc_7251, y₀, hy₀⟩ :=
    modular_relation_bound hL hW hE hG hS blo_104 h_mem_1851 ha ha0 lam homogeneous_pred
  obtain ⟨G', hG', hGG'⟩ :=
    modular_residue_estimate_1 hL hW hE hG hS blo_104 hR h_mem_1851 hO hp hD hD0 h_loc_9608 h_mem_2232 h_loc_10976 h_le_6322 h_loc_5913 h_loc_7251
  have hT : ∀ X τ, G' X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G' X τ := by
    intro X
    refine congrFun (eq_of_eq_off_zeros (f := fun τ => G' X (ModularGroup.T • τ))
      (g := fun τ => ZMod.stdAddChar X.det * G' X τ) hD hD0
      (mdiff_comp_special_linear_action (hG' X) _) (mdifferentiable_const.mul (hG' X)) fun τ hτ => ?_)
    rw [hGG' X _ ((h_loc_10976 τ).1 hτ), hGG' X τ hτ, h_loc_5913 X τ hτ]
  have hper : ∀ X (τ : ℍ), G' X ((p : ℝ) +ᵥ τ) = G' X τ := by
    intro X τ
    have hn : ∀ n : ℕ, G' X ((n : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det ^ n * G' X τ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul, hT, ih, pow_succ]
        ring
    rw [hn p, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul]
  refine ⟨G', fun X => ?_, fun m X hm => ?_, fun X => ?_⟩
  · refine fourier_expansion_of_has_sum (hG' X) (hper X) (y₀ := y₀) fun τ hτ => ?_
    obtain ⟨h_loc_13017, hsum⟩ := hy₀ τ hτ
    rw [hGG' X τ h_loc_13017]
    exact hsum X
  · have hmem : Finsupp.single (m, X) (1 : ℚ) ∈ matrix_relation_space p ⊔ modular_relation_submodule p :=
      Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))
    simp [modular_functional_value, homogeneous_pred _ hmem]
  · open scoped Manifold in
    have hrhs : MDiff fun τ : ℍ => (τ : ℂ) ^ 2 *
        (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * G' Y τ) := by
      refine (UpperHalfPlane.mdifferentiable_coe.pow 2).mul (mdifferentiable_const.mul ?_)
      have := MDifferentiable.sum (t := Finset.univ)
        (fun Y _ => mdifferentiable_const.mul (hG' Y) :
          ∀ Y ∈ Finset.univ, MDiff fun τ : ℍ => ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * G' Y τ)
      convert this using 1
      funext τ
      simp
    refine congrFun (eq_of_eq_off_zeros hD hD0 (mdiff_comp_special_linear_action (hG' X) _) hrhs
      fun τ hτ => ?_)
    rw [hGG' X _ ((h_mem_2232 τ).1 hτ), h_le_6322 X τ hτ]
    congr 2
    exact Finset.sum_congr rfl fun Y _ => by rw [hGG' Y τ hτ]

end Corollaries_1
