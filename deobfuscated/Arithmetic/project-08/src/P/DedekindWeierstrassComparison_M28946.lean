module
public import P.TorsionPeriodValue_M87500

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

private lemma scaled_periods_linear_independent (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    LinearIndependent ℝ ![2 * π / μ * (τ : ℂ), 2 * π / μ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have homogeneous_pred : (2 * π / μ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
  have h1 : (2 * π / μ : ℂ) * ((s : ℂ) * τ + t) = 0 := by
    rw [← hst]; simp only [Complex.real_smul]; ring
  have h2 : (s : ℂ) * τ + t = 0 := (mul_eq_zero.mp h1).resolve_left homogeneous_pred
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at has_fderiv_at_im_of_has_deriv_at
  have hs : s = 0 := by
    rcases mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  refine ⟨hs, ?_⟩
  have twisted_real_part_cosine_bound := congrArg Complex.re h2
  simpa [hs] using twisted_real_part_cosine_bound

private noncomputable def scaled_period_pair_1 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair :=
  ⟨2 * π / μ * τ, 2 * π / μ, scaled_periods_linear_independent τ μ hμ⟩

private lemma map_two_cubic {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) (x : R) : φ (twoCubic_1 W x) = twoCubic_1 (W.map φ) (φ x) := by
  simp [twoCubic_1, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    map_ofNat]

private lemma nsmul_ne_zero_of_mem_prime_interval {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) (ha : a ≠ 0) (k : ℕ)
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  intro h
  apply ha
  have matrix_comparison_of_local_data : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨c, rfl⟩
    simp only [Finset.mem_Ico] at hk
    rcases c with _ | c
    · omega
    · nlinarith
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left matrix_comparison_of_local_data

theorem dedekind_weierstrass_comparison : weierstrass_reduction_condition_28 := by
  intro hA hR F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, hx⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  refine ⟨e, f, ζ, he, hf, hζ, hσ, fun a ha => ?_⟩
  set L := scaled_period_pair_1 τ μ hM.1 with hL
  set satisfies_lie_constraints := (W.baseChange (AlgebraicClosure F)).map ι with h_le_4505
  have h_le_66 : vojta_estimate_condition satisfies_lie_constraints.c₄ satisfies_lie_constraints.c₆ τ μ := by
    simpa [h_le_4505, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆] using hM
  have hp3 : 3 ≤ p := by omega
  have key := hR satisfies_lie_constraints p τ μ L a (fun k => ι ((k • e a).xRep 0)) hp3 h_le_66 rfl rfl ha (by
    intro k hk
    have hka := nsmul_ne_zero_of_mem_prime_interval a ha k hk
    have h := hx L rfl rfl (k • a) hka
    rw [map_nsmul] at h
    simpa [h_le_4505, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using h)
  rw [← key]
  simp only [torsion_point_invariant, map_div₀, map_pow, map_prod, map_two_cubic, h_le_4505, WeierstrassCurve.map_Δ]

theorem dedekind_elliptic_property : dedekind_model_condition_1 := by
  intro hA F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, -⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  exact ⟨e, f, ζ, he, hf, hζ, hσ⟩

theorem dedekind_weierstrass_auxiliary : weierstrass_local_hypothesis := by
  intro hA h_loc_6854 hML hRA hC hT h_le_1485 h_subset_71 h_loc_17789 hD
  exact hRA (hA hC hT h_le_1485 h_subset_71 h_loc_17789) (h_loc_6854 hD hML)

end Corollaries_1
