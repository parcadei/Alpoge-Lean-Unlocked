module
public import P.UpperHalfPlanePoint_M88599
public import P.NumberFieldCondition_M73365
public import P.FinitePlaceOrderMap_M61091
public import P.ProductConditionConvolution_M11946
public import P.HasSumBivariateProduct_M46442
public import P.ValuationCoeffTranslateLeOne_M20841
import P.ModularDiscriminantEqJInv_M29589

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma finite_place_valuation_nat_cast_le_one {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private lemma finite_place_order_pos_of_valuation_lt_one_2 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < finite_place_order v x := by
  have eva_108 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold finite_place_order
  rw [neg_pos, WithZero.log_lt_iff_lt_exp eva_108, WithZero.exp_zero]
  exact h

private lemma le_of_two_rpow_le {a b : ℝ} (h : (2 : ℝ≥0) ^ a ≤ (2 : ℝ≥0) ^ b) : a ≤ b := by
  have h' := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_ofNat] at h'
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h'

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [NumberField F] [NumberField L] [FiniteDimensional F L] [IsGalois F L] in
private lemma level_structure_j_eq (blo_104 : modular_value_eq_discriminant) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : WeierstrassLevelStructure F L W p ι ζ) :
    modular_discriminant P.τ = ι (algebraMap F L (jInv_1 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_loc_21985 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [modular_discriminant_eq_j_inv blo_104 _ h_loc_21985 Λ hΛ P.τ hτ]
  simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_transfer_of_lies_over {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hwv : prime_lies_over w v) {ι : L →+* ℂ} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K)
    (v' : Valuation K ℝ≥0) (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v') {j : F} {c : ℕ}
    (hj : v.valuation F (j - c) < 1) :
    v' ⟨ι (algebraMap F L (j - c)), hK _⟩ ≤ (2 : ℝ≥0) ^ (-(prime_ideal_index_1 (F := F) w : ℤ)) := by
  by_cases h0 : j - c = 0
  · have : (⟨ι (algebraMap F L (j - c)), hK _⟩ : K) = 0 := by
      ext
      simp [h0]
    rw [this, map_zero]
    positivity
  rw [ring_hom_ext_of_surjective_mod _ ((map_ne_zero _).2 h0), finite_place_order_map hwv]
  have h1 : 1 ≤ finite_place_order v (j - c) := finite_place_order_pos_of_valuation_lt_one_2 h0 hj
  apply zpow_le_zpow_right₀ one_le_two
  have : (0 : ℤ) ≤ prime_ideal_index_1 (F := F) w := by positivity
  nlinarith

theorem modular_relation_of_valuation_principles
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube)
    (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers)
    (h_mem_1090 : valuation_bound_condition_7) (blo_104 : modular_value_eq_discriminant) (h_subset_63 : polynomial_valuation_principle) (h_loc_3705 : number_field_dedekind_condition)
    (h_lt_508 : number_field_condition) (h_le_3344 : dedekind_domain_and_field_condition)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_loc_5479 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : WeierstrassLevelStructure F L W₁ p ι ζ)
    (P₂ : WeierstrassLevelStructure F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    (h_lt_505 : ρ ≠ 0) {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0) {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hc₁ : v.valuation F (jInv_1 W₁ - c) < 1) (hc₂ : v.valuation F (jInv_1 W₂ - c) < 1)
    {g₁ g₂ : SL(2, ℤ)} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v') (h_loc_367 : complex_subfield_parameter_condition K p c)
    (hm₁ : modular_point_valuation_condition ι w p (ternary_index c) P₁.τ (upper_half_plane_point c) g₁ K v')
    (hm₂ : modular_point_valuation_condition ι w p (ternary_index c) P₂.τ (upper_half_plane_point c) g₂ K v')
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, is_matrix_lift ψ X ∧ PrescribedLocalFactors X (g₁ • upper_half_plane_point c) (g₂ • upper_half_plane_point c) ∧ -X ∉ s) :
    (N * s.card * prime_ideal_index_1 (F := F) w : ℝ) / 3 ≤ finite_place_order w ρ := by
  classical
  set μ₀ := N * s.card with hμ₀
  set e' : ℕ := if c = 0 then 3 else 2 with lie_bracket_eq_zero_of_ne
  have h_lt_807 : 0 < e' := by rw [lie_bracket_eq_zero_of_ne]; split_ifs <;> norm_num
  have h_loc_24403 : (e' : ℝ) ≤ 3 := by rw [lie_bracket_eq_zero_of_ne]; split_ifs <;> norm_num
  obtain ⟨T₁, hl₁, he₁, hv₁, h_arg_9380, hu₁⟩ := primitive_root_finite_place_estimate h_mem_374 h_le_3977 h_loc_8291 h_loc_3778
    blo_104 h_lt_508 hp hζ hwv h_le_5589 hc K hK v' ring_hom_ext_of_surjective_mod h_loc_367 hm₁ μ₀
  obtain ⟨T₂, hl₂, he₂, hv₂, h_arg_3172, hu₂⟩ := primitive_root_finite_place_estimate h_mem_374 h_le_3977 h_loc_8291 h_loc_3778
    blo_104 h_lt_508 hp hζ hwv h_le_5589 hc K hK v' ring_hom_ext_of_surjective_mod h_loc_367 hm₂ μ₀
  obtain ⟨Q, h_monic_31, hQi, h_loc_1754, h_loc_16921⟩ := integral_fourier_basis_matrix_estimate h_le_3344 hζ hR ψ hψ K hK v' ring_hom_ext_of_surjective_mod s hs hl₁ hl₂
    he₁ he₂ hv₁ hv₂
  have hj₁ : modular_discriminant P₁.τ ∈ K := (level_structure_j_eq blo_104 hΔ₁ P₁) ▸ hK _
  have hj₂ : modular_discriminant P₂.τ ∈ K := (level_structure_j_eq blo_104 h_loc_5479 P₂) ▸ hK _
  have hy : R ψ P₁.τ P₂.τ * T₁ P₁.τ * T₂ P₂.τ ∈ K :=
    mul_mem (mul_mem (hρ ▸ hK ρ) h_arg_9380) h_arg_3172
  set x : Fin 2 → K := ![⟨_, hj₁⟩, ⟨_, hj₂⟩] with hx
  set y : K := ⟨_, hy⟩ with h_arg_2900
  have scaled_root_bound := h_loc_16921 P₁.τ P₂.τ hj₁ hj₂ hy
  have h_loc_8553 : ∀ k, v' (x k - (c : K)) ≤ (2 : ℝ≥0) ^ (-(prime_ideal_index_1 (F := F) w : ℤ)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : x 0 - (c : K) = ⟨ι (algebraMap F L (jInv_1 W₁ - c)), hK _⟩ := by
        ext
        simp [x, level_structure_j_eq blo_104 hΔ₁ P₁]
      rw [e]
      exact valuation_transfer_of_lies_over hwv K hK v' ring_hom_ext_of_surjective_mod hc₁
    · have e : x 1 - (c : K) = ⟨ι (algebraMap F L (jInv_1 W₂ - c)), hK _⟩ := by
        ext
        simp [x, level_structure_j_eq blo_104 h_loc_5479 P₂]
      rw [e]
      exact valuation_transfer_of_lies_over hwv K hK v' ring_hom_ext_of_surjective_mod hc₂
  have h_loc_809 : (2 : ℝ≥0) ^ (-(prime_ideal_index_1 (F := F) w : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by simp)
  have hint : ∀ k, v' ((fun _ => (c : K)) k) ≤ 1 ∧ v' (x k) ≤ 1 := by
    intro k
    refine ⟨finite_place_valuation_nat_cast_le_one v' c, ?_⟩
    have e : x k = (x k - (c : K)) + (c : K) := by ring
    rw [e]
    exact (v'.map_add _ _).trans
      (max_le ((h_loc_8553 k).trans h_loc_809) (finite_place_valuation_nat_cast_le_one v' c))
  have h_loc_4271 := h_subset_63 K v' μ₀ (fun _ => e') (fun _ => (c : K)) x Q y (fun _ => h_lt_807) h_monic_31 hint
    (fun i m => valuation_coeff_translate_le_one v' c _ (hQi i) m)
    (fun i m hm => modular_translate_distance_bound h_mem_1090 blo_104 hc _ g₁ g₂ _ (h_loc_1754 i) m hm) scaled_root_bound
  have hyv : v' y = (2 : ℝ≥0) ^ (-finite_place_order w ρ) := by
    have e : y = ⟨ι ρ, hK ρ⟩ * ⟨_, h_arg_9380⟩ * ⟨_, h_arg_3172⟩ := by
      ext
      simp [y, hρ]
    rw [e, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one, ring_hom_ext_of_surjective_mod ρ h_lt_505]
  set B : ℝ≥0 := (2 : ℝ≥0) ^ (-(prime_ideal_index_1 (F := F) w : ℝ) / e') with hB
  have hsup : (⨆ k, (v' (x k - (fun _ => (c : K)) k) : ℝ≥0) ^ ((1 : ℝ) / e')) ≤ B := by
    refine ciSup_le fun k => ?_
    have h1 := NNReal.rpow_le_rpow (h_loc_8553 k) (by positivity : (0 : ℝ) ≤ 1 / e')
    refine h1.trans (le_of_eq ?_)
    rw [hB, ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hfin := h_loc_4271.trans (pow_le_pow_left₀ (by positivity) hsup μ₀)
  rw [hyv, hB, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_intCast] at hfin
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := le_of_two_rpow_le hfin
  have key : (prime_ideal_index_1 (F := F) w : ℝ) * μ₀ / e' ≤ finite_place_order w ρ := by
    have : -(prime_ideal_index_1 (F := F) w : ℝ) / e' * μ₀ = -((prime_ideal_index_1 (F := F) w : ℝ) *
      μ₀ / e') := by ring
    rw [Int.cast_neg] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    linarith
  have h3 : (prime_ideal_index_1 (F := F) w : ℝ) * μ₀ / 3 ≤ (prime_ideal_index_1 (F := F) w : ℝ) * μ₀ / e' :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by exact_mod_cast h_lt_807) h_loc_24403
  have spe_100 : (N * s.card * prime_ideal_index_1 (F := F) w : ℝ) / 3 =
      (prime_ideal_index_1 (F := F) w : ℝ) * μ₀ / 3 := by
    rw [hμ₀]
    push_cast
    ring
  rw [spe_100]
  exact h3.trans key

end Corollaries_1
