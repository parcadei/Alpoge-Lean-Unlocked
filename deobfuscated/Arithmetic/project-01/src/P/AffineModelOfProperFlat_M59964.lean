module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.DerivationBoundOfGaussValuation_M85414

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Module NumberField IsDedekindDomain Neron_1
open scoped NNReal ENNReal

namespace DedekindNumberRing_3

theorem discriminant_log_bound_1 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K := by
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg ?_) (Real.log_nonneg ?_))
    (Nat.cast_nonneg _)
  · have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · have := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra base_field F]
  {a : L →+* base_field} {ψ : K →+* F} {g : ℕ}

theorem flat_model_function_field_bound (hL : additive_lattice_condition) (hB : integral_subgroup_condition) (hψ : ProperFlatModel a ψ) (m : AffineFunctionFieldModel L K g)
    (σ : base_field →+* ℂ) : m.archimedean_contribution (σ.comp a) = archimedean_height σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have eva_108 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis eva_108 σ).symm

theorem affine_model_of_proper_flat (hL : additive_lattice_condition) (hB : integral_subgroup_condition) (hψ : ProperFlatModel a ψ) (m : AffineFunctionFieldModel L K g)
    (hm : m.Regular_1) : plane_parametrization_condition (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have eva_108 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr eva_108, fun σ => ?_⟩
  rw [← flat_model_function_field_bound hL hB hψ m σ]
  exact hm _

end DedekindNumberRing_3

open DedekindNumberRing_3 in
public theorem core_condition_gimel_holds : core_condition_gimel := by
  intro h_loc_4797 h_loc_18930 hAB special_linear intermediate_field_matrix_2 h_arg_10562 h_le_66 h_mem_1944 hN h_loc_22687 R C C₀ C₃ M₂ C₂ int_109 hR hT hS0 hC
  intro n K _ A S hlo_168 m hm
  have hX := discriminant_log_bound_1 K S
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · refine operator_matrix_transport_and_adjoint.affine_model_height_bound_mono (hS0 n K A ((h_loc_22687 K A).1 h0).1 S hlo_168 m hm) ?_
    have := (hC A.dim n (finrank ℚ K)).2
    have : (C₀ A.dim n (finrank ℚ K) : ℝ) ≤ C₃ A.dim n (finrank ℚ K) := by exact_mod_cast this
    linarith
  obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, h_loc_13536⟩ := int_109 n K A
  obtain ⟨hlo_118, h_loc_23339, h_loc_6413⟩ := hR A.dim n
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, c, hψ, commuting_matrix_polynomial_relation, h_loc_3150, h_loc_21990, h_arg_5120, hc, hloc, h_loc_1904⟩ :=
    hN A.dim μ (R A.dim n) hlo_118 K A (algebraMap K base_field) τ u W T hg hμ h_loc_23339 hτ hW hu hzar
  have hreg := affine_model_of_proper_flat h_loc_18930 hAB hψ m hm
  obtain ⟨c₁, hc₁⟩ := (commuting_matrix_polynomial_relation.2.2 _ _).1 hreg
  have h_loc_24410 : ∀ σ : base_field →+* ℂ, archimedean_height σ (ψ m.coeff) (fun j => ψ (m.coord j)) =
      (‖σ c₁‖₊ : ℝ≥0∞) ^ 2 * archimedean_height σ φ₀ x₀ := fun σ => (commuting_matrix_polynomial_relation.2.2 _ _).2 c₁ hreg.1 hreg.2.1 hc₁ σ
  have h_ne_zero_390 : c₁ ≠ 0 := by
    rintro rfl
    have := (hreg.2.2 (algebraMap base_field ℂ)).1
    rw [h_loc_24410] at this
    simp at this
  have h_loc_23533 : ∀ s : AbsoluteValueExtensionPoint, weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) = s.v c₁ * weighted_local_height s φ₀ x₀ := by
    intro s
    rw [← (h_loc_4797 F F s A.dim φ₀ x₀).1 c₁ h_ne_zero_390]
    unfold weighted_local_height
    rw [hc₁]
  have h_loc_2456 : affine_function_field_model_condition_1 m :=
    h_le_66 K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ hψ A.dim m (intermediate_field_matrix_2.1 F F (AlgHom.id base_field F) A.dim φ₀ x₀ _ _ c₁ commuting_matrix_polynomial_relation.2.1 hc₁)
  classical
  obtain ⟨L, _, _, a', y, F', _, _, ρ, ψ', h_loc_758, hζ, hrel, hcone, hψ', hS, -⟩ :=
    h_mem_1944 (8 * A.dim) (R A.dim n) hlo_118 W h_loc_23339 hW Ψ x' h_loc_3150 (by omega) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ₁', h_arg_13852⟩ := hS (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  choose x₁' h_loc_17242 using fun i => hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ i))))
  have hx₁ : ψ' ∘ x₁' = x₁ := funext h_loc_17242
  have h_loc_5075 : Dua_100 L x₁' := (hAB L _ Ψ a' ψ' hψ' (8 * A.dim) φ₁' x₁').1.mpr (by rw [hx₁]; exact h_loc_21990.1)
  have h_ne_zero_209 : φ₁' ≠ 0 := by
    rintro rfl
    exact h_loc_21990.2.1 (by rw [← h_arg_13852, map_zero])
  obtain ⟨⟨m', h_arg_1883, h_arg_2807⟩, -⟩ := (h_loc_18930 L _ (8 * A.dim)).2 φ₁' x₁' h_loc_5075 h_ne_zero_209
  have h_loc_5654 : ψ' m'.coeff = φ₁ := by rw [h_arg_1883, h_arg_13852]
  have h_loc_21385 : (fun j => ψ' (m'.coord j)) = x₁ := funext fun j => by rw [h_arg_2807, h_loc_17242]
  have h_loc_14669 : m'.Regular_1 := by
    intro s
    obtain ⟨σ, rfl⟩ := (special_linear L a').2.2.1 s
    rw [flat_model_function_field_bound h_loc_18930 hAB hψ' m' σ, h_loc_5654, h_loc_21385]
    exact h_loc_21990.2.2 σ
  have h_loc_22302 : affine_function_field_model_condition_1 m' := h_le_66 L _ Ψ a' ψ' hψ' (8 * A.dim) m' (by rw [h_loc_5654, h_loc_21385]; exact h_arg_5120)
  have qua_113 := (hT (8 * A.dim)).2 (R A.dim n) hlo_118 h_loc_6413 W hW.1 L ((algebraMap base_field ℂ).comp a') y h_loc_758 hζ hrel F' ρ
    hcone m' h_loc_14669 h_loc_22302
  have h_loc_6774 := operator_matrix_transport_and_adjoint.affine_model_height_bound_mono qua_113 (add_le_add (h_loc_13536 S hlo_168 L _ y h_loc_758) le_rfl)
  have hcmp := h_arg_10562 K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ hψ L _ Ψ a' ψ' hψ' A.dim (8 * A.dim) 8 m m'
    (c * c₁ ^ 8) _ (by norm_num) (mul_ne_zero hc (pow_ne_zero _ h_ne_zero_390)) hm h_loc_14669 h_loc_2456 (fun s => by
      rw [h_loc_5654, h_loc_21385, h_loc_23533 s, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow,
        mul_comm (s.v c : ℝ≥0∞), mul_assoc]
      gcongr
      exact hloc s) (fun σ => by
      rw [flat_model_function_field_bound h_loc_18930 hAB hψ m σ, flat_model_function_field_bound h_loc_18930 hAB hψ' m' σ, h_loc_5654, h_loc_21385, h_loc_24410 σ, map_mul,
        map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow]
      calc _ = ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * ((‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedean_height σ φ₁ x₁) := by ring
        _ ≤ ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * archimedean_height σ φ₀ x₀ ^ 8 := by gcongr; exact h_loc_1904 σ
        _ = _ := by ring) h_loc_6774
  refine operator_matrix_transport_and_adjoint.affine_model_height_bound_mono hcmp ?_
  have h1 := (hC A.dim n (finrank ℚ K)).1
  have h2 : (C A.dim n (finrank ℚ K) : ℝ) + C₂ (8 * A.dim) (R A.dim n) + 1 ≤ C₃ A.dim n (finrank ℚ K) := by
    exact_mod_cast h1
  have h3 : 0 ≤ 1 / (n + 1 : ℝ) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
    finrank ℚ K) := mul_nonneg (by positivity) hX
  have h4 : (0 : ℝ) ≤ C A.dim n (finrank ℚ K) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ C₂ (8 * A.dim) (R A.dim n) := Nat.cast_nonneg _
  nlinarith
