module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.ExistsPrimeMemAsIdeal_M75680
public import P.ExistsGradedDerivationLift_M49041
public import P.NumberRingFactorizationHolds_M91086

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open NumberField IsDedekindDomain Module Neron_1
open scoped NNReal ENNReal

namespace valuation_power_bound_1

theorem valuation_lt_one_iff_not_inv_le_one {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem valuation_lt_one_iff_place {s : AbsoluteValueExtensionPoint} {L : Type} [Field L] [NumberField L] {a : L →+* base_field}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.UniformSectionFrameBounds a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_lt_one_iff_not_inv_le_one _ ((map_ne_zero a).2 hc), valuation_lt_one_iff_not_inv_le_one _ hc, ← map_inv₀, hw]

theorem height_one_place_compatibility {s : AbsoluteValueExtensionPoint} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* base_field} {a' : L' →+* base_field} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.UniformSectionFrameBounds a w) (hw' : s.UniformSectionFrameBounds a' w') :
    IsAbovePlace_1 w w' := fun c => by
  rw [← valuation_lt_one_iff_place hw', ← valuation_lt_one_iff_place hw, ← RingHom.comp_apply, hb]

theorem top_form_bound_of_gram {F : Type} [Field F] [Algebra base_field F] {g n : ℕ} {s : AbsoluteValueExtensionPoint} {φ : F} {x : Fin g → F}
    {r : ℝ≥0} (hn : 0 < n) (h : 1 < (r : ℝ≥0∞) * weighted_local_height s φ x ^ n) :
    ∃ (v : Valuation F ℝ≥0) (t : ℝ≥0), top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t ∧ 1 < r * t ^ n := by
  unfold weighted_local_height at h
  simp only [ENNReal.iSup_pow_of_ne_zero hn.ne', ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨v, t, hvt, h⟩ := h
  exact ⟨v, t, hvt, by exact_mod_cast h⟩

theorem exists_differential_coordinates {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : AnalyticGroupCoordinatesAtOne w O T) (f : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hc.smooth.1 f with hf | hf
  · obtain ⟨a, -, ha⟩ := hc.span f hf
    exact ⟨a, ha⟩
  rcases eq_or_ne f 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨a, -, ha⟩ := hc.span f⁻¹ hf
  refine ⟨fun i => -(f ^ 2) * a i, ?_⟩
  have h1 := (KaehlerDifferential.D L K).leibniz f f⁻¹
  rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero] at h1
  have h2 : f • (f • KaehlerDifferential.D L K f⁻¹ + f⁻¹ • KaehlerDifferential.D L K f) = 0 := by
    rw [← h1, smul_zero]
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h0, one_smul] at h2
  have key : KaehlerDifferential.D L K f = -(f ^ 2) • KaehlerDifferential.D L K f⁻¹ := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, sq]
    exact h2
  rw [key, ha, Finset.smul_sum]
  simp only [smul_smul]

theorem exists_gram_form_of_smooth_coordinates (hB : intermediate_valuation_restriction) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : AnalyticGroupCoordinatesAtOne w O T) (φ : K)
    (x : Fin g → K) : ∃ e, gram_form_eq_quadratic_of_sum L φ x = gram_form_eq_quadratic_of_sum L e T := by
  choose A hA using fun i => exists_differential_coordinates hc (x i)
  exact ⟨φ * (Matrix.of A).det, (hB L K g T).1 φ x (Matrix.of A) fun i => by simpa using hA i⟩

theorem gram_form_injective (hB : intermediate_valuation_restriction) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    {T : Fin g → F} (hT : AlgebraicIndependent L T) {e e' : F} (h : gram_form_eq_quadratic_of_sum L e T = gram_form_eq_quadratic_of_sum L e' T) : e = e' := by
  have h0 := ((hB L F g T).2.1).1 hT
  have h1 : (e - e') • gram_form_eq_quadratic_of_sum L 1 T = 0 := by
    unfold gram_form_eq_quadratic_of_sum at h ⊢
    rw [one_smul, sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0)

theorem base_change_of_compatible_maps (hM : gram_sum_zero_base_change) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L'] [Field F']
    [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F')
    (hψ : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {g : ℕ} {φ e : F} {x T : Fin g → F}
    (h : gram_form_eq_quadratic_of_sum L φ x = gram_form_eq_quadratic_of_sum L e T) : gram_form_eq_quadratic_of_sum L' (ψ φ) (ψ ∘ x) = gram_form_eq_quadratic_of_sum L' (ψ e) (ψ ∘ T) := by
  have h1 := (hM L F L' F' a ψ g 2 ![φ, -e] ![x, T] hψ).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [h]
    unfold gram_form_eq_quadratic_of_sum
    rw [neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  unfold gram_form_eq_quadratic_of_sum at h1 ⊢
  rw [neg_smul, add_neg_eq_zero] at h1
  exact h1

theorem two_sided_phase_product_identity {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (O : Subalgebra (𝓞 L) K)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  let M' : Matrix (Fin g) (Fin g) O := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (algebraMap O K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2

theorem regularity_in_smooth_coordinates (hB : intermediate_valuation_restriction) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {g : ℕ} {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : AnalyticGroupCoordinatesAtOne w O T) {e : K}
    (h : RegularOn_1 L (O : Set K) (gram_form_eq_quadratic_of_sum L e T)) : e ∈ O := by
  obtain ⟨N, a, f, hmem, hω⟩ := h
  choose B h_mem_624 hB' using fun j i => hc.span (f j i) ((hmem j).2 i)
  have hj : ∀ j, gram_form_eq_quadratic_of_sum L (a j) (f j) = gram_form_eq_quadratic_of_sum L (a j * (Matrix.of (B j)).det) T := fun j =>
    (hB L K g T).1 (a j) (f j) (Matrix.of (B j)) fun i => by simpa using hB' j i
  have hsum : gram_form_eq_quadratic_of_sum L e T = gram_form_eq_quadratic_of_sum L (∑ j, a j * (Matrix.of (B j)).det) T := by
    rw [hω]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    unfold gram_form_eq_quadratic_of_sum
    rw [Finset.sum_smul]
  rw [gram_form_injective hB hc.indep hsum]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hmem j).1
    (two_sided_phase_product_identity O _ fun i k => by simpa using h_mem_624 j i k)

end valuation_power_bound_1

open valuation_power_bound_1 dedekind_domain_ideal_bound.place_bound_under_extension in
public theorem auxiliary_arithmetic_result : arithmetic_hypothesis_6 := by
  intro hB hM hC hD L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m s w n d hlo_119 hlt hn
  obtain ⟨v, t, hvt, h1⟩ := top_form_bound_of_gram hn hlt
  obtain ⟨T, h_loc_16651, hch, h_arg_559, h_arg_9379⟩ := ((hC F s v g).2 _ t hvt).1
  obtain ⟨L₂, K₂, _, _, _, _, _, b, a', ψ₂, w₂, O, T₂, _, hcomp, hab, h_loc_2450, hψ₂, h_arg_7307, h_loc_84, hT, -, hO⟩ :=
    hD L K F a ψ nonvanishing_on_closed_ball_of_frequently g s v T h_loc_16651 hch
  letI : Algebra L L₂ := b.toAlgebra
  have hw₂ : IsAbovePlace_1 w w₂ := height_one_place_compatibility hab hlo_119 h_arg_7307
  obtain ⟨e, he⟩ := exists_gram_form_of_smooth_coordinates hB h_loc_84 (algebraMap K K₂ (m.coeff : K))
    fun j => algebraMap K K₂ (m.coord j : K)
  have heF : ψ₂ e = h_loc_16651 := by
    have h := base_change_of_compatible_maps hM a' ψ₂ h_loc_2450.1 he
    have hx : ψ₂ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => ψ (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hψ₂ _
    rw [hx, hT, show ψ₂ (algebraMap K K₂ (m.coeff : K)) = ψ m.coeff from RingHom.congr_fun hψ₂ _, h_arg_559] at h
    exact (gram_form_injective hB hch.frame.basis.1 h).symm
  have hb : ∀ z : L₂, ψ₂ (algebraMap L₂ K₂ z) = algebraMap base_field F (a' z) := fun z =>
    RingHom.congr_fun h_loc_2450.1 z
  have eventually_det_norm_controls_sum : a' (b d) = a d := RingHom.congr_fun hab d
  have hvy : 1 < v (ψ₂ (algebraMap L₂ K₂ (b d) * e ^ n)) := by
    simp only [map_mul, map_pow, hb, hch.place.const, heF, h_arg_9379, eventually_det_norm_controls_sum]
    exact h1
  have hy0 : algebraMap L₂ K₂ (b d) * e ^ n ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hvy
    exact absurd hvy (not_lt.2 zero_le_one)
  have h_mem_1530 : (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ O := by
    rw [hO, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hvy.le
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := height_one_place_property_1 L L₂ w w₂ hw₂
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L'' K'' _ _ _ _ _ b' h_arg_13855 j hj w'' c hc h_loc_11385
  have h_loc_6251 : j = b'.comp a₁ := RingHom.ext fun z =>
    (algebraMap L'' K'').injective (RingHom.congr_fun (hj.trans h_arg_13855.1) z)
  subst h_loc_6251
  obtain ⟨β, hβ, h_mem_1424⟩ := hL₁ L'' b' w'' h_loc_11385
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  obtain ⟨κ, hκ, h_loc_20864⟩ := equivariant_family_dedekind_ideal_bound.exists_graded_derivation_lift β (algebraMap L'' K'') (algebraMap K K'') hcomp
    (by rw [hβ]; exact h_arg_13855)
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₂ L'')
  letI : Algebra L₂ L'' := β.toAlgebra
  letI : Algebra K₂ K'' := κ.toAlgebra
  obtain ⟨h_arg_3680, h_arg_5056, h_arg_8704⟩ := number_ring_factorization_holds L₂ K₂ g w₂ O T₂ h_loc_84 L'' K'' w'' h_loc_20864 h_mem_1424
  have h_loc_5029 : m.base_change_volume_form L'' K'' = gram_form_eq_quadratic_of_sum L'' (κ e) (algebraMap K₂ K'' ∘ T₂) := by
    have h := base_change_of_compatible_maps hM β κ h_loc_20864.1 he
    have hx : κ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => algebraMap K K'' (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hκ _
    rw [hx, show κ (algebraMap K K₂ (m.coeff : K)) = algebraMap K K'' (m.coeff : K) from
      RingHom.congr_fun hκ _] at h
    exact h
  have hreg : RegularOn_1 L'' (h_arg_3680 : Set K'')
      (gram_form_eq_quadratic_of_sum L'' (algebraMap L'' K'' c * κ e) (algebraMap K₂ K'' ∘ T₂)) := by
    have h := hc h_arg_3680 h_arg_5056.smooth fun r => (h_arg_5056.above _).2 (w''.valuation_le_one (K := L'') r)
    rw [h_loc_5029] at h
    unfold gram_form_eq_quadratic_of_sum at h ⊢
    rwa [smul_smul] at h
  have hce : algebraMap L'' K'' c * κ e ∈ h_arg_3680 := regularity_in_smooth_coordinates hB h_arg_5056 hreg
  have h_mem_1132 : κ (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ h_arg_3680 := h_arg_8704 _ h_mem_1530
  have h_loc_13547 : κ (algebraMap L₂ K₂ (b d)) = algebraMap L'' K'' ((b'.comp a₁) d) := by
    rw [← RingHom.congr_fun hβ d]
    exact RingHom.congr_fun h_loc_20864.1 (b d)
  have h_ne_zero_163 : κ (algebraMap L₂ K₂ (b d) * e ^ n) ≠ 0 := (map_ne_zero κ).2 hy0
  rw [map_mul, map_pow, h_loc_13547] at h_ne_zero_163
  have has_matrix_derivative_at_ratio : (b'.comp a₁) d ≠ 0 := fun h0 => h_ne_zero_163 (by rw [h0, map_zero, zero_mul])
  have he0 : κ e ≠ 0 := fun h0 => h_ne_zero_163 (by rw [h0, zero_pow hn.ne', mul_zero])
  have hmem : algebraMap L'' K'' (c ^ n / (b'.comp a₁) d) ∈ h_arg_3680 := by
    have h := h_arg_3680.mul_mem (h_arg_3680.pow_mem hce n) h_mem_1132
    rw [map_inv₀, map_mul, map_pow, h_loc_13547] at h
    convert h using 1
    rw [map_div₀, map_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (pow_ne_zero n he0), mul_one]
  rw [h_arg_5056.above, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 has_matrix_derivative_at_ratio))] at hmem
  exact hmem

end w_arith.AbelianHeights_1.Dual
