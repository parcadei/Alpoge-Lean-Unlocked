import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.Cone_M02834

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace valuation_specialization_condition_holds

theorem comap_valuation_le_iff {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔
      O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp [← ha]⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      have h0 : φ x = 0 := by rw [← hb]; simp
      have hx : x = 0 := (map_eq_zero φ).1 h0
      exact ⟨0, by simp [hx]⟩
    · have h_loc_4094 : φ y ≠ 0 := (map_ne_zero φ).2 hy
      have hxy : φ (x / y) = b := by rw [map_div₀, ← hb, mul_div_cancel_right₀ _ h_loc_4094]
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 (hxy ▸ b.2)⟩, ?_⟩
      exact div_mul_cancel₀ x hy

theorem val_100 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) (hx : x ≠ 0) : O.valuation x = 1 := by
  have hu : IsUnit (⟨x, h1⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, h2⟩ : O) (Subtype.ext (by simp [hx]))
  simpa using (ValuationSubring.valuation_eq_one_iff O ⟨x, h1⟩).1 hu

theorem aeval_comp_alg_hom {L L' : Type} [CommRing L] [CommRing L'] (φ : L →+* L') {N : ℕ}
    (y : Fin N → L) (p : MvPolynomial (Fin N) ℤ) : aeval (φ ∘ y) p = φ (aeval y p) := by
  have h := MvPolynomial.comp_aeval_apply y φ.toIntAlgHom p
  simpa [Function.comp_def] using h.symm

theorem aeval_mem_of_integral_coeffs {K : Type} [Field K] (O : ValuationSubring K) {N : ℕ}
    (p : MvPolynomial (Fin N) ℤ) {y : Fin N → K} (hy : ∀ i, y i ∈ O) : aeval y p ∈ O := by
  have h := aeval_comp_alg_hom O.toSubring.subtype (fun i => (⟨y i, hy i⟩ : O.toSubring)) p
  have h2 : (O.toSubring.subtype ∘ fun i => (⟨y i, hy i⟩ : O.toSubring)) = y := rfl
  rw [h2] at h
  rw [h]
  exact (aeval (fun i => (⟨y i, hy i⟩ : O.toSubring)) p).2

theorem weighted_scale_mul_1 (Q : System) {L : Type} [Field L] (μ ν : L) (y : Fin Q.N → L) :
    Q.eval_weighted_homogeneous_scale μ (Q.eval_weighted_homogeneous_scale ν y) = Q.eval_weighted_homogeneous_scale (μ * ν) y := by
  funext p
  simp only [System.eval_weighted_homogeneous_scale, mul_zpow]
  ring

theorem weighted_evaluation_map_1 (Q : System) {K L : Type} [Field K] [Field L] (φ : K →+* L) (μ : K)
    (y : Fin Q.N → K) : φ ∘ Q.eval_weighted_homogeneous_scale μ y = Q.eval_weighted_homogeneous_scale (φ μ) (φ ∘ y) := by
  funext p
  simp [System.eval_weighted_homogeneous_scale, map_zpow₀]

theorem weighted_scale_one (Q : System) {L : Type} [Field L] (y : Fin Q.N → L) :
    Q.eval_weighted_homogeneous_scale (1 : L) y = y := by
  funext p
  simp [System.eval_weighted_homogeneous_scale]

theorem generic_lattice_valuation_comparison (h_loc_8485 : divisor_space_polynomial_system_condition) {Q : System} (h_loc_2020 : Q.EquivariantRadialContraction) {n : ℕ} {X : Mie_100 n}
    (R : InvariantOrthogonalityConditions X) {x : Fin Q.N → X.K} (exists_ad_nilpotent_eigenvector_of_row_pairings : Q.DifferentialGenericPoint x) (h_loc_18939 : Q.finite_lattice_configuration x)
    (O : ValuationSubring R.Ω) (hQ : ∀ q : ℚ, (q : R.Ω) ∈ O) {a : X.K} (ha : a ≠ 0)
    (hw : O.valuation (R.u * algebraMap X.K R.Ω a) = 1) {z : Fin Q.r × (Fin Q.N → X.K)}
    (hz : z ∈ Q.filtered_piece_le_homogeneous_image x) (hint : ∀ p, algebraMap X.K R.Ω (Q.eval_weighted_homogeneous_scale a⁻¹ z.2 p) ∈ O) {l : Fin Q.q}
    (hδ : O.valuation (algebraMap X.K R.Ω (aeval (Q.eval_weighted_homogeneous_scale a⁻¹ z.2) (Q.δ z.1 l))) = 1) :
    Q.Num_100 (Q.con_100 R x) O := by
  set ρ := algebraMap X.K R.Ω with hρ
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hμ : ρ a⁻¹ ≠ 0 := by simp [ha]
  obtain ⟨h_loc_4584, -, h3⟩ := h_loc_8485 Q X.K R.Ω ρ x (ρ a⁻¹) h_loc_2020 exists_ad_nilpotent_eigenvector_of_row_pairings hμ
  obtain ⟨-, h_arg_11800, -⟩ := h3 h_loc_18939
  have heq1 : Q.eval_weighted_homogeneous_scale (ρ a⁻¹) (ρ ∘ z.2) = ρ ∘ Q.eval_weighted_homogeneous_scale a⁻¹ z.2 := (weighted_evaluation_map_1 Q ρ a⁻¹ z.2).symm
  have coordinate_height_bound_one : (z.1, ρ ∘ Q.eval_weighted_homogeneous_scale a⁻¹ z.2) ∈ Q.filtered_piece_le_homogeneous_image (Q.eval_weighted_homogeneous_scale (ρ a⁻¹) (ρ ∘ x)) := by
    rw [h_arg_11800, ← heq1]
    exact ⟨z, hz, rfl⟩
  have polynomial_condition_6 : O.valuation (Q.W : R.Ω) = 1 := by
    have h_ne_zero_699 : (Q.W : R.Ω) ≠ 0 := by exact_mod_cast h_loc_2020.weights.1.ne'
    apply val_100 O _ _ h_ne_zero_699
    · exact_mod_cast hQ (Q.W : ℚ)
    · simpa using hQ ((Q.W : ℚ)⁻¹)
  obtain ⟨-, hunit⟩ := h_loc_2020.unit R.Ω _ O h_loc_4584 polynomial_condition_6 _ coordinate_height_bound_one (fun p => hint p)
    ⟨l, by simpa [aeval_comp_alg_hom] using hδ⟩
  obtain ⟨l', hl'⟩ := hunit _ hw
  obtain ⟨-, -, h_loc_24669⟩ := h_loc_8485 Q X.K R.Ω ρ x R.u h_loc_2020 exists_ad_nilpotent_eigenvector_of_row_pairings hu0
  obtain ⟨-, h_arg_5381, -⟩ := h_loc_24669 h_loc_18939
  have aev_102 : Q.eval_weighted_homogeneous_scale (R.u * ρ a) (ρ ∘ Q.eval_weighted_homogeneous_scale a⁻¹ z.2) = Q.eval_weighted_homogeneous_scale R.u (ρ ∘ z.2) := by
    rw [← heq1, weighted_scale_mul_1, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  refine ⟨(z.1, Q.eval_weighted_homogeneous_scale R.u (ρ ∘ z.2)), ?_, ?_, l', ?_⟩
  · show _ ∈ Q.filtered_piece_le_homogeneous_image (Q.eval_weighted_homogeneous_scale R.u (ρ ∘ x))
    rw [h_arg_5381]
    exact ⟨z, hz, rfl⟩
  · intro p
    show Q.eval_weighted_homogeneous_scale R.u (ρ ∘ z.2) p ∈ O
    rw [← aev_102, ← ValuationSubring.valuation_le_one_iff]
    simp only [System.eval_weighted_homogeneous_scale]
    rw [map_mul, map_zpow₀, hw, one_zpow, one_mul, ValuationSubring.valuation_le_one_iff]
    exact hint p
  · show O.valuation (aeval (Q.eval_weighted_homogeneous_scale R.u (ρ ∘ z.2)) (Q.δ z.1 l')) = 1
    rw [← aev_102]
    exact hl'

theorem generated_cone_subset_closure {Q : System} {n : ℕ} {X : Mie_100 n} (R : InvariantOrthogonalityConditions X) (x : Fin Q.N → X.K) {a : X.K}
    (ha : a ≠ 0) (S : Set X.K) (hS : ∀ p, Q.eval_weighted_homogeneous_scale a⁻¹ x p ∈ S) : ∀ y ∈ gen (Q.con_100 R x),
      y ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S)) := by
  intro y hy
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy
  refine (Subfield.closure_le.2 ?_) hy
  have ha' : algebraMap X.K R.Ω a ≠ 0 := by simpa using ha
  rintro _ (⟨q, rfl⟩ | ⟨p, rfl⟩)
  · rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  · set T := insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S) with hT
    have hmem := Subfield.mul_mem (Subfield.closure T)
      (Subfield.zpow_mem (Subfield.closure T)
        (Subfield.subset_closure (Set.mem_insert _ _)) (Q.wt p))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hS p))))
    rw [SetLike.mem_coe]
    convert hmem using 1
    simp only [System.con_100, System.eval_weighted_homogeneous_scale, Function.comp_apply, map_mul, map_zpow₀, map_inv₀,
      mul_zpow, inv_zpow]
    field_simp

end valuation_specialization_condition_holds

theorem valuation_specialization_condition_holds : frame_multiplier_of_cone_bound := by
  intro h_arg_6218 h_arg_5662 h_loc_5469 h_loc_19247 h_loc_24236 h_arg_4553 h_loc_8485 h_loc_18719 Q n c j X x h_loc_2020 h_loc_2306 h_arg_4412
  obtain ⟨R⟩ := h_arg_5662 n X
  have h_loc_7240 := h_arg_4412
  obtain ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_18939, -, ⟨p₀, h_arg_614, h_ne_zero_357⟩, -⟩ := h_loc_7240
  set ρ := algebraMap X.K R.Ω with hρ
  set J := j * Q.hom_congruence_of_trace_nondegenerate c with blo_104
  set M := j * Q.hom_congruence_of_trace_nondegenerate c + (n + 5) * Q.E + 1 with hM
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  obtain ⟨h_ne_zero_699, h_loc_16797, hdisc⟩ := h_loc_2020.weights
  obtain ⟨f, h_arg_4099, eq_zero_of_rat_mul_integral, h_mem_1140⟩ := h_loc_18719 Q n c j (n + 5) X R x h_loc_2020 h_loc_2306 h_arg_4412
  obtain ⟨h_arg_5796, h_loc_3568, h_le_2638⟩ := h_loc_8485 Q X.K R.Ω ρ x R.u h_loc_2020 exists_ad_nilpotent_eigenvector_of_row_pairings hu0
  obtain ⟨-, -, h_arg_14106⟩ := h_le_2638 h_loc_18939
  have hcone : Q.con_100 R x = Q.eval_weighted_homogeneous_scale R.u (ρ ∘ x) := rfl
  have h_le_2078 : Q.pow x p₀ = 1 := by simp [System.pow, h_arg_614, h_ne_zero_357]
  set g := R.u ^ (J + (n + 5) * Q.W) * f with hg
  have h_le_3234 : ∀ O : ValuationSubring R.Ω, (∀ a, ρ a ∈ O) →
      (R.u ∈ O → g ∈ O) ∧ (R.u ∉ O → g / R.u ^ ((n + 3) * Q.W) ∈ O) := by
    intro O hO
    have hQ : ∀ q : ℚ, (q : R.Ω) ∈ O := fun q => by simpa using hO q
    obtain ⟨ξ, -, h_loc_24173, hξ⟩ := h_mem_1140 O hQ
    obtain ⟨l, hl⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings.2
    have hbase := (h_loc_2020.point X.K x exists_ad_nilpotent_eigenvector_of_row_pairings).1
    have hδ1 : O.valuation (ρ (aeval x (Q.δ Q.base l))) = 1 :=
      valuation_specialization_condition_holds.val_100 O (hO _) (by rw [← map_inv₀]; exact hO _) ((map_ne_zero ρ).2 hl)
    have h_loc_21044 : derivation_height R.D ξ ∈ O := by
      refine h_loc_24236 n X R O ξ hO (fun hu1 => h_loc_24173 ?_)
      refine valuation_specialization_condition_holds.generic_lattice_valuation_comparison h_loc_8485 h_loc_2020 R exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_18939 O hQ one_ne_zero (by simp [hu1]) hbase
        (fun p => hO _) (l := l) ?_
      rw [inv_one, valuation_specialization_condition_holds.weighted_scale_one]
      exact hδ1
    have h_loc_11024 : Q.rooted_direction_relation x (O.comap ρ) 1 := by
      refine h_loc_2020.below X.K x _ exists_ad_nilpotent_eigenvector_of_row_pairings (fun q => ValuationSubring.mem_comap.2 (hO _))
        ⟨(Q.base, x), hbase, fun p => ValuationSubring.mem_comap.2 (hO _), l, ?_⟩
      exact valuation_specialization_condition_holds.val_100 _ (ValuationSubring.mem_comap.2 (hO _))
        (ValuationSubring.mem_comap.2 (hO _)) hl
    have h_ne_zero_1238 : Q.rooted_direction_relation (Q.con_100 R x) O R.u := by
      have h := h_arg_14106 O 1 h_loc_11024
      rw [map_one, mul_one] at h
      exact h
    have hΛ : O.valuation (derivation_height R.D ξ) ≤ 1 := (O.valuation_le_one_iff _).2 h_loc_21044
    have hpc : ∀ q, O.valuation (Q.pow (Q.con_100 R x) q) ≤ O.valuation R.u ^ Q.W := by
      intro q
      rw [hcone, h_loc_3568, map_mul, map_pow]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hO _))
    have hg1 : ∀ B, 1 ≤ B → (∀ q, O.valuation (Q.pow (Q.con_100 R x) q) ≤ B) →
        O.valuation g ≤ B ^ (n + 3) := by
      intro B hB1 h_le_872
      have h := hξ R.u h_ne_zero_1238 B hB1 h_le_872 p₀
      have local_valuation_transfer_of_variable_family : R.u ^ J * (Q.pow (Q.con_100 R x) p₀ ^ (n + 5) * f) = g := by
        rw [hcone, h_loc_3568, h_le_2078, map_one, mul_one, hg]
        ring
      rw [local_valuation_transfer_of_variable_family] at h
      exact le_trans h (mul_le_of_le_one_right' (pow_le_one' hΛ _))
    constructor
    · intro hu
      have hu1 : O.valuation R.u ≤ 1 := (O.valuation_le_one_iff _).2 hu
      have h := hg1 1 le_rfl (fun q => le_trans (hpc q) (pow_le_one' hu1 _))
      rw [one_pow] at h
      exact (O.valuation_le_one_iff _).1 h
    · intro hu
      have hu1 : 1 ≤ O.valuation R.u :=
        le_of_lt (lt_of_not_ge (fun h => hu ((O.valuation_le_one_iff _).1 h)))
      have h := hg1 (O.valuation R.u ^ Q.W) (one_le_pow_of_one_le' hu1 _) hpc
      rw [← pow_mul, ← map_pow, mul_comm Q.W (n + 3)] at h
      obtain ⟨t, ht⟩ := (ValuationSubring.valuation_le_iff O _ _).1 h
      rw [← ht, mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)]
      exact t.2
  obtain ⟨P, hPdeg, h_le_6047⟩ := (h_arg_4553 X.K R.Ω R.u R.free).2 R.top g ((n + 3) * Q.W) h_le_3234
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) eq_zero_of_rat_mul_integral
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at h_le_6047
    exact hg0 h_le_6047.symm
  set i' := P.natDegree with hi'
  set cc := P.leadingCoeff with hcc
  have h_loc_16871 : cc ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have h_le_8183 : i' ≤ (n + 3) * Q.W := hPdeg
  set i := (n + 3) * Q.W - i' with hi
  have hii : i + i' = (n + 3) * Q.W := Nat.sub_add_cancel h_le_8183
  have trace_bound_of_entry_bounds : ∀ a : X.K, a ≠ 0 → Transcendental X.K (R.u * ρ a) := by
    intro a ha
    have h := R.free.aeval (Polynomial.C a * Polynomial.X)
      (by rw [Polynomial.natDegree_C_mul_X a ha]; norm_num)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero ha)
    have he : Polynomial.aeval R.u (Polynomial.C a * Polynomial.X) = R.u * ρ a := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]
    rwa [he] at h
  have hres : ∀ a : X.K, a ≠ 0 →
      Polynomial.aeval (R.u * ρ a) (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) = g := by
    intro a ha
    have ha' : ρ a ≠ 0 := (map_ne_zero ρ).2 ha
    rw [Polynomial.aeval_comp]
    have h : Polynomial.aeval (R.u * ρ a) (Polynomial.C a⁻¹ * Polynomial.X) = R.u := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show ρ a⁻¹ * (R.u * ρ a) = R.u
      rw [map_inv₀]
      field_simp
    rw [h, h_le_6047]
  have core : ∀ (a : X.K) (O' : ValuationSubring R.Ω), a ≠ 0 → (∀ q : ℚ, (q : R.Ω) ∈ O') →
      IntegralValuationPresentation X.K O' (R.u * ρ a) → Q.rooted_direction_relation (Q.con_100 R x) O' (R.u * ρ a) → ∀ p p',
      ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.con_100 R x)) ∧
        (Q.Num_100 (Q.con_100 R x) O' → ∀ i, O'.valuation (ξ i) = 1) ∧
        O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
          O'.valuation (derivation_height R.D ξ) ^ (M * Q.W) := by
    intro a O' ha hQ' hG hB p p'
    obtain ⟨ξ, h_mem_1175, h_loc_24173, hξ⟩ := h_mem_1140 O' hQ'
    refine ⟨ξ, h_mem_1175, h_loc_24173, ?_⟩
    have : Nonempty (Fin Q.N) := ⟨p₀⟩
    obtain ⟨zero_free_polydisc_iff_ring_bifiltration, hps⟩ := Finite.exists_max (fun p => O'.valuation (ρ (Q.pow x p)))
    set Y := O'.valuation (ρ (Q.pow x zero_free_polydisc_iff_ring_bifiltration)) with hY
    have h_le_6454 : 1 ≤ Y := by
      have h := hps p₀
      rw [h_le_2078, map_one, map_one] at h
      exact h
    have hw1 : O'.valuation (R.u * ρ a) = 1 := hG.1
    set B := O'.valuation (Q.pow (Q.con_100 R x) zero_free_polydisc_iff_ring_bifiltration) with h_le_2249
    have h_loc_24475 : O'.valuation (ρ (a ^ Q.W)) * B = Y := by
      rw [h_le_2249, hcone, h_loc_3568, ← map_mul]
      have he : ρ (a ^ Q.W) * (R.u ^ Q.W * ρ (Q.pow x zero_free_polydisc_iff_ring_bifiltration)) =
          (R.u * ρ a) ^ Q.W * ρ (Q.pow x zero_free_polydisc_iff_ring_bifiltration) := by
        rw [map_pow]
        ring
      rw [he, map_mul, map_pow, hw1, one_pow, one_mul]
    have h_le_872 : ∀ q, O'.valuation (Q.pow (Q.con_100 R x) q) ≤ B := by
      intro q
      rw [h_le_2249, hcone, h_loc_3568, h_loc_3568, map_mul, map_mul]
      exact mul_le_mul_right (hps q) _
    have hB1 : 1 ≤ B := by
      obtain ⟨q, h_loc_3709, hq⟩ := hB _ (h_loc_2020.point R.Ω _ h_arg_5796).1
      rw [map_zpow₀, hw1, one_zpow] at hq
      refine le_trans ?_ (h_le_872 q)
      have tan_101 := hdisc q h_loc_3709
      simp only [System.pow, tan_101, ↓reduceIte, map_pow]
      exact one_le_pow_of_one_le' hq _
    have h1 := hξ _ hB B hB1 h_le_872 zero_free_polydisc_iff_ring_bifiltration
    set Λ := O'.valuation (derivation_height R.D ξ) with hΛ
    have h_le_2568 := hG.2 (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) i'
    rw [hres a ha, Polynomial.comp_C_mul_X_coeff] at h_le_2568
    have h_loc_16513 : (R.u * ρ a) ^ J * (Q.pow (Q.con_100 R x) zero_free_polydisc_iff_ring_bifiltration ^ (n + 5) * f) =
        ρ (a ^ J * Q.pow x zero_free_polydisc_iff_ring_bifiltration ^ (n + 5)) * g := by
      rw [hcone, h_loc_3568, hg, map_mul, map_pow, map_pow]
      ring
    rw [h_loc_16513, map_mul] at h1
    have h2 : O'.valuation (ρ (a ^ J * Q.pow x zero_free_polydisc_iff_ring_bifiltration ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i')) ≤ B ^ (n + 3) * Λ ^ M :=
      le_trans (mul_le_mul_right h_le_2568 _) h1
    have h3 := mul_le_mul_right h2 (O'.valuation (ρ (a ^ Q.W)) ^ (n + 3))
    set T := O'.valuation (ρ (a ^ (J + i) * cc)) with hT
    have hlo_102 : (a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i' = a ^ i := by
      rw [← pow_mul, show Q.W * (n + 3) = i + i' by rw [hii]; ring, pow_add, mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    have h_le_2620 : (a ^ Q.W) ^ (n + 3) * ((a ^ J * Q.pow x zero_free_polydisc_iff_ring_bifiltration ^ (n + 5)) * (P.coeff i' * a⁻¹ ^ i')) =
        Q.pow x zero_free_polydisc_iff_ring_bifiltration ^ (n + 3) * (Q.pow x zero_free_polydisc_iff_ring_bifiltration ^ 2 * (a ^ (J + i) * cc)) := by
      calc _ = Q.pow x zero_free_polydisc_iff_ring_bifiltration ^ (n + 5) * a ^ J * P.coeff i' * ((a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i') := by
            ring
        _ = _ := by
            rw [hlo_102, hcc, Polynomial.leadingCoeff]
            ring
    have hL : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) *
        (O'.valuation (ρ (a ^ J * Q.pow x zero_free_polydisc_iff_ring_bifiltration ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i'))) = Y ^ (n + 3) * (Y ^ 2 * T) := by
      have h := congrArg (fun t => O'.valuation (ρ t)) h_le_2620
      simp only [map_mul, map_pow] at h
      simp only [hY, hT, map_mul, map_pow]
      exact h
    have hR : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) * (B ^ (n + 3) * Λ ^ M) =
        Y ^ (n + 3) * Λ ^ M := by
      rw [← mul_assoc, ← mul_pow, h_loc_24475]
    rw [hL, hR] at h3
    have h_lt_1171 : 0 < Y ^ (n + 3) := pow_pos (lt_of_lt_of_le zero_lt_one h_le_6454) _
    have h4 : Y ^ 2 * T ≤ Λ ^ M := (mul_le_mul_iff_of_pos_left h_lt_1171).1 h3
    have integral_base_eq : T ≤ Λ ^ M := le_trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' h_le_6454 2)) h4
    have h_loc_16889 : Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W =
        Q.pow x p * Q.pow x p' * (a ^ (J + i) * cc) * (a ^ (J + i) * cc) ^ (Q.W - 1) := by
      rw [mul_assoc _ (a ^ (J + i) * cc), mul_pow_sub_one h_ne_zero_699.ne', mul_pow, ← pow_mul, mul_assoc]
    rw [h_loc_16889, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, ← hT]
    calc _ ≤ (Y * Y * T) * (Λ ^ M) ^ (Q.W - 1) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul' (hps p) (hps p')) _) (pow_le_pow_left' integral_base_eq _)
      _ ≤ Λ ^ M * (Λ ^ M) ^ (Q.W - 1) := by
          refine mul_le_mul_left ?_ _
          exact (by rw [sq] : Y * Y * T = Y ^ 2 * T).trans_le h4
      _ = Λ ^ (M * Q.W) := by rw [mul_pow_sub_one h_ne_zero_699.ne', ← pow_mul]
  refine ⟨i, cc ^ Q.W, Nat.sub_le _ _, pow_ne_zero _ h_loc_16871, ?_, ?_⟩
  · intro a ha
    set K0 := gen (Q.eval_weighted_homogeneous_scale a⁻¹ x) with hK0
    have hmem : ∀ p, Q.eval_weighted_homogeneous_scale a⁻¹ x p ∈ (K0.toSubfield : Set X.K) :=
      fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
    have hd : ((Q.wt p₀).toNat : ℤ) = Q.wt p₀ := Int.toNat_of_nonneg h_arg_614.le
    set d := (Q.wt p₀).toNat with h_diff_20
    have h_loc_4118 : d ∣ Q.W := by
      have h := h_loc_16797 p₀ h_arg_614.ne'
      rw [← hd] at h
      exact Int.natCast_dvd_natCast.1 h
    have h_loc_14002 : Q.W ∣ J := dvd_mul_of_dvd_right (by unfold System.hom_congruence_of_trace_nondegenerate; exact dvd_mul_right _ _) j
    have nonvanishing_on_closed_ball_of_frequently := valuation_specialization_condition_holds.generated_cone_subset_closure R x ha _ hmem
    have hud : R.u ^ d ∈ gen (Q.con_100 R x) := by
      have h : Q.con_100 R x p₀ = R.u ^ d := by
        rw [hcone]
        simp only [System.eval_weighted_homogeneous_scale, Function.comp_apply, h_ne_zero_357, map_one, mul_one]
        rw [← hd, zpow_natCast]
      rw [← h]
      exact IntermediateField.subset_adjoin _ _ ⟨p₀, rfl⟩
    have h_mem_1506 : R.u ^ (J + (n + 5) * Q.W) ∈ gen (Q.con_100 R x) := by
      obtain ⟨m, hm⟩ : d ∣ J + (n + 5) * Q.W :=
        dvd_add (h_loc_4118.trans h_loc_14002) (dvd_mul_of_dvd_right h_loc_4118 _)
      rw [hm, pow_mul]
      exact pow_mem hud _
    have hg' : g ∈ Subfield.closure (insert (R.u * ρ a) (ρ '' (K0.toSubfield : Set X.K))) :=
      Subfield.mul_mem _ (nonvanishing_on_closed_ball_of_frequently _ h_mem_1506) (nonvanishing_on_closed_ball_of_frequently _ h_arg_4099)
    have co_mul_vec_eq_map_of_real_mul_vec := (h_arg_4553 X.K R.Ω _ (trace_bound_of_entry_bounds a ha)).1 K0.toSubfield _
      (by rw [hres a ha]; exact hg') i'
    rw [Polynomial.comp_C_mul_X_coeff, IntermediateField.mem_toSubfield] at co_mul_vec_eq_map_of_real_mul_vec
    have eventually_det_norm_controls_sum : a ^ d ∈ K0 := by
      have h : (a ^ d)⁻¹ ∈ K0 := by
        have h := hmem p₀
        simp only [System.eval_weighted_homogeneous_scale, h_ne_zero_357, mul_one, ← hd, zpow_natCast, inv_pow] at h
        exact h
      have h2 := K0.inv_mem h
      rwa [inv_inv] at h2
    have h_loc_11090 : a ^ Q.W ∈ K0 := by
      obtain ⟨m, hm⟩ := h_loc_4118
      rw [hm, pow_mul]
      exact pow_mem eventually_det_norm_controls_sum _
    have he : cc ^ Q.W = (P.coeff i' * a⁻¹ ^ i') ^ Q.W * (a ^ Q.W) ^ i' := by
      rw [hcc, Polynomial.leadingCoeff, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, inv_pow,
        mul_comm i' Q.W, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [he]
    exact mul_mem (pow_mem co_mul_vec_eq_map_of_real_mul_vec _) (pow_mem h_loc_11090 _)
  intro p p'
  refine ⟨?_, ?_⟩
  · intro O a ha h_arg_12968 h_loc_15666
    obtain ⟨O', hc, hG⟩ := h_loc_5469 X.K R.Ω (R.u * ρ a) O (trace_bound_of_entry_bounds a ha)
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := by
      intro q
      have h : (q : X.K) ∈ O'.comap ρ := by
        rw [hc]
        simpa using h_arg_12968.1 q
      simpa using ValuationSubring.mem_comap.1 h
    have hB : Q.rooted_direction_relation (Q.con_100 R x) O' (R.u * ρ a) := h_arg_14106 O' a (by rw [hc]; exact h_loc_15666)
    obtain ⟨ξ, h_mem_1175, -, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u'', -, hF⟩ := h_loc_19247 n X X (RingHom.id _) R a O' (by simp) ha hG
      (by rw [RingHom.comp_id, hc]; exact h_arg_12968)
    have h_loc_21044 := (hF ξ (fun k => by
      have h := valuation_specialization_condition_holds.generated_cone_subset_closure R x ha Set.univ (fun _ => trivial) _ (h_mem_1175 k)
      simpa [Set.image_univ] using h)).1
    refine ⟨u, ?_⟩
    have h : O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
        O'.valuation (ρ (derivation_height X.D u)) ^ (M * Q.W) :=
      le_trans hξ (pow_le_pow_left' (by simpa using h_loc_21044) _)
    show O.valuation _ ≤ O.valuation _ ^ _
    rw [← hc, ← map_pow, valuation_specialization_condition_holds.comap_valuation_le_iff]
    simpa [map_pow] using h
  · intro Y ι a z l x' z' b analytic_polynomial_condition_13 hb O h_arg_12968 h_loc_20009
    obtain ⟨h_arg_7925, ha, hz, hx', hz', prime_bound_le⟩ := analytic_polynomial_condition_13
    obtain ⟨finite_witnesses_for_derivation_defect_drop, h_loc_15053⟩ := ((h_arg_6218 n X).1 Y ι h_arg_7925).2.2.2 O
    obtain ⟨O', hc, hG⟩ := h_loc_5469 X.K R.Ω (R.u * ρ a) finite_witnesses_for_derivation_defect_drop (trace_bound_of_entry_bounds a ha)
    have hcomp : O'.comap (ρ.comp ι) = O := by rw [← ValuationSubring.comap_comap, hc, h_loc_15053]
    have h_loc_21958 : ∀ y : Y.K, y ∈ O → ρ (ι y) ∈ O' := by
      intro y hy
      rw [← hcomp] at hy
      exact ValuationSubring.mem_comap.1 hy
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := fun q => by simpa using h_loc_21958 _ (h_loc_20009.1 q)
    have h_mem_991 : ∀ p, z' p ∈ O := fun p => by simpa using h_loc_20009.2 p.succ
    have h_mem_1405 : (aeval z' (Q.δ z.1 l))⁻¹ ∈ O := by simpa using h_loc_20009.2 0
    have h_mem_381 : aeval z' (Q.δ z.1 l) ∈ O := valuation_specialization_condition_holds.aeval_mem_of_integral_coeffs O (Q.δ z.1 l) h_mem_991
    have h_loc_19465 : Q.eval_weighted_homogeneous_scale a⁻¹ z.2 = ι ∘ z' := hz'.symm
    have continuous_matrix_eq : Q.Num_100 (Q.con_100 R x) O' := by
      refine valuation_specialization_condition_holds.generic_lattice_valuation_comparison h_loc_8485 h_loc_2020 R exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_18939 O' hQ' ha hG.1 hz (l := l) ?_ ?_
      · intro q
        rw [h_loc_19465]
        exact h_loc_21958 _ (h_mem_991 q)
      · rw [h_loc_19465, valuation_specialization_condition_holds.aeval_comp_alg_hom]
        refine valuation_specialization_condition_holds.val_100 O' (h_loc_21958 _ h_mem_381) ?_ ?_
        · rw [← map_inv₀, ← map_inv₀]
          exact h_loc_21958 _ h_mem_1405
        · exact (map_ne_zero _).2 ((map_ne_zero _).2 prime_bound_le)
    have hB1 := h_loc_2020.below R.Ω _ O' h_arg_5796 hQ' continuous_matrix_eq
    have hB : Q.rooted_direction_relation (Q.con_100 R x) O' (R.u * ρ a) := by
      intro w hw
      obtain ⟨q, hq, h⟩ := hB1 w hw
      refine ⟨q, hq, ?_⟩
      rw [map_zpow₀, hG.1]
      rw [map_zpow₀, map_one] at h
      exact h
    obtain ⟨ξ, h_mem_1175, h_loc_24173, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u', hu', hF⟩ := h_loc_19247 n X Y ι R a O' h_arg_7925 ha hG (by rw [hcomp]; exact h_arg_12968)
    have h_loc_21044 := (hF ξ (fun k => by
      have h := valuation_specialization_condition_holds.generated_cone_subset_closure R x ha (Set.range ι)
        (fun q => ⟨x' q, congrFun hx' q⟩) _ (h_mem_1175 k)
      rwa [← Set.range_comp] at h)).2 (h_loc_24173 continuous_matrix_eq)
    refine ⟨u', fun k => ?_, ?_⟩
    · have h := hu' k
      rw [← hcomp]
      apply le_antisymm
      · rw [← (ValuationSubring.valuation _).map_one, valuation_specialization_condition_holds.comap_valuation_le_iff]
        simpa using h.le
      · rw [← (ValuationSubring.valuation _).map_one, valuation_specialization_condition_holds.comap_valuation_le_iff]
        simpa using h.ge
    · have h : O'.valuation (ρ (ι b)) ≤ O'.valuation (ρ (ι (derivation_height Y.D u'))) ^ (M * Q.W) := by
        rw [hb]
        exact le_trans hξ (pow_le_pow_left' h_loc_21044 _)
      show O.valuation _ ≤ O.valuation _ ^ _
      rw [← hcomp, ← map_pow, valuation_specialization_condition_holds.comap_valuation_le_iff]
      simpa [map_pow] using h

end w_arith.PolynomialLinearAlgebra_1.Cone
