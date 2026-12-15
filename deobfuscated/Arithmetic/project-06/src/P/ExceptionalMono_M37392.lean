import P.TwiceAddTwoLePow_M32218
import P.ExceptionalMono_M22208

noncomputable section
namespace w_arith.NumberFieldNorms
open NumberField Module Height MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.MonotoneChainCompleteness ProperIntegralVariety
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open w_arith.V.number_field_polynomial_2.valuation_extension_of_uniform_error_bounds (coordinate_derivation_data)

namespace valuation_uniformity_of_local_global_estimates

private theorem bounded_of_card_and_pow_le {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : projective_point_field_condition 2 b P) : Bounded_1 b P :=
  ⟨h.1, h.2⟩

private theorem exists_bounded_nested_representation {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : Bounded_1 g P) :
    projective_point_field_condition 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem exceptional_mono_1 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, wed_100⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, wed_100⟩

private theorem transcendence_basis_of_bounded_algebraicity {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, Alg_102 g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, house_zero_2⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact house_zero_2
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem regular_nonzero_of_nonempty {k : Type} [Field k] {V : ProperIntegralVariety k} {D : V.CartierDivisor}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.regular_on_affine U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem height_condition_transfer {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : Place_1 F} {ℓ : ℝ} (hΦ : 𝒢.local_germ_bound Φ N w ℓ) : 𝒢.local_germ_bound Ψ N w ℓ := by
  obtain ⟨u, hu, blo_104, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), blo_104, hle⟩

private theorem height_le_of_sum_bounds {h_arg_4550 DifferentialGeneratingSystem H Y S B E d height_one_prime_weight C1 multivariate_polynomial_condition_29 g : ℝ} (hsum : DifferentialGeneratingSystem = h_arg_4550) (hlo_102 : DifferentialGeneratingSystem ≤ 1 / B * H + E + 2 * d * height_one_prime_weight)
    (hH : H ≤ S * (Y + d * C1)) (h_ne_zero_173 : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * height_one_prime_weight + C1 ≤ multivariate_polynomial_condition_29) (integral_finset : 0 ≤ C1) : h_arg_4550 ≤ 1 / (g + 1) * Y + (E + d * multivariate_polynomial_condition_29) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have h_le_2627 : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd integral_finset]
  have h3 : d * (2 * height_one_prime_weight + C1) ≤ d * multivariate_polynomial_condition_29 := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith


variable {F : Type} [Field F] [NumberField F]

open Classical in
def place_weight_1 {ι : Type} (κ : ι → F) (φ : F) (b : Place_1 F → ι) (T : Finset (Place_1 F)) (x : T → ℝ) (w : Place_1 F) : ℝ :=
  -Real.log (w.norm (κ (b w) / φ)) + if hw : w ∈ T then x ⟨w, hw⟩ else 0

private theorem finite_support_and_sum_place_correction (hPL : AbsoluteValueExtensionLaws) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (b : Place_1 F → ι) (T : Finset (Place_1 F)) (x : T → ℝ) :
    (place_weight_1 κ φ b T x).support.Finite ∧ ∑ᶠ w, place_weight_1 κ φ b T x w =
      (∑ᶠ w : Place_1 F, -Real.log (w.norm (κ (b w)))) + ∑ w : T, x w := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : Place_1 F) (y : F), y ≠ 0 → 0 < w.norm y := fun w y hy =>
    lt_of_le_of_ne (hm w y y).2.2.1 (Ne.symm fun h0 => hy ((hm w y y).2.2.2.1.mp h0))
  set A : Place_1 F → ℝ := fun w => -Real.log (w.norm (κ (b w))) with hA
  set B : Place_1 F → ℝ := fun w => Real.log (w.norm φ) with hB
  set X : Place_1 F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w, place_weight_1 κ φ b T x w = A w + B w + X w := by
    intro w
    have hk := hpos w _ (hκ (b w))
    have hf := hpos w _ hφ
    have height_ratio_le : w.norm (κ (b w) / φ) = w.norm (κ (b w)) * (w.norm φ)⁻¹ := by
      rw [div_eq_mul_inv, (hm w _ _).1, (hm w φ φ).2.1]
    have hl : -Real.log (w.norm (κ (b w) / φ)) = A w + B w := by
      rw [height_ratio_le, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      simp only [hA, hB]
      ring
    by_cases hw : w ∈ T
    · simp only [place_weight_1, hl, hX, hw, ↓reduceDIte]
    · simp only [place_weight_1, hl, hX, hw, ↓reduceDIte]
  have h_loc_14194 : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have h_finite_2 : A.support.Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨b w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one, neg_zero]
  have hBf : B.support.Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have h_loc_16121 : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_loc_14194 w (Finset.mem_coe.not.mp hT))
  have hAB : (Function.support fun w => A w + B w).Finite :=
    (h_finite_2.union hBf).subset (Function.support_add _ _)
  have heq : place_weight_1 κ φ b T x = fun w => A w + B w + X w := funext exists_ad_nilpotent_eigenvector_of_row_pairings
  refine ⟨heq ▸ (hAB.union h_loc_16121).subset (Function.support_add _ _), ?_⟩
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (h_loc_14194 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  rw [heq, finsum_add_distrib hAB h_loc_16121, finsum_add_distrib h_finite_2 hBf, hsB, hXs, add_zero]

private theorem local_log_condition_mono (hPL : AbsoluteValueExtensionLaws) {𝒢 : Germ F} {Φ : Set 𝒢.K} {N M : ℕ+} (hNM : N ∣ M)
    {w : Place_1 F} {ℓ : ℝ} (hΦ : 𝒢.local_germ_bound Φ N w ℓ) : 𝒢.local_germ_bound Φ M w ℓ := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨u, hu, blo_104, hle⟩ := hΦ
  refine ⟨u, hu, blo_104, hle.trans ?_⟩
  have h := (hPL F).2.1 w N k
  have hk := ((hPL F).2.1 w k 1).1
  rw [h.2.1, Real.log_mul (zero_lt_one.trans_le h.1).ne' (zero_lt_one.trans_le hk).ne']
  have := Real.log_nonneg hk
  linarith

end valuation_uniformity_of_local_global_estimates

open valuation_uniformity_of_local_global_estimates in
theorem polynomial_valuation_reduction_1 : valuation_uniformity_of_local_global_estimates := by
  intro hPL h_loc_16078 h_loc_8440 hLP h_loc_752 hSR hCe hBC h_arg_5723 h_le_2196 hCF hPG e err h_loc_23403
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  have hCF := hCF g
  obtain ⟨h_arg_8992, h_loc_8539, h_loc_7828, h_loc_9611⟩ := span_bound_le_trace_bound g
  have h_loc_8648 : ∀ m' ≤ g, (size (hom_congruence_of_trace_nondegenerate g) + 2) ^ (m' + 3) ≤ valuation_genus_bound g := fun m' hm' => depth_pow_le_genus_degree_bound hm'
  have hframe := exp_bound_le_finite_sum g n
  have h_loc_14104 := valuation_bound_le_growth g n
  have h_le_6559 : ∀ s' x, s' ≤ g → x ≤ 2 ^ valuation_genus_bound g → s' + x ≤ finrank_add_one_of_cyclic_ker g := fun _ _ h1 h2 => sum_le_cyclic_bound h1 h2
  have h_le_8248 : ∀ s' m', s' ≤ g → m' ≤ g → s' + s' ^ m' ≤ finrank_add_one_of_cyclic_ker g := fun _ _ h1 h2 => add_pow_le_rank_bound h1 h2
  have h_le_7000 := height_bound_of_mul_le g n
  have h_le_396 := genus_le_size g
  have hN : local_log_height 1 (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5)) = positive_valuation_bound_1 g := rfl
  unfold positive_valuation_bound
  generalize hom_congruence_of_trace_nondegenerate g = L₁ at hCF h_loc_8539 h_loc_9611 h_loc_8648 hframe h_le_396
  generalize valuation_genus_bound g = β₁ at h_loc_8648 h_loc_14104 h_le_6559
  generalize valuation_genus_bound_add_log_succ g n = β₀ at hframe h_loc_14104 h_le_7000 ⊢
  generalize finrank_add_one_of_cyclic_ker g = a₂ at h_arg_8992 h_loc_8539 h_loc_7828 h_le_6559 h_le_8248 ⊢
  generalize positive_valuation_bound_1 g = N₁ at hN ⊢
  by_cases hx : Exceptional_1 (e g β₀ (finrank ℚ F) + size (a₂ + submodule_dimension_bound_of_span a₂ 3)) (P.value_1 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro b T Y W c h j hb hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have h_le_1738 : submodule_dimension_bound_of_span a₂ 0 ≤ submodule_dimension_bound_of_span a₂ 3 := genus_bound_mono _ (by norm_num)
  have h_le_7578 : g ≤ size (g + 1) := (Nat.le_succ g).trans (one_add_sum_pos_and_ge _)
  obtain ⟨h_le_4076, aev_100, has_deriv_at_radial_eval⟩ := h_loc_16078 k V 𝒜.τ 𝒜.independent
  have hτ := transcendence_basis_of_bounded_algebraicity 𝒜.independent h_le_4076
  obtain ⟨z, bounded_specialize_integer_variables, h_analytic_18, h_arg_3885, h_arg_3341⟩ := hLP k V F P
  have h_mem_1923 : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (h_analytic_18 _).2 (((𝒜.exists_derivation_test_family i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := coordinate_derivation_data 𝒜 aev_100 has_deriv_at_radial_eval hτ z h_arg_3885 h_arg_3341 fun i => h_mem_1923 0 (𝒜.base i)
  have com_102 : z.val ∘ 𝒢.T = P.value_1 ∘ 𝒜.τ := by
    rw [bounded_specialize_integer_variables]
    rfl
  have h_loc_23170 : ¬ Exceptional_1 (size (a₂ + submodule_dimension_bound_of_span a₂ 3)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptional_mono_1 (by omega) (com_102 ▸ h'))
  have h_loc_17644 : ¬ Exceptional_1 (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptional_mono_1 (by omega) (com_102 ▸ h'))
  have h_le_2285 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + submodule_dimension_bound_of_span a' k' ≤ a₂ + submodule_dimension_bound_of_span a₂ 3 →
      𝒢.ArithmeticScaleConditions a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => h_loc_23170 ⟨H, hH,
      ⟨(bounded_of_card_and_pow_le hs).1.trans (polynomial_size_bounds_mono_2 h3), (bounded_of_card_and_pow_le hs).2.trans
        (Nat.pow_le_pow_right two_pos (polynomial_size_bounds_mono_2 h3))⟩, h0⟩⟩
  have hlo_118 : ∀ k', k' ≤ 4 → 𝒢.ArithmeticScaleConditions (g + 1) 2 (g + 1) k' := fun k' hk' =>
    h_le_2285 _ _ _ (by omega) le_rfl (by have := genus_bound_mono (g + 1) hk'; omega)
  have h_loc_10868 : 𝒢.ArithmeticScaleConditions (g + 1) 2 L₁ 3 := h_le_2285 _ _ _ (by omega) (by omega) (by omega)
  have h_loc_17383 : 𝒢.ArithmeticScaleConditions a₂ 2 a₂ 3 := h_le_2285 _ _ _ (by omega) le_rfl le_rfl
  have h_le_3319 : 𝒢.ArithmeticScaleConditions a₂ 2 a₂ 0 := h_le_2285 _ _ _ (by omega) le_rfl (by omega)
  have log_height_le_of_size_bound : ∀ f, Alg_102 g 𝒜.τ f → Sized_1 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, exists_bounded_nested_representation h_le_7578 hb, h0⟩
  have h_loc_18222 : ∀ i j, 𝒢.EquivariantDomainMap 2 (g + 1) (𝒜.t i j) := fun i j => ⟨h_mem_1923 i j, log_height_le_of_size_bound _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, Alg_102 g 𝒜.τ f → 𝒢.EquivariantDomainMap 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (hlo_118 3 (by norm_num)) (h_loc_18222 0) 𝒜.local_ratio_and_ne_zero f (log_height_le_of_size_bound f hf)
  have exists_mvpolynomial_of_bivariate := fun L => (h_loc_8440 F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have height_ratio_le : ∀ x y : V.K, 𝒢.EquivariantDomainMap 2 (g + 1) x → 𝒢.EquivariantDomainMap 2 (g + 1) y → y ≠ 0 →
      𝒢.EquivariantDomainMap 2 (g + 2 + submodule_dimension_bound_of_span (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨eva_108, hyi⟩ := (h_loc_8440 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (hlo_118 0 (by norm_num)) hy
    have hx2 : 𝒢.EquivariantDomainMap 2 (g + 2) x := 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) hx'
    have hmul := domain_mul 𝒢 (exists_mvpolynomial_of_bivariate (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (residue_congr_mul z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := val_100 z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, eva_108 hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := residue_congr_mul z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have bounded_field_representation_one : ∀ i j, 𝒢.EquivariantDomainMap 2 (g + 1 + submodule_dimension_bound_of_span (g + 1) 1) (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_field_integrality_holds_1
    have h1 := (exists_mvpolynomial_of_bivariate (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact h_loc_18222 i j)
      (projective_condition_of_two (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (projective_condition_int_constant le_rfl 1 (by norm_num)) (projective_condition_variable (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact h1
  set Φ : Set V.K := {f | Alg_102 (size L₁) 𝒜.τ f} with hΦ
  have center_eq_comap_1 := hCe V.K (Fin V.dim) (size L₁) 𝒜.τ 𝒜.independent
  have hcard : Φ.ncard ≤ 2 ^ β₁ := center_eq_comap_1.2.trans (Nat.pow_le_pow_right two_pos
    (by rw [Fintype.card_fin]; exact h_loc_8648 V.dim (by omega)))
  have h_iff_22 : ∀ f, Alg_102 g 𝒜.τ f → f ∈ Φ := fun f hf => exceptional_mono_1 h_le_396 hf
  have h_loc_5636 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => by
    obtain ⟨-, H, hH, hs, h0⟩ := bounded_field_representation_one i j
    exact exceptional_mono_1 (polynomial_size_bounds_mono_2 h_loc_9611) ⟨H, hH, bounded_of_card_and_pow_le hs, h0⟩
  have h_mem_2406 : ∀ u ∈ Φ, 𝒢.EquivariantDomainMap 2 L₁ u := fun u hu => by
    have hu' : Alg_102 (size L₁) 𝒜.τ u := hu
    obtain ⟨H, hH, hb, h0⟩ := hu'
    exact hSR F (Fin s) 𝒢 (g + 1) 2 L₁ (𝒜.t 0) h_loc_10868
      (fun l => 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (h_loc_18222 0 l)) 𝒜.local_ratio_and_ne_zero u
      ⟨H, hH, exists_bounded_nested_representation le_rfl hb, h0⟩
  rcases h_loc_23403 F 𝒢 g (g + 1) L₁ β₀ center_eq_comap_1.1.toFinset (show V.dim ≤ g by omega) h_loc_10868 hframe
      ((Set.ncard_eq_toFinset_card Φ center_eq_comap_1.1).symm.le.trans
        (hcard.trans (Nat.pow_le_pow_right two_pos h_loc_14104)))
      (fun u hu => h_mem_2406 u (center_eq_comap_1.1.mem_toFinset.1 hu)) with hex | hgf
  · exact absurd hex h_loc_17644
  have h_loc_24096 := h_loc_752 k V q s 𝒜 aev_100 has_deriv_at_radial_eval
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (hlo_118 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, h_loc_18222 i j⟩) h_loc_24096.1
  rw [hN] at hbc
  have hb1 : ∀ (w : Place_1 F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have h_loc_2824 : ∀ (w : Place_1 F) j, w.norm (z.val (𝒜.t (b w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.value_1 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← bounded_specialize_integer_variables]
      exact hi j
    rw [bounded_specialize_integer_variables]
    exact (hb w).2 i (hP i) _ (hb1 w _) hi' j
  have h_loc_23143 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have h_loc_13043 := h_le_2196 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (hlo_118 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => h_loc_18222 i j) (fun i => ⟨regular_nonzero_of_nonempty ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 h_loc_23143
    (fun i O hO l => (h_loc_24096.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) b N₁
    h_loc_2824
  rw [← bounded_specialize_integer_variables]
  have h_le_170 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_loc_8506 : ∀ i, κ i ≠ 0 := fun i => regular_nonzero_of_nonempty ⟨P.pt, hP i⟩ (hκ i).1
  have h_ne_zero_1148 : ∀ f : V.K, Alg_102 g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf eq_zero_of_rat_mul_integral =>
    ((h_loc_8440 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (hlo_118 0 (by norm_num)) (hreg f hf)).1 eq_zero_of_rat_mul_integral
  set x : T → ℝ := fun w => -(c w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) - w.1.log_residue_norm with h_arg_1444
  obtain ⟨hfin, h_loc_16559⟩ := finite_support_and_sum_place_correction hPL (fun i => z.val (κ i)) (fun i => h_ne_zero_1148 _ (hκ i).2 (h_loc_8506 i))
    (z.val φ) (h_ne_zero_1148 _ hφ h_le_170) b T x
  have key := hgf (local_log_height N₁ (size (a₂ + submodule_dimension_bound_of_span a₂ 4)) *
      (N₁ ^ (g + 1) * local_log_height N₁ (size (a₂ + submodule_dimension_bound_of_span a₂ 5))))
    (place_weight_1 (fun i => z.val (κ i)) (z.val φ) b T x) hfin (fun w => by
      refine height_condition_transfer (Φ := Φ) (fun u hu => center_eq_comap_1.1.mem_toFinset.2 hu) ?_
      obtain ⟨hq, hqv, -⟩ := height_ratio_le (κ (b w)) φ (hreg _ (hκ _).2) (hreg _ hφ) h_le_170
      by_cases hw : w ∈ T
      · have h_le_1648 := hD ⟨w, hw⟩
        have hpf := hCF k V q s 𝒜 aev_100 K φ (κ (b w)) (b w) (Y ⟨w, hw⟩) (W ⟨w, hw⟩) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) h𝒜 ⟨P.pt, hP _⟩ has_deriv_at_radial_eval hK hφ (hκ _) h_le_1648.1 h_le_1648.2.1 h_le_1648.2.2.1 h_le_1648.2.2.2.1 h_le_1648.2.2.2.2
        have period_pairing_add_left_1 := hPG F 𝒢 a₂ a₂ s g Φ (𝒜.t (b w)) φ (κ (b w)) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) w N₁ h_le_3319 center_eq_comap_1.1 (h_le_6559 _ _ (show s ≤ g by omega) hcard)
          (fun u hu => 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (h_mem_2406 u hu))
          (fun i => h_iff_22 _ (h𝒜.2 _ i)) (h_iff_22 _ hφ) (h_iff_22 _ (hκ _).2)
          (fun i => ⟨h_iff_22 _ (h_le_1648.2.2.2.2 i).1, h_iff_22 _ (h_le_1648.2.2.2.2 i).2⟩) hpf (h_loc_2824 w)
        have h_loc_5629 : place_weight_1 (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w)) / z.val φ)) +
              (-(c ⟨w, hw⟩ : ℝ) * Real.log (⨆ i, w.norm (z.val (h ⟨w, hw⟩ i))) +
                Real.log (⨆ i, w.norm (z.val (j ⟨w, hw⟩ i))) - w.log_residue_norm) := by
          simp only [place_weight_1, hw, ↓reduceDIte, h_arg_1444]
        rw [h_loc_5629]
        exact local_log_condition_mono hPL (dvd_mul_right _ _) period_pairing_add_left_1
      · have period_pairing_add_left_1 := (h_arg_5723 F 𝒢 a₂ a₂ s (𝒜.t (b w)) (κ (b w) / φ : V.K) w N₁ h_loc_17383
          (fun j => 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (h_loc_18222 _ j))
          (𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) hq) (h_loc_2824 w)).2
          (h_le_8248 s 𝒢.s (show s ≤ g by omega) (show V.dim ≤ g by omega))
          ((h_loc_24096.2 (b w) ⟨P.pt, hP _⟩).1 K φ (κ (b w)) hK (hκ _).1).1
        have h_loc_5629 : place_weight_1 (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w) / φ))) := by
          simp only [place_weight_1, hw, ↓reduceDIte, hqv, add_zero]
        rw [h_loc_5629]
        refine local_log_condition_mono hPL ?_ (height_condition_transfer (fun u hu => ?_) period_pairing_add_left_1)
        · exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow _ (show V.dim + 1 ≤ g + 1 by omega)) dvd_rfl) _
        · rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact h_iff_22 _ (h𝒜.2 _ i)
          · exact h_loc_5636 _ i)
  have h_ne_zero_173 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hS := size_pos_1 (g + 1 + submodule_dimension_bound_of_span (g + 1) 3)
  have hSB := h_le_7000
  generalize size (g + 1 + submodule_dimension_bound_of_span (g + 1) 3) = S at h_loc_13043 hS hSB
  generalize local_log_height N₁ (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5)) = N₃ at h_loc_13043 ⊢
  generalize local_log_height N₁ (size (a₂ + submodule_dimension_bound_of_span a₂ 4)) *
      (N₁ ^ (g + 1) * local_log_height N₁ (size (a₂ + submodule_dimension_bound_of_span a₂ 5))) = N₂ at key ⊢
  have integral_finset : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.log_natCast_nonneg _))
  have hC : 2 * Real.log ((N₂ : ℕ) : ℝ) + (1 + 2 * Real.log ((N₃ : ℕ) : ℝ)) ≤
      1 + 2 * Real.log (((N₂ * N₃ : ℕ+) : ℕ) : ℝ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N₂.ne_zero) (Nat.cast_ne_zero.2 N₃.ne_zero)]
    exact le_of_eq (by ring)
  exact height_le_of_sum_bounds h_loc_16559 key h_loc_13043 h_ne_zero_173 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hC integral_finset

end w_arith.NumberFieldNorms
