import P.AdmissibleHeightIndexOfAdaptedBasis_M21329
import P.ResidueCongrMul_M48751
import P.VojtaBoundsDiagonal_M12552

noncomputable section
namespace w_arith.V.number_field_polynomial_2.valuation_extension_of_uniform_error_bounds
open NumberField Module Height MvPolynomial w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety
open AbcStatement_1 (tower_1)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)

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

def coordinate_derivation_data {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s)
    (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0) (hτ : IsTranscendenceBasis ℚ 𝒜.τ)
    {F : Type} [Field F] (z : w_arith.V.FieldValuedPoint V.K F) (hloc : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z)
    (h_loc_19293 : Subfield.closure (z.A : Set V.K) = ⊤) (hmem : ∀ i, 𝒜.τ i ∈ z.A) : Germ F where
  K := V.K
  s := V.dim
  T := 𝒜.τ
  basis := hτ
  D := ⇑aev_100
  dual i j := by
    rw [has_deriv_at_radial_eval j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  exists_valuation_extension_adjoin := h_loc_19293
  mem := hmem

variable {F : Type} [Field F] [NumberField F]

open Classical in
def place_contribution {ι : Type} (κ : ι → F) (φ : F) (c : Place_1 F → ι) (T : Finset (Place_1 F)) (h : T → F)
    (w : Place_1 F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - if w ∈ T then w.log_residue_norm else 0

private theorem place_contribution_finite_sum (hPL : AbsoluteValueExtensionLaws) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (c : Place_1 F → ι) (T : Finset (Place_1 F)) (h : T → F) (hh : ∀ w, h w ≠ 0) :
    (place_contribution κ φ c T h).support.Finite ∧ ∑ᶠ w, place_contribution κ φ c T h w =
      (∑ᶠ w : Place_1 F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.log_residue_norm) := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : Place_1 F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  set A : Place_1 F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : Place_1 F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : Place_1 F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.log_residue_norm else 0 with hC
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w, place_contribution κ φ c T h w = -A w + B w - C w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [place_contribution, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
    · simp only [place_contribution, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      have h1 : w.norm 1 = 1 := by
        have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
        have h2 := (hm w 1 1).1
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0 (h2.symm.trans (mul_one _).symm)
      rw [h1, mul_one, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have h_loc_10869 : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have h_finite_2 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_loc_10869 w (Finset.mem_coe.not.mp hT))
  have h_loc_5435 : (Function.support fun w => -A w).Finite :=
    h_finite_2.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (h_loc_5435.union hBf).subset (Function.support_add _ _)
  have heq : place_contribution κ φ c T h = fun w => -A w + B w - C w := funext exists_ad_nilpotent_eigenvector_of_row_pairings
  refine ⟨heq ▸ (hAB.union hCf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib hAB hCf, finsum_add_distrib h_loc_5435 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.log_residue_norm) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (h_loc_10869 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have h_loc_23778 : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.log_residue_norm) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.log_residue_norm) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, hsC, h_loc_23778]
  ring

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

structure RankLevelSizeBounds (g j β Z C a L : ℕ) (N : ℕ+) : Prop where
  exists_chart_for_parameter_fiber : local_log_height 1 (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5)) = N
  rank : g + 1 ≤ a
  level : L = a + (g + 1 + submodule_dimension_bound_of_span (g + 1) 4)
  size_le : size (L + submodule_dimension_bound_of_span a 3) ≤ Z
  count : ∀ q s, q + s ≤ g → (q + 1) * (s + s + size (submodule_dimension_bound_of_span g 2) * (g + 2) ^ (2 * g + 3)) ≤ 2 ^ β
  frame : 2 ^ (g + 1 + submodule_dimension_bound_of_span (g + 1) 4 + submodule_dimension_bound_of_span (g + 1) 2) ≤ β
  family : ∀ s n x, s ≤ g → n ≤ g → x ≤ (g + 2) ^ (2 * g + 3) → s + x ^ n ≤ a ∧ s + s ^ n ≤ a
  slope : (j + 1) * size (g + 1 + submodule_dimension_bound_of_span (g + 1) 3) ≤ 2 ^ β
  derivation_bound_of_gauss_valuation : ∀ n ≤ g, 2 * Real.log ((N ^ (n + 1) * local_log_height N (size (L + submodule_dimension_bound_of_span a 5)) : ℕ+) : ℕ) +
    (1 + 2 * Real.log (local_log_height N (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5)) : ℕ)) ≤ C

theorem number_field_valuation_exponent_bound (hPL : AbsoluteValueExtensionLaws) (h_loc_16078 : adapted_derivation_basis) (h_loc_8440 : absolute_value_integral_condition) (hLP : local_valuation_model_condition) (h_loc_752 : valuation_chart_cover_and_divisor_bounds)
    (hSR : equivariant_domain_map_of_sized) (hCe : adapted_basis_valuation_condition) (h_arg_6683 : germ_family_card_and_complexity_bound) (hBC : valuation_error_condition_2) (h_arg_5723 : local_germ_bound_of_derivative_valuations)
    (h_le_2196 : germ_log_height_sum_bound) {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h_loc_23403 : exponent_error_bound e err) (β : ℕ → ℕ → ℕ)
    (Z B : ℕ → ℕ) (hN : ∀ g j, ∃ a L N, RankLevelSizeBounds g j (β g j) (Z g) (B g) a L N) :
    effective_vojta_conjecture (fun g j d => e g (β g j) d + Z g) fun g j d L => err g (β g j) d L + (d * B g : ℕ) := by
  intro g j₀ k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  obtain ⟨a₂, L₂, N₁, hn⟩ := hN g j₀
  generalize β g j₀ = β₀ at hn ⊢
  generalize Z g = Z₀ at hn ⊢
  generalize B g = B₀ at hn ⊢
  obtain ⟨L₁, coefficient_norm_4⟩ : ∃ L₁, L₁ = g + 1 + submodule_dimension_bound_of_span (g + 1) 4 := ⟨_, rfl⟩
  by_cases hx : Exceptional_1 (e g β₀ (finrank ℚ F) + Z₀) (P.value_1 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro c T D h hc hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have c1 := genus_bound_pos (g + 1) 1
  have hle_128 : 2 * submodule_dimension_bound_of_span (g + 1) 1 ≤ submodule_dimension_bound_of_span (g + 1) 2 := twice_genus_bound_le_succ (g + 1) 1
  have h_le_4294 : 2 * submodule_dimension_bound_of_span (g + 1) 2 ≤ submodule_dimension_bound_of_span (g + 1) 3 := twice_genus_bound_le_succ (g + 1) 2
  have h_le_6857 : 2 * submodule_dimension_bound_of_span (g + 1) 3 ≤ submodule_dimension_bound_of_span (g + 1) 4 := twice_genus_bound_le_succ (g + 1) 3
  have hrank := hn.rank
  have h_loc_24601 := genus_bound_monotone_1 3 hrank
  have hL2 := hn.level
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
  have h_loc_23170 : ¬ Exceptional_1 Z₀ (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptional_mono_1 (by omega) (com_102 ▸ h'))
  have h_loc_17644 : ¬ Exceptional_1 (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptional_mono_1 (by omega) (com_102 ▸ h'))
  have h_le_2285 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + submodule_dimension_bound_of_span a' k' ≤ L₂ + submodule_dimension_bound_of_span a₂ 3 → 𝒢.ArithmeticScaleConditions a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => h_loc_23170 ⟨H, hH,
      ⟨(bounded_of_card_and_pow_le hs).1.trans ((polynomial_size_bounds_mono_2 h3).trans hn.size_le), (bounded_of_card_and_pow_le hs).2.trans
        (Nat.pow_le_pow_right two_pos ((polynomial_size_bounds_mono_2 h3).trans hn.size_le))⟩, h0⟩⟩
  have hlo_118 : ∀ k', k' ≤ 4 → 𝒢.ArithmeticScaleConditions (g + 1) 2 (g + 1) k' := fun k' hk' =>
    h_le_2285 _ _ _ (by omega) le_rfl (by have := genus_bound_mono (g + 1) hk'; omega)
  have hR1 : 𝒢.ArithmeticScaleConditions (g + 1) 2 L₁ 3 := h_le_2285 _ _ _ (by omega) (by omega) (by omega)
  have h_le_389 : 𝒢.ArithmeticScaleConditions a₂ 2 L₂ 3 :=
    h_le_2285 _ _ _ (by omega) (by omega) (by omega)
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
  have h_loc_21190 : ∀ x y : V.K, 𝒢.EquivariantDomainMap 2 (g + 2 + submodule_dimension_bound_of_span (g + 1) 1) x → 𝒢.EquivariantDomainMap 2 (g + 1) y →
      𝒢.EquivariantDomainMap 2 (g + 2 + submodule_dimension_bound_of_span (g + 1) 1 + submodule_dimension_bound_of_span (g + 1) 1) (x * y) ∧ z.val (x * y) = z.val x * z.val y := by
    intro x y hx' hy
    have hy2 : 𝒢.EquivariantDomainMap 2 (g + 2 + submodule_dimension_bound_of_span (g + 1) 1) y := 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) hy
    exact ⟨domain_mul 𝒢 (exists_mvpolynomial_of_bivariate _) (by omega) (by omega) (by omega) le_rfl hx' hy2, residue_congr_mul z hx'.1 hy.1⟩
  have bounded_field_representation_one : ∀ i j, 𝒢.EquivariantDomainMap 2 L₁ (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_field_integrality_holds_1
    have h1 := (exists_mvpolynomial_of_bivariate (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact h_loc_18222 i j)
      (projective_condition_of_two (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (projective_condition_int_constant le_rfl 1 (by norm_num)) (projective_condition_variable (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) h1
  have h_loc_24096 := h_loc_752 k V q s 𝒜 aev_100 has_deriv_at_radial_eval
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (hlo_118 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, h_loc_18222 i j⟩) h_loc_24096.1
  rw [hn.exists_chart_for_parameter_fiber] at hbc
  have hb1 : ∀ (w : Place_1 F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have h_loc_2824 : ∀ (w : Place_1 F) j, w.norm (z.val (𝒜.t (c w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.value_1 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← bounded_specialize_integer_variables]
      exact hi j
    rw [bounded_specialize_integer_variables]
    exact (hc w).2 i (hP i) _ (hb1 w _) hi' j
  have h_loc_23143 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have h_loc_13043 := h_le_2196 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (hlo_118 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => h_loc_18222 i j) (fun i => ⟨regular_nonzero_of_nonempty ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 h_loc_23143
    (fun i O hO l => (h_loc_24096.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) c N₁ h_loc_2824
  have center_eq_comap_1 := hCe V.K V.dim g 𝒜.τ (by omega) 𝒜.independent
  have pairing_sub_left : ∀ i f, Alg_102 g 𝒜.τ f → (shifted_coordinate_set (⇑aev_100) (𝒜.t i) f).Finite ∧
      (shifted_coordinate_set (⇑aev_100) (𝒜.t i) f).ncard ≤ (g + 2) ^ (2 * g + 3) ∧
      ∀ u ∈ shifted_coordinate_set (⇑aev_100) (𝒜.t i) f, 𝒢.EquivariantDomainMap 2 L₁ u := fun i f hf =>
    coefficient_norm_4 ▸ h_arg_6683 F 𝒢 (g + 1) 2 (g + 1) s (𝒜.t i) f (hlo_118 4 le_rfl) (by omega) (h_loc_18222 i) (hreg f hf)
  let fs : Fin (q + 1) → V.K → Finset V.K := fun i f =>
    if hf : (shifted_coordinate_set (⇑aev_100) (𝒜.t i) f).Finite then hf.toFinset else ∅
  let Φ : Finset V.K := Finset.univ.biUnion fun i =>
    (Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪ center_eq_comap_1.1.toFinset.biUnion (fs i)
  have h_mem_993 : ∀ i f, Alg_102 g 𝒜.τ f → ∀ u ∈ shifted_coordinate_set (⇑aev_100) (𝒜.t i) f, u ∈ Φ := by
    intro i f hf u hu
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, center_eq_comap_1.1.mem_toFinset.2 hf, ?_⟩)⟩
    simp only [fs, (pairing_sub_left i f hf).1, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hu
  have h_loc_22409 : ∀ i j, 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have h_mem_1612 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => 1 + 𝒜.t i j) (Finset.mem_univ j)))⟩
  have h_mem_2406 : ∀ u ∈ Φ, 𝒢.EquivariantDomainMap 2 L₁ u := by
    intro u hu
    obtain ⟨i, -, hu⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (h_loc_18222 i j)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact bounded_field_representation_one i j
    · obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.1 hu
      have hf' : Alg_102 g 𝒜.τ f := center_eq_comap_1.1.mem_toFinset.1 hf
      simp only [fs, (pairing_sub_left i f hf').1, ↓reduceDIte, Set.Finite.mem_toFinset] at hu
      exact (pairing_sub_left i f hf').2.2 u hu
  have h_le_248 : Φ.card ≤ 2 ^ β₀ := by
    refine le_trans ?_ (hn.count q s hqs)
    refine Finset.card_biUnion_le.trans ?_
    have shear_error_le_max : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
        ((Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪
          center_eq_comap_1.1.toFinset.biUnion (fs i)).card ≤ s + s + size (submodule_dimension_bound_of_span g 2) * (g + 2) ^ (2 * g + 3) := by
      intro i _
      refine (Finset.card_union_le _ _).trans
        (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((g + 2) ^ (2 * g + 3)) fun f hf => ?_).trans ?_
        · have hf' : Alg_102 g 𝒜.τ f := center_eq_comap_1.1.mem_toFinset.1 hf
          simp only [fs, (pairing_sub_left i f hf').1, ↓reduceDIte]
          rw [← Set.ncard_eq_toFinset_card _ (pairing_sub_left i f hf').1]
          exact (pairing_sub_left i f hf').2.1
        · rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ center_eq_comap_1.1]
          exact Nat.mul_le_mul_right _ center_eq_comap_1.2
    refine (Finset.sum_le_card_nsmul _ _ _ shear_error_le_max).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases h_loc_23403 F 𝒢 g (g + 1) L₁ β₀ Φ (show V.dim ≤ g by omega) hR1
      (by rw [coefficient_norm_4]; exact hn.frame) h_le_248 h_mem_2406 with hex | hgf
  · exact absurd hex h_loc_17644
  rw [← bounded_specialize_integer_variables]
  have h_le_170 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_loc_8506 : ∀ i, κ i ≠ 0 := fun i => regular_nonzero_of_nonempty ⟨P.pt, hP i⟩ (hκ i).1
  have log_height_linear_family : ∀ w : T, h w ≠ 0 := fun w => regular_nonzero_of_nonempty ⟨P.pt, hP _⟩ (hD w).2.1
  have h_ne_zero_1148 : ∀ f : V.K, Alg_102 g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf eq_zero_of_rat_mul_integral =>
    ((h_loc_8440 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (hlo_118 0 (by norm_num)) (hreg f hf)).1 eq_zero_of_rat_mul_integral
  obtain ⟨hfin, h_loc_16559⟩ := place_contribution_finite_sum hPL (fun i => z.val (κ i)) (fun i => h_ne_zero_1148 _ (hκ i).2 (h_loc_8506 i))
    (z.val φ) (h_ne_zero_1148 _ hφ h_le_170) c T (fun w => z.val (h w)) (fun w => h_ne_zero_1148 _ (hD w).2.2 (log_height_linear_family w))
  have extended_function_family := fun (n' : ℕ) (hn' : n' ≤ (g + 2) ^ (2 * g + 3)) =>
    hn.family s V.dim n' (show s ≤ g by omega) (show V.dim ≤ g by omega) hn'
  have key := hgf (N₁ ^ (𝒢.s + 1) * local_log_height N₁ (size (L₂ + submodule_dimension_bound_of_span a₂ 5)))
    (place_contribution (fun i => z.val (κ i)) (z.val φ) c T fun w => z.val (h w))
    hfin (fun w => by
      obtain ⟨hq, hqv, -⟩ := height_ratio_le (κ (c w)) φ (hreg _ (hκ _).2) (hreg _ hφ) h_le_170
      by_cases hw : w ∈ T
      · obtain ⟨hb, hbv⟩ := h_loc_21190 _ (h ⟨w, hw⟩) hq (hreg _ (hD ⟨w, hw⟩).2.2)
        have hfr := ((h_loc_24096.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).2 (D ⟨w, hw⟩) (h ⟨w, hw⟩)
          (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2.1
        have hF := pairing_sub_left (c w) (h ⟨w, hw⟩) (hD ⟨w, hw⟩).2.2
        have period_pairing_add_left_1 := (h_arg_5723 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ * h ⟨w, hw⟩ : V.K) w
          N₁ h_le_389 (fun j => 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (h_loc_18222 _ j))
          (𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) hb) (h_loc_2824 w)).1 _ hF.1 (extended_function_family _ hF.2.1).1
          (fun u hu => 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (hF.2.2 u hu)) hfr
        have h_loc_5629 : place_contribution (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ * h ⟨w, hw⟩))) - w.log_residue_norm := by
          simp only [place_contribution, hw, ↓reduceDIte, ↓reduceIte, hbv, hqv]
        rw [h_loc_5629]
        exact height_condition_transfer (fun u hu => h_mem_993 _ _ (hD ⟨w, hw⟩).2.2 u hu) period_pairing_add_left_1
      · have period_pairing_add_left_1 := (h_arg_5723 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ : V.K) w
          N₁ h_le_389 (fun j => 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (h_loc_18222 _ j))
          (𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) hq) (h_loc_2824 w)).2 (extended_function_family 0 (Nat.zero_le _)).2
          ((h_loc_24096.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).1
        have h_loc_5629 : place_contribution (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ))) := by
          simp only [place_contribution, hw, ↓reduceDIte, ↓reduceIte, hqv, mul_one, sub_zero]
        rw [h_loc_5629]
        refine height_condition_transfer (fun u hu => ?_) period_pairing_add_left_1
        rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact h_loc_22409 _ j
        · exact h_mem_1612 _ j)
  have h_ne_zero_173 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hC := hn.derivation_bound_of_gauss_valuation 𝒢.s (show V.dim ≤ g by omega)
  have hS := size_pos_1 (g + 1 + submodule_dimension_bound_of_span (g + 1) 3)
  have hSB := hn.slope
  generalize size (g + 1 + submodule_dimension_bound_of_span (g + 1) 3) = S at h_loc_13043 hS hSB
  generalize local_log_height N₁ (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5)) = N₃ at h_loc_13043 hC
  generalize N₁ ^ (𝒢.s + 1) * local_log_height N₁ (size (L₂ + submodule_dimension_bound_of_span a₂ 5)) = N₂ at key hC
  have integral_finset : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul]
  exact height_le_of_sum_bounds h_loc_16559 key h_loc_13043 h_ne_zero_173 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hC integral_finset

end w_arith.V.number_field_polynomial_2.valuation_extension_of_uniform_error_bounds
