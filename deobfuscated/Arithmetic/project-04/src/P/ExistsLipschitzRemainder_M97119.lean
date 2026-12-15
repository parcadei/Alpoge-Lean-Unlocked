module
public import P.ExistsLocalReconstruction_M75123
public import P.BoundLeBoundProd_M77788
public import P.UniformBoundOfParameterBounds_M11705
public import P.ExistsAdmissibleSmulPluckerCoordinates_M40159
public import P.NormPowEqNormCombine_M66579
public import P.PlaceEstimateOfExtensionLaws_M40318

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

private theorem alg_of_size_mono_1 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem exists_common_nat_bound {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩

private theorem log_product_power_le (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

private theorem is_unit_at_of_not_mem_support {k : Type} [Field k] {V : ProperIntegralVariety k} {D : V.CartierDivisor} {U : V.X.affineOpens}
    {f : V.K} (hf : D.regular_on_affine U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.log_has_finite_support_of_finite_ne_one) : is_unit_at x f := by
  have hu : is_unit_at x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.cartier_eqn_ne_zero x)] at h

private theorem unit_family_place_bound (hL : AbsoluteValueExtensionLaws) {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, is_unit_at P.pt (f i))
    (c : Place_1 F → Fin (q + 1)) : (fun w : Place_1 F => -Real.log (w.norm (P.value_1 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.value_ne_zero_iff_is_unit_at_1).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]

theorem exists_lipschitz_remainder (hL : AbsoluteValueExtensionLaws) (h_loc_14065 : number_field_valuation_hypothesis_5) (contains_special_linear_2 : valuation_comparison_condition_6) (h_loc_6143 : adapted_derivation_basis)
    (h_arg_14714 : number_field_valuation_approximation) (formHeight_1 : number_field_extension_condition_11) (h_arg_1949 : number_field_valuation_condition_115) (h_arg_8610 : local_valuation_condition_1)
    (h_arg_7048 : local_number_field_condition) {G₀ : ℕ → ℕ} (h_loc_9701 : vojta_conjecture G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : uniform_error_condition e err) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ)
    (D : Fin p → V.CartierDivisor) (hK : K.ExponentialIntegrabilityBounds) (hA : A.projective_measure_condition) (hD : ∀ i, (D i).vojta_conjecture_for_places) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (h_loc_24946 legendre_parameter : V.local_model) (number_field_log_bound : Fin p → V.local_model), K.divisor_place_condition h_loc_24946 → A.divisor_place_condition legendre_parameter →
        (∀ i, (D i).divisor_place_condition (number_field_log_bound i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.FieldValuedPoint F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
            h_loc_24946.height_1 P + (∑ w : T, (number_field_log_bound (j w) F P w - w.1.log_residue_norm)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * legendre_parameter.height_1 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := contains_special_linear_2 k V A hA
  let h_loc_20512 : Option (Option (Fin p)) → V.CartierDivisor := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, eva_108, heq⟩ := h_loc_14065 k V (Option (Option (Fin p))) h_loc_20512
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_admissible_smul_plucker_coordinates h_arg_14714 h_loc_6143 formHeight_1 K hK 𝒜.τ 𝒜.independent
  choose sz log_height_le_of_size_bound using (h_loc_6143 k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := exists_common_nat_bound
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have h_loc_7044 : 𝒜.Pol_100 g := ⟨by omega, fun i j => alg_of_size_mono_1 (hgb (.inl (i, j))) (log_height_le_of_size_bound _)⟩
  have h_surj_15 : Alg_102 g 𝒜.τ φ := alg_of_size_mono_1 (by omega) (log_height_le_of_size_bound φ)
  have pairing_sub_left : ∀ o i, Alg_102 g 𝒜.τ (f o i) := fun o i => alg_of_size_mono_1 (hgb (.inr (.inl (o, i)))) (log_height_le_of_size_bound _)
  have h_ne_zero_788 : ∀ l, Alg_102 g 𝒜.τ (σ l) := fun l => alg_of_size_mono_1 (hgb (.inr (.inr l))) (log_height_le_of_size_bound _)
  have exists_homogeneous_specialization : m ≤ g := by omega
  have h_le_2735 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, int_109, h_loc_8148⟩ := exists_divisor_specialization h_arg_7048 𝒜 eva_108 (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) h_loc_20512
  refine ⟨Z, int_109, fun h_loc_24946 legendre_parameter number_field_log_bound h_loc_4966 h_loc_10252 h_le_8600 => ?_⟩
  let N : ℕ+ := counting_profile_condition_factorial (G₀ g)
  obtain ⟨analytic_continuity_condition_10, analytic_extension_condition_14⟩ := regular_family_divisor_bound hL h_arg_8610 𝒜 K h_loc_24946 (f none) h_loc_4966 (hf none) N
  obtain ⟨is_double_indexing, h_mem_1609⟩ := regular_family_divisor_bound hL h_arg_8610 𝒜 A legendre_parameter (f (some none)) h_loc_10252 (hf (some none)) N
  choose polynomial_witness_bound h_loc_9999 using fun i => regular_family_divisor_bound hL h_arg_8610 𝒜 (D i) (number_field_log_bound i) (f (some (some i))) (h_le_8600 i)
    (hf (some (some i))) N
  obtain ⟨N'', h_loc_21775⟩ := affine_regular_section_bound hL h_arg_1949 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let finite_encoding_bound : ℕ+ := analytic_continuity_condition_10 * is_double_indexing * ∏ i, polynomial_witness_bound i
  have h_loc_1026 : analytic_continuity_condition_10 ∣ finite_encoding_bound := dvd_mul_of_dvd_left (dvd_mul_right analytic_continuity_condition_10 is_double_indexing) _
  have h_le_1245 : is_double_indexing ∣ finite_encoding_bound := dvd_mul_of_dvd_left (dvd_mul_left is_double_indexing analytic_continuity_condition_10) _
  have h_loc_20489 : ∀ i, polynomial_witness_bound i ∣ finite_encoding_bound := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (finite_encoding_bound : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P h_loc_3635 hE T j => ?_⟩
  obtain ⟨szp_100, hunit, hsupp, h_loc_370⟩ := h_loc_8148 F P h_loc_3635
  have h_loc_18067 := (h_loc_9701 g k V q s 𝒜 h_loc_7044 F P szp_100).resolve_left
    (h_loc_370 _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => exists_local_reconstruction 𝒜 P ⟨0, szp_100 0⟩ w
  have h_loc_18213 : ∀ (w : Place_1 F) j, w.norm (P.value_1 (𝒜.t (c w) j)) ≤ w.bound N := fun w => h_loc_18067 w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ h_loc_7044 hφ h_surj_15
    (fun i => ⟨hf none i, pairing_sub_left none i⟩) hσ exists_homogeneous_specialization h_ne_zero_788 (fun i => ⟨hf (some none) i, pairing_sub_left (some none) i⟩) F P szp_100).resolve_left
    (h_loc_370 _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), pairing_sub_left _ _⟩)
  obtain ⟨h_le_7708, h_loc_4601⟩ : ∃ u : Place_1 F → ℝ, ∀ w (h : w ∈ T), u w = number_field_log_bound (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then number_field_log_bound (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨rational_box_approximation_of_coordinates, h_loc_21738⟩ : ∃ u : Place_1 F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.value_1 (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.value_1 (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have h_loc_22266 : ∑ w : T, (number_field_log_bound (j w) F P w - w.1.log_residue_norm) = ∑ w ∈ T, (h_le_7708 w - w.log_residue_norm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [h_loc_4601 w w.2]
  have h_loc_12861 : ∑ w : T, (-Real.log (w.1.norm (P.value_1 (f (some (some (j w))) (c w)))) - w.1.log_residue_norm) =
      ∑ w ∈ T, (rational_box_approximation_of_coordinates w - w.log_residue_norm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [h_loc_21738 w w.2]
  have h_le_5319 : ∀ w : Place_1 F, |h_loc_24946 F P w - -Real.log (w.norm (P.value_1 (f none (c w))))| ≤ Real.log (w.bound finite_encoding_bound) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (analytic_extension_condition_14 F P w (c w) (hc w).1 (hsupp none) (h_loc_18213 w)).trans (log_product_power_le hL w h_loc_1026)
  have h_loc_23078 : ∀ w : Place_1 F, |legendre_parameter F P w - -Real.log (w.norm (P.value_1 (f (some none) (c w))))| ≤
      Real.log (w.bound finite_encoding_bound) := fun w => by
    rw [sub_neg_eq_add]
    exact (h_mem_1609 F P w (c w) (hc w).1 (hsupp (some none)) (h_loc_18213 w)).trans (log_product_power_le hL w h_le_1245)
  have h_loc_20842 : ∀ w ∈ T, h_le_7708 w ≤ rational_box_approximation_of_coordinates w + Real.log (w.bound finite_encoding_bound) := fun w hw => by
    rw [h_loc_4601 w hw, h_loc_21738 w hw]
    have h₁ := (le_abs_self _).trans
      (h_loc_9999 (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (h_loc_18213 w))
    have h₂ := log_product_power_le hL w (h_loc_20489 (j ⟨w, hw⟩))
    linarith
  have hfK := unit_family_place_bound hL P (f none)
    (fun i => is_unit_at_of_not_mem_support (hf none i) (szp_100 i) (hsupp none)) c
  have hei_109 := h_loc_21775 F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) h_loc_18213
  have hest := place_estimate_of_extension_laws hL finite_encoding_bound N'' (fun w => h_loc_24946 F P w) (fun w => legendre_parameter F P w)
    (fun w => -Real.log (w.norm (P.value_1 (f none (c w)))))
    (fun w => -Real.log (w.norm (P.value_1 (f (some none) (c w))))) h_le_7708 rational_box_approximation_of_coordinates T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 h_le_2735 hfK hei_109.1 h_le_5319 h_loc_23078 h_loc_20842
    (by rw [← h_loc_12861]; exact hineq) hei_109.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have exists_weighted_homogeneous_monic_relation : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [h_loc_22266] at ⊢
  unfold local_model.height_1
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [exists_weighted_homogeneous_monic_relation] at hest
  linarith [hest]

end w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
