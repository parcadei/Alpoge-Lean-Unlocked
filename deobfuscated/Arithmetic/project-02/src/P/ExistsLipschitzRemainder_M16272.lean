module
public import P.AlgOfSizeMono_M14364
public import P.ExistsLocalReconstruction_M75123
public import P.BoundLeBoundProd_M77788
public import P.UniformBoundOfParameterBounds_M11705
public import P.ExistsAdmissibleSmulPluckerCoordinates_M40159
public import P.NormPowEqNormCombine_M66579
public import P.PlaceEstimateOfExtensionLaws_M40318

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.weighted_ideal_sheaf_reduction
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety
open w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition (exists_divisor_specialization affine_regular_section_bound place_estimate_of_extension_laws exists_local_reconstruction exists_admissible_smul_plucker_coordinates)

theorem is_unit_at_of_not_mem_support {k : Type} [Field k] {V : ProperIntegralVariety k} {D : V.CartierDivisor} {U : V.X.affineOpens}
    {f : V.K} (hf : D.regular_on_affine U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.log_has_finite_support_of_finite_ne_one) : is_unit_at x f := by
  have hu : is_unit_at x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.cartier_eqn_ne_zero x)] at h

theorem unit_family_place_bound (hL : AbsoluteValueExtensionLaws) {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, is_unit_at P.pt (f i))
    (c : Place_1 F → Fin (q + 1)) : (fun w : Place_1 F ↦ -Real.log (w.norm (P.value_1 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i ↦ ((hL F).2.2.1 _ ((P.value_ne_zero_iff_is_unit_at_1).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ ↦ hw ?_⟩
  simp [h₁]

theorem exists_lipschitz_remainder (hL : AbsoluteValueExtensionLaws) (h_loc_14065 : number_field_valuation_hypothesis_5) (contains_special_linear_2 : valuation_comparison_condition_6) (h_loc_6143 : adapted_derivation_basis)
    (h_arg_14714 : number_field_valuation_approximation) (formHeight_1 : number_field_extension_condition_11) (h_arg_1949 : number_field_valuation_condition_115) (h_arg_8610 : MonotoneChainCompleteness.local_valuation_condition_1)
    (h_arg_7048 : local_number_field_condition) (h_loc_8050 : satisfies_product_formula) (h_arg_195 : ArithmeticValuations.local_valuation_condition_1) {G₀ : ℕ → ℕ}
    (h_loc_9701 : vojta_conjecture G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (hAB : ArithmeticValuations.uniform_error_condition e err)
    (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ)
    (Y W : Fin p → V.X.IdealSheafData) (c : Fin p → ℚ≥0) (hK : K.ExponentialIntegrabilityBounds) (hA : A.projective_measure_condition)
    (hYW : ∀ i, complex_curve_relation (Y i) (c i) (W i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (h_loc_24946 legendre_parameter : V.local_model) (prime_exponent has_lift : Fin p → V.local_model), K.divisor_place_condition h_loc_24946 → A.divisor_place_condition legendre_parameter →
        (∀ i, divisor_place_condition (Y i) (prime_exponent i)) → (∀ i, divisor_place_condition (W i) (has_lift i)) → ∃ C : ℝ,
          ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ Z →
            e g (finrank ℚ F) ∈ E → ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
              h_loc_24946.height_1 P + (∑ w : T, ((c (j w) : ℝ) * prime_exponent (j w) F P w - has_lift (j w) F P w - w.1.log_residue_norm)) /
                  finrank k F ≤
                err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * legendre_parameter.height_1 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := contains_special_linear_2 k V A hA
  let h_loc_20512 : Bool → V.CartierDivisor := fun b ↦ cond b A K
  obtain ⟨q, s, 𝒜, eva_108, heq⟩ := h_loc_14065 k V Bool h_loc_20512
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_admissible_smul_plucker_coordinates h_arg_14714 h_loc_6143 formHeight_1 K hK 𝒜.τ 𝒜.independent
  choose sz log_height_le_of_size_bound using (h_loc_6143 k V 𝒜.τ 𝒜.independent).1
  let I : Fin p ⊕ Fin p → V.X.IdealSheafData := Sum.elim Y W
  choose local_polynomial hI hI0 h_arg_4198 using fun o ↦ exists_factorial_multiple_mem_span h_loc_8050 𝒜 (I o)
  obtain ⟨n₀, hn₀⟩ := exists_uniform_finite_bound local_polynomial
  obtain ⟨g₁, hg₁⟩ := exists_uniform_finite_bound fun x : Fin (q + 1) × Fin s ↦ sz (𝒜.t x.1 x.2)
  obtain ⟨g₂, hg₂⟩ := exists_uniform_finite_bound fun x : Bool × Fin (q + 1) ↦ sz (f x.1 x.2)
  obtain ⟨g₃, hg₃⟩ := exists_uniform_finite_bound fun l : Fin (V.dim + 1) ↦ sz (σ l)
  obtain ⟨g₄, hg₄⟩ := exists_uniform_finite_bound fun x : (Fin p ⊕ Fin p) × Fin (q + 1) × Fin n₀ ↦ sz (hI x.1 x.2.1 x.2.2)
  obtain ⟨h_arg_10700, h_loc_17674⟩ := exists_uniform_finite_bound fun i : Fin p ↦ (c i).num + (c i).den
  obtain ⟨M₀, h_loc_3537⟩ := exists_uniform_finite_bound fun i : Fin p ↦ ⌈((c i : ℚ≥0) : ℝ)⌉₊
  set g : ℕ := g₁ + g₂ + g₃ + g₄ + h_arg_10700 + q + s + m + sz φ + ⌈1 / ε⌉₊ + n₀ + 1 with hg
  have h_loc_7044 : 𝒜.Pol_100 g := ⟨by omega, fun i j ↦ alg_111 (by have : sz (𝒜.t i j) ≤ g₁ := hg₁ (i, j); omega) (log_height_le_of_size_bound _)⟩
  have h_surj_15 : Alg_102 g 𝒜.τ φ := alg_111 (by omega) (log_height_le_of_size_bound φ)
  have pairing_sub_left : ∀ b i, Alg_102 g 𝒜.τ (f b i) := fun b i ↦ alg_111 (by have : sz (f b i) ≤ g₂ := hg₂ (b, i); omega) (log_height_le_of_size_bound _)
  have h_ne_zero_788 : ∀ l, Alg_102 g 𝒜.τ (σ l) := fun l ↦ alg_111 (by have := hg₃ l; omega) (log_height_le_of_size_bound _)
  have exists_homogeneous_specialization : m ≤ g := by omega
  have h_le_2735 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  let H : (Fin p ⊕ Fin p) → Fin (q + 1) → Fin g → V.K := fun o a l ↦ hI o a l
  have h_loc_22914 : ∀ o a, regular_on_affine_open (I o) (𝒜.U a) (H o a) := fun o a ↦
    h_arg_4198 o a g (by have := hn₀ o; omega)
  have hHs : ∀ o a l, Alg_102 g 𝒜.τ (H o a l) := by
    intro o a l
    by_cases hl : (l : ℕ) < n₀
    · exact alg_111 (by have : sz (H o a l) ≤ g₄ := hg₄ (o, a, ⟨l, hl⟩); omega) (log_height_le_of_size_bound _)
    · have h0 : H o a l = 0 := hI0 o a l (by have := hn₀ o; omega)
      rw [h0]
      exact zero_alg_of_size _ (by omega)
  have hcg : ∀ i, (c i).num + (c i).den ≤ g := fun i ↦ by have := h_loc_17674 i; omega
  have hcM : ∀ i, ((c i : ℚ≥0) : ℝ) ≤ M₀ := fun i ↦
    (Nat.le_ceil _).trans (by exact_mod_cast h_loc_3537 i)
  refine ⟨g, fun E ↦ ?_⟩
  obtain ⟨Z₁, h_loc_16244, h_arg_13532⟩ := exists_divisor_specialization h_arg_7048 𝒜 eva_108 (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) h_loc_20512
  have h_loc_5459 : ∀ o, (I o).support ≠ ⊤ := by
    rintro (i | i)
    · exact (h_loc_8050 k V (Y i)).1 (hYW i).1
    · exact (h_loc_8050 k V (W i)).1 (hYW i).2.1
  let h_loc_7063 : Option (Fin p ⊕ Fin p) → Closeds V.X := fun o ↦ o.elim Z₁ fun o' ↦ (I o').support
  obtain ⟨Z, int_109, h_le_6929⟩ := (h_arg_7048 k V).2.2 _ h_loc_7063 (by rintro (_ | o); exacts [h_loc_16244, h_loc_5459 o])
  refine ⟨Z, int_109, fun h_loc_24946 legendre_parameter prime_exponent has_lift h_loc_4966 h_loc_10252 h_loc_2689 h_le_8808 ↦ ?_⟩
  let N : ℕ+ := counting_profile_condition_factorial (G₀ g)
  obtain ⟨analytic_continuity_condition_10, analytic_extension_condition_14⟩ := number_field_valuation_product_condition.regular_family_divisor_bound hL h_arg_8610 𝒜 K h_loc_24946 (f false) h_loc_4966 (hf false) N
  obtain ⟨is_double_indexing, h_mem_1609⟩ := number_field_valuation_product_condition.regular_family_divisor_bound hL h_arg_8610 𝒜 A legendre_parameter (f true) h_loc_10252 (hf true) N
  let parameter_polynomial_1 : Fin p ⊕ Fin p → V.local_model := Sum.elim prime_exponent has_lift
  have h_loc_11349 : ∀ o, divisor_place_condition (I o) (parameter_polynomial_1 o) := by
    rintro (i | i)
    exacts [h_loc_2689 i, h_le_8808 i]
  choose analytic_family_at h_le_2447 using fun o ↦ regular_family_divisor_bound hL h_arg_195 𝒜 (I o) (parameter_polynomial_1 o) (H o) (h_loc_11349 o) (h_loc_22914 o) N
  obtain ⟨N'', h_loc_21775⟩ := affine_regular_section_bound hL h_arg_1949 𝒜 A (f true) (hf true) m (σ 0) (hσ.2.2.1 0) N
  let finite_encoding_bound : ℕ+ := analytic_continuity_condition_10 * is_double_indexing * ∏ o, analytic_family_at o
  let NT : ℕ+ := finite_encoding_bound ^ (M₀ + 1)
  have h_loc_1026 : analytic_continuity_condition_10 ∣ finite_encoding_bound := dvd_mul_of_dvd_left (dvd_mul_right analytic_continuity_condition_10 is_double_indexing) _
  have h_le_1245 : is_double_indexing ∣ finite_encoding_bound := dvd_mul_of_dvd_left (dvd_mul_left is_double_indexing analytic_continuity_condition_10) _
  have h_loc_2131 : ∀ o, analytic_family_at o ∣ finite_encoding_bound := fun o ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ o)) _
  have h_loc_24193 : finite_encoding_bound ∣ NT := dvd_pow_self finite_encoding_bound (Nat.succ_ne_zero M₀)
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (NT : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P h_loc_3635 hE T j ↦ ?_⟩
  have hoff : ∀ o, P.pt ∉ (h_loc_7063 o : Set V.X) := fun o h ↦ h_loc_3635 (h_le_6929 o h)
  obtain ⟨szp_100, hunit, hsupp, h_loc_370⟩ := h_arg_13532 F P (hoff none)
  have h_loc_17976 : ∀ o, P.pt ∉ (I o).support := fun o ↦ hoff (some o)
  have h_loc_18067 := (h_loc_9701 g k V q s 𝒜 h_loc_7044 F P szp_100).resolve_left
    (h_loc_370 _ (Finset.mem_insert_self _ _))
  choose b hb using fun w ↦ exists_local_reconstruction 𝒜 P ⟨0, szp_100 0⟩ w
  have h_loc_18213 : ∀ (w : Place_1 F) l, w.norm (P.value_1 (𝒜.t (b w) l)) ≤ w.bound N := fun w ↦ h_loc_18067 w (b w) (hb w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f false) (f true) m σ h_loc_7044 hφ h_surj_15
    (fun i ↦ ⟨hf false i, pairing_sub_left false i⟩) hσ exists_homogeneous_specialization h_ne_zero_788 (fun i ↦ ⟨hf true i, pairing_sub_left true i⟩) F P szp_100).resolve_left
    (h_loc_370 _ (Finset.mem_insert_of_mem hE))) b T (fun w ↦ Y (j w)) (fun w ↦ W (j w)) (fun w ↦ c (j w))
    (fun w ↦ H (.inl (j w)) (b w)) (fun w ↦ H (.inr (j w)) (b w)) hb
    (fun w ↦ ⟨hYW (j w), hcg (j w), h_loc_22914 (.inl (j w)) (b w), h_loc_22914 (.inr (j w)) (b w),
      fun i ↦ ⟨hHs _ _ i, hHs _ _ i⟩⟩)
  obtain ⟨h_le_7708, h_loc_4601⟩ : ∃ u : Place_1 F → ℝ, ∀ w (h : w ∈ T),
      u w = (c (j ⟨w, h⟩) : ℝ) * prime_exponent (j ⟨w, h⟩) F P w - has_lift (j ⟨w, h⟩) F P w :=
    ⟨fun w ↦ if h : w ∈ T then (c (j ⟨w, h⟩) : ℝ) * prime_exponent (j ⟨w, h⟩) F P w - has_lift (j ⟨w, h⟩) F P w else 0,
      fun w h ↦ by simp [h]⟩
  obtain ⟨rational_box_approximation_of_coordinates, h_loc_21738⟩ : ∃ u : Place_1 F → ℝ, ∀ w (h : w ∈ T),
      u w = -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.value_1 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
        Real.log (⨆ i, w.norm (P.value_1 (H (.inr (j ⟨w, h⟩)) (b w) i))) :=
    ⟨fun w ↦ if h : w ∈ T then
        -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.value_1 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
          Real.log (⨆ i, w.norm (P.value_1 (H (.inr (j ⟨w, h⟩)) (b w) i))) else 0,
      fun w h ↦ by simp [h]⟩
  have h_loc_22266 : ∑ w : T, ((c (j w) : ℝ) * prime_exponent (j w) F P w - has_lift (j w) F P w - w.1.log_residue_norm) =
      ∑ w ∈ T, (h_le_7708 w - w.log_residue_norm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [h_loc_4601 w w.2]
  have h_loc_12861 : ∑ w : T, (-(c (j w) : ℝ) * Real.log (⨆ i, w.1.norm (P.value_1 (H (.inl (j w)) (b w) i))) +
        Real.log (⨆ i, w.1.norm (P.value_1 (H (.inr (j w)) (b w) i))) - w.1.log_residue_norm) =
      ∑ w ∈ T, (rational_box_approximation_of_coordinates w - w.log_residue_norm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [h_loc_21738 w w.2]
  have h_loc_13339 : ∀ w : Place_1 F, 0 ≤ Real.log (w.bound finite_encoding_bound) := fun w ↦ Real.log_nonneg ((hL F).2.1 w finite_encoding_bound 1).1
  have h_loc_17465 : ∀ w : Place_1 F, ((M₀ : ℝ) + 1) * Real.log (w.bound finite_encoding_bound) = Real.log (w.bound NT) := fun w ↦ by
    rw [log_bound_pow hL w finite_encoding_bound (M₀ + 1)]
    push_cast
    ring
  have h_le_5319 : ∀ w : Place_1 F, |h_loc_24946 F P w - -Real.log (w.norm (P.value_1 (f false (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((analytic_extension_condition_14 F P w (b w) (hb w).1 (hsupp false) (h_loc_18213 w)).trans (log_bound_mono_dvd hL w h_loc_1026)).trans
        (log_bound_mono_dvd hL w h_loc_24193)
  have h_loc_23078 : ∀ w : Place_1 F, |legendre_parameter F P w - -Real.log (w.norm (P.value_1 (f true (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((h_mem_1609 F P w (b w) (hb w).1 (hsupp true) (h_loc_18213 w)).trans (log_bound_mono_dvd hL w h_le_1245)).trans
        (log_bound_mono_dvd hL w h_loc_24193)
  have h_loc_20842 : ∀ w ∈ T, h_le_7708 w ≤ rational_box_approximation_of_coordinates w + Real.log (w.bound NT) := fun w hw ↦ by
    rw [h_loc_4601 w hw, h_loc_21738 w hw, ← h_loc_17465 w]
    set i := j ⟨w, hw⟩
    have hY : |prime_exponent i F P w + Real.log (⨆ l, w.norm (P.value_1 (H (.inl i) (b w) l)))| ≤ Real.log (w.bound (analytic_family_at (.inl i))) :=
      h_le_2447 (.inl i) F P w (b w) (hb w).1 (h_loc_17976 (.inl i)) (h_loc_18213 w)
    have hW : |has_lift i F P w + Real.log (⨆ l, w.norm (P.value_1 (H (.inr i) (b w) l)))| ≤ Real.log (w.bound (analytic_family_at (.inr i))) :=
      h_le_2447 (.inr i) F P w (b w) (hb w).1 (h_loc_17976 (.inr i)) (h_loc_18213 w)
    have hY' := (le_abs_self _).trans (hY.trans (log_bound_mono_dvd hL w (h_loc_2131 (.inl i))))
    have hW' := (neg_le_abs _).trans (hW.trans (log_bound_mono_dvd hL w (h_loc_2131 (.inr i))))
    have hc0 : (0 : ℝ) ≤ c i := by positivity
    have h_le_7130 := mul_le_mul_of_nonneg_left hY' hc0
    have hcM' : (c i : ℝ) * Real.log (w.bound finite_encoding_bound) ≤ M₀ * Real.log (w.bound finite_encoding_bound) :=
      mul_le_mul_of_nonneg_right (hcM i) (h_loc_13339 w)
    nlinarith
  have hfK := unit_family_place_bound hL P (f false)
    (fun i ↦ is_unit_at_of_not_mem_support (hf false i) (szp_100 i) (hsupp false)) b
  have hei_109 := h_loc_21775 F P b (fun w ↦ (hb w).1) (hsupp true) (hunit _ (Finset.mem_singleton_self _)) h_loc_18213
  have hest := place_estimate_of_extension_laws hL NT N'' (fun w ↦ h_loc_24946 F P w) (fun w ↦ legendre_parameter F P w)
    (fun w ↦ -Real.log (w.norm (P.value_1 (f false (b w)))))
    (fun w ↦ -Real.log (w.norm (P.value_1 (f true (b w))))) h_le_7708 rational_box_approximation_of_coordinates T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 h_le_2735 hfK hei_109.1 h_le_5319 h_loc_23078 h_loc_20842
    (by rw [← h_loc_12861]; exact hineq) hei_109.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have exists_weighted_homogeneous_monic_relation : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [h_loc_22266]
  unfold local_model.height_1
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [exists_weighted_homogeneous_monic_relation] at hest
  linarith [hest]

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.weighted_ideal_sheaf_reduction
