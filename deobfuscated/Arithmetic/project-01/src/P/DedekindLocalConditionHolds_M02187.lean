module
public import P.IntegralExtensionComparison_M32284

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module w_arith.AbelianHeights_1.AbelianHeightPlaces

section RationalUltrascale

private def ereal_positive_scale_iso (r : ℝ) (hr : 0 < r) : EReal ≃o EReal where
  toFun x := (r : EReal) * x
  invFun x := ((r⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
  right_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hr.ne', EReal.coe_one, one_mul]
  map_rel_iff' {x y} := by
    show (r : EReal) * x ≤ r * y ↔ x ≤ y
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hr.le))
      simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
        using h'
    · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hr.le)

private lemma ereal_scale_eq_mul (r : ℝ) (hr : 0 < r) (x : EReal) :
    ereal_positive_scale_iso r hr x = (r : EReal) * x := rfl

end RationalUltrascale

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma abs_norm_eq_pow_inertia_degree (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    (h : w'.asIdeal.under (𝓞 K) = w.asIdeal) :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  exact (Ideal.absNorm_pow_inertiaDeg w.asIdeal w'.asIdeal).symm

private lemma place_under_tower {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (h : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (c : L'') :
    normalizedLogAbs_1 w' w'' c = ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) :
      ℝ) * normalizedLogAbs_1 w w'' c := by
  have hf : 0 < w'.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [abs_norm_eq_pow_inertia_degree w w' h, map_natCast, Nat.cast_pow]
  have h₁ : placeOrder_1 w' (Ideal.absNorm w'.asIdeal : L) =
      w'.asIdeal.inertiaDeg (𝓞 K) * ((w'.asIdeal.ramificationIdx (𝓞 K) : ℤ) *
        placeOrder_1 w (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, place_order_pow_1, place_order_algebra_map_1 w w' h]
  have h₂ : placeOrder_1 w'' (algebraMap L L'' (Ideal.absNorm w'.asIdeal : L)) =
      w'.asIdeal.inertiaDeg (𝓞 K) * placeOrder_1 w'' (algebraMap K L'' (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, map_pow, place_order_pow_1, ← IsScalarTower.algebraMap_apply]
  have h₃ : Real.log (Ideal.absNorm w'.asIdeal) =
      w'.asIdeal.inertiaDeg (𝓞 K) * Real.log (Ideal.absNorm w.asIdeal) := by
    rw [abs_norm_eq_pow_inertia_degree w w' h, Nat.cast_pow, Real.log_pow]
  simp only [normalizedLogAbs_1, h₁, h₂, h₃]
  push_cast
  have hf' : (w'.asIdeal.inertiaDeg (𝓞 K) : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  rcases eq_or_ne (placeOrder_1 w'' (Ideal.absNorm w.asIdeal : L'') : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

section ApproximateRootTranslations

private def number_field_base_change {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}
    (m : AffineFunctionFieldModel F E g) (v : HeightOneSpectrum (𝓞 F)) (L' K' : Type) [Field L'] [NumberField L']
    [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K'] [Algebra E K']
    (v' : HeightOneSpectrum (𝓞 L')) : EReal :=
  ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ v'.valuation L' c ≤ 1)
    (_ : ∀ a : K', ∃ k : ℕ, algebraMap F K' ((Ideal.absNorm v.asIdeal : F) ^ k) * a ∈ O),
    sInf ((fun t : ℝ => (t : EReal)) '' m.relative_place_values v v' O)

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}

private lemma function_field_place_extension (m : AffineFunctionFieldModel F E g) (v : HeightOneSpectrum (𝓞 F))
    {L' K' : Type} [Field L'] [NumberField L'] [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K']
    [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K'] (v' : HeightOneSpectrum (𝓞 L'))
    (h₁ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
      (IsScalarTower.toAlgHom F L' K')))
    (h₂ : IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤) (h₃ : IsAbovePlace_1 v v') :
    m.local_height_contribution v ≤ number_field_base_change m v L' K' v' :=
  iInf_le_of_le L' <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le K' <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le v' <|
    iInf_le_of_le h₁ <| iInf_le_of_le h₂ <| iInf_le_of_le h₃ le_rfl

private lemma function_field_place_comparison (m : AffineFunctionFieldModel F E g) (v : HeightOneSpectrum (𝓞 F)) (x : EReal)
    (h : ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra F L'] (K' : Type) [Field K'] [Algebra F K']
      [Algebra L' K'] [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K']
      (v' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
        (IsScalarTower.toAlgHom F L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤ → IsAbovePlace_1 v v' →
      x ≤ number_field_base_change m v L' K' v') :
    x ≤ m.local_height_contribution v :=
  le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun v' => le_iInf fun h₁ => le_iInf fun h₂ => le_iInf fun h₃ =>
    h L' K' v' h₁ h₂ h₃

end ApproximateRootTranslations

section BaseChange

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma local_degree_strict_bound (w' : HeightOneSpectrum (𝓞 L)) :
    0 < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := Ideal.ramificationIdx_pos w'.asIdeal (𝓞 K)
  have := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  positivity

private lemma place_transport_of_coeff_map (φ : E →+* E') (m : AffineFunctionFieldModel K E g) (m' : AffineFunctionFieldModel L E' g)
    (h_loc_18213 : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra L L''] [Field K''] [Algebra L K'']
    [Algebra L'' K''] [Algebra E' K''] [IsScalarTower L L'' K''] (w'' : HeightOneSpectrum (𝓞 L'')) :
    letI : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    letI : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    letI : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    number_field_base_change m' w' L'' K'' w'' = ((w'.asIdeal.ramificationIdx (𝓞 K) *
      w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * number_field_base_change m w L'' K'' w'' := by
  let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
  let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
  let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
  have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr := local_degree_strict_bound (K := K) w'
  rw [← ereal_scale_eq_mul _ hr]
  have hK (x : K) : algebraMap K K'' x = algebraMap L K'' (algebraMap K L x) := rfl
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [abs_norm_eq_pow_inertia_degree w w' hw, map_natCast, Nat.cast_pow]
  have complex_function_pairing : m'.base_change_volume_form L'' K'' = m.base_change_volume_form L'' K'' := by
    simp only [AffineFunctionFieldModel.base_change_volume_form, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, h_loc_18213, hcoeff]
  simp only [number_field_base_change]
  rw [OrderIso.map_iSup]
  refine iSup_congr fun O => ?_
  rw [OrderIso.map_iSup]
  refine iSup_congr fun h₁ => ?_
  have hNO : algebraMap K K'' (Ideal.absNorm w.asIdeal : K) ∈ O := by
    rw [hK, IsScalarTower.algebraMap_apply L L'' K'', map_natCast, map_natCast, h₁,
      ← map_natCast (algebraMap (𝓞 L'') L''), HeightOneSpectrum.valuation_of_algebraMap]
    exact w''.intValuation_le_one _
  have ten_101 (k : ℕ) : algebraMap L K'' ((Ideal.absNorm w'.asIdeal : L) ^ k) =
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ (w'.asIdeal.inertiaDeg (𝓞 K) * k)) := by
    rw [hN, hK, map_pow, map_pow, map_pow, map_pow, pow_mul]
  rw [OrderIso.map_iSup]
  refine iSup_congr_Prop ⟨fun h a => ?_, fun h a => ?_⟩ fun h₂ => ?_
  · obtain ⟨k, hk⟩ := h a
    exact ⟨w'.asIdeal.inertiaDeg (𝓞 K) * k, by rw [← ten_101]; exact hk⟩
  · obtain ⟨k, hk⟩ := h a
    refine ⟨k, ?_⟩
    rw [ten_101]
    have hf := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
    obtain ⟨f, hf'⟩ : ∃ f, w'.asIdeal.inertiaDeg (𝓞 K) = f + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hf).symm⟩
    rw [hf', add_mul, one_mul, pow_add, map_mul, mul_assoc]
    exact O.mul_mem _ _ (by rw [map_pow]; exact pow_mem hNO _) hk
  · rw [OrderIso.map_sInf, ← sInf_image]
    simp only [Set.image_image]
    congr 1
    ext x
    simp only [AffineFunctionFieldModel.relative_place_values, complex_function_pairing, Set.mem_image, Set.mem_ofPred_eq, ereal_scale_eq_mul]
    constructor
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨normalizedLogAbs_1 w w'' c, ⟨c, hc, hl, rfl⟩, by rw [place_under_tower w w' hw,
        EReal.coe_mul]⟩
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨normalizedLogAbs_1 w' w'' c, ⟨c, hc, hl, rfl⟩, by rw [place_under_tower w w' hw,
        EReal.coe_mul]⟩

end BaseChange

section Restrict

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E']

private lemma inertia_degree_tower {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (h : IsAbovePlace_1 w' w'') : IsAbovePlace_1 w w'' := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw.symm⟩
  intro c
  rw [IsScalarTower.algebraMap_apply K L L'', h, ← HeightOneSpectrum.valuation_liesOver L w w' c]
  exact pow_lt_one_iff (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

omit [NumberField K] [NumberField L] in
private lemma compositum_tower_compatibility (φ : E →+* E')
    (hφ : IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    {L'' K'' : Type} [Field L''] [Algebra L L''] [Field K''] [Algebra L K''] [Algebra L'' K'']
    [Algebra E' K''] [IsScalarTower L L'' K''] [IsScalarTower L E' K'']
    (h : IntermediateField.adjoin L'' (Set.range (algebraMap E' K'')) = ⊤) :
    IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ)) = ⊤ := by
  set A := IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ))
  have hsub : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) ≤
      A.toSubfield.comap (algebraMap E' K'') := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      change algebraMap E' K'' (algebraMap L E' l) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L L'' K'']
      exact A.algebraMap_mem _
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hφ.2.2] at hsub
  refine eq_top_iff.mpr (h ▸ IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨y, rfl⟩
  exact hsub (Set.mem_univ y)

end Restrict

section local_approximation_data_transfer

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma affine_model_field_extension (m : AffineFunctionFieldModel K E g) (w : HeightOneSpectrum (𝓞 K))
    {L'' K'' F h_arg_5423 : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [Field F] [NumberField F] [Algebra K F] [Field h_arg_5423]
    [Algebra K h_arg_5423] [Algebra F h_arg_5423] [Algebra E h_arg_5423] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    [IsScalarTower K F h_arg_5423] [IsScalarTower K E h_arg_5423]
    (w'' : HeightOneSpectrum (𝓞 L'')) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* h_arg_5423)
    (hι : ∀ x : K, ι (algebraMap K L'' x) = algebraMap K F x)
    (h_loc_13458 : ∀ x : E, κ (algebraMap E K'' x) = algebraMap E h_arg_5423 x)
    (h_le_6337 : ∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F h_arg_5423 (ι x))
    (e₀ : ℕ) (he₀ : 0 < e₀) (h_loc_11950 : ∀ c : L'', placeOrder_1 w''' (ι c) = e₀ * placeOrder_1 w'' c) :
    number_field_base_change m w F h_arg_5423 w''' ≤ number_field_base_change m w L'' K'' w'' := by
  have h_loc_21617 : (e₀ : ℝ) ≠ 0 := by exact_mod_cast he₀.ne'
  have com_102 (c : L'') : w'''.valuation F (ι c) ≤ 1 ↔ w''.valuation L'' c ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have h1 : w''.valuation L'' c ≠ 0 := by simpa using hc
    have h2 : w'''.valuation F (ι c) ≠ 0 := by simpa using hc
    have := h_loc_11950 c
    simp only [placeOrder_1] at this
    rw [← WithZero.log_le_log h1 one_ne_zero, ← WithZero.log_le_log h2 one_ne_zero]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor <;> intro h <;> simp only [WithZero.log_one] at h ⊢ <;> nlinarith
  have h_loc_14574 (x : K) : κ (algebraMap K K'' x) = algebraMap K h_arg_5423 x := by
    rw [IsScalarTower.algebraMap_apply K L'' K'', h_le_6337, hι, ← IsScalarTower.algebraMap_apply]
  have h_loc_12361 (c : L'') : normalizedLogAbs_1 w w''' (ι c) = normalizedLogAbs_1 w w'' c := by
    simp only [normalizedLogAbs_1, ← hι, h_loc_11950]
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ h_loc_21617]
  let : Algebra L'' F := ι.toAlgebra
  let : Algebra K'' h_arg_5423 := κ.toAlgebra
  let : Algebra L'' h_arg_5423 := ((algebraMap F h_arg_5423).comp ι).toAlgebra
  have : IsScalarTower L'' K'' h_arg_5423 := IsScalarTower.of_algebraMap_eq fun x => (h_le_6337 x).symm
  have : IsScalarTower L'' F h_arg_5423 := IsScalarTower.of_algebraMap_eq fun x => rfl
  let auxiliary_matrix_minor : Ω[K''⁄L''] →ₗ[K''] Ω[h_arg_5423⁄F] := KaehlerDifferential.map L'' F K'' h_arg_5423
  let Ψ : ⋀[K'']^g Ω[K''⁄L''] →ₗ[K''] ⋀[h_arg_5423]^g Ω[h_arg_5423⁄F] :=
    exteriorPower.alternatingMapLinearEquiv
      { ((exteriorPower.ιMulti h_arg_5423 g).toMultilinearMap.restrictScalars K'').compLinearMap
          fun _ => auxiliary_matrix_minor with
        map_eq_zero_of_eq' := fun v i j wed_100 hij =>
          (exteriorPower.ιMulti h_arg_5423 g).map_eq_zero_of_eq (fun k => auxiliary_matrix_minor (v k)) (congrArg auxiliary_matrix_minor wed_100) hij }
  have hΨ (v : Fin g → Ω[K''⁄L'']) :
      Ψ (exteriorPower.ιMulti K'' g v) = exteriorPower.ιMulti h_arg_5423 g (fun i => auxiliary_matrix_minor (v i)) := by
    simp only [Ψ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have h_loc_21879 (x : K'') : auxiliary_matrix_minor (KaehlerDifferential.D L'' K'' x) = KaehlerDifferential.D F h_arg_5423 (κ x) :=
    KaehlerDifferential.map_D L'' F K'' h_arg_5423 x
  have aeval_smul_of_homogeneous_2 (a : K'') (y : ⋀[h_arg_5423]^g Ω[h_arg_5423⁄F]) : a • y = κ a • y :=
    (algebraMap_smul h_arg_5423 a y).symm
  have complex_function_pairing : Ψ (m.base_change_volume_form L'' K'') = m.base_change_volume_form F h_arg_5423 := by
    simp only [AffineFunctionFieldModel.base_change_volume_form, map_smul, hΨ, h_loc_21879, h_loc_13458, aeval_smul_of_homogeneous_2]
  have h_loc_3002 (O : ValuationSubring h_arg_5423) (c : L'')
      (h : InLogLattice_1 (O.comap κ) (algebraMap L'' K'' c) (m.base_change_volume_form L'' K'')) :
      InLogLattice_1 O (algebraMap F h_arg_5423 (ι c)) (m.base_change_volume_form F h_arg_5423) := by
    obtain ⟨n, a, u, ha, hω⟩ := h
    refine ⟨n, fun j => κ (a j), fun j i => Units.map κ.toMonoidHom (u j i), fun j => ha j, ?_⟩
    rw [← complex_function_pairing, hω, map_smul, aeval_smul_of_homogeneous_2, h_le_6337, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, aeval_smul_of_homogeneous_2, hΨ]
    congr 2
    funext i
    rw [map_smul, h_loc_21879, ← algebraMap_smul h_arg_5423, map_inv₀]
    rfl
  simp only [number_field_base_change]
  refine iSup_le fun O => iSup_le fun h_loc_11790 => iSup_le fun h_loc_12713 => ?_
  have p₁ : ∀ c : L'', algebraMap L'' K'' c ∈ O.comap κ ↔ w''.valuation L'' c ≤ 1 := fun c => by
    rw [ValuationSubring.mem_comap, h_le_6337, h_loc_11790, com_102]
  have p₂ : ∀ a : K'', ∃ k : ℕ,
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ k) * a ∈ O.comap κ := fun a => by
    obtain ⟨k, hk⟩ := h_loc_12713 (κ a)
    exact ⟨k, by rw [ValuationSubring.mem_comap, map_mul, h_loc_14574]; exact hk⟩
  refine le_iSup_of_le (O.comap κ) (le_iSup_of_le p₁ (le_iSup_of_le p₂ (sInf_le_sInf ?_)))
  rintro _ ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
  exact ⟨normalizedLogAbs_1 w w''' (ι c), ⟨ι c, (map_ne_zero ι).mpr hc, h_loc_3002 O c hl, rfl⟩,
    by rw [h_loc_12361]⟩


private lemma compositum_place_compatibility (φ : E →+* E')
    (hφ : IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : IsAbovePlace_1 w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (h_arg_5423 : Type) (_ : Field h_arg_5423)
      (_ : Algebra L h_arg_5423) (_ : Algebra F h_arg_5423) (_ : Algebra E' h_arg_5423) (_ : IsScalarTower L F h_arg_5423)
      (_ : IsScalarTower L E' h_arg_5423) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* h_arg_5423)
      (e₀ : ℕ),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' h_arg_5423)
        (IsScalarTower.toAlgHom L F h_arg_5423)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' h_arg_5423)) = ⊤ ∧ IsAbovePlace_1 w' w''' ∧
      (∀ x : K, ι (algebraMap K L'' x) = algebraMap L F (algebraMap K L x)) ∧
      (∀ x : E, κ (algebraMap E K'' x) = algebraMap E' h_arg_5423 (φ x)) ∧
      (∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F h_arg_5423 (ι x)) ∧
      0 < e₀ ∧ ∀ c : L'', placeOrder_1 w''' (ι c) = e₀ * placeOrder_1 w'' c := by
  obtain ⟨F, _, _, ι, ι₂, w''', e₀, hι, hab, he₀, h_loc_11950⟩ := exists_common_place_extension w w' hw w'' h₃
  letI : Algebra L F := ι₂.toAlgebra
  obtain ⟨h_arg_5423, _, _, _, _, _, _, κ, hi, ha, h_loc_13458, h_le_6337⟩ := integral_extension_comparison φ hφ hK h₂ ι ι₂ hι
  exact ⟨F, _, _, _, h_arg_5423, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, h_loc_13458, h_le_6337, he₀, h_loc_11950⟩

private lemma compositum_model_coordinates (φ : E →+* E')
    (hφ : IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (m : AffineFunctionFieldModel K E g) (m' : AffineFunctionFieldModel L E' g)
    (h_loc_18213 : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : IsAbovePlace_1 w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (h_arg_5423 : Type) (_ : Field h_arg_5423)
      (_ : Algebra L h_arg_5423) (_ : Algebra F h_arg_5423) (_ : Algebra E' h_arg_5423) (_ : IsScalarTower L F h_arg_5423)
      (_ : IsScalarTower L E' h_arg_5423) (w''' : HeightOneSpectrum (𝓞 F)),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' h_arg_5423)
        (IsScalarTower.toAlgHom L F h_arg_5423)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' h_arg_5423)) = ⊤ ∧ IsAbovePlace_1 w' w''' ∧
      number_field_base_change m' w' F h_arg_5423 w''' ≤ ((w'.asIdeal.ramificationIdx (𝓞 K) *
        w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * number_field_base_change m w L'' K'' w'' := by
  obtain ⟨F, _, _, _, h_arg_5423, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, h_loc_13458, h_le_6337, he₀, h_loc_11950⟩ :=
    compositum_place_compatibility φ hφ hK w w' hw w'' h₂ h₃
  refine ⟨F, _, _, _, h_arg_5423, _, _, _, _, _, _, w''', hi, ha, hab, ?_⟩
  let : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  let : Algebra K h_arg_5423 := ((algebraMap L h_arg_5423).comp (algebraMap K L)).toAlgebra
  let : Algebra E h_arg_5423 := ((algebraMap E' h_arg_5423).comp φ).toAlgebra
  have : IsScalarTower K F h_arg_5423 := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L h_arg_5423 (algebraMap K L x) = _
    rw [IsScalarTower.algebraMap_apply L F h_arg_5423]
    rfl
  have : IsScalarTower K E h_arg_5423 := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L h_arg_5423 (algebraMap K L x) = algebraMap E' h_arg_5423 (φ (algebraMap K E x))
    rw [IsScalarTower.algebraMap_apply L E' h_arg_5423, ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
  have hr := local_degree_strict_bound (K := K) w'
  rw [place_transport_of_coeff_map φ m m' h_loc_18213 hcoeff w w' hw w''']
  exact (ereal_positive_scale_iso _ hr).monotone (affine_model_field_extension m w w'' w''' ι κ hι h_loc_13458 h_le_6337 e₀ he₀ h_loc_11950)

end local_approximation_data_transfer

theorem dedekind_local_condition_holds : local_height_base_change_ramification_inertia := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hK m m' _ _ h_loc_18213 hcoeff w w' hw
  have hr := local_degree_strict_bound (K := K) w'
  rw [← ereal_scale_eq_mul _ hr]
  apply le_antisymm
  · rw [← OrderIso.symm_apply_le]
    refine function_field_place_comparison m w _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' _ h₂ h₃ => ?_
    obtain ⟨F, _, _, _, h_arg_5423, _, _, _, _, _, _, w''', hi, ha, hab, hle⟩ :=
      compositum_model_coordinates φ hφ hK m m' h_loc_18213 hcoeff w w' hw w'' h₂ h₃
    rw [OrderIso.symm_apply_le, ereal_scale_eq_mul]
    exact (function_field_place_extension m' w' w''' hi ha hab).trans hle
  · refine function_field_place_comparison m' w' _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' h₁ h₂ h₃ => ?_
    let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K L'' K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = _
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      rfl
    have : IsScalarTower K E K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = algebraMap E' K'' (φ (algebraMap K E x))
      rw [IsScalarTower.algebraMap_apply L E' K'', ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
    have : FiniteDimensional K L'' := Module.Finite.of_restrictScalars_finite ℚ K L''
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E K'')
        (IsScalarTower.toAlgHom K L'' K'')) :=
      injective_of_is_field (is_field_tensor_of_relatively_closed hK) (AlgHom.toRingHom _)
    rw [place_transport_of_coeff_map φ m m' h_loc_18213 hcoeff w w' hw w'', ← ereal_scale_eq_mul _ hr]
    exact (ereal_positive_scale_iso _ hr).monotone (function_field_place_extension m w w'' hinj
      (compositum_tower_compatibility φ hφ h₂) (inertia_degree_tower w w' hw w'' h₃))

end w_arith.AbelianHeights_1
