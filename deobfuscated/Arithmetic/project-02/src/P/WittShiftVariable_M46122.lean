import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace absolute_value_of_intermediate_field_1

theorem order_and_coeff_of_power_series {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have eva_108 : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists eva_108).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def valuation_power_series_to_laurent (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem power_series_to_laurent_eq {k : Type} [Field k] (p : k[X]) :
    valuation_power_series_to_laurent k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (valuation_power_series_to_laurent k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [valuation_power_series_to_laurent, LaurentSeries.algebraMap_apply]
    · simp [valuation_power_series_to_laurent]
  exact DFunLike.congr_fun e p

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (valuation_power_series_to_laurent k).comp (Polynomial.aeval (X + C a))

theorem witt_shift_variable {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, power_series_to_laurent_eq, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem order_and_coeff_of_eval_ne_zero {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (x : K)
    (a : k) (hj : j x = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) (p : k[X])
    (hp : p.eval a ≠ 0) : (j (aeval x p)).order = 0 ∧ (j (aeval x p)).coeff 0 = p.eval a := by
  have e : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k ((aeval (X + C a) p : k[X]) : PowerSeries k) := by
    rw [← Polynomial.aeval_algHom_apply, hj, ← witt_shift_variable, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply, shift, AlgHom.comp_apply, power_series_to_laurent_eq]
  have h0 : PowerSeries.constantCoeff ((aeval (X + C a) p : k[X]) : PowerSeries k) =
      p.eval a := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, ← comp_eq_aeval, eval_comp]
    simp
  rw [e, ← h0]
  exact order_and_coeff_of_power_series _ (by rw [h0]; exact hp)

theorem finrank_adjoin_algebra_map {k E K' : Type} [Field k] [Field E] [Field K'] [Algebra k E] [Algebra E K']
    [Algebra k K'] [IsScalarTower k E K'] (x : E) :
    finrank k⟮algebraMap E K' x⟯ K' = finrank k⟮x⟯ E * finrank E K' := by
  let φ := IsScalarTower.toAlgHom k E K'
  have is_unit_of_matrix_base_change : k⟮x⟯.map φ = k⟮algebraMap E K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  let i : k⟮x⟯ ≃+* k⟮algebraMap E K' x⟯ :=
    ((k⟮x⟯.equivMap φ).trans (IntermediateField.equivOfEq is_unit_of_matrix_base_change)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K') (by ext; rfl)).symm

theorem map_aeval_of_commutes {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : A) (p : ℤ[X]) :
    φ (aeval z p) = aeval (φ z) p :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom z p).symm

theorem nat_degree_cubic_map {k : Type} [Field k] :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)).natDegree = 3 := by
  have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) = X ^ 3 - C 2 := by
    simp [map_ofNat C 2]
  rw [this, natDegree_X_pow_sub_C]

theorem nat_degree_map_homogeneous_pullback {k : Type} [Field k] (n : ℕ) (hn : 0 < n) :
    ((homogeneous_pullback_comparison n).map (Int.castRingHom k)).natDegree = n := by
  have : ((homogeneous_pullback_comparison n).map (Int.castRingHom k)) = (X - C 3) ^ n + 1 := by
    simp [homogeneous_pullback_comparison, map_ofNat C 3]
  rw [this]
  have hm : ((X - C (3 : k)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hm, natDegree_one]; exact hn), hm]

theorem number_field_integer_bound_1 {k E : Type} [Field k] [PerfectField k] [Field E] [Algebra k E]
    (h_loc_14536 : number_field_place_condition_7) (h_arg_13564 : RelatedMatrixImages) (h_arg_233 : laurent_uniformizer_condition) (h_arg_13345 : global_absolute_condition)
    (h_arg_6834 : number_field_place_bound_condition) (h_arg_13309 : hyperelliptic_nonresonance_and_genus) (n : ℕ) (hn : 0 < n) (N : ℤ)
    (hN : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
      (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * homogeneous_pullback_comparison n).map (Int.castRingHom κ)).Separable)
    (hk : (N : k) ≠ 0) (x y : E)
    (hxy : HyperellipticLaurentPair ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) x y)
    (a b c : k) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b ^ 2 = a ^ 3 - 2)
    (hac : c ^ 2 = aeval a (homogeneous_pullback_comparison n)) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra E K') (_ : Algebra k K')
      (_ : IsScalarTower k E K') (w : K') (j : K' →ₐ[k] k⸨X⸩),
      is_local_equation_pair.local_expansion_condition 2 (aeval x (homogeneous_pullback_comparison n)) w ∧
      (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 ∧
      w ^ 2 = aeval (algebraMap E K' x) (homogeneous_pullback_comparison n) ∧
      point_coordinate_condition j (algebraMap E K' x) (algebraMap E K' y) a b ∧ point_coordinate_condition j (algebraMap E K' x) w a c ∧
      finrank k⟮algebraMap E K' x⟯ K' = 4 ∧ rational_bivariate_degree_condition k K' (n + 1) := by
  obtain ⟨hlo_156, hsep⟩ := hN k hk
  have h2 : (2 : k) ≠ 0 := fun h => hlo_156 (by rw [show (10 : k) = 5 * 2 by norm_num, h, mul_zero])
  set G := (X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k) with hG
  set H := (homogeneous_pullback_comparison n).map (Int.castRingHom k) with hH
  have hGH : (G * H).Separable := by rw [hG, hH, ← Polynomial.map_mul]; exact hsep
  have h_le_8386 : G.natDegree = 3 := nat_degree_cubic_map
  have h_loc_10253 : 0 < H.natDegree := by rw [hH, nat_degree_map_homogeneous_pullback n hn]; exact hn
  have h_loc_17913 : ∀ (A : Type) [CommRing A] [Algebra k A] (z : A),
      aeval z H = aeval z (homogeneous_pullback_comparison n) := by
    intro A _ _ z; rw [hH, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_ne_zero_1114 : aeval x G = x ^ 3 - 2 := by
    rw [hG, ← algebraMap_int_eq, aeval_map_algebraMap]; simp [map_ofNat]
  have h_loc_22416 : power_nonresonance 2 (aeval x (homogeneous_pullback_comparison n)) := by
    rw [← h_loc_17913]; exact (h_arg_13309 k E E G H x y inferInstance h2 hGH h_le_8386 h_loc_10253 hxy).1
  obtain ⟨K', _, _, w, hw⟩ := h_arg_13345 E 2 (aeval x (homogeneous_pullback_comparison n)) two_pos h_loc_22416
  letI : Algebra k K' := ((algebraMap E K').comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_lt_1250 : 0 < G.natDegree := by rw [h_le_8386]; norm_num
  obtain ⟨j, hj⟩ := h_loc_14536 k E G x y h2 hGH.of_mul_left h_lt_1250 hxy a b hb (by rw [hab, hG]; simp)
  have h_analytic_40 : H.eval a = c ^ 2 := by rw [← coe_aeval_eq_eval, h_loc_17913, hac]
  obtain ⟨h_loc_11950, h_loc_16179⟩ := order_and_coeff_of_eval_ne_zero j x a hj.1 H (by rw [h_analytic_40]; exact pow_ne_zero 2 hc)
  rw [h_loc_17913] at h_loc_11950 h_loc_16179
  obtain ⟨j', h_arg_1256, h_arg_11297, h_arg_14477⟩ := h_arg_6834 k E K' 2 (aeval x (homogeneous_pullback_comparison n)) w j c
    (by exact_mod_cast h2) hw hc h_loc_11950 (by rw [h_loc_16179, h_analytic_40])
  have hfin : finrank k⟮algebraMap E K' x⟯ K' = 4 := by
    rw [finrank_adjoin_algebra_map, (h_arg_13564 k E G x y h2 hGH.of_mul_left h_lt_1250 hxy).1, hw.2.2]
  have hfd : FiniteDimensional k⟮algebraMap E K' x⟯ K' :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have hunif : ∃ t, (j' t).order = 1 := by
    refine ⟨algebraMap E K' x - algebraMap k K' a, ?_⟩
    rw [map_sub, h_arg_1256, hj.1, AlgHom.commutes, add_sub_cancel_left,
      HahnSeries.order_single one_ne_zero]
  obtain ⟨g, hg⟩ := h_arg_233 k K' (algebraMap E K' x) j' hfd hunif
  have hwH : is_local_equation_pair.local_expansion_condition 2 (aeval x H) w := by rw [h_loc_17913]; exact hw
  have hgn := (h_arg_13309 k E K' G H x y inferInstance h2 hGH h_le_8386 h_loc_10253 hxy).2 w g hwH hg
  rw [hH, nat_degree_map_homogeneous_pullback n hn] at hgn
  have hy2 : (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 := by
    rw [← map_pow, hxy.2.1, h_ne_zero_1114, map_sub, map_pow, map_ofNat]
  have exists_norm_reduction : w ^ 2 = aeval (algebraMap E K' x) (homogeneous_pullback_comparison n) := by
    rw [hw.1, map_aeval_of_commutes]
  have h_loc_4933 : point_coordinate_condition j' (algebraMap E K' x) (algebraMap E K' y) a b :=
    ⟨by rw [h_arg_1256]; exact hj.1, by rw [h_arg_1256]; exact hj.2.1, by rw [h_arg_1256]; exact hj.2.2.1, hb⟩
  have h_loc_13425 : point_coordinate_condition j' (algebraMap E K' x) w a c := ⟨by rw [h_arg_1256]; exact hj.1, h_arg_11297, h_arg_14477, hc⟩
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, w, j', hw, hy2, exists_norm_reduction,
    h_loc_4933, h_loc_13425, hfin, hgn ▸ hg⟩

end absolute_value_of_intermediate_field_1

theorem absolute_value_of_intermediate_field_1 : quartic_model_of_slope_and_height_bounds := by
  intro hB h_arg_233 h_arg_13345 h_arg_6834 h_arg_2497 h_arg_419 h_arg_2717 h_arg_13309 n hn
  obtain ⟨N, lie_103, hN⟩ := h_arg_2717 n hn
  refine ⟨N, lie_103, ?_⟩
  intro F _ _ a b c hb hc hab hac
  obtain ⟨E, _, _, x, y, hxy⟩ := hB.intermediate_field_eq F ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F))
  have hNF : (N : F) ≠ 0 := by exact_mod_cast lie_103
  obtain ⟨K', _, _, _, _, w, j, hw, hy2, exists_norm_reduction, h_loc_4933, h_loc_13425, hfin, hgen⟩ :=
    absolute_value_of_intermediate_field_1.number_field_integer_bound_1 hB.radical_field_eq hB.normal h_arg_233 h_arg_13345 h_arg_6834 h_arg_13309 n hn N hN hNF
      x y hxy a b c hb hc hab hac
  refine ⟨K', inferInstance, inferInstance, algebraMap E K' x, algebraMap E K' y, w, j, hy2, exists_norm_reduction,
    h_loc_4933, h_loc_13425, hfin, hgen, ?_⟩
  intro v wed_100
  have h_exists_120 : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
      ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).Separable ∧
      0 < ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).natDegree := by
    intro κ _ hκ
    obtain ⟨hlo_156, hsep⟩ := hN κ hκ
    refine ⟨fun h => hlo_156 (by rw [show (10 : κ) = 5 * 2 by norm_num, h, mul_zero]), ?_, ?_⟩
    · rw [Polynomial.map_mul] at hsep; exact hsep.of_mul_left
    · rw [absolute_value_of_intermediate_field_1.nat_degree_cubic_map]; norm_num
  obtain ⟨V, κ, L, _, _, _, ρ, hx, hy, h_arg_11830, h_loc_9360, h_loc_10644, h_loc_16081⟩ :=
    h_arg_2497 F E (X ^ 3 - 2) N x y v h_exists_120 wed_100 hxy
  obtain ⟨hlo_156, -⟩ := hN κ h_loc_9360
  have h5 : (5 : κ) ≠ 0 := fun h => hlo_156 (by rw [show (10 : κ) = 2 * 5 by norm_num, h, mul_zero])
  have h31 : (1 : κ) ^ 2 = aeval (3 : κ) (homogeneous_pullback_comparison n) := by
    rw [homogeneous_pullback_comparison, map_add, map_pow, map_sub, aeval_X, map_ofNat, map_one, sub_self,
      zero_pow hn.ne', zero_add, one_pow]
  obtain ⟨L', _, _, _, _, w', eventually_eq_of_equal_invariants, hw', -, -, -, -, -, h_arg_11447⟩ :=
    absolute_value_of_intermediate_field_1.number_field_integer_bound_1 hB.radical_field_eq hB.normal h_arg_233 h_arg_13345 h_arg_6834 h_arg_13309 n hn N hN h_loc_9360
      (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) h_loc_16081 3 5 1 h5 one_ne_zero (by norm_num) h31
  let f : V := aeval (⟨x, hx⟩ : V) (homogeneous_pullback_comparison n)
  have hf : (f : E) = aeval x (homogeneous_pullback_comparison n) := absolute_value_of_intermediate_field_1.map_aeval_of_commutes V.subtype _ _
  have h_loc_3213 : ρ f = aeval (ρ ⟨x, hx⟩) (homogeneous_pullback_comparison n) := absolute_value_of_intermediate_field_1.map_aeval_of_commutes ρ _ _
  exact h_arg_419 F E K' κ L L' v.1 V ρ ⟨x, hx⟩ f (n + 1) 2 w w' two_pos h_loc_10644 (hf ▸ hw)
    (h_loc_3213 ▸ hw') h_arg_11447

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
