module
public import P.FractionalIdealPlaceWeight_M96147

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
open NumberField IsDedekindDomain Module

def valuation_subring_of_subalgebra {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K)
    (h : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring K where
  toSubring := O.toSubring
  mem_or_inv_mem' := h

section ideal_growth_bound
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem valuation_eq_exp_neg_of_order_eq {c : L} (hc : c ≠ 0) : w.valuation L c = WithZero.exp (-placeOrder_1 w c) := by
  unfold placeOrder_1
  rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hc)]

theorem valuation_le_one_iff_of_lies_above {c : L} (hc : c ≠ 0) : w.valuation L c ≤ 1 ↔ 0 ≤ placeOrder_1 w c := by
  rw [valuation_eq_exp_neg_of_order_eq w hc, WithZero.exp_le_one_iff, neg_nonpos]

theorem valuation_subring_lt_one_iff {c : L} (hc : c ≠ 0) : w.valuation L c < 1 ↔ 0 < placeOrder_1 w c := by
  rw [valuation_eq_exp_neg_of_order_eq w hc, WithZero.exp_lt_one_iff, neg_lt_zero]

theorem place_order_mul_1 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrder_1 w (x * y) = placeOrder_1 w x + placeOrder_1 w y := by
  unfold placeOrder_1
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem place_order_inv_1 (x : L) : placeOrder_1 w x⁻¹ = -placeOrder_1 w x := by
  unfold placeOrder_1
  rw [map_inv₀, WithZero.log_inv]

theorem place_order_zpow_1 (x : L) (k : ℤ) : placeOrder_1 w (x ^ k) = k * placeOrder_1 w x := by
  unfold placeOrder_1
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem abs_norm_factor_ne_zero : (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem place_order_abs_norm_pos : 0 < placeOrder_1 w (Ideal.absNorm w.asIdeal : L) := by
  have h := (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)
  have h' : w.valuation L (Ideal.absNorm w.asIdeal : L) < 1 := by simpa using h
  exact (valuation_subring_lt_one_iff w (abs_norm_factor_ne_zero w)).1 h'

end ideal_growth_bound

section UniformSectionFrameBounds
variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

theorem valuation_algebra_map_le_one_iff (h : IsAbovePlace_1 w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have key := h c⁻¹
  rw [map_inv₀, valuation_subring_lt_one_iff _ (inv_ne_zero hc'), valuation_subring_lt_one_iff _ (inv_ne_zero hc),
    place_order_inv_1, place_order_inv_1] at key
  rw [valuation_le_one_iff_of_lies_above _ hc', valuation_le_one_iff_of_lies_above _ hc]
  constructor
  · intro h1; by_contra h2; push_neg at h2; have := key.2 (by omega); omega
  · intro h1; by_contra h2; push_neg at h2; have := key.1 (by omega); omega

theorem exists_ramification_index_place_order (h : IsAbovePlace_1 w w') :
    ∃ e : ℤ, 0 < e ∧ ∀ y : L, y ≠ 0 → placeOrder_1 w' (algebraMap L L' y) = e * placeOrder_1 w y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hpo : placeOrder_1 w π = 1 := by
    unfold placeOrder_1
    rw [hπ]
    rfl
  have hπ' : algebraMap L L' π ≠ 0 := (map_ne_zero _).2 uniformizer_ne_zero_1
  refine ⟨placeOrder_1 w' (algebraMap L L' π), ?_, fun y hy => ?_⟩
  · rw [← valuation_subring_lt_one_iff _ hπ', h π, valuation_subring_lt_one_iff _ uniformizer_ne_zero_1, hpo]
    exact one_pos
  set k := placeOrder_1 w y
  set u := y * π ^ (-k) with hu
  have hu0 : u ≠ 0 := mul_ne_zero hy (zpow_ne_zero _ uniformizer_ne_zero_1)
  have hpu : placeOrder_1 w u = 0 := by
    rw [hu, place_order_mul_1 _ hy (zpow_ne_zero _ uniformizer_ne_zero_1), place_order_zpow_1, hpo]
    ring
  have hu' : algebraMap L L' u ≠ 0 := (map_ne_zero _).2 hu0
  have h1 := (valuation_algebra_map_le_one_iff h u).2 ((valuation_le_one_iff_of_lies_above _ hu0).2 hpu.ge)
  have h2 := (valuation_algebra_map_le_one_iff h u⁻¹).2 ((valuation_le_one_iff_of_lies_above _ (inv_ne_zero hu0)).2
    (by rw [place_order_inv_1, hpu]; rfl))
  rw [valuation_le_one_iff_of_lies_above _ hu'] at h1
  rw [map_inv₀, valuation_le_one_iff_of_lies_above _ (inv_ne_zero hu'), place_order_inv_1] at h2
  have h_loc_99 : y = u * π ^ k := by
    rw [hu, mul_assoc, ← zpow_add₀ uniformizer_ne_zero_1, neg_add_cancel, zpow_zero, mul_one]
  rw [h_loc_99, map_mul, map_zpow₀, place_order_mul_1 _ hu' (zpow_ne_zero _ hπ'), place_order_zpow_1,
    mul_comm (placeOrder_1 w' (algebraMap L L' π)) k]
  omega

end UniformSectionFrameBounds

theorem exterior_power_matrix_action {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (a : Fin n → Fin n → R) (v : Fin n → M) :
    exteriorPower.ιMulti R n (fun j => ∑ k, a j k • v k) = (Matrix.of a).det • exteriorPower.ιMulti R n v := by
  let e := Pi.basisFun R (Fin n)
  let F := (exteriorPower.ιMulti R n (M := M)).compLinearMap (Fintype.linearCombination R v)
  have hF : F = e.det.smulRight (F e) := by
    refine e.ext_alternating fun u hu => ?_
    let σ := Equiv.ofBijective u (Finite.injective_iff_bijective.1 hu)
    have hσ : (fun i => e (u i)) = e ∘ σ := rfl
    rw [hσ, AlternatingMap.smulRight_apply, F.map_perm, e.det.map_perm, e.det_self]
    simp
  have h_monic_44 : F e = exteriorPower.ιMulti R n v := by
    simp [F, e, Fintype.linearCombination_apply, Pi.single_apply]
  have := congrArg (fun G => G a) hF
  simp only [AlternatingMap.smulRight_apply, Pi.basisFun_det_apply, h_monic_44, e] at this
  rw [← this]
  simp [F, Fintype.linearCombination_apply]

theorem differential_integral_span {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (O : Set K)
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (T : Fin g → K)
    (hlo_136 : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
      KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) (y : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K y = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hO y with h | h
  · obtain ⟨a, -, ha⟩ := hlo_136 y h
    exact ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := hlo_136 _ h
    refine ⟨fun i => -y ^ 2 * a i, ?_⟩
    have hinv := (KaehlerDifferential.D L K).leibniz_inv y⁻¹
    rw [inv_inv] at hinv
    rw [hinv, ha, Finset.smul_sum]
    simp only [smul_smul]

theorem padic_scalar_tower_condition {L₁ K₁ L₄ padic_subfield : Type} [Field L₁] [Field K₁] [Field L₄] [Field padic_subfield]
    [Algebra L₁ K₁] [Algebra L₁ L₄] [Algebra L₄ padic_subfield] [Algebra K₁ padic_subfield] [Algebra L₁ padic_subfield]
    [IsScalarTower L₁ K₁ padic_subfield] [IsScalarTower L₁ L₄ padic_subfield] {g : ℕ} (T : Fin g → K₁) (y : K₁) (a : Fin g → K₁)
    (h : KaehlerDifferential.D L₁ K₁ y = ∑ i, a i • KaehlerDifferential.D L₁ K₁ (T i)) :
    KaehlerDifferential.D L₄ padic_subfield (algebraMap K₁ padic_subfield y) =
      ∑ i, algebraMap K₁ padic_subfield (a i) • KaehlerDifferential.D L₄ padic_subfield (algebraMap K₁ padic_subfield (T i)) := by
  have := congrArg (KaehlerDifferential.map L₁ L₄ K₁ padic_subfield) h
  rw [KaehlerDifferential.map_D, map_sum] at this
  simp only [map_smul, KaehlerDifferential.map_D] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => (algebraMap_smul padic_subfield (a i) _).symm

theorem height_one_prime_condition : finsum_le_height_threshold_of_local_bounds := by
  intro g L K _ _ _ _ m ℓ hfin hle
  classical
  set s := hfin.toFinset
  have hs : ∀ w ∉ s, ℓ w = 0 := fun w hw => by simpa [s] using hw
  rw [finsum_eq_sum ℓ hfin]
  have e₁ : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  set P := ∑ w ∈ s, max (ℓ w) 0
  set Q := ∑ w ∈ s, max (-ℓ w) 0
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h_ne_zero_368 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hpos : ENNReal.ofReal P ≤ ∑' w, (m.local_height_contribution w).toENNReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (ENNReal.sum_le_tsum s)
    rw [← e₁, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal (hle w)
  have hneg : ∑' w, (-m.local_height_contribution w).toENNReal ≤ ENNReal.ofReal Q := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    calc ∑' w, (-m.local_height_contribution w).toENNReal ≤ ∑' w, ENNReal.ofReal (-ℓ w) := ENNReal.tsum_le_tsum fun w => by
          rw [← EReal.real_coe_toENNReal, EReal.coe_neg]
          exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hle w))
      _ = ∑ w ∈ s, ENNReal.ofReal (-ℓ w) := tsum_eq_sum fun w hw => by
          rw [hs w hw, neg_zero, ENNReal.ofReal_zero]
      _ = _ := Finset.sum_congr rfl fun w _ => e₁ _
  unfold AffineFunctionFieldModel.height_threshold_1
  calc ((∑ w ∈ s, ℓ w : ℝ) : EReal) = (ENNReal.ofReal P : EReal) - (ENNReal.ofReal Q : EReal) := by
        rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hP0, max_eq_left h_ne_zero_368,
          ← EReal.coe_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun w _ => (max_zero_sub_max_neg_zero_eq_self (ℓ w)).symm)
    _ ≤ _ := EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hpos)
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg)

end w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
