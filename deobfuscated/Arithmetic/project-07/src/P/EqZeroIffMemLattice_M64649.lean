module
public import P.WeierstrassUniformizationPoint_M37826
public import P.MeromorphicWeierstrassIdentity_M33278
public import P.HalfPeriodCubicEqZero_M83996
public import P.WeierstrassMeromorphic_M98477
public import P.PeriodLatticeCountable_M49247
public import P.WeierstrassMeromorphicity_M94959
public import P.WeierstrassMeromorphicity_M79526
public import P.WeierstrassPAndDerivLimitsAtZero_M95705

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private lemma period_lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private def period_fiber (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma countable_weierstrass_exceptional_set (L : PeriodPair) (z : ℂ) :
    (period_fiber L z).Countable :=
  (period_lattice_countable L).union (((period_lattice_countable L).preimage (add_right_injective z)).union
    ((period_lattice_countable L).preimage sub_right_injective))

private lemma curve_condition_of_sharp_szpiro (hF : sharp_szpiro_conjecture_3) : meromorphic_uniformization_condition :=
  weierstrass_meromorphic (weierstrass_meromorphic_reduction hF weierstrass_meromorphicity_1 weierstrass_p_and_deriv_limits_at_zero)
    (weierstrass_meromorphicity weierstrass_meromorphicity_1
      (weierstrass_meromorphic_reduction hF weierstrass_meromorphicity_1 weierstrass_p_and_deriv_limits_at_zero))

private lemma uniformization_eq_zero_of_mem_lattice {z : ℂ} (hz : z ∈ L.lattice) : weierstrass_uniformization_point W L z = 0 := by
  simp [weierstrass_uniformization_point, hz]

section Nonsingular

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_uniformization_coordinate W L z) (weierstrass_period_function W L z))
include hW

private lemma uniformization_point_of_not_mem_lattice {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrass_uniformization_point W L z = .some _ _ (hW z hz) := by
  simp [weierstrass_uniformization_point, hz, hW z hz]

private lemma uniformization_add_period_1 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    weierstrass_uniformization_point W L (z + l) = weierstrass_uniformization_point W L z := by
  have hX : weierstrass_uniformization_coordinate W L (z + l) = weierstrass_uniformization_coordinate W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : weierstrass_period_function W L (z + l) = weierstrass_period_function W L z := by
    unfold weierstrass_period_function
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * weierstrass_uniformization_coordinate W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [uniformization_eq_zero_of_mem_lattice hz, uniformization_eq_zero_of_mem_lattice (add_mem hz hl)]
  · have h_le_1280 : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    rw [uniformization_point_of_not_mem_lattice hW hz, uniformization_point_of_not_mem_lattice hW h_le_1280]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma uniformization_add_1 (hF : sharp_szpiro_conjecture_3) (z : ℂ) {t : ℂ}
    (ht : t ∉ period_fiber L z) :
    weierstrass_uniformization_point W L (z + t) = weierstrass_uniformization_point W L z + weierstrass_uniformization_point W L t := by
  simp only [period_fiber, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, uniformization_add_period_1 hW t hz, uniformization_eq_zero_of_mem_lattice hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : weierstrass_uniformization_coordinate W L z ≠ weierstrass_uniformization_coordinate W L t := fun h ↦ hP (by simpa [weierstrass_uniformization_coordinate] using h)
  obtain ⟨hx, hy⟩ := curve_condition_of_sharp_szpiro hF W L z t hz ht hP
  rw [uniformization_point_of_not_mem_lattice hW hs, uniformization_point_of_not_mem_lattice hW hz, uniformization_point_of_not_mem_lattice hW ht,
    Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma uniformization_point_add (hF : sharp_szpiro_conjecture_3) (z w : ℂ) :
    weierstrass_uniformization_point W L (z + w) = weierstrass_uniformization_point W L z + weierstrass_uniformization_point W L w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (period_fiber L (z + w) ∪ period_fiber L w ∪
      (w + ·) ⁻¹' period_fiber L z)ᶜ :=
    ((((countable_weierstrass_exceptional_set L _).union (countable_weierstrass_exceptional_set L w)).union
      ((countable_weierstrass_exceptional_set L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := uniformization_add_1 hW hF z ht.2
  rw [← add_assoc, uniformization_add_1 hW hF _ ht.1.1,
    uniformization_add_1 hW hF w ht.1.2, ← add_assoc] at h
  exact add_right_cancel h

end Nonsingular

private lemma uniformization_nonsingular (hF : sharp_szpiro_conjecture_3) (hL : is_period_pair W L) :
    ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_uniformization_coordinate W L z) (weierstrass_period_function W L z) :=
  (meromorphic_weierstrass_identity_1 hF (weierstrass_meromorphic_bound_holds hF) W L hL).1

theorem eq_zero_iff_mem_lattice (hF : sharp_szpiro_conjecture_3) (hL : is_period_pair W L) (z : ℂ) :
    weierstrass_uniformization_point W L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ ?_, uniformization_eq_zero_of_mem_lattice⟩
  by_contra hz
  rw [uniformization_point_of_not_mem_lattice (uniformization_nonsingular hF hL) hz] at h
  exact Point.some_ne_zero _ h

theorem uniformization_point_eq_some (hF : sharp_szpiro_conjecture_3) (hL : is_period_pair W L) {z : ℂ}
    (hz : z ∉ L.lattice) : ∃ h : W.toAffine.Nonsingular (weierstrass_uniformization_coordinate W L z) (weierstrass_period_function W L z),
      weierstrass_uniformization_point W L z = .some _ _ h :=
  ⟨_, uniformization_point_of_not_mem_lattice (uniformization_nonsingular hF hL) hz⟩

theorem weierstrass_map_add (hF : sharp_szpiro_conjecture_3) (hL : is_period_pair W L) (z w : ℂ) :
    weierstrass_uniformization_point W L (z + w) = weierstrass_uniformization_point W L z + weierstrass_uniformization_point W L w :=
  uniformization_point_add (uniformization_nonsingular hF hL) hF z w

theorem uniformization_surjective (hF : sharp_szpiro_conjecture_3) (hL : is_period_pair W L) :
    Function.Surjective (weierstrass_uniformization_point W L) := by
  obtain ⟨hW, hsurj⟩ := meromorphic_weierstrass_identity_1 hF (weierstrass_meromorphic_bound_holds hF) W L hL
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, uniformization_eq_zero_of_mem_lattice L.lattice.zero_mem⟩
  · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
    refine ⟨z, ?_⟩
    rw [uniformization_point_of_not_mem_lattice hW hz]
    subst hx hy
    rfl

noncomputable def uniformization_hom (hF : sharp_szpiro_conjecture_3) (hL : is_period_pair W L) :
    ℂ →+ W.toAffine.Point :=
  AddMonoidHom.mk' (weierstrass_uniformization_point W L) (weierstrass_map_add hF hL)

end Corollaries_1
