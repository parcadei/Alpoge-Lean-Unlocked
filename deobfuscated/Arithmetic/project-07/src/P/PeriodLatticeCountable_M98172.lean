module

public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

open scoped Classical in
private noncomputable def weierstrass_uniformization_point
    (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_uniformization_coordinate W L z) (weierstrass_period_function W L z)) (z : ℂ) :
    W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (hW z hz)

private def period_fiber (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma period_lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private lemma countable_weierstrass_exceptional_set (L : PeriodPair) (z : ℂ) :
    (period_fiber L z).Countable :=
  (period_lattice_countable L).union (((period_lattice_countable L).preimage (add_right_injective z)).union
    ((period_lattice_countable L).preimage sub_right_injective))

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_uniformization_coordinate W L z) (weierstrass_period_function W L z))

private lemma uniformization_eq_zero_of_mem_lattice {z : ℂ} (hz : z ∈ L.lattice) : weierstrass_uniformization_point hW z = 0 := by
  simp [weierstrass_uniformization_point, hz]

private lemma uniformization_add_period_1 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    weierstrass_uniformization_point hW (z + l) = weierstrass_uniformization_point hW z := by
  have hX : weierstrass_uniformization_coordinate W L (z + l) = weierstrass_uniformization_coordinate W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : weierstrass_period_function W L (z + l) = weierstrass_period_function W L z := by
    unfold weierstrass_period_function
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * weierstrass_uniformization_coordinate W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [uniformization_eq_zero_of_mem_lattice hW hz, uniformization_eq_zero_of_mem_lattice hW (add_mem hz hl)]
  · have h_le_1280 : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    simp only [weierstrass_uniformization_point, hz, h_le_1280, dite_false, Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma weierstrass_map_add (hF : sharp_szpiro_conjecture_3) (h_le_3895 : meromorphic_uniformization_condition) (z : ℂ) {t : ℂ}
    (ht : t ∉ period_fiber L z) :
    weierstrass_uniformization_point hW (z + t) = weierstrass_uniformization_point hW z + weierstrass_uniformization_point hW t := by
  simp only [period_fiber, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, uniformization_add_period_1 hW t hz, uniformization_eq_zero_of_mem_lattice hW hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : weierstrass_uniformization_coordinate W L z ≠ weierstrass_uniformization_coordinate W L t := fun h ↦ hP (by simpa [weierstrass_uniformization_coordinate] using h)
  obtain ⟨hx, hy⟩ := h_le_3895 W L z t hz ht hP
  simp only [weierstrass_uniformization_point, hz, ht, hs, dite_false, Point.add_of_X_ne hX, Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma weierstrass_uniformization_add (hF : sharp_szpiro_conjecture_3) (h_le_3895 : meromorphic_uniformization_condition) (z w : ℂ) :
    weierstrass_uniformization_point hW (z + w) = weierstrass_uniformization_point hW z + weierstrass_uniformization_point hW w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (period_fiber L (z + w) ∪ period_fiber L w ∪
      (w + ·) ⁻¹' period_fiber L z)ᶜ :=
    ((((countable_weierstrass_exceptional_set L _).union (countable_weierstrass_exceptional_set L w)).union
      ((countable_weierstrass_exceptional_set L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := weierstrass_map_add hW hF h_le_3895 z ht.2
  rw [← add_assoc, weierstrass_map_add hW hF h_le_3895 _ ht.1.1, weierstrass_map_add hW hF h_le_3895 w ht.1.2,
    ← add_assoc] at h
  exact add_right_cancel h

theorem weierstrass_meromorphic_identity : weierstrass_derivative_condition := by
  intro hF hC h_le_3895 W L hL
  obtain ⟨hW, hsurj⟩ := hC W L hL
  refine ⟨AddMonoidHom.mk' (weierstrass_uniformization_point hW) (weierstrass_uniformization_add hW hF h_le_3895), ?_, ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, uniformization_eq_zero_of_mem_lattice hW L.lattice.zero_mem⟩
    · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
      refine ⟨z, ?_⟩
      simp only [AddMonoidHom.mk'_apply, weierstrass_uniformization_point, hz, dite_false, Point.some.injEq]
      exact ⟨hx, hy⟩
  · intro z
    by_cases hz : z ∈ L.lattice
    · simp [uniformization_eq_zero_of_mem_lattice hW hz, hz]
    · simp [weierstrass_uniformization_point, hz, Point.some_ne_zero]
  · intro z hz
    simp [weierstrass_uniformization_point, hz, Point.xRep_some, weierstrass_uniformization_coordinate]

end Corollaries_1
