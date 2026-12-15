import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace finite_field_condition_of_reduction_atlas
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential SchemeFamilyOverRationals

section
variable {X : Scheme.{0}} [IsIntegral X]

lemma algebra_map_germ_eq_generic_germ {V : X.Opens} {x : X} (hx : x ∈ V) (hη : genericPoint X ∈ V)
    (a : Γ(X, V)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx a) =
      X.presheaf.germ V _ hη a := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

lemma differential_factor_ne_zero {V : X.Opens} (hη : genericPoint X ∈ V) (y : PrimeSpectrum Γ(X, V))
    (s : Γ(X, V)) (hs : s ∉ y.asIdeal) : X.presheaf.germ V _ hη s ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := germ_injective_of_isIntegral X _ hη (by rw [h0, map_zero])
  rw [this]
  exact y.asIdeal.zero_mem

lemma mem_germ_iff_exists_fraction {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (y : PrimeSpectrum Γ(X, V)) (hy : hV.fromSpec y ∈ V) (g : X.functionField) :
    g ∈ localRing_1 (hV.fromSpec y) ↔ ∃ a s : Γ(X, V), s ∉ y.asIdeal ∧
      g = X.presheaf.germ V _ hη a * (X.presheaf.germ V _ hη s)⁻¹ := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : V)
  have : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  have key : ∀ a : Γ(X, V), algebraMap (X.presheaf.stalk (hV.fromSpec y)) X.functionField
      (algebraMap Γ(X, V) _ a) = X.presheaf.germ V _ hη a := fun a => algebra_map_germ_eq_generic_germ hy hη a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
    refine ⟨a, s, s.2, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (differential_factor_ne_zero hη y s s.2), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : y.asIdeal.primeCompl), ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (differential_factor_ne_zero hη y s hs), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]

lemma place_condition_mul_unit {z : X} {a b : X.functionField} (ha : is_unit_at z a) (hb : is_unit_at z b) :
    is_unit_at z (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

lemma order_zero_inv {z : X} {a : X.functionField} (ha : is_unit_at z a) : is_unit_at z a⁻¹ :=
  ⟨inv_ne_zero ha.1, ha.2.2, by rw [inv_inv]; exact ha.2.1⟩

lemma unit_or_unit_of_unit_difference (hl : number_field_valuation_condition_4) {z : X} {u v p q : X.functionField} (hu : u ∈ localRing_1 z)
    (wed_100 : v ∈ localRing_1 z) (hp : p ∈ localRing_1 z) (hq : q ∈ localRing_1 z)
    (hw : is_unit_at z (u * p - v * q)) : is_unit_at z p ∨ is_unit_at z q := by
  by_contra h
  rw [not_or] at h
  have vp : regular_at_point z p := by
    by_contra H
    exact h.1 ((((hl X).1 p).2.2 z hp).2 H)
  have exists_homogeneous_polynomial_over_algebra : regular_at_point z q := by
    by_contra H
    exact h.2 ((((hl X).1 q).2.2 z hq).2 H)
  obtain ⟨m, hm, rfl⟩ := vp
  obtain ⟨n, hn, rfl⟩ := exists_homogeneous_polynomial_over_algebra
  obtain ⟨u', rfl⟩ := RingHom.mem_range.1 hu
  obtain ⟨v', rfl⟩ := RingHom.mem_range.1 wed_100
  have h_mem_816 : regular_at_point z (algebraMap _ X.functionField u' * algebraMap _ _ m -
      algebraMap _ _ v' * algebraMap _ _ n) :=
    ⟨u' * m - v' * n, Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hn),
      by rw [map_sub, map_mul, map_mul]⟩
  exact (((hl X).1 _).2.2 z hw.2.1).1 hw h_mem_816

end

lemma vanishing_normalized_iff (hl : number_field_valuation_condition_4) (Φ : SchemeFamilyOverRationals) (χ : Φ.AnalyticLocalSection) (z : Φ.X) (hz : z ∈ χ.U) :
    Φ.admissible_place z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a) := by
  have hce := χ.unit z hz
  have hcz : Φ.c z ≠ 0 := (div_ne_zero_iff.1 hce.1).2
  have he : χ.e ≠ 0 := (div_ne_zero_iff.1 hce.1).1
  have h_loc_18476 : ∀ a : Γ(Φ.X, χ.U), _ := fun a => (hl Φ.X).2.2 χ.U χ.mem a z hz
  constructor
  · rintro ⟨f, hf, e₀, h_le_7000, he₀⟩
    set y := χ.affine.primeIdealOf ⟨z, hz⟩
    have hp : χ.affine.fromSpec y = z := χ.affine.fromSpec_primeIdealOf ⟨z, hz⟩
    rw [← hp] at hf
    obtain ⟨b, s, hs, rfl⟩ := (mem_germ_iff_exists_fraction χ.affine χ.mem y (hp ▸ hz) _).1 hf
    have hzs : z ∈ Φ.X.basicOpen s := by
      have : y ∈ χ.affine.fromSpec ⁻¹ᵁ Φ.X.basicOpen s := by
        rw [χ.affine.fromSpec_preimage_basicOpen]
        exact (PrimeSpectrum.mem_basicOpen _ _).2 hs
      rw [← hp]
      exact this
    have hS := (h_loc_18476 s).2.2 hzs
    have hb : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem b) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) * χ.e) • Φ.θ := χ.slope b
    have hs' : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem s) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s) * χ.e) • Φ.θ := χ.slope s
    unfold ApproximateInvariantBounds at h_le_7000
    rw [← div_eq_mul_inv, Derivation.leibniz_div] at h_le_7000
    rw [hb, hs', smul_smul, smul_smul, ← sub_smul, smul_smul] at h_le_7000
    have heq := smul_left_injective Φ.K Φ.ne h_le_7000
    simp only at heq
    have hw : is_unit_at z (Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) -
        Φ.X.presheaf.germ χ.U _ χ.mem b * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s)) := by
      have com_102 : Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) -
          Φ.X.presheaf.germ χ.U _ χ.mem b * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s) =
          e₀ * (Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem s) *
            (χ.e / Φ.c z)⁻¹ := by
        have hs0 := hS.1
        field_simp at heq ⊢
        linear_combination heq
      rw [com_102]
      exact place_condition_mul_unit (place_condition_mul_unit he₀ (place_condition_mul_unit hS hS)) (order_zero_inv hce)
    rcases unit_or_unit_of_unit_difference hl (h_loc_18476 s).1 (h_loc_18476 b).1 (h_loc_18476 _).1 (h_loc_18476 _).1 hw with h | h
    · exact ⟨b, (h_loc_18476 _).2.1 h⟩
    · exact ⟨s, (h_loc_18476 _).2.1 h⟩
  · rintro ⟨a, ha⟩
    refine ⟨_, (h_loc_18476 a).1, Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ a) * (χ.e / Φ.c z), ?_,
      place_condition_mul_unit ((h_loc_18476 _).2.2 ha) hce⟩
    have h : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem a) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ a) * χ.e) • Φ.θ := χ.slope a
    unfold ApproximateInvariantBounds
    rw [h]
    congr 1
    field_simp

end finite_field_condition_of_reduction_atlas

theorem finite_field_condition_of_reduction_atlas : extension_condition_6 := by
  intro _ hl _ Φ
  have h3 := _root_.w_arith.SmoothCurve_1.witt_homogeneous_certificate.finite_field_condition_of_reduction_atlas.vanishing_normalized_iff hl Φ
  have h1 : IsOpen {z | Φ.admissible_place z} := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨χ, h_arg_3503⟩ := Φ.exists_siegel_combination_matrix z
    obtain ⟨a, ha⟩ := (h3 χ z h_arg_3503).1 hz
    exact ⟨Φ.X.basicOpen (U := χ.U) (χ.δ a),
      fun w hw => (h3 χ w (Φ.X.basicOpen_le _ hw)).2 ⟨a, hw⟩, (Φ.X.basicOpen _).isOpen, ha⟩
  refine ⟨h1, ?_, h3⟩
  have hc : IsClosed (Φ.π '' {z | ¬ Φ.admissible_place z}) := Φ.π.isClosedMap _ h1.isClosed_compl
  convert hc.isOpen_compl using 1
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and,
    SchemeFamilyOverRationals.parameter_condition_1]
  constructor
  · intro h z hz hzt
    exact hz (h z hzt)
  · intro h z hzt
    by_contra hz
    exact h z hz hzt

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
