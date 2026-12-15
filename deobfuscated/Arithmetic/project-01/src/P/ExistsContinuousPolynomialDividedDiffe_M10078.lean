import P.AnalyticLocalSection_M94713
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties_1.uniform_lie_comparison

variable {N : ℕ}

theorem mem_saturation_iff_1 {A : Type} [CommRing A] {I : Ideal (is_polynomial_map N A)} {f : is_polynomial_map N A} : f ∈ exists_nsmul_mem_lattice_span I ↔ IsSaturated_1 I f := Iff.rfl

theorem ideal_le_lattice_closure {A : Type} [CommRing A] (I : Ideal (is_polynomial_map N A)) : I ≤ exists_nsmul_mem_lattice_span I :=
  fun f hf => mem_saturation_iff_1.2 fun _ => ⟨0, by simpa using hf⟩

theorem top_saturation_saturation {A : Type} [CommRing A] (I : Ideal (is_polynomial_map N A)) : exists_nsmul_mem_lattice_span (exists_nsmul_mem_lattice_span I) = exists_nsmul_mem_lattice_span I := by
  refine le_antisymm (fun f hf => mem_saturation_iff_1.2 fun l => ?_) (ideal_le_lattice_closure _)
  obtain ⟨u, hu⟩ := mem_saturation_iff_1.1 hf l
  obtain ⟨v, wed_100⟩ := mem_saturation_iff_1.1 hu l
  exact ⟨v + u, by rw [pow_add, mul_assoc]; exact wed_100⟩

theorem lattice_span_value_mono {A : Type} [CommRing A] {I I' : Ideal (is_polynomial_map N A)} (h : I ≤ I') : exists_nsmul_mem_lattice_span I ≤ exists_nsmul_mem_lattice_span I' :=
  fun _ hf => mem_saturation_iff_1.2 fun l => (mem_saturation_iff_1.1 hf l).imp fun _ hu => h hu

theorem map_lattice_span_le {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (is_polynomial_map N A)) :
    (exists_nsmul_mem_lattice_span I).map (map ψ) ≤ exists_nsmul_mem_lattice_span (I.map (map ψ)) :=
  Ideal.map_le_iff_le_comap.2 fun f hf => Ideal.mem_comap.2 (mem_saturation_iff_1.2 fun l =>
    (mem_saturation_iff_1.1 hf l).imp fun u hu => by simpa using Ideal.mem_map_of_mem (map ψ) hu)

theorem lattice_span_map {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (M : Ideal (is_polynomial_map N B)) :
    exists_nsmul_mem_lattice_span ((exists_nsmul_mem_lattice_span M).map (map φ)) = exists_nsmul_mem_lattice_span (M.map (map φ)) :=
  le_antisymm ((lattice_span_value_mono (map_lattice_span_le φ M)).trans (top_saturation_saturation _).le) (lattice_span_value_mono (Ideal.map_mono (ideal_le_lattice_closure M)))

def exists_continuous_polynomial_divided_difference {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : is_polynomial_map N R) : k :=
  ∑ i, eval₂ φ x (pderiv i f) * w i

theorem directional_eval_mul_1 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : is_polynomial_map N R) :
    exists_continuous_polynomial_divided_difference φ x w (g * f) = eval₂ φ x g * exists_continuous_polynomial_divided_difference φ x w f + eval₂ φ x f * exists_continuous_polynomial_divided_difference φ x w g := by
  unfold exists_continuous_polynomial_divided_difference
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul]
  ring

theorem comparison_evaluation_add {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : is_polynomial_map N R) :
    exists_continuous_polynomial_divided_difference φ x w (g + f) = exists_continuous_polynomial_divided_difference φ x w g + exists_continuous_polynomial_divided_difference φ x w f := by
  unfold exists_continuous_polynomial_divided_difference
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, eval₂_add]
  ring

theorem weighted_evaluation_map {R S k : Type} [CommRing R] [CommRing S] [Field k] (ψ : R →+* S) (φ : S →+* k) (x w : Fin N → k)
    (f : is_polynomial_map N R) : exists_continuous_polynomial_divided_difference φ x w (map ψ f) = exists_continuous_polynomial_divided_difference (φ.comp ψ) x w f := by
  simp only [exists_continuous_polynomial_divided_difference, pderiv_map, eval₂_map]

def integer_matrix_certificate_spec {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) : Ideal (is_polynomial_map N R) where
  carrier := {f | eval₂ φ x f = 0 ∧ exists_continuous_polynomial_divided_difference φ x w f = 0}
  add_mem' := fun {f g} hf hg => ⟨by rw [eval₂_add, hf.1, hg.1, add_zero], by rw [comparison_evaluation_add, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp [exists_continuous_polynomial_divided_difference]⟩
  smul_mem' := fun c f hf => ⟨by rw [smul_eq_mul, eval₂_mul, hf.1, mul_zero],
    by rw [smul_eq_mul, directional_eval_mul_1, hf.1, hf.2]; simp⟩

theorem mem_certificate_iff {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : is_polynomial_map N R) :
    f ∈ integer_matrix_certificate_spec φ x w ↔ eval₂ φ x f = 0 ∧ exists_continuous_polynomial_divided_difference φ x w f = 0 := Iff.rfl

theorem mem_tangent_iff {R k : Type} [CommRing R] [Field k] (I : Ideal (is_polynomial_map N R)) (φ : R →+* k) (x w : Fin N → k) :
    w ∈ tangent_1 I φ x ↔ ∀ f ∈ I, exists_continuous_polynomial_divided_difference φ x w f = 0 := Iff.rfl

theorem evaluation_condition_ideal_iff {A : Type} [CommRing A] (I : Ideal (is_polynomial_map N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) :
    power_series_evaluation_condition (exists_nsmul_mem_lattice_span I) φ x ↔ power_series_evaluation_condition I φ x := by
  refine ⟨fun h => ⟨h.1, fun f hf => h.2 f (ideal_le_lattice_closure I hf)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := mem_saturation_iff_1.1 hf l
  have := h.2 _ hu
  rw [eval₂_mul, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem tangent_eq_of_evaluation {A : Type} [CommRing A] (I : Ideal (is_polynomial_map N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)
    (h : power_series_evaluation_condition I φ x) : tangent_1 (exists_nsmul_mem_lattice_span I) φ x = tangent_1 I φ x := by
  have hs := (evaluation_condition_ideal_iff I φ x).2 h
  ext w
  rw [mem_tangent_iff, mem_tangent_iff]
  refine ⟨fun hw f hf => hw f (ideal_le_lattice_closure I hf), fun hw f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := mem_saturation_iff_1.1 hf l
  have := hw _ hu
  rw [directional_eval_mul_1, hs.2 f hf, zero_mul, add_zero, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem evaluation_condition_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (is_polynomial_map N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) : power_series_evaluation_condition (I.map (map ψ)) φ x ↔ power_series_evaluation_condition I (φ.comp ψ) x := by
  refine ⟨fun h => ⟨h.1, fun f hf => ?_⟩, fun h => ⟨h.1, fun g hg => ?_⟩⟩
  · rw [← eval₂_map]
    exact h.2 _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ RingHom.ker (eval₂Hom φ x) := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
      exact h.2 f hf
    simpa [RingHom.mem_ker] using this hg

theorem tangent_map_eq_tangent_comp {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (is_polynomial_map N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) (h : power_series_evaluation_condition I (φ.comp ψ) x) :
    tangent_1 (I.map (map ψ)) φ x = tangent_1 I (φ.comp ψ) x := by
  ext w
  rw [mem_tangent_iff, mem_tangent_iff]
  refine ⟨fun hw f hf => ?_, fun hw g hg => ?_⟩
  · rw [← weighted_evaluation_map]
    exact hw _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ integer_matrix_certificate_spec φ x w := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, mem_certificate_iff, eval₂_map, weighted_evaluation_map]
      exact ⟨h.2 f hf, hw f hf⟩
    exact ((mem_certificate_iff φ x w g).1 (this hg)).2

theorem evaluation_condition_of_tangent_equiv {A : Type} [CommRing A] {n a b e : ℕ} {I I' : Ideal (is_polynomial_map N A)} (γ : map_111 N n a A)
    (hon : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), power_series_evaluation_condition I φ x ↔ power_series_evaluation_condition I' φ x)
    (htan : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), power_series_evaluation_condition I' φ x → tangent_1 I φ x = tangent_1 I' φ x) :
    ExponentialIntegrabilityBounds n a b e I γ → ExponentialIntegrabilityBounds n a b e I' γ := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, fun k _ φ x hx hI' => ?_⟩
  have h_loc_11025 : power_series_evaluation_condition I' φ x := ⟨hx, hI'⟩
  obtain ⟨w, c, hw, hlo_136, hc, com_102⟩ := h2 k φ x hx ((hon k φ x).2 h_loc_11025).2
  exact ⟨w, c, hw, hlo_136.trans (htan k φ x h_loc_11025), hc, com_102⟩

theorem integrability_bounds_iff {A : Type} [CommRing A] {n a b e : ℕ} (I : Ideal (is_polynomial_map N A)) (γ : map_111 N n a A) :
    ExponentialIntegrabilityBounds n a b e (exists_nsmul_mem_lattice_span I) γ ↔ ExponentialIntegrabilityBounds n a b e I γ :=
  ⟨evaluation_condition_of_tangent_equiv γ (fun _ _ φ x => evaluation_condition_ideal_iff I φ x) (fun _ _ φ x h => tangent_eq_of_evaluation I φ x h),
    evaluation_condition_of_tangent_equiv γ (fun _ _ φ x => (evaluation_condition_ideal_iff I φ x).symm) (fun _ _ φ x h => (tangent_eq_of_evaluation I φ x ((evaluation_condition_ideal_iff I φ x).1 h)).symm)⟩

theorem integrability_bounds_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {n a b e : ℕ} (I : Ideal (is_polynomial_map N A))
    (γ : map_111 N n a A) (h : ExponentialIntegrabilityBounds n a b e I γ) :
    ExponentialIntegrabilityBounds n a b e (I.map (map ψ)) fun l S => map ψ (γ l S) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l S => (h1 l S).map ψ, fun k _ φ x hx hI => ?_⟩
  have hon : power_series_evaluation_condition I (φ.comp ψ) x := (evaluation_condition_map ψ I φ x).1 ⟨hx, hI⟩
  obtain ⟨w, c, hw, hlo_136, hc, com_102⟩ := h2 k (φ.comp ψ) x hx hon.2
  refine ⟨w, c, hw, hlo_136.trans (tangent_map_eq_tangent_comp ψ I φ x hon).symm, hc, fun l S => ?_⟩
  rw [eval₂_map]
  exact com_102 l S

theorem polynomial_direction_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (is_polynomial_map N A)) (h : polynomial_direction_condition_1 I) :
    polynomial_direction_condition_1 (I.map (map ψ)) := fun k _ _ φ l hl =>
  h k (φ.comp ψ) l fun x hx => hl x ((evaluation_condition_map ψ I φ x).2 hx)

theorem integral_projective_family_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (is_polynomial_map N A)) {n d a b : ℕ}
    (h : IntegralProjectiveFamily n d a b I) : IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (I.map (map ψ))) := by
  obtain ⟨h_loc_11894, hint, ⟨e, γ, hcan⟩⟩ := h
  refine ⟨fun f => ?_, fun k _ φ => ?_, ⟨e, _, (integrability_bounds_iff (I.map (map ψ)) _).2 (integrability_bounds_map ψ I γ hcan)⟩⟩
  · have h1 : exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ exists_nsmul_mem_lattice_span (I.map (map ψ)) ∧ g.IsHomogeneous d}) ≤ exists_nsmul_mem_lattice_span (I.map (map ψ)) :=
      (lattice_span_value_mono (Ideal.span_le.2 fun g hg => hg.1)).trans (top_saturation_saturation _).le
    have h0 : I ≤ exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := fun f hf => mem_saturation_iff_1.2 ((h_loc_11894 f).1 hf)
    have h2 : I.map (map ψ) ≤ exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ exists_nsmul_mem_lattice_span (I.map (map ψ)) ∧ g.IsHomogeneous d}) := by
      refine (Ideal.map_mono h0).trans ((map_lattice_span_le ψ _).trans (lattice_span_value_mono ?_))
      rw [Ideal.map_span]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      exact Ideal.subset_span ⟨ideal_le_lattice_closure _ (Ideal.mem_map_of_mem _ hg.1), hg.2.map ψ⟩
    have h3 := (lattice_span_value_mono h2).trans (top_saturation_saturation _).le
    exact ⟨fun hf => mem_saturation_iff_1.1 (h3 hf), fun hf => h1 (mem_saturation_iff_1.2 hf)⟩
  · obtain ⟨P, hP, hiff, coefficient_linear_map_3⟩ := hint k (φ.comp ψ)
    refine ⟨P, hP, fun f => (hiff f).trans ?_, coefficient_linear_map_3⟩
    have hc : (map φ).comp (map ψ) = (map (φ.comp ψ) : is_polynomial_map N A →+* is_polynomial_map N k) :=
      RingHom.ext fun p => by simp [MvPolynomial.map_map]
    rw [← mem_saturation_iff_1, ← mem_saturation_iff_1, lattice_span_map, Ideal.map_map, hc]

theorem null {A : Type} [CommRing A] (I : Ideal (is_polynomial_map N A)) (f : is_polynomial_map N A)
    (hf : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), power_series_evaluation_condition I φ x → eval₂ φ x f = 0) (l : Fin N) :
    ∃ e : ℕ, (X l * f) ^ e ∈ I := by
  have hr : X l * f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal (is_polynomial_map N A)) ⟨hIP, hP⟩
    haveI : P.IsPrime := hP
    let ρ : is_polynomial_map N A →+* FractionRing (is_polynomial_map N A ⧸ P) :=
      (algebraMap (is_polynomial_map N A ⧸ P) (FractionRing (is_polynomial_map N A ⧸ P))).comp (Ideal.Quotient.mk P)
    have hρ : ∀ g, ρ g = 0 ↔ g ∈ P := fun g => by
      constructor
      · intro h
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact IsFractionRing.injective (is_polynomial_map N A ⧸ P) (FractionRing (is_polynomial_map N A ⧸ P)) (h.trans (map_zero _).symm)
      · intro h
        simp [ρ, Ideal.Quotient.eq_zero_iff_mem.2 h]
    have exi_115 : ∀ g, eval₂ (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) g = ρ g := fun g => by
      conv_rhs => rw [← eval₂_eta g]
      rw [eval₂_comp_left]
    by_cases hx : (⇑ρ ∘ X : Fin N → FractionRing (is_polynomial_map N A ⧸ P)) = 0
    · have h0 : ρ (X l) = 0 := congrFun hx l
      exact P.mul_mem_right f ((hρ _).1 h0)
    · have hon : power_series_evaluation_condition I (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) := ⟨hx, fun g hg => by rw [exi_115]; exact (hρ g).2 (hIP hg)⟩
      have h1 := hf _ (ρ.comp MvPolynomial.C) _ hon
      rw [exi_115] at h1
      exact P.mul_mem_left _ ((hρ f).1 h1)
  exact hr

end ProjectiveVarieties_1.uniform_lie_comparison

theorem ProjectiveVarieties_1.projective_analytic_polynomial_condition : ProjectiveVarieties_1.analytic_polynomial_condition_14 := by
  intro N A _ I
  exact ⟨ProjectiveVarieties_1.uniform_lie_comparison.ideal_le_lattice_closure I, ProjectiveVarieties_1.uniform_lie_comparison.top_saturation_saturation I, fun _ h => ProjectiveVarieties_1.uniform_lie_comparison.lattice_span_value_mono h,
    fun _ _ φ x => ⟨ProjectiveVarieties_1.uniform_lie_comparison.evaluation_condition_ideal_iff I φ x, ProjectiveVarieties_1.uniform_lie_comparison.tangent_eq_of_evaluation I φ x⟩, fun f hf l => ProjectiveVarieties_1.uniform_lie_comparison.null I f hf l,
    fun _ _ _ _ γ => ProjectiveVarieties_1.uniform_lie_comparison.integrability_bounds_iff I γ,
    fun _ _ ψ => ⟨ProjectiveVarieties_1.uniform_lie_comparison.map_lattice_span_le ψ I, fun _ _ φ x => ⟨ProjectiveVarieties_1.uniform_lie_comparison.evaluation_condition_map ψ I φ x, ProjectiveVarieties_1.uniform_lie_comparison.tangent_map_eq_tangent_comp ψ I φ x⟩,
      fun _ _ _ _ γ h => ProjectiveVarieties_1.uniform_lie_comparison.integrability_bounds_map ψ I γ h, ProjectiveVarieties_1.uniform_lie_comparison.polynomial_direction_map ψ I, fun _ _ _ _ h => ProjectiveVarieties_1.uniform_lie_comparison.integral_projective_family_map ψ I h⟩⟩
