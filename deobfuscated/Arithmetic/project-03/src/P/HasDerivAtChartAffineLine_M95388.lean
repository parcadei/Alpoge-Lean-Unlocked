import P.FiberDegreeBounds_M00430

noncomputable section
namespace w_arith.AbelianHeights_1.WeierstrassModelHeights
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain WeierstrassCurve
open IntermediateField MonObj

def weierstrass_projective_point_descent : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (W : WeierstrassCurve K)
  [W.IsElliptic], ∃ (A : AbelianVariety_1 K) (c : ∀ {F : Type} [Field F], (Spec (.of F) ⟶ A.toOver.left) → (Fin 3 → F) → Prop)
    (θ : A.abelian_variety_data ≃+ (W.baseChange (AlgebraicClosure ℚ)).toProjective.Point), A.dim = 1 ∧
    (∀ P, ∃ y, c P.toMul.left y ∧ (θ P).point = ⟦y⟧) ∧ ∀ (F : Type) [Field F] (P : Spec (.of F) ⟶ A.toOver.left),
      (∃ x, c P x) ∧ ∀ x, c P x → (∃ j, IsUnit (x j)) ∧ (∀ y, c P y ↔ ∃ a : Fˣ, y = a • x) ∧
        (∀ σ : F →+* F, c (Spec.map (CommRingCat.ofHom σ) ≫ P) fun i => σ (x i)) ∧
        ∀ (E : Type) [Field E] (e : K →+* E) (i : E →+* F),
          P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (i.comp e)) → W.toProjective.polynomial.eval₂ (i.comp e) x = 0 ∧
            ∀ v : Fin 3 → E, (x = fun j => i (v j)) → ∃ Q, Spec.map (CommRingCat.ofHom i) ≫ Q = P

def polynomial_valuation_condition : Prop := ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ),
  (∃ A : AbelianVariety_1 K, A.dim = 0 ∧ IsIso A.toOver.hom) ∧ ∀ A B : AbelianVariety_1 K, ∃ (C : AbelianVariety_1 K)
    (p : C.toOver ⟶ A.toOver) (q : C.toOver ⟶ B.toOver), C.dim = A.dim + B.dim ∧ IsIso (lift p q) ∧
      IsMonHom p ∧ IsMonHom q

namespace DerivationEmbeddingFamily

theorem affine_point_of_projective_nonzero {k : Type} [Field k] [DecidableEq k] {W : WeierstrassCurve.Projective k} (σ : k →+* k) {Q : W.Point}
    {z : Fin 3 → k} {x y : k} {h : W.toAffine.Nonsingular x y}
    (hz : ((WeierstrassCurve.Projective.Point.toAffineAddEquiv W).symm (.some x y h)).point = ⟦z⟧) (hQ : Q.point = ⟦fun i => σ (z i)⟧) :
    ∃ h', WeierstrassCurve.Projective.Point.toAffineAddEquiv W Q = .some (σ x) (σ y) h' := by
  obtain ⟨u, rfl⟩ : ∃ u : kˣ, u • ![x, y, 1] = z := Quotient.eq.1 hz.symm
  obtain @⟨Q, n⟩ := Q
  obtain rfl : Q = ⟦![σ x, σ y, 1]⟧ := hQ.trans (Quotient.eq.2 ⟨Units.map σ u, funext fun i => by
    fin_cases i <;> simp [Units.smul_def]⟩)
  exact ⟨_, WeierstrassCurve.Projective.Point.toAffineLift_some n⟩

theorem coordinate_field_spec_comp {K : Type} [Field K] (A : AbelianVariety_1 K) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.coordinate_field_of_two_families)) := by
  change _ = Spec.map (_ ≫ _ ≫ A.toOver.left.presheaf.germ ⊤ _ trivial)
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc, Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc]
  simp

variable (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t : ℕ)

def SubobjectReindexing (g : ℕ) (A : AbelianVariety_1 K) : Prop := A.dim = g ∧ (∃ x y : Fin g → A.coordinate_field_of_two_families, coordinate_pair_condition K t x y) ∧
  ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.local_reduction_condition_2 w

theorem has_100 (cubic_coeff_nonneg : weierstrass_projective_point_descent) (good : weierstrass_torsion_integral_and_separated) (gen : weierstrass_arithmetic_condition_8) (ht : 0 < t) : ∃ A, SubobjectReindexing K t 1 A := by
  classical
  let W : WeierstrassCurve ℤ := ⟨1, 4 * t, 0, t, 0⟩
  have hΔ : W.Δ = ((t * (16 * t - 1) : ℕ) : ℤ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    push_cast
    ring
  have : (W.baseChange K).IsElliptic := ⟨by
    rw [WeierstrassCurve.baseChange, map_Δ, hΔ, isUnit_iff_ne_zero, map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.mul_pos ht (by omega)).ne')⟩
  obtain ⟨B, c, θ, dim, hθ, hc⟩ := cubic_coeff_nonneg K (W.baseChange K)
  refine ⟨B, dim, ?_, fun w hw σ hσ ⟨p, _, e, above, valuation_congruence_of_fixed_coordinates⟩ n P hn hP => ?_⟩
  · obtain ⟨⟨z, hz⟩, hc⟩ := hc B.coordinate_field_of_two_families (B.toOver.left.fromSpecStalk (genericPoint _))
    obtain ⟨unit, smul, -, eq⟩ := hc z hz
    have top (E : IntermediateField K B.coordinate_field_of_two_families) (v : Fin 3 → E)
        (h : ∃ a : B.coordinate_field_of_two_familiesˣ, (fun i => (v i).1) = a • z) : E = ⊤ := by
      obtain ⟨Q, hQ⟩ := ((hc _ ((smul _).2 h)).2.2.2 E (algebraMap K E) (algebraMap E _) (coordinate_field_spec_comp B)).2 v rfl
      exact eq_top_iff.2 fun x _ => (gen _ E _ _ hQ x).elim fun y e => e ▸ y.2
    replace eq := (eq K (RingHom.id K) (algebraMap K _) (coordinate_field_spec_comp B)).1
    simp only [WeierstrassCurve.Projective.polynomial, W, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_X', map_sub, map_add, map_pow, map_one, map_zero, map_mul,
      map_natCast, map_ofNat] at eq
    by_cases h : z 2 = 0
    · have h₀ : z 0 = 0 := by simpa [h] using eq
      obtain ⟨u, hu⟩ : IsUnit (z 1) := unit.elim fun j => by fin_cases j <;> simp [h, h₀]
      refine ⟨0, 0, fun _ => by simp [FiberDegreeBounds], top _ ![0, 1, 0] ⟨u⁻¹, funext fun i => ?_⟩⟩
      fin_cases i <;> simp [h, h₀, ← hu, Units.smul_def]
    · refine ⟨fun _ => z 0 / z 2, fun _ => z 1 / z 2, fun _ => ?_, top _ ![⟨z 0 / z 2, subset_adjoin _ _ (by simp)⟩,
        ⟨z 1 / z 2, subset_adjoin _ _ (by simp)⟩, 1] ⟨(Units.mk0 _ h)⁻¹, funext fun i => ?_⟩⟩
      · unfold FiberDegreeBounds
        field_simp
        linear_combination eq
      · fin_cases i <;> simp [h, Units.smul_def, div_eq_inv_mul]
  · let v := (NormedField.valuation (K := PadicAlgCl p)).comap e
    have one (m : ℕ) (h : (m : 𝓞 K) ∉ w.asIdeal) : v m = 1 := le_antisymm
      (show ‖e m‖ ≤ 1 from map_natCast e m ▸ IsUltrametricDist.norm_natCast_le_one _ m)
      (show 1 ≤ ‖e m‖ by simpa using (above m).not.1 h)
    have sep := good _ v W n
    rw [show @WeierstrassCurve.baseChange _ _ W _ _ (Ring.toIntAlgebra _) = (W.baseChange K).baseChange _ from
      (congrArg W.map (RingHom.ext_int _ _)).trans (W.map_map _ _).symm] at sep
    let ϑ := θ.trans (WeierstrassCurve.Projective.Point.toAffineAddEquiv _)
    obtain ⟨R, rfl⟩ := ϑ.symm.surjective P
    have hR : n • R = 0 := ϑ.symm.injective (by rw [map_nsmul, map_zero]; exact hP)
    obtain _ | ⟨x, y, h⟩ := R
    · exact (congrArg _ ϑ.symm.map_zero).trans ((map_zero _).trans ϑ.symm.map_zero.symm)
    obtain ⟨z, hz, specialize_integer_variables⟩ := hθ (ϑ.symm (.some x y h))
    obtain ⟨z', hz', h_loc_5276⟩ := hθ (B.galois_action_on_points σ hσ (ϑ.symm (.some x y h)))
    obtain ⟨u, hu⟩ := (((hc _ _).2 _ (((hc _ _).2 z hz).2.2.1 σ)).2.1 z').1 hz'
    obtain ⟨h', e'⟩ := affine_point_of_projective_nonzero (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
      ((congrArg _ (θ.apply_symm_apply _).symm).trans specialize_integer_variables) (h_loc_5276.trans (Quotient.eq.2 ⟨u, hu.symm⟩))
    obtain ⟨⟨hx, hy⟩, k⟩ := sep x y _ _ h h' (by rw [hΔ, Int.cast_pow, map_pow, Int.cast_natCast, one _ hw, one_pow])
      (one n hn) hR
    obtain ⟨ex, specialize_coefficients⟩ := k (by
      rw [← e']
      exact (map_nsmul ϑ n _).symm.trans ((congrArg ϑ ((map_nsmul (B.galois_action_on_points σ hσ) n _).symm.trans
        ((congrArg _ hP).trans (map_zero _)))).trans (map_zero ϑ))) (valuation_congruence_of_fixed_coordinates x hx) (valuation_congruence_of_fixed_coordinates y hy)
    refine ϑ.injective (e'.trans (.trans ?_ (ϑ.apply_symm_apply _).symm))
    simp only [ex, specialize_coefficients]

end DerivationEmbeddingFamily

open DerivationEmbeddingFamily in
theorem weierstrass_model_bound_of_valuation_and_height (cubic_coeff_nonneg : weierstrass_projective_point_descent) (prods : polynomial_valuation_condition) (good : weierstrass_torsion_integral_and_separated) (gen : weierstrass_arithmetic_condition_8)
    (weierstrass_parameters_map : exceptional_polynomial_height_bound) : weierstrass_model_bound := by
  intro K _ t g ht
  obtain ⟨E, deriv_adjoint_exponential, ⟨a, b, norm_bound_operator_action, top⟩, hE⟩ := has_100 K t cubic_coeff_nonneg good gen ht
  suffices ∃ A, SubobjectReindexing K t g A by
    obtain ⟨A, rfl, ⟨x, y, h⟩, k⟩ := this
    exact ⟨A, x, y, rfl, h, k⟩
  induction g with
  | zero =>
    obtain ⟨A, d, iso⟩ := (prods K).1
    refine ⟨A, d, ⟨0, 0, nofun, eq_top_iff.2 fun x _ => ?_⟩, fun _ _ _ _ _ _ _ _ _ => Over.OverMorphism.ext
      ((cancel_mono A.toOver.hom).1 ((Over.w _).trans (Over.w _).symm))⟩
    obtain ⟨c, rfl⟩ := gen _ K (algebraMap K A.coordinate_field_of_two_families) (inv A.toOver.hom) (by simp [← coordinate_field_spec_comp]) x
    exact IntermediateField.algebraMap_mem _ c
  | succ g ih =>
    obtain ⟨A, dA, ⟨x, y, binary_component, top'⟩, hA⟩ := ih
    obtain ⟨C, p, q, d, iso, _, _⟩ := (prods K).2 E A
    obtain ⟨i, j, weighted_polynomial_degree⟩ := weierstrass_parameters_map K E A C p q iso
    refine ⟨C, by omega, ⟨Fin.cons (i (a 0)) (j ∘ x), Fin.cons (i (b 0)) (j ∘ y),
      Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩, eq_top_iff.2 (weighted_polynomial_degree.ge.trans (adjoin_le_iff.2 ?_))⟩,
      fun w hw σ hσ s n P hn hP => ?_⟩
    · simpa [FiberDegreeBounds, map_ofNat] using congrArg i (norm_bound_operator_action 0)
    · simpa [FiberDegreeBounds, map_ofNat] using congrArg j (binary_component l)
    · have key {F : Type} [Field F] [Algebra K F] (f : F →ₐ[K] C.coordinate_field_of_two_families) {s : Set F} (h : adjoin K s = ⊤) {s'}
          (le : f '' s ⊆ s') (z : F) : f z ∈ adjoin K s' :=
        adjoin.mono _ _ _ le ((adjoin_map K s f).le ⟨z, h.ge trivial, rfl⟩)
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · refine key i top ?_ z
        rintro _ ⟨_, ⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩ <;> obtain rfl := Subsingleton.elim l 0
        exacts [.inl ⟨0, rfl⟩, .inr ⟨0, rfl⟩]
      · refine key j top' ?_ z
        rintro _ ⟨_, ⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩
        exacts [.inl ⟨l.succ, rfl⟩, .inr ⟨l.succ, rfl⟩]
    · have z {X : AbelianVariety_1 K} (f : C.toOver ⟶ X.toOver) [IsMonHom f] : (P.toMul ≫ f) ^ n = 1 := by
        rw [← pow_comp, show P.toMul ^ n = 1 from hP, one_comp]
      refine (cancel_mono (CartesianMonoidalCategory.lift p q)).1 (.trans (comp_lift _ _ _) (.trans ?_ (comp_lift _ _ _).symm))
      exact congrArg₂ CartesianMonoidalCategory.lift ((Category.assoc _ _ _).trans (hE w hw σ hσ s n (.ofMul _) hn (z p)))
        ((Category.assoc _ _ _).trans (hA w hw σ hσ s n (.ofMul _) hn (z q)))

end w_arith.AbelianHeights_1.WeierstrassModelHeights
