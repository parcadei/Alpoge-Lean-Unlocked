import P.SeparatingFormFamily_M56965
import P.GaloisPrimeSetEstimate_M10297
import P.ProjectiveMatrixDescent_M33288
import P.ExistsPreimageOfAlgebraic_M62269

namespace NumberFieldEmbeddings_1

open Eff_100 CategoryTheory

variable {K : Equ_100} [NumberField K] {A A' : Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ} {ι : Type}

section
open Matrix

omit [NumberField K] in
private theorem Com_100.exists_integral_of_interval_pairing (F : Com_100 A e g) (F' : Com_100 A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : polynomial_map_family_condition g => (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

private theorem FlatGradedFrame.eq_one_of_frame_mul_eq {P : Matrix (Fin g) (polynomial_map_family_condition g) ℂ} {j : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ} (p : FlatGradedFrame P j)
    {c : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i => ((1 : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
private theorem Com_100.is_of_fin_add_order_torsion (F : Com_100 A e g) (N : ℕ+) (m : polynomial_map_family_condition g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (WittCoordinateLift.map A e rfl : TranslatedThresholdFamily A →+ _) := PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem arithmetic_geometry_condition.uniformization_kernel_comparison (h : arithmetic_geometry_condition) (F : Com_100 A e g) (F' : Com_100 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : compatible_group_actions K) (P : TranslatedThresholdFamily A) (P' : TranslatedThresholdFamily A') z w, IsOfFinAddOrder P → WittCoordinateLift.map A e rfl P = F.exp z →
      WittCoordinateLift.map A' e rfl P' = F'.exp (T z) → WittCoordinateLift.map A e rfl (s • P) = F.exp w → WittCoordinateLift.map A' e rfl (s • P') = F'.exp (T w)) :
    Isomorphic_1 A A' := by
  obtain ⟨a, ha⟩ := F.exists_integral_of_interval_pairing F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.exists_integral_of_interval_pairing F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.flat_graded_frame.eq_one_of_frame_mul_eq ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_correspondence_iff_intertwining F.flat_graded_frame F'.flat_graded_frame).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_map_of_matrix_correspondence F' linear
  have value : ∀ q, WittCoordinateLift.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (WittCoordinateLift.map A' e rfl : TranslatedThresholdFamily A' →+ _) := PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (Com_100.smul_torsion_equivariance hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.exponent_comparison s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.is_of_fin_add_order_torsion N m) (F.map_torsion _) (value _) (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

private theorem ev_pullback {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : ev P (f ⁻¹ᵁ U) (f.app U s) = ev (P ≫ f) U s := by
  unfold ev
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : AffineRatioCover Y ι) (f : X ≅ Y)

private instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

private noncomputable def AffineRatioCover.exi_108 : AffineRatioCover X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  tangent_minor_self_eq_one j := by rw [c.tangent_minor_self_eq_one, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [ev_pullback, ev_pullback, ev_pullback]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [ev_pullback]
    exact hp R e (P ≫ f.hom) hP

private theorem AffineRatioCover.pullback_point_condition_iff {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) :
    (c.exi_108 f).represents_in_ratio_cover P x ↔ c.represents_in_ratio_cover (P ≫ f.hom.left) x := by
  simp only [AffineRatioCover.represents_in_ratio_cover, AffineRatioCover.exi_108, ev_pullback]
  rfl

end

omit [NumberField K] in
theorem abelian_variety_height_condition_2.the_101 {H : ℕ} {p : K → Prop} (h : abelian_variety_height_condition_2 H p A') (i : Isomorphic_1 A A') :
    abelian_variety_height_condition_2 H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : TranslatedThresholdFamily A, (φ P).derivation_compatibility_of_realizations = P.derivation_compatibility_of_realizations ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.exi_108 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.pullback_point_condition_iff, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.pullback_point_condition_iff f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (c.pullback_point_condition_iff f _ y).2 ?_⟩
    have : P.derivation_compatibility_of_realizations = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end NumberFieldEmbeddings_1
