import P.ExistsBoundAfterMatrixMap_M10231
import P.TrdegOfIndependentCoordinatePolynomial_M72208
import P.SpecializationComparison_M72377
import P.CompatibleLatticeActionLift_M83169

namespace NumberFieldEmbeddings_1

open Eff_100 ComplexArithmetic.K CategoryTheory AlgebraicGeometry

variable {K : Equ_100} [NumberField K] {A A' : Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ} {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : SeparatingFormFamily g k C Γ}
  {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem SeparatingFormFamily.IntegralProjectiveFamily.tor (h : X.IntegralProjectiveFamily ψ f Λ)
    (is_algebraic_of_is_integral_adjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) : is_dependent_over_set.Gal_100 e Λ f := by
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => exists_preimage_of_algebraic_1 e
    (is_algebraic_of_is_integral_adjoin i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem SeparatingFormFamily.IntegralProjectiveFamily.equivariant_period_action (h : X.IntegralProjectiveFamily ψ f Λ) (s : X.TranslationInvariantForms ψ) {σ : Γ} {n : ℕ} (n₀ : n ≠ 0) {a a' : V (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : is_dependent_over_set.conjugate_coordinate_relation f σ.1 (eve_101 X.Ω a) (eve_101 X.Ω a') := by
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (eve_101 X.Ω (n • b')) (eve_101 X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul, sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.form_transform_self σ i n b b' n₀ (by rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem SeparatingFormFamily.IntegralProjectiveFamily.exists_galois_intertwiner (h : X.IntegralProjectiveFamily ψ f Λ) (s : X.TranslationInvariantForms ψ) (tor : is_dependent_over_set.Gal_100 e Λ f) (σ : Γ) :
    ∃ φ, is_dependent_over_set.quotient_action_compatible (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨γ, hγ⟩ := ComplexArithmetic.exists_automorphism_between_embeddings_1 e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧ X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine finite_place_sum.MatrixParameterBounds.galois_orbit_conjugate_coordinates tor (fun x => (hγ x).symm) (fun z n n₀ m => ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.equivariant_period_action s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.equivariant_period_action s n₀ ha ha', h.equivariant_period_action s n₀ hb hb', h.equivariant_period_action s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem exists_local_uniform_crt [Fintype ι] (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition) {F : Com_100 A e g}
    {X : SeparatingFormFamily g k _ _} (cover : F.Isc_100 X) {ψ : ι → V (Fin g) → ℂ} {f Λ} (s : X.TranslationInvariantForms ψ) (h : X.IntegralProjectiveFamily ψ f Λ)
    (is_algebraic_of_is_integral_adjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : Abe_100 K) (c : AffineRatioCover A'.X ι), Isomorphic_1 A A' ∧
      (∀ y : ι → Alg_100, (e ∘ y = fun i => ψ i 0) → c.represents_in_ratio_cover (0 : TranslatedThresholdFamily A').derivation_compatibility_of_realizations y) ∧
      ∀ y : ι → Alg_100, (∃ P : TranslatedThresholdFamily A', c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) ↔ y ≠ 0 ∧ ∃ z, ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) is_algebraic_of_is_integral_adjoin
  obtain ⟨B, c, u, hu⟩ := tor.exists_equivariant_frame_lift K fun σ hσ =>
    h.exists_galois_intertwiner s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (eve_101 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → Alg_100) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : PairedCoreHypotheses.TranslatedThresholdFamily B, c.EtaleSolution Q.derivation_compatibility_of_realizations y ∧ PairedCoreHypotheses.WittCoordinateLift.map B e rfl Q = u z := fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction c (algebraMap K Alg_100) e (P := (u z).hom) ((hu.co z).smul.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, PairedCoreHypotheses.WittCoordinateLift.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    linear.uniformization_kernel_comparison F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := DualLieFrames.T.specialization_comparison e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.exists_independent_descent (g := γ) hσ (hQ'.trans ha') _).2 (h.equivariant_period_action s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (WittCoordinateLift.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specMap_1 (σ : ℂ →+* ℂ) ≫ specMap_1 e ≫ Q.derivation_compatibility_of_realizations = specMap_1 e ≫ specMap_1 (γ.1 : Alg_100 →+* Alg_100) ≫ Q.derivation_compatibility_of_realizations
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specMap_1 · ≫ Q.derivation_compatibility_of_realizations) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 := is_dependent_over_set.tensor_map_left_injective B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (PairedCoreHypotheses.WittCoordinateLift.map B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).smul.1 (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end NumberFieldEmbeddings_1
