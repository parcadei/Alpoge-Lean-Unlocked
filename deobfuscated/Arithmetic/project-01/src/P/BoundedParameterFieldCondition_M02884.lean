import P.ExistsQuotientHomOfConjugate_M33500
import P.ResidueMatrixBound_M69575
import P.EquivariantPeriodAction_M79231

namespace NumberFieldEmbeddings_1

open Eff_100

theorem bounded_parameter_field_condition (K : Equ_100) [NumberField K] {e : Alg_100 →+* ℂ} {g m : ℕ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : Pro_100 f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, is_etale_polynomial_presentation e y (f z))
    (der_100 : ∀ σ : Eff_100.bou_100 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : Abe_100 K) (F : Com_100 A e g) (c : AffineRatioCover A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, is_etale_polynomial_presentation e y (f z) → ∃ P, WittCoordinateLift.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : TranslatedThresholdFamily A) y z, WittCoordinateLift.map A e rfl P = F.exp (T z) → (c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y ↔ is_etale_polynomial_presentation e y (f z))) ∧
        ∀ (P : TranslatedThresholdFamily A) (y : Fin m → Alg_100) (s : compatible_group_actions K), c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : is_dependent_over_set.Gal_100 e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.exists_equivariant_frame_lift K fun σ hσ => by
    let τ : Eff_100.bou_100 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine exists_quotient_hom_of_conjugate tor (der_100 τ).2 (fun w => ?_) (der_100 τ).1
    obtain ⟨z, a, q⟩ := (der_100 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (is_dependent_over_set.scalar_ne_zero_of_conjugate_eq_smul tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.EtaleSolution P.derivation_compatibility_of_realizations y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.exists_iterate_stable_prime_subset z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction c (algebraMap K Alg_100) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := is_dependent_over_set.tensor_map_left_injective B e ((PairedCoreHypotheses.WittCoordinateLift.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.EtaleSolution (s • P).derivation_compatibility_of_realizations fun i => s.1 (y i) := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map c (s.1 : Alg_100 →+* Alg_100) k
    refine ⟨fun q i j => ?_, fun q => is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ext c (P := (s • P).hom) (Q := P.hom) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.smul.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.smul.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero), funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end NumberFieldEmbeddings_1
