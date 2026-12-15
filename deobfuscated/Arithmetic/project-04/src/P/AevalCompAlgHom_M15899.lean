import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.Cone_M02834

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace valued_ring_property

variable (Q : System)

theorem aeval_comp_alg_hom {σ K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : σ → K)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem map_weighted_homogeneous_scale {K L : Type} [Field K] [Field L] (ρ : K →+* L) (μ : K) (y : Fin Q.N → K) :
    ρ ∘ Q.eval_weighted_homogeneous_scale μ y = Q.eval_weighted_homogeneous_scale (ρ μ) (ρ ∘ y) := by
  funext p
  simp only [Function.comp_apply, System.eval_weighted_homogeneous_scale, map_mul, map_zpow₀]

theorem scale_inv_cancel_1 {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.eval_weighted_homogeneous_scale μ (Q.eval_weighted_homogeneous_scale μ⁻¹ y) = y := by
  funext p
  simp only [System.eval_weighted_homogeneous_scale]
  rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hμ, one_zpow, one_mul]

theorem inv_scale_cancel {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.eval_weighted_homogeneous_scale μ⁻¹ (Q.eval_weighted_homogeneous_scale μ y) = y := by
  funext p
  simp only [System.eval_weighted_homogeneous_scale]
  rw [← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hμ, one_zpow, one_mul]

theorem presentation_map {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
    (hx : Q.DifferentialGenericPoint x) : Q.DifferentialGenericPoint (ρ ∘ x) := by
  obtain ⟨h1, l, h2⟩ := hx
  refine ⟨fun i => by rw [aeval_comp_alg_hom, h1 i, map_zero], l, ?_⟩
  rw [aeval_comp_alg_hom]
  exact (map_ne_zero ρ).mpr h2

theorem map_mem_homogeneous_image {K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : Fin Q.N → K)
    (z : Fin Q.r × (Fin Q.N → K)) (hz : z ∈ Q.filtered_piece_le_homogeneous_image y) :
    (z.1, ρ ∘ z.2) ∈ Q.filtered_piece_le_homogeneous_image (ρ ∘ y) := by
  rw [System.filtered_piece_le_homogeneous_image, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have e : Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) =
      ρ ∘ Sum.elim y (Sum.elim z.2 b) := by
    funext t
    rcases t with t | t | t <;> rfl
  show aeval (Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b))) (Q.exists_local_modular_solution z.1 i) = 0
  rw [e, aeval_comp_alg_hom, hb i, map_zero]

theorem weighted_eval_image {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.EquivariantRadialContraction) (hx : Q.DifferentialGenericPoint x) (hμ : μ ≠ 0)
    (hs : Q.finite_lattice_configuration x) :
    Q.filtered_piece_le_homogeneous_image (Q.eval_weighted_homogeneous_scale μ (ρ ∘ x)) = (fun z => (z.1, Q.eval_weighted_homogeneous_scale μ (ρ ∘ z.2))) '' Q.filtered_piece_le_homogeneous_image x := by
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have h_loc_25062 : Q.DifferentialGenericPoint (ρ ∘ x) := presentation_map Q ρ x hx
  have hp := (hQ.point L (ρ ∘ x) h_loc_25062).2.2.2
  ext z
  constructor
  · intro hz
    have h1 := ((hQ.point L _ (hp μ hμ).1).2.2.2 μ⁻¹ (inv_ne_zero hμ)).2 z hz
    rw [inv_scale_cancel Q hμ] at h1
    obtain ⟨z', hz', e⟩ := hs L ρ _ h1
    refine ⟨z', hz', ?_⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    show (z'.1, Q.eval_weighted_homogeneous_scale μ (ρ ∘ z'.2)) = z
    rw [← e1, ← e2, scale_inv_cancel_1 Q hμ]
  · rintro ⟨z', hz', rfl⟩
    have h2 := (hp μ hμ).2 (z'.1, ρ ∘ z'.2) (map_mem_homogeneous_image Q ρ x z' hz')
    dsimp only at h2 ⊢
    exact h2

theorem pow_eq_combined_weight {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K) (μ : L)
    (hQ : Q.EquivariantRadialContraction) (p : Fin Q.N) : Q.pow (Q.eval_weighted_homogeneous_scale μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p) := by
  unfold System.pow System.eval_weighted_homogeneous_scale
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, Q.wt p = t :=
      ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg h.le).symm⟩
    have hdvd : t ∣ Q.W := by
      have := hQ.weights.2.1 p h.ne'
      rw [ht] at this
      exact Int.natCast_dvd_natCast.mp this
    rw [ht, Int.toNat_natCast, zpow_natCast, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdvd,
      Function.comp_apply, map_pow]
  · simp

theorem filtered_model_lift_comap {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.EquivariantRadialContraction) (hx : Q.DifferentialGenericPoint x) (hμ : μ ≠ 0) (hs : Q.finite_lattice_configuration x)
    (O : ValuationSubring L) (a : K) (hb : Q.rooted_direction_relation x (O.comap ρ) a) :
    Q.rooted_direction_relation (Q.eval_weighted_homogeneous_scale μ (ρ ∘ x)) O (μ * ρ a) := by
  intro z hz
  rw [weighted_eval_image Q ρ x μ hQ hx hμ hs] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨p, hp, hle⟩ := hb z' hz'
  refine ⟨p, hp, ?_⟩
  obtain ⟨c, hc⟩ := (ValuationSubring.valuation_le_iff _ _ _).mp hle
  refine (ValuationSubring.valuation_le_iff _ _ _).mpr
    ⟨⟨ρ c, ValuationSubring.mem_comap.mp c.2⟩, ?_⟩
  show ρ c * (Q.eval_weighted_homogeneous_scale μ (ρ ∘ z'.2) p) = (μ * ρ a) ^ Q.wt p
  simp only [System.eval_weighted_homogeneous_scale, Function.comp_apply]
  rw [mul_zpow, ← map_zpow₀ ρ, ← hc, map_mul]
  ring

end valued_ring_property

theorem valued_ring_property : divisor_space_polynomial_system_condition := by
  intro Q K L _ _ _ ρ x μ hQ hx hμ
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have h_loc_25062 := valued_ring_property.presentation_map Q ρ x hx
  refine ⟨((hQ.point L _ h_loc_25062).2.2.2 μ hμ).1, valued_ring_property.pow_eq_combined_weight Q ρ x μ hQ,
    fun hs => ⟨?_,
    valued_ring_property.weighted_eval_image Q ρ x μ hQ hx hμ hs,
    fun O a hb => valued_ring_property.filtered_model_lift_comap Q ρ x μ hQ hx hμ hs O a hb⟩⟩
  intro L' _ ρ' z hz
  have e : ρ' ∘ Q.eval_weighted_homogeneous_scale μ (ρ ∘ x) = Q.eval_weighted_homogeneous_scale (ρ' μ) ((ρ'.comp ρ) ∘ x) := by
    rw [valued_ring_property.map_weighted_homogeneous_scale]
    rfl
  rw [e, valued_ring_property.weighted_eval_image Q (ρ'.comp ρ) x (ρ' μ) hQ hx ((map_ne_zero ρ').mpr hμ) hs]
    at hz
  obtain ⟨z', hz', rfl⟩ := hz
  refine ⟨(z'.1, Q.eval_weighted_homogeneous_scale μ (ρ ∘ z'.2)), ?_, ?_⟩
  · rw [valued_ring_property.weighted_eval_image Q ρ x μ hQ hx hμ hs]
    exact ⟨z', hz', rfl⟩
  · show (z'.1, Q.eval_weighted_homogeneous_scale (ρ' μ) ((ρ'.comp ρ) ∘ z'.2)) =
      (z'.1, ρ' ∘ Q.eval_weighted_homogeneous_scale μ (ρ ∘ z'.2))
    rw [valued_ring_property.map_weighted_homogeneous_scale]
    rfl

end w_arith.PolynomialLinearAlgebra_1.Cone
