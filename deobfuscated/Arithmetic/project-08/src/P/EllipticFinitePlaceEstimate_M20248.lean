module

public import P.DedekindFieldBound_M82324

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups

variable {F : Type} [Field F]

private def affine_point_coordinates_1 (W : WeierstrassCurve F) : weierstrass_representation_space W → Set (AlgebraicClosure F)
  | 0 => ∅
  | .some x y _ => {x, y}

private lemma finite_affine_point_coordinates (W : WeierstrassCurve F) (T : weierstrass_representation_space W) :
    (affine_point_coordinates_1 W T).Finite := by
  cases T <;> simp [affine_point_coordinates_1]

private lemma galois_fixed_iff_coordinates_fixed (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : weierstrass_representation_space W) :
    galois_action_on_points W σ T = T ↔ ∀ x ∈ affine_point_coordinates_1 W T, σ x = x := by
  cases T with
  | zero => exact iff_of_true rfl (by simp [affine_point_coordinates_1])
  | some h => simp [affine_point_coordinates_1, galois_action_on_points, Affine.Point.map_some]

private lemma gl_eq_one_of_mul_vec_eq_self {p : ℕ} (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = v) : g = 1 := by
  ext i j
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm]
    using congrFun (hg (Pi.single j 1)) i

theorem elliptic_finite_place_estimate : elliptic_valuation_condition_1 := by
  classical
  intro hrep exists_det_difference_representation hbasis h_loc_9146 h_loc_17868 hprime
  obtain ⟨C₁, hC₁⟩ := h_loc_17868
  obtain ⟨C₂, hC₂⟩ := hprime
  refine ⟨max C₁ C₂, fun F _ _ W p hΔ hp h3 h_loc_15676 ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := hbasis F W p hΔ h3
  obtain ⟨r, hr⟩ := hrep F W p e he
  by_cases hG : p ∣ Nat.card r.range
  · rcases h_loc_9146 p r.range hG with ⟨v, wed_100, hfix⟩ | exists_bounded_automorphy_factor_1
    · have hT : addOrderOf (e v) = p := by
        refine addOrderOf_eq_prime ?_ fun h ↦ wed_100 (he.1 (h.trans (map_zero e).symm))
        rw [← map_nsmul]
        convert map_zero e
        ext i
        simp
      refine (hC₁ F W p (e v) hΔ hp h3 hT fun σ ↦ ?_).trans (by linarith [le_max_left C₁ C₂])
      obtain ⟨c, hc⟩ := hfix (r σ) (MonoidHom.mem_range.mpr ⟨σ, rfl⟩)
      rw [hr, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
      exact nsmul_mem (AddSubgroup.mem_zmultiples _) _
    · refine absurd ⟨e, he, fun g ↦ ?_⟩ h_loc_15676
      obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (exists_bounded_automorphy_factor_1 g)
      exact ⟨σ, fun v ↦ by rw [hr, hσ]; rfl⟩
  · set S := ⋃ v, affine_point_coordinates_1 W (e v)
    have hS : S.Finite := Set.finite_iUnion fun v ↦ finite_affine_point_coordinates W (e v)
    have h_loc_19559 : ∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x := by
      intro σ
      simp only [S, Set.mem_iUnion, forall_exists_index]
      rw [forall_comm]
      simp_rw [← galois_fixed_iff_coordinates_fixed]
      refine ⟨fun h v ↦ by simp [hr, h], fun h ↦ ?_⟩
      exact gl_eq_one_of_mul_vec_eq_self _ fun v ↦ he.1 ((hr σ v).symm.trans (h v))
    obtain ⟨L, hfd, h_loc_19729, exists_weighted_homogeneous_monic_relation, hL⟩ := exists_det_difference_representation F _ r S hS h_loc_19559
    have hbound := hC₂ F W p L hΔ hp h3 hfd h_loc_19729 (exists_weighted_homogeneous_monic_relation ▸ hG) fun σ hσ T hT ↦ by
      obtain ⟨v, rfl⟩ := he.2 T hT
      rw [hL] at hσ
      simp [hr, MonoidHom.mem_ker.mp hσ]
    have hh : 0 ≤ ht (jInv_1 W) := by unfold ht; positivity
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hpq : 1 / (p : ℝ) ≤ 2 / (p + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right hpq hh, le_max_right C₁ C₂]

end Corollaries_1
