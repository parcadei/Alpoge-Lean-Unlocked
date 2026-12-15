module
public import P.WeightedIncidenceOperator_M91876
public import P.ImageTopEqPower_M85652
public import P.OpLeftInverse_M44294
import P.RelTriangle_M51352
import P.MapAddLeSup_M69789

@[expose] public section

noncomputable section
open scoped ENNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

theorem model_level_integral_nonneg_1 (𝔟 : SaturatedSiegelFamilyData M) (s : O) (E : ℝ) : 0 ≤ B.model_level_integral 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem model_level_integral_le (𝔟 : SaturatedSiegelFamilyData M) (s : O) {E : ℝ} (hE : 0 ≤ E) : B.model_level_integral 𝔟 s E ≤ E * 𝔟.exi_111 := by
  set T := B.T
  set I := B.disjoint_average_norm_dist_bounds (𝔟.exi_113 (algebraMap O 𝔽 s, 1))
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.prime_congruence_1 (𝔟.exi_113 (algebraMap O 𝔽 s, 1))
  have hrk : T.exi_111 I = 𝔟.exi_111 := by rw [hpure.2, SaturatedSiegelFamilyData.fiber_rank_eq 𝔟 hp]
  have h_mem_156 : T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic E I) = ENNReal.ofReal (E * 𝔟.exi_111) := by
    have h := PolynomialMatrixMethods.principal_basis_power_measure (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.ree_100 bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      (B.frobenius_descent_of_stable (binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds (𝔟.b e)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I (B.frobenius_descent_of_stable (binary_monomial_row (s, 1) 0) (B.disjoint_average_norm_dist_bounds (𝔟.b 0)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic E I) ≤ T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic E I) :=
    MatrixSubspaces_1.rel_antitone_right_1 _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.exi_111 := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic E I)).toReal := ENNReal.toReal_mono (by rw [h_mem_156]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.exi_111 := by rw [h_mem_156, ENNReal.toReal_ofReal hnn]

theorem model_level_integral_const_top (s : O) (E : ℝ) : B.model_level_integral (SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (B.model_level_integral_nonneg_1 _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      (B.T.rel (B.disjoint_average_norm_dist_bounds ((SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)).exi_113 (algebraMap O 𝔽 s, 1)))
        (B.frobenius_descent_of_stable (binary_monomial_row (s, 1) e) (B.disjoint_average_norm_dist_bounds ((SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)).b e)) ⊔
          B.T.exists_uniform_valuation_bound_of_is_algebraic E (B.disjoint_average_norm_dist_bounds ((SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)).exi_113 (algebraMap O 𝔽 s, 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  rw [SaturatedSiegelFamilyData.const_fiber, SaturatedSiegelFamilyData.const_top_apply]
  set t : Matrix Unit (Fin 1) O := binary_monomial_row (s, 1) 1 with ht
  set r : Matrix (Fin 1) Unit O := Matrix.of fun _ _ => 1 with hr
  have trace_bound_of_entry_bounds : t * r = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [ht, hr, binary_monomial_row]
  have hmono : ∀ {X Y : B.T.Sub (Fin 1)}, X ≤ Y → B.frobenius_descent_of_stable t X ≤ B.frobenius_descent_of_stable t Y := fun h =>
    (B.iso Unit).monotone (int_102.Sub.map_monomial_1 _ ((B.iso (Fin 1)).symm.monotone h))
  have hr' : B.frobenius_descent_of_stable r (B.disjoint_average_norm_dist_bounds (⊤ : M.Sub Unit)) ≤ B.disjoint_average_norm_dist_bounds (⊤ : M.Sub (Fin 1)) :=
    le_trans (B.local_subspace_map r ⊤) (B.disjoint_average_norm_dist_bounds.monotone le_top)
  have hle : B.disjoint_average_norm_dist_bounds (⊤ : M.Sub Unit) ≤ B.frobenius_descent_of_stable t (B.disjoint_average_norm_dist_bounds (⊤ : M.Sub (Fin 1))) := by
    calc B.disjoint_average_norm_dist_bounds (⊤ : M.Sub Unit) = B.frobenius_descent_of_stable (t * r) (B.disjoint_average_norm_dist_bounds (⊤ : M.Sub Unit)) := by rw [trace_bound_of_entry_bounds, B.matrix_op_one]
      _ = B.frobenius_descent_of_stable t (B.frobenius_descent_of_stable r (B.disjoint_average_norm_dist_bounds (⊤ : M.Sub Unit))) := (B.op_left_inverse t r _).symm
      _ ≤ B.frobenius_descent_of_stable t (B.disjoint_average_norm_dist_bounds (⊤ : M.Sub (Fin 1))) := hmono hr'
  rw [B.T.ree_100 (le_sup_of_le_left hle)]
  simp

theorem model_level_integral_const_bot (s : O) (E : ℝ) : B.model_level_integral (SaturatedSiegelFamilyData.const (⊥ : M.Sub Unit)) s E = 0 := by
  unfold model_level_integral
  simp only [SaturatedSiegelFamilyData.const_fiber, B.local_image_bot]
  simp [B.T.ree_100 bot_le]

end PrimeIdealModel
end com_125.Field
