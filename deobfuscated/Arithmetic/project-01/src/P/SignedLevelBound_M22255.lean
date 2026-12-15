import P.Core_M99115
import P.ComputablePermutedCoordinateMatrix_M69146
import P.RelationCoefficientEqPhasePow_M95027
import P.HomCongruenceOfTraceNondegenerate_M61532

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1

theorem signed_level_bound :
    degree_bound_compatible (fun g n => 4 * signed_level_realization g (n + 1)) fun g n M d => level_bound_2 g M (n + 1) * d := by
  refine fun g _ n => ⟨by unfold signed_level_realization rank_bound_1 matrix_dimension_bound_1; positivity, fun M hM hd => ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_succ] using logarithmic_linear_growth_bound n.succ_ne_zero
    (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)) ((dvd_mul_right _ _).trans hd)

private theorem computable_parameter_family {α : Type} [Primcodable α] {B : ℕ → ℕ → ℕ → ℕ} {g n M d : α → ℕ}
    (h : Computable fun x : ℕ × ℕ × ℕ => B x.1 x.2.1 x.2.2) (hg : Computable g) (hn : Computable n) (hM : Computable M)
    (hd : Computable d) : Computable fun x => B (g x) (M x) (n x + 1) * d x :=
  ind_102.val_166.mul (h.comp (hg.pair (hM.pair (Computable.succ.comp hn))) :) hd

theorem computable_four_mul_signed_level : Computable₂ fun g n => 4 * signed_level_realization g (n + 1) := by
  have h := computable_signed_level_realization
  generalize signed_level_realization = A at h
  exact ind_102.val_166.mul (.const 4) (h.comp .fst (Computable.succ.comp .snd))

theorem computable_scaled_successor_bound :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => level_bound_2 x.1 x.2.2.1 (x.2.1 + 1) * x.2.2.2 := by
  have h := computable_growth_constant
  generalize level_bound_2 = B at h
  have a := (@Computable.snd ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _)
  have k := computable_parameter_family h (@Computable.fst ℕ (ℕ × ℕ × ℕ) _ _)
    ((@Computable.fst ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _))
    ((@Computable.fst ℕ ℕ _ _).comp a) ((@Computable.snd ℕ ℕ _ _).comp a)
  exact k.of_eq fun _ => rfl

theorem polynomial_property_constant_four : polynomial_threshold_condition fun _ => 4 := by
  refine fun g hg => ⟨four_pos, fun M hM h₄ Ω h L _ _ i y hy => ?_⟩
  obtain ⟨k, hk, alg⟩ := abelian_height_bound_of_polynomial_bound g hg
  obtain ⟨K, _, _, _, z, rfl, rfl, -⟩ := exists_field_for_embedded_coordinates hM.ne' h₄ hk.ne' Ω h L i y hy
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.torsion_subgroup_reduction
  have N₀ : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_pos hM hk).ne'
  obtain ⟨F, _, _, _, j, w, e, c, hc⟩ := alg (M * k) (mul_pos hM hk) (dvd_mul_left _ _) z.Ω h K z.i
    (fun b => ζ ^ (∑ l, (b.1 l : ℕ) * (b.2 l : ℕ)) * z.y b) ⟨κ, funext fun b => by
      have e : EvenAutomorphicFunctionConditions z.Ω (field_range_le_of_ratios_generate b) = κ * z.i (z.y b) := congrFun hκ b
      rw [theta_value_factorization h.1, e, Pi.smul_apply, Function.comp, map_mul, map_pow, hζ, smul_eq_mul,
        mul_left_comm, ← zpow_natCast, ← ex_int_mul, complex_relation_coefficient]
      refine congrArg (fun t => κ * (ex t * z.i (z.y b))) ?_
      rw [Int.cast_natCast]
      simp only [dotProduct, complex_of_rooted_direction_system, field_range_le_of_ratios_generate, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      clear e
      generalize M * k = N at b N₀
      push_cast
      field_simp⟩
  let u (a : Fin M) : Fin (M * k) := ⟨a * k, Nat.mul_lt_mul_of_pos_right a.2 hk⟩
  have hu (b : FiniteRelationWitnesses (Fin g) M) : field_range_le_of_ratios_generate ((u ∘ b.1, u ∘ b.2) : FiniteRelationWitnesses (Fin g) (M * k)) = field_range_le_of_ratios_generate b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    ext l <;> simp [field_range_le_of_ratios_generate, u, mul_div_mul_right _ _ this]
  refine ⟨F, inferInstance, inferInstance, ((algebraMap K F).comp (algebraMap L K)).toAlgebra, j,
    fun f => w fun o => (u ∘ (f o).1, u ∘ (f o).2), by rw [← e]; rfl, c, funext fun f => Eq.trans ?_ (congrFun hc _)⟩
  simp only [siegel_divergence_bound h, complex_relation_coefficient, hu]

end NumberFieldEmbeddings_1
