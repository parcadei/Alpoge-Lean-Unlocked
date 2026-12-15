import P.RelationCoefficientEqPhasePow_M95027
import P.ArithmeticBoundOfEven_M76969

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 Module MvPolynomial IntermediateField

open private sized_polynomial_coordinate_bound from P.SizedPolynomialCoordinateBound_M68857

variable {g M : ℕ}

theorem polynomial_bound_of_four_dvd_level (hM : 0 < M) (h₄ : 4 ∣ M) : theta_degree_condition_2 g M hM (ran_100 g M) := by
  intro Ω h_mem_2487 L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a top free
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := exists_field_for_embedded_coordinates hM.ne' h₄ hk Ω h_mem_2487 L i y hy
  have := period_relation_ideal_prime_1 (M := M) z.i h_mem_2487
  obtain ⟨K', _, _, π, ker⟩ := sized_polynomial_coordinate_bound (L := L') (period_relation_ideal L' z.i z.Ω M)
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := .of_algebraMap_eq' rfl
  let o : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨φ, hφ⟩ := exists_adjoin_map_of_ker_eq ρ ((π.restrictScalars L).comp (mapAlgHom (Algebra.ofId L L')))
    (hρ.trans (Ideal.ext fun G => by
      rw [RingHom.mem_ker (f := AlgHom.comp _ _), AlgHom.comp_apply, AlgHom.restrictScalars_apply, ker,
        period_relation_ideal, period_relation_ideal, RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom,
        mapAlgHom_apply, eval₂_map]
      rfl)) o
  have ρ₀ : ρ (X o) ≠ 0 := fun e => variable_not_mem_period_relation_ideal _ h_mem_2487 o (hρ.le e)
  have π₀ : π (X o) ≠ 0 := mt (ker _).1 (variable_not_mem_period_relation_ideal _ h_mem_2487 o)
  let _ : Algebra (evaluation_field hM ρ) K' := φ.toAlgebra
  have : IsScalarTower L (evaluation_field hM ρ) K' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  refine (finite_extension_tower_bound (L := L) (L' := L') (K' := K') (t := t) (o := o)
    (x := fun c => (⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ : evaluation_field hM ρ)) ?_ (Subtype.ext (div_self ρ₀)) ?_
    L'' K'' (u := fun j => specialized_rank_value hM ρ (a j)) (fun _ => rfl) top free).imp_right fun h => h.trans ?_
  · refine lift_injective _ ?_
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · obtain ⟨κ, s, hs, span, ind⟩ := exists_linearIndependent' L' fun f : Fin ((g + 1) * t) → Der_100 g M =>
      ∏ j, algebraMap (evaluation_field hM ρ) K' ⟨_, subset_adjoin _ _ ⟨f j, rfl⟩⟩
    let _ := Fintype.ofInjective s hs
    rw [← span, finrank_span_eq_card ind]
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (Nat.pow_lt_pow_left t.lt_succ_self g.succ_ne_zero)
    obtain ⟨c, c₀, hc⟩ := hom_102 z hM.ne' (even_iff_two_dvd.2 (.trans (by decide) h₄)) hk
      (G := fun b => ∏ j, X (s b j)) (fun b => by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X L' (s b j))
      (h.trans_eq' (by rw [mul_right_comm, mul_pow, ← ht, pow_succ']))
    refine c₀ (funext (Fintype.linearIndependent_iff.1 ind c ?_))
    have e := congrArg (· / π (X o) ^ ((g + 1) * t)) ((ker _).2 hc)
    simp only [map_sum, map_smul, map_prod, zero_div, Finset.sum_div, smul_div_assoc] at e
    refine .trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_) e
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => (hφ _).trans (by simp)
  · rw [ran_100, ← ht, show Fintype.card (Der_100 g M) = M ^ (2 * g) by simp [two_mul, pow_add]]
    exact Nat.mul_le_mul_right _ d

theorem computable_binary_function : Computable₂ ran_100 := by
  have level : Computable fun x : ℕ × ℕ => dimension_size_bound x.1 x.2 := by
    unfold dimension_size_bound
    fun_prop
  have base : Computable fun x : ℕ × ℕ => ((x.1 + 1) * x.2 ^ 2) ^ x.1 := by fun_prop
  have card : Computable fun x : ℕ × ℕ => x.2 ^ (2 * x.1) := by fun_prop
  have index := Computable.fst.pair (ind_102.val_166.mul Computable.snd (ind_102.val_166.mul (ind_102.val_166.resolution_step_of_smooth Computable.fst) base))
  have power := ind_102.val_166.pow base card
  have product := ind_102.val_166.mul (ind_102.val_166.comp level index) power
  exact product

end NumberFieldEmbeddings_1
