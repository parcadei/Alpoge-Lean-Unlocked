module

public import P.ResidueObservableDecomposition_M36420

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.ResidueReduction
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem repr_nat_cast_mul (N : ℕ) (y : 𝓞 L) (j : D) : b.repr ((N : 𝓞 L) * y) j = (N : ℤ) * b.repr y j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem level_product_equiv_apply (G : IntegralBasisPrimeParameters b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (a : mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n)) (h : mem_of_coordinate_extension D M') :
    NumberFieldResidues_2.level_product_equiv G M' hM (a, h) =
      basis_coordinates_mod b (G.M 0) (exists_uniform_adjoint_residual_bound b a + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * exists_uniform_adjoint_residual_bound b h) := by
  funext j
  rw [NumberFieldResidues_2.level_product_equiv, FiniteResidueRings.zmod_pair_map_apply]
  have e : ((G.q₀ : ℕ) ^ G.n : 𝓞 L) = (((G.q₀ : ℕ) ^ G.n : ℕ) : 𝓞 L) := by push_cast; rfl
  simp only [basis_coordinates_mod, e, map_add, Finsupp.add_apply, repr_nat_cast_mul, repr_lift_apply]
  push_cast
  rfl

theorem level_product_equiv_symm_fst (G : IntegralBasisPrimeParameters b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (y : mem_of_coordinate_extension D (G.M 0)) (j : D) :
    ((NumberFieldResidues_2.level_product_equiv G M' hM).symm y).1 j =
      ZMod.castHom (hM ▸ dvd_mul_right _ _ : (G.q₀ : ℕ) ^ G.n ∣ G.M 0) _ (y j) := by
  set p := (NumberFieldResidues_2.level_product_equiv G M' hM).symm y
  have hy : y = NumberFieldResidues_2.level_product_equiv G M' hM p := (Equiv.apply_symm_apply _ y).symm
  rw [hy, NumberFieldResidues_2.level_product_equiv, FiniteResidueRings.zmod_pair_map_apply, map_natCast, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem exists_prime_power_dvd_statistic (G : IntegralBasisPrimeParameters b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    ∃ B : ℕ, (G.q₀ : ℕ) ^ G.n ∣ B ∧ G.loc_100 = (B : 𝓞 L) := by
  refine ⟨∑ k ∈ Finset.range G.n, G.s ^ k * (G.q₀ : ℕ) ^ (G.n - k), Finset.dvd_sum fun k hk => ?_, ?_⟩
  · have hk : k ≤ G.n := (Finset.mem_range.1 hk).le
    have h1 : (G.q₀ : ℕ) ^ k ∣ G.s ^ k := by
      rw [IntegralBasisPrimeParameters.s, ← pow_mul]
      exact Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left k (by have := G.one_le_exponent; omega))
    have h2 : (G.q₀ : ℕ) ^ G.n = (G.q₀ : ℕ) ^ k * (G.q₀ : ℕ) ^ (G.n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2]
    exact mul_dvd_mul_right h1 _
  · unfold IntegralBasisPrimeParameters.loc_100 IntegralBasisPrimeParameters.scaled_coordinate_measure
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hπ, Finset.prod_const, Nat.card_Ico]

theorem level_product_equiv_symm_top (G : IntegralBasisPrimeParameters b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M']
    [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : characteristic_locus) :
    ((NumberFieldResidues_2.level_product_equiv G M' hM).symm (NumberFieldResidues.top G j ω)).1 =
      ((NumberFieldResidues_2.level_product_equiv G M' hM).symm (NumberFieldResidues.top G 0 ω)).1 := by
  obtain ⟨B, hB, hbe⟩ := exists_prime_power_dvd_statistic G hπ
  have hS : (G.q₀ : ℕ) ^ G.n ∣ G.S :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left G.n (by have := G.one_le_exponent; omega))
  have key : ∀ i : ℕ, ∀ d : D, ((NumberFieldResidues_2.level_product_equiv G M' hM).symm (NumberFieldResidues.top G i ω)).1 d =
      ((b.repr (NumberFieldResidues.lam G ω) d : ℤ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
    intro i d
    rw [level_product_equiv_symm_fst]
    simp only [NumberFieldResidues.top, basis_coordinates_mod, map_intCast, hbe, map_add, Finsupp.add_apply, repr_nat_cast_mul]
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 hB, (ZMod.natCast_eq_zero_iff _ _).2 hS]
    ring
  funext d
  rw [key j d, key 0 d]

theorem binary_integral_basis_decomposition (G : IntegralBasisPrimeParameters b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    ∃ (g : ℕ → residue_coordinate_space) (E : characteristic_locus → mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n)) (H : Fin 2 → characteristic_locus → mem_of_coordinate_extension D M'),
      (∀ j < G.N, (∀ k < G.n, prime_power_lift_condition_reindex (g j) (G.X k) = fun ω => translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))) ∧
        prime_power_lift_condition_reindex (g j) G.Z = G.hypersurface_coefficient_family j) ∧
      siegel_uniformization_1 (fun ω => (E ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, thi_100 (fun ω => prime_power_lift_condition_reindex (g j.1) (fun ω => basis_coordinates_mod b (G.M 0) (G.exi_138 0 ω)) ω ≠
        basis_coordinates_mod b (G.M 0) (exists_uniform_adjoint_residual_bound b (E ω) + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * exists_uniform_adjoint_residual_bound b (H j ω))) ≤
        2 * G.n * Fintype.card D / G.u := by
  classical
  have hg : ∀ j : ℕ, ∃ g : residue_coordinate_space, j < G.N →
      (∀ k < G.n, prime_power_lift_condition_reindex g (G.X k) = fun ω => translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))) ∧
        prime_power_lift_condition_reindex g G.Z = G.hypersurface_coefficient_family j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := NumberFieldResidues.exists_subset_shift_of_norm_le G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  refine ⟨g, NumberFieldResidues_2.prime_power_coordinate_map G M' hM, fun j => NumberFieldResidues_2.reduced_coordinate_observable G M' hM j.1,
    fun j hj => hg j hj, NumberFieldResidues_2.residue_observable_decomposition G hπ hN hn M' hM, ?_⟩
  intro j
  have hj : j.1 < G.N := by rw [hN]; exact j.2
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  have hd : (1 : ℝ) ≤ Fintype.card D := by
    have : Nonempty D := b.index_nonempty
    exact_mod_cast Fintype.card_pos
  calc thi_100 (fun ω => prime_power_lift_condition_reindex (g j.1) (fun ω => basis_coordinates_mod b (G.M 0) (G.exi_138 0 ω)) ω ≠
        basis_coordinates_mod b (G.M 0) (exists_uniform_adjoint_residual_bound b (NumberFieldResidues_2.prime_power_coordinate_map G M' hM ω) +
          ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * exists_uniform_adjoint_residual_bound b (NumberFieldResidues_2.reduced_coordinate_observable G M' hM j.1 ω)))
      ≤ thi_100 (fun ω => ∃ k ∈ Finset.range G.n, exists_uniform_adjoint_residual_bound b (translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j.1 ω))) ≠
          exists_uniform_adjoint_residual_bound b (G.X k ω) + G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j.1 ω)) := by
        refine ResidueSums.event_functional_mono fun ω eva_108 => ?_
        by_contra hno
        push_neg at hno
        apply eva_108
        have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * exists_uniform_adjoint_residual_bound b (G.X k ((g j.1).1.symm ω)) =
            (G.s : 𝓞 L) ^ k * exists_uniform_adjoint_residual_bound b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j.1 ω) := by
          intro k hk
          have h1 : G.X k ((g j.1).1.symm ω) = translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j.1 ω)) :=
            congrFun ((hg j.1 hj).1 k (Finset.mem_range.1 hk)) ω
          rw [h1, hno k hk]
          ring
        have int_109 : G.Z ((g j.1).1.symm ω) = G.hypersurface_coefficient_family j.1 ω := congrFun (hg j.1 hj).2 ω
        have hsum : NumberFieldResidues.lam G ((g j.1).1.symm ω) + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.Z ((g j.1).1.symm ω)) =
            NumberFieldResidues.lam G ω + G.loc_100 * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j.1 ω) + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j.1 ω) := by
          unfold NumberFieldResidues.lam
          rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, int_109]
          unfold IntegralBasisPrimeParameters.loc_100
          rw [Finset.sum_mul]
        show basis_coordinates_mod b (G.M 0) (G.exi_138 0 ((g j.1).1.symm ω)) = _
        rw [NumberFieldResidues.lift_sum_identity G, basis_coordinates_mod_lift_1, hsum, ← level_product_equiv_apply G M' hM]
        have hp : (NumberFieldResidues_2.prime_power_coordinate_map G M' hM ω, NumberFieldResidues_2.reduced_coordinate_observable G M' hM j.1 ω) =
            (NumberFieldResidues_2.level_product_equiv G M' hM).symm (NumberFieldResidues.top G j.1 ω) :=
          Prod.ext (level_product_equiv_symm_top G hπ M' hM j.1 ω).symm rfl
        rw [hp, Equiv.apply_symm_apply]
        rfl
    _ ≤ ∑ k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
        (NumberFieldResidues.measure_finset_union_le_sum _ _).trans
          (Finset.sum_le_sum fun k hk => NumberFieldResidues.admissible_pair_error_le_inv G hj (Finset.mem_range.1 hk))
    _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * G.n * Fintype.card D / G.u := by
        rw [div_le_div_iff_of_pos_right hu]
        have : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
        nlinarith

end ExtendedRiemannHypothesis_1.ResidueReduction

end
