import P.BihomogeneousAtlasHypotheses_M32477
import P.IsIntegralOfPrimeLocalTests_M36018
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
open MvPolynomial SmoothHypersurfaces_1.ValuedSubfield
attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem finite_field_set_of_valuation : BihomogeneousAtlasHypotheses → finite_polynomial_stabilizer_of_cone_transform → mapped_matrix_eq_smul_of_quotient_pow_eq_one → finite_projective_orbit_descent := by
  intro o sf is s N n d a b K Ω _ _ _ _ _ T F₀ a0 cont_diff_at_smul_fderiv_apply f₀
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have scaled_det_eq_of_mem_span := fun F => (o.matrix_action_on_polynomial s N Ω F).2.1
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have exists_uniform_adjoint_residual_bound : ∀ g h : GL (Fin N) Ω, matrix_action_on_polynomial g.val E = matrix_action_on_polynomial h.val E → matrix_action_on_polynomial (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← scaled_det_eq_of_mem_span, e, scaled_det_eq_of_mem_span, Units.mul_inv, (o.matrix_action_on_polynomial s N Ω E).1]
  let A : Subgroup (GL (Fin N) Ω) := .ofDiv {g | matrix_action_on_polynomial g.val E = E} ⟨1, (o.matrix_action_on_polynomial s N Ω E).1⟩ fun g a h b => exists_uniform_adjoint_residual_bound g h (Eq.trans a (Eq.symm b))
  have : Finite A := sf s N n d a b Ω E (by rw [hE]; exact ((o.finite_field_condition_2 s N n d a b K F₀).2 Ω _).2 f₀.1)
  obtain ⟨S, hS⟩ : ∃ S : Set (matrix_coordinate_polynomial s N K), ∀ F, F ∈ S ↔ matrix_polynomial_grid_condition n d a b T F ∧ ∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = matrix_action_on_polynomial g.val (map (algebraMap K Ω) F₀) :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  choose! g hg using fun F m => ((hS F).1 m).2
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : matrix_coordinate_polynomial s N K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ S, ∀ σ : Ω ≃ₐ[K] Ω, exists_map_of_cone_preserving σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => exists_uniform_adjoint_residual_bound _ _ (by
    have := ((o.matrix_action_on_polynomial s N Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := cont_diff_at_smul_fderiv_apply Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (T.finite_toSet.insert _)
  obtain ⟨t, l, f, q⟩ := polynomial_continuity_condition_17.fin S g c M fun F m i j i' j' => hM _ (polynomial_continuity_condition_17.finrank_adjoin_le_card_of_galois_labels (c F m) i j i' j') fun O p σ I => by
    have u := (O.valuation_le_one_iff _).2 (p _ (Set.mem_insert _ _))
    rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')))] at u
    obtain ⟨ζ, e⟩ := is s N n d a b K Ω T F₀ F (g F) O σ (Nat.card A) a0 f₀ ((hS F).1 m).1 (hg F m) (fun t v => p t (Set.mem_insert_of_mem _ v)) I
      (((O.valuation_le_one_iff _).2 (natCast_mem O _)).antisymm u) ((Units.val_pow_eq_pow_val (exists_map_of_cone_preserving σ (g F) * (g F)⁻¹) _).symm.trans
        (congrArg Units.val (show (exists_map_of_cone_preserving σ (g F) * (g F)⁻¹) ^ Nat.card A = 1 from congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, c F m σ⟩ : A))))))
    exact polynomial_continuity_condition_17.exists_intermediate_field_with_indep_generators e i j i' j'
  refine ⟨f.toFinset, fun F f₁ h₁ => ?_⟩
  have m := (hS F).2 ⟨f₁, h₁⟩
  obtain ⟨F₁, m₁, γ, μ, e⟩ := q F m
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, -, -, mul_106⟩ := (o.matrix_action_on_polynomial s N K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)
  have k : map (algebraMap K Ω) F = C (μ ^ ((s + 1) * d)) * map (algebraMap K Ω) (matrix_action_on_polynomial γ.val F₁) := by
    rw [shifted_commutator_sandwich_eq_zero, ← ((o.matrix_action_on_polynomial s N Ω _).2.2.2.1 d (mul_106 d ((hS F₁).1 (l m₁)).1.1.multiadditive_extension)).2.1, hg F m, hg F₁ (l m₁), scaled_det_eq_of_mem_span, e]
  obtain ⟨α, α0⟩ := exists_coeff_ne_zero f₁.1.ne
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := congrArg (fun P : matrix_coordinate_polynomial s N Ω => P.coeff α) k
  simp only [coeff_C_mul, coeff_map] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have n0 := right_ne_zero_of_mul (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm.trans_ne ((map_ne_zero _).2 α0))
  rw [← (div_eq_iff n0).2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← map_div₀, ← map_C, ← map_mul] at k
  obtain ⟨u, map_partial_sum⟩ : ∃ u : Kˣ, F = C (u : K) * matrix_action_on_polynomial γ.val F₁ := ⟨.mk0 _ (div_ne_zero α0 ((map_ne_zero _).1 n0)), map_injective _ (algebraMap K Ω).injective k⟩
  refine ⟨u⁻¹, γ⁻¹, ?_⟩
  rw [map_partial_sum, (o.matrix_action_on_polynomial s N K _).2.2.1, (o.matrix_action_on_polynomial s N K F₁).2.1, Units.mul_inv, (o.matrix_action_on_polynomial s N K F₁).1, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact f.mem_toFinset.2 m₁

end ProjectiveVarieties_1.D
