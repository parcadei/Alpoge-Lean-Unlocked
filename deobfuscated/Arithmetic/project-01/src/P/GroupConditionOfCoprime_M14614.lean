import P.PairedBoundOfEightDvd_M46926
import P.ThetaTableReduction_M25865

namespace NumberFieldEmbeddings_1

open Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData int_106 finite_place_sum finite_place_sum.K

variable {L : Equ_100} [NumberField L] {e : Alg_100 →+* ℂ} {E : ℚ → Alg_100} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : Alg_100 →+* PadicAlgCl p} {a₀ : auxiliary_index_type (Fin g)}

omit [NumberField L] in
theorem padic_coefficient_condition.difference_mem_of_theta_approx (h : padic_coefficient_condition ι X.θ a₀) (t : p ≠ 3) {a a' : auxiliary_index_type (Fin g)} {N : ℕ} (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ NondegenerateAdjointRepresentation _) {κ : Alg_100} (k : ∀ b, ‖ι (exists_homogeneous_polynomial_over_algebra 9 E X.θ a b - κ * exists_homogeneous_polynomial_over_algebra 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ NondegenerateAdjointRepresentation _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := IntegralPolynomials_4.exists_alg_closed_valuation_extension ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (theta_character_norm_eq_one (period_matrix_intertwining_2 X.dyadic_quadratic_valuation_bound) s).le⟩
  let ϑ (c : auxiliary_index_type (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have affine_map_intertwines : EvenThetaCharacter 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    EvenThetaCharacter.matrix_bound_of_split_map (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.measure_estimate_of_continuous_graph.affine_map_intertwines 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : coefficient_order_condition 3 fun c => ρ (ϑ c) := fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : coefficient_degree_condition fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.dyadic_quadratic_valuation_bound.ex, ComplexArithmetic.K.ex]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : auxiliary_index_type (Fin g) → FiniteRelationWitnesses (Fin g) 9 → R,
      (∀ c b, exists_homogeneous_polynomial_over_algebra 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b, exists_homogeneous_polynomial_over_algebra 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (9 • c)) * ϑ (9 • c + exists_coordinate_slice_degree_lt_three b), fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [exists_homogeneous_polynomial_over_algebra, hθ (9 • c + exists_coordinate_slice_degree_lt_three b), mul_left_comm, MulMemClass.coe_mul]⟩
  have mab_100 (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : DualLieFrames.T.BihomogeneousAdditionLaw 3 (exists_homogeneous_polynomial_over_algebra 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) := DualLieFrames.T.substitution_addition_law affine_map_intertwines (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (mab_100 b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := DualLieFrames.T.PolynomialSpecialization_6.proportional_add_of_proportional_1 law (a := a) (a' := a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (mab_100 b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact DualLieFrames.T.index_mem_of_nsmul_mem affine_map_intertwines Nat.prime_three three supp prim (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem homogeneous_substitution_proportional {τ : compatible_group_actions L} (f : group_condition_of_coprime X.Φ τ (2 * 9 ^ 2)) {a a' : auxiliary_index_type (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : Alg_100, ∀ b, τ.1 (exists_homogeneous_polynomial_over_algebra 9 E X.θ a b) = c * exists_homogeneous_polynomial_over_algebra 9 E X.θ a' b := by
  have h := X.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, finite_index_system_data, u₃⟩ := subspace_action_sub_mem X.measure_estimate_of_continuous_graph τ (N := 2 * 9 ^ 2 * m) (by positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ NondegenerateAdjointRepresentation _ := adjoint_mem_of_dvd (dvd_mul_left _ _) hm
  have w := DualLieFrames.T.PolynomialSpecialization_6.even_theta_translation_formula h nine a' (QuotientAddGroup.eq_iff_sub_mem.1 ((finite_index_system_data a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := MonomialExpansion.smul_coordinate_mem nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_adjoint_correction h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation _ := adjoint_mem_of_dvd ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ NondegenerateAdjointRepresentation _ := smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.eve_101 _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (E (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) _)), ← y₃, ← h.add]
  congr 2
  simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_add, LinearMap.add_apply]
  linear_combination MonomialExpansion.witt_pairing_skew y (9 • U a)

theorem padic_coefficient_condition.group_condition_of_coprime (h : padic_coefficient_condition ι X.θ a₀) (t : p ≠ 3) {τ : compatible_group_actions L} (f : padic_automorphism_condition ι 1 τ.1) (fx : group_condition_of_coprime X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : group_condition_of_coprime X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := homogeneous_substitution_proportional fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2 (h.difference_mem_of_theta_approx t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  have := f (exists_homogeneous_polynomial_over_algebra 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, exists_homogeneous_polynomial_over_algebra, map_mul, norm_mul, theta_character_norm_eq_one (period_matrix_intertwining_2 X.dyadic_quadratic_valuation_bound), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul, map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem coprime_condition_mul_pow_three {τ : compatible_group_actions L} {A : ℕ} (hA : A ≠ 0) (h₁ : PlaneCurveParametrizationData.group_condition_of_coprime X.Φ τ A)
    (h₂ : ∀ j, PlaneCurveParametrizationData.group_condition_of_coprime X.Φ τ (3 ^ j)) (j : ℕ) : PlaneCurveParametrizationData.group_condition_of_coprime X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := DualLieFrames.T.UnivariateReduction.weighted_sum_on_count_fibre (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem exists_bounded_principal_multiple (t : p ≠ 3) (u : ∀ τ : compatible_group_actions L, padic_automorphism_condition ι 1 τ.1 → ∀ j, PlaneCurveParametrizationData.group_condition_of_coprime X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ NondegenerateAdjointRepresentation _ ∧ padic_coefficient_condition ι X.θ a₀ := by
  obtain ⟨a₀, z₀, homogeneous_relation_matrix⟩ := (even_theta_character_map (X.measure_estimate_of_continuous_graph.affine_map_intertwines 3 (by decide)) ι).ultrametric_theta_torsion_criterion (by decide)
    (padic_norm_nat_eq_one fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (polynomial_subspace_of_embedding X.dyadic_quadratic_valuation_bound.sg (by decide) e X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := coprime_action_of_torsion_compatibility X.measure_estimate_of_continuous_graph (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := IntegralPolynomials_4.scaled_ball_mean_le_integral ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := Int_102.base_intermediate_field K p ι (X.θ a) fun σ hσ =>
        theta_fixed_of_multiple X.measure_estimate_of_continuous_graph (g := exists_residue_specialization le σ) (m := N * 3 ^ j) (by positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact coprime_condition_mul_pow_three (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (homogeneous_relation_matrix 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end NumberFieldEmbeddings_1
