import P.PeriodUniformization_M31849
import P.EqOfCoefficientMapEq_M50669
import P.OneMatrixAction_M12715
import P.ExpMulExpNeg_M62028

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.MatrixAction
open Matrix L
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
section
variable {n : ℕ} {L : IntegralLieBracket n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g z : transform_compatible n R}
theorem map_matrix_ad (x : complex_coordinate_condition n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem map_matrix_mul_vec {a b : Type} [Fintype b] (g : Matrix a b R) (x : b → R) : f ∘ (g *ᵥ x) = g.map f *ᵥ (f ∘ x) :=
  funext fun i => f.map_mulVec g x i
theorem ad_apply_single (i : Fin n) : ad L R (Pi.single i 1) = (L.c i).map Int.cast := by simp [ad, Pi.single_apply, ite_smul]
theorem map_ad_intertwining (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (g.map f) := fun x => by
  have e : ∀ i, g.map f * matrix_to_derivation_polynomial L S (Pi.single i 1) = matrix_to_derivation_polynomial L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg (·.map f) (h (Pi.single i 1))
    simp only [Matrix.map_mul, map_matrix_ad, map_matrix_mul_vec] at this
    rwa [show f ∘ Pi.single i 1 = (Pi.single i 1 : complex_coordinate_condition n S) from funext fun k => by simp [Pi.single_apply]] at this
  rw [ad_eq_structure_matrix, ad_eq_structure_matrix, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem bounded_ratio_multiplier_of_joint_hypotheses (i : Function.Injective f) (h : SurjectiveParabolicLieEndomorphism L (g.map f)) : SurjectiveParabolicLieEndomorphism L g := fun x => map_injective i (by
  simp only [Matrix.map_mul, map_matrix_ad, map_matrix_mul_vec]; exact h _)
theorem commutes_ad_iff_commutes_generators : (∀ x, z * ad L R x = ad L R x * z) ↔ ∀ i, z * (L.c i).map Int.cast = (L.c i).map Int.cast * z :=
  ⟨fun h i => by rw [← ad_apply_single]; exact h _, fun h x => by
    simp only [ad, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]⟩
theorem period_growth_of_dual_coordinates (h : ∀ x, z * ad L R x = ad L R x * z) : ∀ x, z.map f * ad L S x = ad L S x * z.map f := commutes_ad_iff_commutes_generators.2 fun i => by
  rw [show (L.c i).map (Int.cast : ℤ → S) = ((L.c i).map Int.cast).map f from Matrix.ext fun _ _ => (map_intCast f _).symm,
    ← Matrix.map_mul, commutes_ad_iff_commutes_generators.1 h, Matrix.map_mul]
theorem ad_mul_vec_of_commute (h : ∀ x, z * ad L R x = ad L R x * z) (a : complex_coordinate_condition n R) : ad L R (z *ᵥ a) = z * ad L R a := exists_endomorphism_of_transcendence_basis fun u y => by
  rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← h y, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem transpose_form_eq_form_mul (h : ∀ x, z * ad L R x = ad L R x * z) : zᵀ * scaled_mul_mem_filtration L R = scaled_mul_mem_filtration L R * z := exists_endomorphism_of_transcendence_basis fun u y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ad_mul_vec_of_commute h, ad_mul_vec_of_commute h, h, mul_assoc]
end
section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K} {r s b : ℝ} {g k : GL (Fin n) K} {ι κ : Type}
theorem mem_weight_space_iff : g ∈ G L K ↔ SurjectiveParabolicLieEndomorphism L g.1 ∧ ∀ z ∈ exists_common_valuation_denominator L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨((Submonoid.mem_units_iff _ _).1 h.1).1, ((Submonoid.mem_units_iff _ _).1 h.2).1⟩, fun h =>
    ⟨(Submonoid.mem_units_iff _ _).2 ⟨h.1, h.1.exi_104 g.mul_inv⟩, (Submonoid.mem_units_iff _ _).2
      ⟨h.2, fun z a => Commute.units_inv_right (h.2 z a)⟩⟩⟩
theorem separating_level_coordinates_mono_1 {A : Matrix ι κ K} (a : SeparatingLevelCoordinates v r A) (h : r ≤ s) : SeparatingLevelCoordinates v s A := fun i j => (a i j).trans h
theorem separating_coordinates_neg {A : Matrix ι κ K} (a : SeparatingLevelCoordinates v r A) : SeparatingLevelCoordinates v r (-A) := fun i j => (v.ν.map_neg _).trans_le (a i j)
theorem separating_coordinates_of_mul [Finite κ] {A : transform_compatible n K} {X Y : Matrix (Fin n) κ K} (a : SeparatingLevelCoordinates v r (A - 1)) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : r < 1) (e : A * X = Y)
    (y : SeparatingLevelCoordinates v s Y) : SeparatingLevelCoordinates v s X := fun i j => by
  haveI : Nonempty (Fin n × κ) := ⟨(i, j)⟩
  obtain ⟨⟨p, q⟩, m⟩ := Finite.exists_max fun x : Fin n × κ => v.ν (X x.1 x.2)
  have o := v.ν.nonneg (X p q)
  have t : SeparatingLevelCoordinates v (max s (r * v.ν (X p q))) (Y + -((A - 1) * X)) := (separating_level_coordinates_mono_1 y le_sup_left).add
    (separating_coordinates_neg (separating_level_coordinates_mono_1 (a.mul (fun i j => m (i, j)) tendsto_inv_pow_at_top_zero o) le_sup_right))
  rw [Matrix.sub_mul, Matrix.one_mul, e, neg_sub, add_sub_cancel] at t
  exact (m (i, j)).trans ((le_max_iff.1 (t p q)).elim id fun c => le_trans (by nlinarith) ((v.ν.nonneg _).trans (y i j)))
theorem bounded_family_mem_group (h : k ∈ bounded_linear_family L v r) : k ∈ G L K := h.1
theorem normalized_inverse_of_mem (h : k ∈ bounded_linear_family L v r) : has_normalized_inverse_data v 1 k := ⟨((Submonoid.mem_units_iff _ _).1 h.2).1.1, ((Submonoid.mem_units_iff _ _).1 h.2).2.1⟩
theorem separating_coordinates_sub_one (h : k ∈ bounded_linear_family L v r) (tendsto_inv_pow_at_top_zero : 0 ≤ r) : SeparatingLevelCoordinates v r (k.1 - 1) :=
  separating_level_coordinates_mono_1 ((Submonoid.mem_units_iff _ _).1 h.2).1.2 (abs_of_nonneg tendsto_inv_pow_at_top_zero).le
theorem unit_bound_of_sub_one {A : transform_compatible n K} (p : SeparatingLevelCoordinates v r (A - 1)) (r1 : r ≤ 1) : SeparatingLevelCoordinates v 1 A := by simpa using (separating_level_coordinates_mono_1 p r1).add separating_identity
theorem mem_bounded_family_of_inverse_bound (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : r ≤ 1) (a : k ∈ G L K) (p : SeparatingLevelCoordinates v r (k.1 - 1)) (q : SeparatingLevelCoordinates v 1 k⁻¹.1) : k ∈ bounded_linear_family L v r :=
  ⟨a, (Submonoid.mem_units_iff _ _).2 ⟨⟨unit_bound_of_sub_one p r1, separating_level_coordinates_mono_1 p (le_abs_self r)⟩, q, by
    have := q.mul (separating_coordinates_neg p) one_pos.le tendsto_inv_pow_at_top_zero
    rw [neg_sub, mul_sub, mul_one, k.inv_mul, one_mul] at this
    exact separating_level_coordinates_mono_1 this (le_abs_self r)⟩⟩
theorem bounded_linear_family_mono (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h : r ≤ s) (s1 : s ≤ 1) : bounded_linear_family L v r ≤ bounded_linear_family L v s := fun _ a =>
  mem_bounded_family_of_inverse_bound (tendsto_inv_pow_at_top_zero.trans h) s1 (bounded_family_mem_group a) (separating_level_coordinates_mono_1 (separating_coordinates_sub_one a tendsto_inv_pow_at_top_zero) h) (normalized_inverse_of_mem a).2
theorem conjugate_mem_bounded_family (a : g ∈ G L K) (p : has_normalized_inverse_data v b g) (exi_122 : 0 ≤ b) (h : k ∈ bounded_linear_family L v r) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (e : b * r * b ≤ s) (s1 : s ≤ 1) :
    g⁻¹ * k * g ∈ bounded_linear_family L v s := by
  have t : ∀ k ∈ bounded_linear_family L v r, SeparatingLevelCoordinates v s ((g⁻¹ * k * g).1 - 1) := fun k h => by
    have := (p.2.mul (separating_coordinates_sub_one h tendsto_inv_pow_at_top_zero) exi_122 tendsto_inv_pow_at_top_zero).mul p.1 (mul_nonneg exi_122 tendsto_inv_pow_at_top_zero) exi_122
    rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
    exact separating_level_coordinates_mono_1 this e
  refine mem_bounded_family_of_inverse_bound (le_trans (by positivity) e) s1 (mul_mem (mul_mem (inv_mem a) (bounded_family_mem_group h)) a) (t k h) ?_
  rw [show (g⁻¹ * k * g)⁻¹ = g⁻¹ * k⁻¹ * g by group]
  exact unit_bound_of_sub_one (t _ (inv_mem h)) s1
theorem normalized_inverse_data_mul_2 (p : has_normalized_inverse_data v r g) (q : has_normalized_inverse_data v s k) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (s0 : 0 ≤ s) : has_normalized_inverse_data v (r * s) (g * k) :=
  ⟨p.1.mul q.1 tendsto_inv_pow_at_top_zero s0, mul_comm s r ▸ q.2.mul p.2 s0 tendsto_inv_pow_at_top_zero⟩
theorem arithmetic_action_invariant (p : has_normalized_inverse_data v r g) : has_normalized_inverse_data v r g⁻¹ := ⟨p.2, p.1⟩
variable [CharZero K]
theorem denominator_elements_commute {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {a c : transform_compatible n K} (p : a ∈ exists_common_valuation_denominator L K) (q : c ∈ exists_common_valuation_denominator L K) : a * c = c * a :=
  ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero blo_104).isUnit).mul_left_cancel (by
    rw [← transpose_form_eq_form_mul (z := a * c) fun x => by rw [mul_assoc, q, ← mul_assoc, p, mul_assoc], transpose_mul, mul_assoc, transpose_form_eq_form_mul p,
      ← mul_assoc, transpose_form_eq_form_mul q, mul_assoc])
theorem map_mem_generated_group {g : growth_subalgebra n} (h : g ∈ G L ℚ) : GeneralLinearGroup.map (Rat.castHom K) g ∈ G L K :=
  mem_weight_space_iff.2 ⟨map_ad_intertwining _ (mem_weight_space_iff.1 h).1, fun z a => Matrix.ext fun i j => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have u : ∀ (q : ℚ) x, φ (q * x) = q * φ x := fun q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
    have p : ∀ A : transform_compatible n ℚ, (A.map (Rat.castHom K) * z).map φ = A * z.map φ ∧ (z * A.map (Rat.castHom K)).map φ = z.map φ * A := fun A =>
      ⟨Matrix.ext fun i j => by simp [mul_apply, u], Matrix.ext fun i j => by simp [mul_apply, mul_comm (z _ _), mul_comm (φ _), u]⟩
    have := (mem_weight_space_iff.1 h).2 (z.map φ) fun x => by rw [← (p _).1, ← (p _).2, map_matrix_ad, a]
    rw [← (p _).1, ← (p _).2] at this
    rw [map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)⟩
end
theorem intertwine_matrix_combination {ι κ : Type} {l : ℕ} [Fact l.Prime] (c : ℚ) (B : Matrix ι κ ℤ) :
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖(c : ℚ_[l])‖ ((c • B.map Int.cast : Matrix ι κ ℚ).map (Rat.castHom _)) := fun i j => by
  change ‖((c * (B i j : ℚ) : ℚ) : ℚ_[l])‖ ≤ _
  rw [Rat.cast_mul, norm_mul, Rat.cast_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
theorem local_bounds_iff_integral_multiple {ι κ : Type} {A : Matrix ι κ ℚ} (c : ℚ) (c0 : c ≠ 0) {r : IntegralFieldRealization → ℝ} (e : ∀ l : IntegralFieldRealization, ‖(c : ℚ_[l])‖ = r l) :
    (∀ l : IntegralFieldRealization, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (r l) (A.map (Rat.castHom _))) ↔ ∃ B : Matrix ι κ ℤ, c • B.map Int.cast = A := by
  refine ⟨fun h => ⟨fun i j => (A i j / c).num, Matrix.ext fun i j => ?_⟩, fun ⟨B, h⟩ l => h ▸ e l ▸ intertwine_matrix_combination c B⟩
  have : (A i j / c).den = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a => a.coprime_iff_not_dvd.1
    (@den_coprime_of_mem_valuation_ring p ⟨a⟩ _ (by
      rw [Rat.cast_div, norm_div]; exact div_le_one_of_le₀ ((h ⟨p, a⟩ i j).trans_eq (e ⟨p, a⟩).symm) (norm_nonneg _)))
  change c * ((A i j / c).num : ℚ) = _
  rw [(Rat.den_eq_one_iff _).1 this, mul_div_cancel₀ _ c0]
section
variable {n : ℕ} {g : growth_subalgebra n} {M : ℕ}
theorem map_subst_of_constant_coeff_zero {K : Type} [Field K] [CharZero K] (A : transform_compatible n ℚ) : A.map (Rat.castHom K) - 1 = (A - 1).map (Rat.castHom K) := by
  have := (Rat.castHom K).mapMatrix.map_sub A 1
  rw [map_one] at this
  exact this.symm
theorem ideal_point_iff_norm_bounds (m : 0 < M) : (∀ l : IntegralFieldRealization, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖⁻¹ (admissible_polynomial_family_estimate l g)) ↔ polynomial_ideal_point_set_condition M g.1 := by
  have m0 : (M : ℚ) ≠ 0 := by positivity
  have t := fun A : transform_compatible n ℚ => local_bounds_iff_integral_multiple (A := A) (M : ℚ)⁻¹ (inv_ne_zero m0) (r := fun l => ‖(M : ℚ_[l])‖⁻¹) fun l => by simp
  simp only [inv_smul_eq_iff₀ m0] at t
  refine (forall_and.trans ((t g.1).and (t g⁻¹.1))).trans ?_
  rw [polynomial_ideal_point_set_condition, ← coe_units_inv]
  exact ⟨fun ⟨⟨A, a⟩, B, b⟩ => ⟨m, ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero, A, B, a, b⟩, fun ⟨_, _, A, B, a, b⟩ => ⟨⟨A, a⟩, B, b⟩⟩
theorem exists_level_of_growth_subalgebra (g : growth_subalgebra n) : ∃ N, polynomial_ideal_point_set_condition N g.1 := by
  have e : ∀ (z : transform_compatible n ℚ) (k : ℕ), multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le ((k : ℤ) • z.num) = ((k * z.den : ℕ) : ℚ) • z := fun z k => Matrix.ext fun i j => by
    have d : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [Matrix.smul_apply, ← z.num_div_den, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ d]
    exact (Int.cast_mul _ _).trans (by rw [Int.cast_natCast])
  exact ⟨_, Nat.pos_of_ne_zero (mul_ne_zero g.1⁻¹.den_ne_zero g.1.den_ne_zero), ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero,
    _, _, e _ _, mul_comm g.1.den _ ▸ e _ _⟩
theorem padic_deviation_bound {q l : ℕ} [Fact l.Prime] {α : transform_compatible n ℚ} (h : multivariate_polynomial_analytic_hypothesis.Eqv q M α 1) (c : l.Coprime q) :
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖ (α.map (Rat.castHom _) - 1) := by
  obtain ⟨j, A, e⟩ := h
  have q0 : (q : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by rintro h; simp [Nat.cast_eq_zero.1 h, (Fact.out : l.Prime).ne_one] at c)
  rw [map_subst_of_constant_coeff_zero, (eq_inv_smul_iff₀ q0).2 e, smul_smul]
  exact separating_level_coordinates_mono_1 (intertwine_matrix_combination _ A) (by simp [Padic.norm_natCast_eq_one_iff.2 c])
theorem rational_action_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (x : complex_coordinate_condition c ℝ) :
    aeval_eq_zero_iff_of_prime_relation (α * β) x = aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation β x) := (congrArg (· *ᵥ x) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec _ _ _).symm
theorem growth_one_apply (x : complex_coordinate_condition n ℝ) : aeval_eq_zero_iff_of_prime_relation 1 x = x := (congrArg (· *ᵥ x) trace_ratio_one).trans (one_mulVec x)
theorem lift_action_eq_arithmetic_action (γ : matrix_transformation_group n) (x : complex_coordinate_condition n ℝ) : aeval_eq_zero_iff_of_prime_relation (exists_factorial_unit_threshold_of_std γ).1 x = arithmeticAction_1 γ x := congrArg (· *ᵥ x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
end
variable {D : IsHypersurfacePresentation} {g : growth_subalgebra D.n} {M : ℕ}
theorem mem_group_of_padic_estimate (p : ℕ) [Fact p.Prime] (projection_eq_of_bracket_eq_zero : 3 ≤ p) (h : SurjectiveParabolicLieEndomorphism D.L g.1) (a : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra p) ‖(p : ℚ_[p])‖ ((admissible_polynomial_family_estimate p g).1 - 1)) : g ∈ G D.L ℚ := by
  have c : ∀ z, z ∈ Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ)) ↔ z ∈ exists_common_valuation_denominator D.L ℚ := fun z =>
    ⟨fun a x => (a _ ⟨x, rfl⟩).symm, fun a _ ⟨x, e⟩ => e ▸ (a x).symm⟩
  refine mem_weight_space_iff.2 ⟨h, fun z m => ((Units.mul_inv_eq_iff_eq_mul g).1 (eq_of_coefficient_map_eq (fun a p b q => denominator_elements_commute D.mem ((c a).1 p) ((c b).1 q))
    (fun z m o => ?_) (fun z m => (c _).2 fun x => ?_) projection_eq_of_bracket_eq_zero exists_int_eq_of_padic_integral (fun i j => ?_)
    (separating_coordinates_of_mul a (norm_nonneg _) Padic.norm_p_lt_one (admissible_polynomial_family_estimate p g).mul_inv separating_identity) z ((c z).2 m))).symm⟩
  · have u := period_growth_of_dual_coordinates (Rat.castHom ℝ) ((c z).1 m)
    have := trace_transpose_mul_pos_1 D.mem.2 (z := z.map (Rat.castHom ℝ)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, transpose_form_eq_form_mul u, mul_assoc, mul_assoc,
        ((Commute.one_right _).add_right ((Commute.pow_right (u _) 2).smul_right _)).eq])
      fun e => o (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j))
    rw [← Matrix.map_mul, show ((z * z).map (Rat.castHom ℝ)).trace = ((z * z).trace : ℚ) by simp [trace]] at this
    exact_mod_cast this
  · rw [← one_mulVec x, ← g.mul_inv, ← mulVec_mulVec, h.adjoint_matrix_eq g.mul_inv]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc z, (c z).1 m, mul_assoc]
  · have := a i j
    change ‖(((p : ℚ)⁻¹ * (g.1 - 1) i j : ℚ) : ℚ_[p])‖ ≤ 1
    rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ((congrArg norm (congrFun₂ (map_subst_of_constant_coeff_zero g.1) i j)).symm.trans_le this) (norm_nonneg _)
theorem domain_membership_implies_morphism (h : SurjectiveParabolicLieEndomorphism D.L g.1) {x} (a : x ∈ D.X) (b : aeval_eq_zero_iff_of_prime_relation g.1 x ∈ D.X) : D.Hom D g.1 := ⟨h, fun y c => by
  rw [IsHypersurfacePresentation.X, prime_quotient_substitution_relations, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (aeval_eq_zero_iff_of_prime_relation g.1) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn (F := homogeneous_system_of_integral_extension D.L) ⟨x, a, rfl⟩ (Set.image_subset_iff.2 fun z m =>
      (map_ad_intertwining (Rat.castHom ℝ) h).homogeneous_system_of_integral_extension (GeneralLinearGroup.map (Rat.castHom ℝ) g).mul_inv (connectedComponentIn_subset _ _ m)) ⟨y, c, rfl⟩⟩
theorem mem_rational_group_iff : g ∈ Q D ↔ g ∈ G D.L ℚ ∧ D.Hom D g.1 := and_congr_right' ⟨fun h => by
  have o : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨fun x => by simp, fun y a => (congrArg (· ∈ D.X) (growth_one_apply y)).mpr a⟩
  | mul a b _ _ p q => exact ⟨SurjectiveParabolicLieEndomorphism.mul p.1 q.1, fun y c => (congrArg (· ∈ D.X) (rational_action_mul a.1 b.1 y)).mpr (p.2 _ (q.2 y c))⟩
  | inv a _ p => exact domain_membership_implies_morphism (SurjectiveParabolicLieEndomorphism.exi_104 p.1 a.mul_inv) (p.2 _ o) ((congrArg (· ∈ D.X)
      ((rational_action_mul a⁻¹.1 a.1 _).symm.trans (by rw [a.inv_mul, growth_one_apply]))).mpr o), fun h => Subgroup.subset_closure h⟩
theorem action_mem_domain_1 (h : g ∈ Q D) {x} (a : x ∈ D.X) : aeval_eq_zero_iff_of_prime_relation g.1 x ∈ D.X := (mem_rational_group_iff.1 h).2.2 x a
theorem padic_image_mem_group (h : g ∈ Q D) (l : ℕ) [Fact l.Prime] : admissible_polynomial_family_estimate l g ∈ G D.L ℚ_[l] := map_mem_generated_group h.1
theorem mem_congruence_image_iff (m : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) :
    g ∈ (D.norm_kronecker_eq_mul M).map exists_factorial_unit_threshold_of_std ↔ g ∈ Q D ∧ ∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l g ∈ bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖ := by
  have t := fun A : transform_compatible D.n ℚ => local_bounds_iff_integral_multiple (A := A) M (by positivity) (r := fun l => ‖(M : ℚ_[l])‖) fun l => by simp
  have u := fun A : transform_compatible D.n ℚ => local_bounds_iff_integral_multiple (A := A) 1 one_ne_zero (r := fun _ => 1) fun l => by simp
  have w : ∀ γ : matrix_transformation_group D.n, ConjugatePeriodLattice M γ.1 1 ↔ ∀ l : IntegralFieldRealization, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖ ((admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std γ)).1 - 1) := fun γ => by
    refine Iff.trans ?_ ((t ((exists_factorial_unit_threshold_of_std γ).1 - 1)).symm.trans (forall_congr' fun l => by rw [← map_subst_of_constant_coeff_zero]; rfl))
    have e : ∀ i j, ((exists_factorial_unit_threshold_of_std γ).1 - 1) i j = ((γ.1 - 1) i j : ℤ) := fun i j => by
      simp only [Matrix.sub_apply, one_apply]; push_cast; rfl
    refine ⟨fun h => ?_, fun ⟨B, h⟩ i j => ⟨B i j, ?_⟩⟩
    · choose B h using h
      exact ⟨of B, Matrix.ext fun i j => by simp [e, h]⟩
    · exact_mod_cast (show (M : ℚ) * (B i j : ℚ) = _ from (congrFun₂ h i j).trans (e i j)).symm
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    obtain ⟨a, b⟩ := ((canonical_heights D M).1 γ).1 h
    have q : exists_factorial_unit_threshold_of_std γ ∈ Q D := mem_rational_group_iff.2 ⟨mem_group_of_padic_estimate 3 le_rfl (mul_ad_eq_ad_mul a) (separating_level_coordinates_mono_1 ((w γ).1 b ⟨3, Nat.prime_three⟩) (padic_norm_le_of_dvd_1 ad_cube_apply_eq_ad_apply)), ((canonical_heights D M).2 γ a).2.2⟩
    exact ⟨q, fun l => mem_bounded_family_of_inverse_bound (norm_nonneg _) (factorial_exp_bound_le_log_sum M) (padic_image_mem_group q l) ((w γ).1 b l) ((u (exists_factorial_unit_threshold_of_std γ⁻¹).1).2 ⟨_, one_smul _ _⟩ l)⟩
  · obtain ⟨A, p⟩ := (u g.1).1 fun l => (normalized_inverse_of_mem (b l)).1
    obtain ⟨B, q⟩ := (u g⁻¹.1).1 fun l => (normalized_inverse_of_mem (b l)).2
    rw [one_smul] at p q
    have e : A * B = 1 := map_injective (Int.cast_injective (α := ℚ)) ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ _ p q).trans (g.mul_inv.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)))
    obtain ⟨γ, rfl⟩ : ∃ γ, exists_factorial_unit_threshold_of_std γ = g := ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, Units.ext p⟩
    refine ⟨γ, Subgroup.subset_closure ⟨⟨bounded_ratio_multiplier_of_joint_hypotheses (Int.castRingHom ℚ) Int.cast_injective (mem_rational_group_iff.1 a).2.1, Set.Subset.antisymm
      (Set.image_subset_iff.2 fun y c => ?_) fun y c => ⟨_, action_mem_domain_1 (inv_mem a) c, ?_⟩⟩, (w γ).2 fun l => separating_coordinates_sub_one (b l) (norm_nonneg _)⟩, rfl⟩
    · exact (lift_action_eq_arithmetic_action γ y ▸ action_mem_domain_1 a c :)
    · rw [← lift_action_eq_arithmetic_action, ← rational_action_mul, Units.mul_inv, growth_one_apply]
theorem exists_rational_lift_of_congruence (p : ℕ) [Fact p.Prime] (projection_eq_of_bracket_eq_zero : 3 ≤ p) {q : ℕ} {α : transform_compatible D.n ℚ} (h : D.Hom D α) (c : p.Coprime q) (d : p ∣ M)
    (e : multivariate_polynomial_analytic_hypothesis.Eqv q M α 1) : ∃ g ∈ Q D, g.1 = α := by
  have a := separating_level_coordinates_mono_1 (padic_deviation_bound e c) (padic_norm_le_of_dvd_1 d)
  obtain ⟨g, rfl⟩ : IsUnit α := (isUnit_iff_isUnit_det _).2 <| Ne.isUnit fun o => by
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 o
    refine x0 (funext fun i => (Rat.cast_eq_zero (α := ℚ_[p])).1 (norm_le_zero_iff.1 (separating_coordinates_of_mul (X := fun i (_ : Unit) => (x i : ℚ_[p])) (Y := 0) a
      (norm_nonneg _) Padic.norm_p_lt_one (Matrix.ext fun i _ => ?_) (fun _ _ => (exists_homogeneous_polynomial_over_algebra p).ν.map_zero.le) i ())))
    exact ((Rat.castHom ℚ_[p]).map_mulVec α x i).symm.trans (by simp [hx])
  exact ⟨g, mem_rational_group_iff.2 ⟨mem_group_of_padic_estimate p projection_eq_of_bracket_eq_zero h.1 a, h⟩, rfl⟩
theorem prime_matrix_integrality : integral_field_condition := fun _ => ⟨fun g h => ⟨fun _ => map_mem_generated_group h, mem_rational_group_iff.trans ⟨fun a => ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _),
  rfl, a.2⟩, fun a => ⟨h, a.2.2⟩⟩, fun ⟨_, a, b⟩ => mem_rational_group_iff.2 ⟨h, domain_membership_implies_morphism (mem_weight_space_iff.1 h).1 a b⟩⟩, fun _ _ m => ⟨ideal_point_iff_norm_bounds m, mem_congruence_image_iff m⟩,
  fun _ _ h c => exists_rational_lift_of_congruence 3 le_rfl h c.symm dvd_rfl⟩
theorem not_countable_image_ball (h : valuative_differential_condition D) : E.UnitRatioConditions D := fun a p => by
  let U : RootCorootAxioms D.n := ⟨⟨⟨{a | ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0}, fun p q y c => by rw [perfect_field_map_add, mulVec_add, p y c, q y c, add_zero]⟩,
    fun y _ => by rw [show cartier_operator_of_perfect_field 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]⟩, fun c a p y d => by
      rw [show cartier_operator_of_perfect_field (c • a) = (c : ℝ) • cartier_operator_of_perfect_field a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, p y d, smul_zero]⟩
  refine (h.2 U fun x a p y c => ?_).elim (fun e => e.le p) fun e => absurd (eq_zero_of_ad_eq_zero D.mem (exists_endomorphism_of_transcendence_basis fun u x => ?_)) h.1
  · have := exists_binomial_sum_coefficients (ad D.L ℝ (cartier_operator_of_perfect_field x)) ((ad D.L ℝ (cartier_operator_of_perfect_field a)).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun t => by
      rw [← ad_smul_of_comm_ring]; exact (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (p _ (exp_ad_mem _ c)))
    replace this : ad D.L ℝ (ad D.L ℝ (cartier_operator_of_perfect_field x) *ᵥ y) *ᵥ cartier_operator_of_perfect_field a = 0 := (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 this)
    rwa [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, p y c, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec, real_ad_rat] at this
  · rw [ad_mem_of_mem_derivation_residue (W := ⊥) (U := ⊤) (fun x m => e.ge m _ (mem_connectedComponentIn D.mem)) x mem_derivation_residue_set_top, zero_mulVec]
abbrev CompactChartedSpace (D : IsHypersurfacePresentation) (M : ℕ) (l : ℕ) [Fact l.Prime] := bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖
section
variable {N l : ℕ} [Fact l.Prime] {g k : rational_transform_condition_1 D.n l}
theorem charted_space_antitone_of_dvd (h : M ∣ N) : CompactChartedSpace D N l ≤ CompactChartedSpace D M l := bounded_linear_family_mono (norm_nonneg _) (padic_norm_le_of_dvd_1 h) (factorial_exp_bound_le_log_sum M)
theorem conjugate_mem_compact_chart (n : 0 < N) (a : g ∈ G D.L ℚ_[l]) (p : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖(N : ℚ_[l])‖⁻¹ g) (h : k ∈ CompactChartedSpace D (M * N ^ 2) l) :
    g⁻¹ * k * g ∈ CompactChartedSpace D M l := conjugate_mem_bounded_family a p (by positivity) h (norm_nonneg _) (by
  have := (coordinate_bound_pos_and_attained (p := l) n).ne'
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; apply le_of_eq; field_simp) (factorial_exp_bound_le_log_sum M)
end
end finite_scale_index.finitary_prime_condition.MatrixAction
