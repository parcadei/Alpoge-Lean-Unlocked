module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.MulPowLeOfMulLe_M16000

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1 Module
open w_arith.V.weighted_order_bound (rational_place_norm)
open Fintype (card)
open scoped Pointwise

variable {γ σ : Type} {s r : ℕ}

private theorem map_eval_nested_polynomial {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (eval_polynomial_mv_polynomial c x Θ W) = eval_polynomial_mv_polynomial (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [eval_polynomial_mv_polynomial, eval_polynomial_mv_polynomial, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [eval_nested_mv_polynomial]
  · cases i <;> simp [eval_nested_mv_polynomial]

private theorem fiber_sum_eq_linear_combination [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z f = ∑ k, z k * 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ (Pi.single k 1) f := by
  classical
  simp only [MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem evaluation_eq_sum_single [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ z l = ∑ k, z k * 𝒮.extended_substitution c t ϑ (Pi.single k 1) l := by
  simp only [MonicPolynomialSystem.extended_substitution, fiber_sum_eq_linear_combination 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem map_extended_substitution [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.extended_substitution c t ϑ z l) = 𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [MonicPolynomialSystem.extended_substitution, MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, map_div₀, map_sub, map_mul, map_sum, map_eval_nested_polynomial]

private theorem map_generator_bound {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.exists_geometric_bound_of_generators c t ϑ l) = 𝒮.exists_geometric_bound_of_generators (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, map_div₀, map_eval_nested_polynomial]

private theorem regular_map {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular_1 c t ϑ) : 𝒮.Regular_1 (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← map_eval_nested_polynomial, h1, map_zero]
  · rw [← map_eval_nested_polynomial]; exact (map_ne_zero φ).2 h2
  · rw [← map_generator_bound]; exact (map_ne_zero φ).2 (h3 l)


private theorem ring_hom_comp_single_one [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

private theorem extended_substitution_expand [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.extended_substitution c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.extended_substitution c t ϑ (Pi.single (.inr j) 1) l := by
  rw [evaluation_eq_sum_single, Fintype.sum_sum_type]
  rfl

private theorem scaled_minor_formula [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (I : Fin s → σ ⊕ Fin r) :
    𝒮.row_100 c t ϑ I = (Matrix.of fun j i => 𝒮.extended_substitution c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold MonicPolynomialSystem.row_100
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, extended_substitution_expand]
  simp [Pi.single_apply]

private theorem extended_substitution_single [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.extended_substitution c t ϑ (Pi.single k 1) l) := by
  rw [map_extended_substitution, ring_hom_comp_single_one]

private theorem map_aeval_int {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem extended_substitution_apply [Fintype γ] [DecidableEq γ] {E : Type} [Field E] [NumberField E] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (x : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (fun k => K * Algebra.trace ℚ E (ω * x k)) l = K * Algebra.trace ℚ E
      (ω * 𝒮.extended_substitution (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) x l) := by
  rw [evaluation_eq_sum_single, evaluation_eq_sum_single (z := x)]
  simp_rw [extended_substitution_single]
  rw [dedekind_extension_property.trace_mul_sum_algebra_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem trace_monic_system_relation [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {E : Type} [Field E] [NumberField E] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (u : γ → E)
    (h : 𝒮.integral_parameter_condition ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) u) :
    𝒮.integral_parameter_condition ρ c t ϑ (fun k => K * Algebra.trace ℚ E (ω * u k)) := by
  intro i
  have e1 : ∀ l, 𝒮.extended_substitution c t ϑ (Sum.elim (fun k => K * Algebra.trace ℚ E (ω * u k)) 0) l = K *
      Algebra.trace ℚ E (ω * 𝒮.extended_substitution (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ)
        (Sum.elim u 0) l) := by
    intro l
    rw [← extended_substitution_apply]
    congr 1
    funext k
    cases k <;> simp
  simp_rw [e1]
  rw [← mul_zero (K : ℚ), ← map_zero (Algebra.trace ℚ E), ← mul_zero ω, ← h i, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.exists_geometric_bound_of_generators (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) = algebraMap ℚ E ∘ 𝒮.exists_geometric_bound_of_generators c t ϑ :=
    funext fun l => (map_generator_bound _ _ _ _ _ l).symm
  rw [hc, ← map_aeval_int, Function.comp_apply,
    show ω * (algebraMap ℚ E (aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (pderiv l (ρ i))) * (algebraMap ℚ E (𝒮.exists_geometric_bound_of_generators c t ϑ l) *
      𝒮.extended_substitution (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l)) =
      (aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (pderiv l (ρ i)) * 𝒮.exists_geometric_bound_of_generators c t ϑ l) • (ω *
      𝒮.extended_substitution (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l) by
      rw [Algebra.smul_def, map_mul]; ring, map_smul, smul_eq_mul]
  ring

private theorem derivation_coefficient_det_map [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.row_100 (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.row_100 c t ϑ I) := by
  rw [scaled_minor_formula, scaled_minor_formula, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, extended_substitution_single]

private theorem is_integral_nat_cast_over_int {E : Type} [Field E] (m : ℕ) : IsIntegral ℤ (m : E) := by
  have : IsIntegral ℤ (algebraMap ℤ E (m : ℤ)) := isIntegral_algebraMap
  simpa using this

private theorem height_le_of_log_house (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

theorem number_field_finset_condition_3 : integral_basis_condition_2 := by
  intro γ σ E _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ h_loc_18741 hW hd hy hN h1 hyh hz hq
  classical
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast exists_normalized_moment_derivative.trans hd
  set R : ℝ := Real.exp (N * h) with h_loc_18331
  have hlo_162 : (N : ℝ) ≤ N * h := by nlinarith
  have h_le_389 : 2 ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hR1 : 1 ≤ R := by linarith
  have h_loc_19003 : (N : ℝ) ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := by
    intro x hx
    rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
    apply Real.exp_le_exp.2
    have hx' := hyh x hx
    rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx'
    have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
    linarith
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (dedekind_extension_property.norm_embedding_le_mul_height_one x τ).trans (hmul x hx)
  choose mem_succ_of_bounded_iteration h_le_8679 h_arg_3084 h_arg_6192 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D₀ : ℕ := ∏ x ∈ y, mem_succ_of_bounded_iteration x with h_arg_6491
  have h_mem_1074 : ∀ x ∈ y, IsIntegral ℤ ((D₀ : E) * x) := by
    intro x hx
    rw [h_arg_6491, ← Finset.mul_prod_erase y mem_succ_of_bounded_iteration hx, Nat.cast_mul, mul_comm (mem_succ_of_bounded_iteration x : E), mul_assoc]
    exact (is_integral_nat_cast_over_int _).mul (h_arg_6192 x)
  have h_loc_3109 : (D₀ : ℝ) ≤ R ^ N := by
    rw [h_arg_6491, Nat.cast_prod]
    calc ∏ x ∈ y, (mem_succ_of_bounded_iteration x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (h_arg_3084 x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  set Y : Set E := (y : Set E)
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, h_loc_2026, hj⟩ := dedekind_extension_property.exists_stable_submodule_power M (Submodule.subset_span (Set.mem_insert _ _))
  have h_le_4657 : j ≤ N := h_loc_2026.trans hd
  set F := M ^ j with h_loc_13165
  have h_le_5627 : F * M ≤ F := by rw [h_loc_13165, ← pow_succ, hj]
  have h_mem_1663 : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    dedekind_extension_property.mul_pow_le_of_mul_le h_le_5627 j (Submodule.mul_mem_mul ha hb)
  have h_loc_18094 : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have definable_irreducible_chart_criterion : ∀ x ∈ y, x ∈ F := fun x hx => by
    simpa using h_le_5627 (Submodule.mul_mem_mul h_loc_18094 (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => h_mem_1663 _ ha _ hb
        one_mem' := h_loc_18094
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a h_loc_18094 }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, h_loc_854, hrec⟩ := dedekind_extension_property.exists_finite_orbit_expansion F _ (Submodule.span_pow _ j).symm hinv
  have h_loc_11495 : ∀ i, (∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω i) := by
    intro i
    obtain ⟨h_loc_21736, h2'⟩ := dedekind_extension_property.embedding_bound_and_integrality_of_power Y D₀ hR1 (fun x hx => ⟨hconj x hx, h_mem_1074 x hx⟩) j (ω i) (h_loc_854 i)
    refine ⟨fun τ => (h_loc_21736 τ).trans (pow_le_pow_right₀ hR1 h_le_4657), ?_⟩
    rw [show (D₀ : E) ^ N * ω i = (D₀ : E) ^ (N - j) * ((D₀ : E) ^ j * ω i) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_le_4657]]
    exact ((is_integral_nat_cast_over_int D₀).pow _).mul h2'
  set φ : ℚ →+* E := algebraMap ℚ E with hφ
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have h_mem_2410 : ∀ b, z b ∈ Submodule.span E (Set.range U) := by
    intro b
    have e : z b = ∑ i, β i • U (i, b) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (definable_irreducible_chart_criterion _ (hz b k))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, b), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.extended_substitution (φ ∘ c) t₀ h_loc_18741 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.extended_substitution (φ ∘ c) t₀ h_loc_18741 (Pi.single (.inr j) 1) (.inl i)
  have commuting_matrix_polynomial_relation : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.extended_substitution (φ ∘ c) t₀ h_loc_18741 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [extended_substitution_expand]
    rfl
  obtain ⟨e, he⟩ := dedekind_extension_property.matrix_span_of_local_relations A T U z h_mem_2410 fun v => by
    obtain ⟨integer_constraint_entry, y', wed_100⟩ := hW.2.2.1 v
    exact ⟨integer_constraint_entry, y', funext fun i => by rw [wed_100 i, commuting_matrix_polynomial_relation, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun b => (e b).elim 0 fun p => ω p.1
  let b' : Fin (card σ) → Fin (card σ) := fun b => (e b).elim b fun p => p.2
  have h_mem_1269 : ∀ b, (e b).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' b * z (b' b) k)) := by
    intro b
    simp only [U, ω', b']
    cases e b <;> funext k <;> simp
  have h_loc_1716 : ∀ b, (∀ τ : E →+* ℂ, ‖τ (ω' b)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω' b) := by
    intro b
    cases hb : e b with
    | none => simp [ω', hb, isIntegral_zero, pow_nonneg (zero_le_one.trans hR1)]
    | some p => simpa [ω', hb] using h_loc_11495 p.1
  set K : ℕ := D₀ ^ (N + 1) with hK
  have h_loc_5254 : (K : ℝ) ≤ R ^ (N * (N + 1)) := by
    rw [hK, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_3109 _
  have hint : ∀ b k, ∃ m : ℤ, (m : ℚ) = K * Algebra.trace ℚ E (ω' b * z (b' b) k) := by
    intro b k
    obtain ⟨m, hm⟩ := dedekind_extension_property.exists_int_cast_eq_trace ((h_loc_1716 b).2.mul (h_mem_1074 _ (hz _ k)))
    refine ⟨m, ?_⟩
    rw [hm, show (D₀ : E) ^ N * ω' b * ((D₀ : E) * z (b' b) k) = ((K : ℕ) : E) * (ω' b * z (b' b) k) by
      rw [hK]; push_cast; ring, dedekind_extension_property.trace_nat_cast_mul]
  choose z' hz' using hint
  have h_loc_11585 : ∀ (a x : E) {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → (∀ τ : E →+* ℂ, ‖τ a‖ ≤ A') →
      (∀ τ : E →+* ℂ, ‖τ x‖ ≤ B') → |((Algebra.trace ℚ E (a * x) : ℚ) : ℝ)| ≤ N * (A' * B') := by
    intro a x A' B' hA hB ha hx
    refine (dedekind_extension_property.abs_trace_le_finrank_mul_height _).trans ?_
    calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (a * x)‖ ≤ ∑ h_arg_5252 : E →ₐ[ℚ] ℂ, A' * B' := Finset.sum_le_sum fun τ _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (ha (τ : E →+* ℂ)) (hx (τ : E →+* ℂ)) (norm_nonneg _) hA
      _ = finrank ℚ E * (A' * B') := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
      _ ≤ N * (A' * B') := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mul_nonneg hA hB)
  have h_lt_205 : 0 ≤ R := by linarith
  have h_le_5400 : N * (N + 1) + N + 5 ≤ (N + 2) ^ 5 := by
    have h_loc_1546 : 1 ≤ N := by exact_mod_cast hN1
    calc N * (N + 1) + N + 5 ≤ (N + 2) ^ 2 := by nlinarith
      _ ≤ (N + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) ≤ (N + 2) ^ 6 * h := by
    have : (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 6 := by
      calc (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 5 * (N + 2) := Nat.mul_le_mul h_le_5400 (by omega)
        _ = (N + 2) ^ 6 := by ring
    have h' : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N ≤ (N + 2) ^ 6 := by exact_mod_cast this
    calc ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N * h := by ring
      _ ≤ (N + 2) ^ 6 * h := mul_le_mul_of_nonneg_right h' (by linarith)
  have h_loc_15062 : ∀ a : ℕ, Real.log (R ^ a) = a * (N * h) := fun a => by rw [Real.log_pow, h_loc_18331, Real.log_exp]
  set m₁ : ℕ := ⌈R ^ (N * (N + 1) + N + 4)⌉₊ with hm₁
  have h_lt_349 : 0 < m₁ := Nat.ceil_pos.2 (pow_pos (by linarith) _)
  have h_loc_21300 : (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 5) := by
    have h_loc_21736 : 1 ≤ R ^ (N * (N + 1) + N + 4) := one_le_pow₀ hR1
    calc (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 4) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ R ^ (N * (N + 1) + N + 4) * R := by nlinarith
      _ = R ^ (N * (N + 1) + N + 5) := by rw [← pow_succ]
  refine ⟨z', 1, m₁, one_pos, h_lt_349, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc Real.log m₁ ≤ Real.log (R ^ (N * (N + 1) + N + 5)) := Real.log_le_log (by exact_mod_cast h_lt_349) h_loc_21300
      _ = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := h_loc_15062 _
      _ ≤ _ := parabolic_lie_automorphism_exp_of_nilpotent_ad
  · intro b k
    have hb : |((z' b k : ℤ) : ℝ)| ≤ R ^ (N * (N + 1) + N + 2) := by
      have e1 : ((z' b k : ℤ) : ℝ) = (K : ℝ) * ((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hz' b k)
        push_cast at this ⊢
        exact this
      rw [e1, abs_mul, Nat.abs_cast]
      have trace_bound_of_entry_bounds := h_loc_11585 (ω' b) (z (b' b) k) (pow_nonneg h_lt_205 N) h_lt_205 (h_loc_1716 b).1 (hconj _ (hz _ k))
      calc (K : ℝ) * |((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ)| ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R)) :=
            mul_le_mul h_loc_5254 trace_bound_of_entry_bounds (abs_nonneg _) (pow_nonneg h_lt_205 _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 2) := by ring
    calc ht ((z' b k : ℤ) : ℚ) ≤ Real.log (R ^ (N * (N + 1) + N + 2)) := height_le_of_log_house _ (one_le_pow₀ hR1) hb
      _ = ((N * (N + 1) + N + 2 : ℕ) : ℝ) * (N * h) := h_loc_15062 _
      _ ≤ ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := by
          apply mul_le_mul_of_nonneg_right _ (by nlinarith)
          exact_mod_cast (by omega : N * (N + 1) + N + 2 ≤ N * (N + 1) + N + 5)
      _ ≤ _ := parabolic_lie_automorphism_exp_of_nilpotent_ad
  · intro v
    obtain ⟨integer_constraint_entry, y', wed_100⟩ := he v
    have h_lt_1333 : 0 < D₀ := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (h_le_8679 x)
    have hK0 : (K : E) ≠ 0 := by rw [hK]; exact_mod_cast (pow_pos h_lt_1333 _).ne'
    refine ⟨integer_constraint_entry, fun b => y' b / K, fun i => ?_⟩
    rw [commuting_matrix_polynomial_relation, congrFun wed_100 i, Pi.add_apply]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h_mem_1269]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← map_intCast φ, hz' b k, φ.map_mul, map_natCast]
    field_simp
  · intro t ϑ hreg b
    have h_loc_17736 := regular_map φ 𝒮 c t ϑ hreg
    obtain ⟨h_loc_17045, h_loc_5482⟩ := hW.2.2.2 E (φ ∘ t) (φ ϑ) h_loc_17736 (b' b)
    refine ⟨?_, ?_⟩
    · have e : (fun k => ((z' b k : ℤ) : ℚ)) = fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * z (b' b) k) :=
        funext (hz' b)
      rw [e]
      exact trace_monic_system_relation 𝒮 ρ c t ϑ K (ω' b) (z (b' b)) h_loc_17045
    intro w I v stable_subspace_of_commuting_span hmax wed_100 l
    set aQ : γ ⊕ Fin s → σ ⊕ Fin r → ℚ := fun k l => 𝒮.extended_substitution c t ϑ (Pi.single k 1) l with h_loc_11852
    let scalar_extension_property : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j i => aQ (.inr j) (I i)
    have h_ne_zero_250 : scalar_extension_property.det ≠ 0 := by rw [← scaled_minor_formula]; exact stable_subspace_of_commuting_span
    let ValuationLinearAlgebra : Matrix (Fin s) (Fin s) E := Matrix.of fun j i => φ (aQ (.inr j) (I i))
    have h_ne_zero_1122 : ValuationLinearAlgebra.det ≠ 0 := by
      have : ValuationLinearAlgebra = φ.mapMatrix scalar_extension_property := by ext; rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero φ).2 h_ne_zero_250
    have hLE : ∀ (u : γ → E) (v : Fin s → E) l, 𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim u v) l =
        ∑ k, u k * φ (aQ (.inl k) l) + ∑ j, v j * φ (aQ (.inr j) l) := by
      intro u v l
      rw [extended_substitution_expand]
      simp only [extended_substitution_single, h_loc_11852]
    let coordinate_matrix_linear_map_2 : Fin s → E := fun i => ∑ k, z (b' b) k * φ (aQ (.inl k) (I i))
    let specialized_y_eq_d : Fin s → E := Matrix.vecMul (-coordinate_matrix_linear_map_2) ValuationLinearAlgebra⁻¹
    have h_loc_18099 : Matrix.vecMul specialized_y_eq_d ValuationLinearAlgebra = -coordinate_matrix_linear_map_2 := by
      simp only [specialized_y_eq_d, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_ne_zero_1122), Matrix.vecMul_one]
    have house_zero_2 : ∀ i, 𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) specialized_y_eq_d) (I i) = 0 := by
      intro i
      rw [hLE]
      have := congrFun h_loc_18099 i
      simp only [Matrix.vecMul, dotProduct, ValuationLinearAlgebra, Matrix.of_apply, Pi.neg_apply] at this
      rw [this]
      simp [coordinate_matrix_linear_map_2]
    have h_loc_353 : ∀ I', 𝒮.row_100 (φ ∘ c) (φ ∘ t) (φ ϑ) I' = φ (𝒮.row_100 c t ϑ I') := fun I' =>
      derivation_coefficient_det_map φ 𝒮 c t ϑ I'
    have h_ne_zero_1001 : 𝒮.row_100 (φ ∘ c) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [h_loc_353]; exact (map_ne_zero φ).2 stable_subspace_of_commuting_span
    have h_loc_231 := h_loc_5482 I specialized_y_eq_d h_ne_zero_1001 house_zero_2 l
    set h_loc_13601 : (Fin s → σ ⊕ Fin r) → ℚ := fun I' => 𝒮.row_100 c t ϑ I' / 𝒮.row_100 c t ϑ I with h_loc_10500
    have h_loc_12721 : (fun I' => 𝒮.row_100 (φ ∘ c) (φ ∘ t) (φ ϑ) I' / 𝒮.row_100 (φ ∘ c) (φ ∘ t) (φ ϑ) I) =
        fun I' => φ (h_loc_13601 I') := by
      funext I'
      rw [h_loc_10500, map_div₀, h_loc_353, h_loc_353]
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at h_loc_231
    simp only [h_loc_12721] at h_loc_231
    set VojtaEffective_1 := 𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) specialized_y_eq_d) l with h_arg_5428
    let v' : Fin s → ℚ := fun j => K * Algebra.trace ℚ E (ω' b * specialized_y_eq_d j)
    have hdir : Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v' =
        fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * (Sum.elim (z (b' b)) specialized_y_eq_d) k) := by
      funext k
      cases k with
      | inl k => exact hz' b k
      | inr j => rfl
    have com_102 : ∀ l', 𝒮.extended_substitution c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') l' =
        K * Algebra.trace ℚ E (ω' b * 𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) specialized_y_eq_d) l') := by
      intro l'
      rw [hdir, extended_substitution_apply]
    have hv' : ∀ i, 𝒮.extended_substitution c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') (I i) = 0 := by
      intro i
      rw [com_102, house_zero_2, mul_zero, map_zero, mul_zero]
    have h_loc_23247 : v = v' := by
      have hdiff : Matrix.vecMul (v - v') scalar_extension_property = 0 := by
        funext i
        have h1 := wed_100 i
        have h2 := hv' i
        rw [extended_substitution_expand] at h1 h2
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, scalar_extension_property,
          Matrix.of_apply, h_loc_11852]
        linarith
      have := congrArg (fun x => Matrix.vecMul x scalar_extension_property⁻¹) hdiff
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_ne_zero_250), Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact sub_eq_zero.1 this
    rw [h_loc_23247, com_102]
    have hcard : (n : ℝ) * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) ≤ N := by
      have : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
        rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
        calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
          _ ≤ N := hN
      exact_mod_cast this
    cases w with
    | none =>
      simp only [rational_place_norm, Option.elim, Nat.cast_one, one_mul]
      have hρ : ∀ I', |(h_loc_13601 I' : ℝ)| ≤ 1 := by
        intro I'
        have := hmax I'
        simp only [rational_place_norm, Option.elim] at this
        rw [h_loc_10500, Rat.cast_div, abs_div, div_le_one (abs_pos.2 (by exact_mod_cast stable_subspace_of_commuting_span))]
        exact this
      have h_loc_15241 : ∀ τ : E →+* ℂ, ‖τ VojtaEffective_1‖ ≤ R ^ 3 := by
        intro τ
        have heq := congrArg τ h_loc_231
        simp only [map_add, map_sum, map_mul, map_pow, map_zero] at heq
        have hb1 := dedekind_extension_property.norm_root_le_one_add_sum (τ VojtaEffective_1) _ heq
        have hb2 : ∑ k : Fin n, ‖τ (aeval (fun I' => φ (h_loc_13601 I')) (q (b' b) I l k))‖ ≤ N * R := by
          calc ∑ k : Fin n, ‖τ (aeval (fun I' => φ (h_loc_13601 I')) (q (b' b) I l k))‖
              ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := Finset.sum_le_sum fun k _ => by
                have := dedekind_extension_property.embedding_bound_of_bounded_values (q (b' b) I l k) (hW.1 _ _ _ _) Y (hq _ _ _ _) τ h_lt_205
                  (fun x hx => hconj x hx τ) h_loc_13601 hρ
                exact_mod_cast this
            _ = n * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ N * R := mul_le_mul_of_nonneg_right hcard h_lt_205
        have h3 : (N : ℝ) * R ≤ R * R := mul_le_mul_of_nonneg_right h_loc_19003 h_lt_205
        have h4 : 1 + R * R ≤ R ^ 3 := by nlinarith
        linarith
      calc |(((K : ℚ) * Algebra.trace ℚ E (ω' b * VojtaEffective_1) : ℚ) : ℝ)|
          = K * |((Algebra.trace ℚ E (ω' b * VojtaEffective_1) : ℚ) : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
        _ ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R ^ 3)) :=
            mul_le_mul h_loc_5254 (h_loc_11585 _ _ (pow_nonneg h_lt_205 _) (pow_nonneg h_lt_205 _) (h_loc_1716 b).1 h_loc_15241) (abs_nonneg _)
              (pow_nonneg h_lt_205 _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R ^ 3)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 4) := by ring
        _ ≤ m₁ := Nat.le_ceil _
    | some p =>
      have : Fact (p : ℕ).Prime := ⟨p.2⟩
      simp only [rational_place_norm, Option.elim, Nat.cast_one, one_mul]
      have h_le_332 : ∀ I', padicNorm p (h_loc_13601 I') ≤ 1 := by
        intro I'
        have h' := hmax I'
        simp only [rational_place_norm, Option.elim] at h'
        have h'' : padicNorm p (𝒮.row_100 c t ϑ I') ≤ padicNorm p (𝒮.row_100 c t ϑ I) := by exact_mod_cast h'
        rw [h_loc_10500, padicNorm.div, div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero stable_subspace_of_commuting_span).symm)]
        exact h''
      set β : ℕ := ∏ I', (h_loc_13601 I').den with h_arg_7427
      have hβ : padicNorm p ((β ^ n : ℕ) : ℚ) = 1 := by
        have := (padicNorm.int_eq_one_iff (p := p) ((β ^ n : ℕ) : ℤ)).2 (by
          intro hdvd
          have h_loc_21736 : (p : ℕ) ∣ β ^ n := Int.natCast_dvd_natCast.1 hdvd
          have h_loc_7549 := (Nat.Prime.prime p.2).dvd_of_dvd_pow h_loc_21736
          obtain ⟨I', -, hI'⟩ := ((Nat.Prime.prime p.2).dvd_finsetProd_iff _).1 h_loc_7549
          have h2' := dedekind_extension_property.padic_norm_den_eq_one (h_le_332 I')
          rw [padicNorm.int_eq_one_iff] at h2'
          exact h2' (Int.natCast_dvd_natCast.2 hI'))
        simpa using this
      set μ : E := ((β : ℕ) : E) ^ n * D₀ with hμ
      have h_loc_15537 : ∀ k, IsIntegral ℤ (μ * aeval (fun I' => φ (h_loc_13601 I')) (q (b' b) I l k)) := fun k =>
        dedekind_extension_property.integral_of_cleared_coefficients _ (hW.1 _ _ _ _) Y (hq _ _ _ _) D₀ h_mem_1074 h_loc_13601
      have h_loc_12518 : IsIntegral ℤ μ := ((is_integral_nat_cast_over_int _).pow _).mul (is_integral_nat_cast_over_int _)
      have h_loc_21540 : IsIntegral ℤ (μ * VojtaEffective_1) := by
        refine dedekind_extension_property.is_integral_of_monic_relation (μ * VojtaEffective_1)
          (fun k => μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (h_loc_13601 I')) (q (b' b) I l k)))
          (fun k => (h_loc_12518.pow _).mul (h_loc_15537 k)) ?_
        have e : (μ * VojtaEffective_1) ^ n + ∑ k : Fin n, μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (h_loc_13601 I')) (q (b' b) I l k)) *
            (μ * VojtaEffective_1) ^ (k : ℕ) = μ ^ n * (VojtaEffective_1 ^ n + ∑ k : Fin n, aeval (fun I' => φ (h_loc_13601 I')) (q (b' b) I l k) *
              VojtaEffective_1 ^ (k : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.2
          rw [show μ ^ n = μ ^ (n - 1 - k) * μ * μ ^ (k : ℕ) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          ring
        rw [e, h_loc_231, mul_zero]
      obtain ⟨m, hm⟩ := dedekind_extension_property.exists_int_cast_eq_trace ((h_loc_1716 b).2.mul h_loc_21540)
      have hX : ((β ^ n : ℕ) : ℚ) * (K * Algebra.trace ℚ E (ω' b * VojtaEffective_1)) = m := by
        rw [hm, show (D₀ : E) ^ N * ω' b * (μ * VojtaEffective_1) = ((β ^ n * K : ℕ) : E) * (ω' b * VojtaEffective_1) by
          rw [hμ, hK]; push_cast; ring, dedekind_extension_property.trace_nat_cast_mul]
        push_cast
        ring
      have hpn : padicNorm p (K * Algebra.trace ℚ E (ω' b * VojtaEffective_1)) ≤ 1 := by
        have := padicNorm.of_int (p := p) m
        rw [← hX, padicNorm.mul, hβ, one_mul] at this
        exact this
      exact_mod_cast hpn

end w_arith.V.CoprimeSumHypotheses
