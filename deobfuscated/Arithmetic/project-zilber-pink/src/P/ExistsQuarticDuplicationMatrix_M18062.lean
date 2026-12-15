import P.AffineRelationSystem_M95547
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open Matrix Complex SiegelGeometry Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

theorem exists_maximal_valuation_coordinate_2 {k : Type} [Field k] (v : AbsoluteValue k ℝ) {ρ : ℕ} {P : ℝ} {A : (Fin ρ → k) → ℝ → Prop}
    (H : ∀ (r : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, A (r j) (b j)) → v (Matrix.of r).det ≤ P * ∏ j, b j) (h1 : ∀ j, A (fun i => if j = i then 1 else 0) 1)
    (z : Fin ρ) {r : Fin ρ → k} {b : ℝ} (h : A r b) : v (r z) ≤ P * b := by
  have := H (Function.update (fun j i => if j = i then 1 else 0) z r) (Function.update (fun _ => 1) z b) fun j => by
    by_cases e : j = z
    · rw [e, Function.update_self, Function.update_self]; exact h
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h1 j
  rw [Finset.prod_update_of_mem (Finset.mem_univ z), Finset.prod_const_one, mul_one] at this
  have e : ((1 : Matrix (Fin ρ) (Fin ρ) k).updateRow z r).det = r z := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  exact e ▸ this
theorem auxiliary_height_estimate {E P a b f : ℝ} {n n' : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P * 1) (hf : f ≤ P * 1) (ha : a ≤ P * max 1 f ^ 2)
    (hb : b ≤ E ^ n) (hn : n ≤ n') : a ≤ E ^ n' * P ^ 3 ∧ b ≤ E ^ n' * P ^ 3 ∧ 1 ≤ E ^ (n' + 1) * P ^ 3 := by
  rw [mul_one] at hP hf
  have projection_eq_of_bracket_eq_zero : 1 ≤ P ^ 3 := one_le_pow₀ hP
  refine ⟨ha.trans (le_trans ?_ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hE))),
    (hb.trans (pow_le_pow_right₀ hE hn)).trans (le_mul_of_one_le_right (by positivity) projection_eq_of_bracket_eq_zero),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) projection_eq_of_bracket_eq_zero⟩
  rw [pow_succ' P 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hP hf) 2) (by linarith)

namespace ModularDivisibilityData
variable {S : NumberFieldUltrafilterData} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] {D : ModularDivisibilityData S O C X}
theorem AffineRelationSystem.mapped_linear_sum_bound (hD : D.AffineRelationSystem) (δ : D.residue_derivation_compatible) (h : ∀ o b, δ (D.characteristic_locus δ o b) = 0) (χ : X) {c : O → C}
    (hc : ∀ o, D.x o (c o) 0 ≠ 0) : D.gaussian_twist_jet δ χ = δ (D.det_linear_evaluations_eq_det_mul_det δ (D.exists_equivariant_coordinate_algebra χ c)) - ∑ o, D.e χ o * D.block_submodule δ o (c o) := by
  rw [hD.character_derivative_formula δ χ hc, map_add, map_sum, gaussian_twist_jet]
  simp only [derivation_int_mul_1, hD.deriv_eq_sub_base_value δ h _ _ (hc _), mul_sub, Finset.sum_sub_distrib]
  ring

theorem AffineRelationSystem.weighted_and_affine_bounds (hD : D.AffineRelationSystem) [Nonempty C] (h0 : integral_differential_tensor_lattice) (h_arg_10914 : polynomial_atlas_arithmetic_condition) {ρ : ℕ} (trace_bound_of_entry_bounds : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.residue_derivation_compatible) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) (J : Fin ρ → O × C) (z : Fin ρ)
    (blo_104 : ∀ i j, D.characteristic_locus (δ i) (J j).1 (J j).2 = if j = i then 1 else 0) (h_mem_2487 : ∀ o b, D.characteristic_locus (δ z) o b ∈ D.k₀) (χ : X) :
    D.gaussian_twist_jet (δ z) χ ∈ D.k₀ := by
  classical
  have lm : ∀ c, prime_weight_term S (D.exists_equivariant_coordinate_algebra χ c) ∈ D.K := fun c => projective_generator_mem_degree_lt (φ := Empty.elim) (fun f => f.elim) (.inr (.inl (χ, c)))
  have mollify_support_and_fderiv : ∀ c, D.det_linear_evaluations_eq_det_mul_det (δ z) (D.exists_equivariant_coordinate_algebra χ c) ∈ D.K := fun c => mul_mem (inv_mem (lm c)) (hK _ _ (lm c))
  choose φ hφ using fun c => hD.rep (mollify_support_and_fderiv c)
  have hφ' : ∀ c, prime_weight_term S (φ c) ∈ D.K := fun c => (hφ c).symm ▸ mollify_support_and_fderiv c
  obtain ⟨d, ω, hd, hω⟩ := hD.exists_theta_addition_numerator δ hK hφ'
  obtain ⟨P, hP⟩ : ∃ P : (O → C) → MvPolynomial (O × Option (Fin 4 × C)) ℚ, ∀ c,
    P c = -∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c o)) := ⟨_, fun _ => rfl⟩
  choose n Q hn using fun c => exists_rational_coeff_bound (P c)
  let derivation_expansion_with_integral_remainder : (O → C) → arithmetic_compatibility_of_three_comparisons S := fun c => d z (.inr (.inr c)) +
    aeval (fun p : O × _ => augmented_inverse_family D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2) (P c)
  have hy : ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → prime_weight_term S (derivation_expansion_with_integral_remainder c) = D.gaussian_twist_jet (δ z) χ := fun c hc => by
    rw [hD.mapped_linear_sum_bound _ (fun o b => dot_product_ad_eq _ (h_mem_2487 o b)) χ hc, map_add, hd, map_aeval_of_commutes, hP, map_neg, map_sum, ← hφ, sub_eq_add_neg]
    refine congrArg (fun y => _ + -y) (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename, block_submodule, ← funext (hω z o), ← map_augmented_inverse_family (prime_weight_term S) prime_weight_inv]
    rfl
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have key := hD.use h0 h_arg_10914 trace_bound_of_entry_bounds δ hφ' hd hω
    (Sum.elim (fun p : O × _ => augmented_inverse_family D.ζ D.u (ω z p.1) D.u p.2) fun q : Finset.univ.biUnion Q => algebraMap ℚ _ q.1) (by
      rintro (⟨o, i⟩ | q)
      · exact augmented_inverse_family_property (fun z => prime_weight_term S z ∈ D.k₀) hD.algebraic_relation_of_cofinite_specializations.1 (fun c => ⟨hD.algebraic_relation_of_cofinite_specializations.2 c, inv_mem (hD.algebraic_relation_of_cofinite_specializations.2 c)⟩)
          (fun b => (hω z o b).symm ▸ h_mem_2487 o b) hD.algebraic_relation_of_cofinite_specializations.2 i
      · exact ((prime_weight_term S).map_rat_algebraMap q.1).symm ▸ map_rat_mem_of_inv_nat_mem q.1) 3 (Finset.univ.sup n + 1) (by norm_num) (derivation_expansion_with_integral_remainder D.c₀) 1 ?_
  · rwa [map_one, div_one, hy _ c0] at key
  have e1 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → derivation_expansion_with_integral_remainder D.c₀ m = derivation_expansion_with_integral_remainder c m :=
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => ultraproduct_eq_iff_eventually_eq.1 ((hy _ c0).trans (hy c hc).symm)
  have e2 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, φ c m = ((D.exists_equivariant_coordinate_algebra χ c)⁻¹ * d z (.inr (.inl (χ, c)))) m :=
    eventually_all.2 fun c => ultraproduct_eq_iff_eventually_eq.1 (by rw [hφ, map_mul, prime_weight_inv, hd]; rfl)
  have spe_100 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ j i, ω i (J j).1 (J j).2 m = (if j = i then 1 else 0 : arithmetic_compatibility_of_three_comparisons S) m :=
    eventually_all.2 fun j => eventually_all.2 fun i => ultraproduct_eq_iff_eventually_eq.1 (by rw [hω, blo_104, apply_ite (prime_weight_term S), map_one, map_zero])
  filter_upwards [e1, e2, spe_100] with m e1 e2 spe_100
  refine ⟨one_ne_zero, fun v c E R hc hE ht H => ?_⟩
  have h1 : ∀ j, period_map_absolute_value_bound v (fun i o e => ω i o e m) (D.pro_100 φ · m) (fun i j => d i j m) c (fun i => if j = i then 1 else 0) 1 :=
    fun j => ⟨le_rfl, .inl ⟨(J j).1, (J j).2, funext fun i => ((spe_100 j i).trans (ite_apply _ _ _ _)).symm⟩⟩
  have a1 := exists_maximal_valuation_coordinate_2 v H h1 z (h1 z)
  have a2 := exists_maximal_valuation_coordinate_2 v H h1 z ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := exists_maximal_valuation_coordinate_2 v H h1 z ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨c, rfl, le_rfl⟩)⟩
  have le_one_sub_inv_mul := hn c (S.k m) v E
    (fun p : O × _ => augmented_inverse_family D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2 m) hE
    (fun p => augmented_inverse_family_property (fun z : arithmetic_compatibility_of_three_comparisons S => v (z m) ≤ E) (ht (.inl (p.1, none)))
      (fun e => ⟨ht (.inl (p.1, some (0, e))), ht (.inl (p.1, some (1, e)))⟩) (fun e => ht (.inl (p.1, some (2, e))))
      (fun c' => ((hc p.1).2 c').trans hE.1) p.2)
    fun q hq => ht (.inr ⟨q, Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hq⟩⟩)
  obtain ⟨evr_100, blm_100, def_100⟩ := auxiliary_height_estimate hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1))
    ((congrArg v (e2 c)).le.trans a2) a3 le_one_sub_inv_mul (Finset.le_sup (Finset.mem_univ c))
  refine ⟨?_, (map_one v).le.trans def_100⟩
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, pow_succ', mul_assoc]
  exact hE.add evr_100 ((congrArg v (map_aeval_of_commutes (Pi.evalRingHom (fun m => S.k m) m) _ _)).le.trans blm_100)

theorem AffineRelationSystem.reduce_to_relatively_closed_field (hD : D.AffineRelationSystem) [Nonempty C] (h0 : integral_differential_tensor_lattice) (h_arg_10914 : polynomial_atlas_arithmetic_condition) {ρ : ℕ} (trace_bound_of_entry_bounds : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.residue_derivation_compatible) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Ω : O × C → Fin ρ → S.G} {L : X → Fin ρ → S.G}
    (h_mem_2487 : ∀ p i, Ω p i = D.characteristic_locus (δ i) p.1 p.2) (hL : ∀ χ i, L χ i = D.det_linear_evaluations_eq_det_mul_det (δ i) (D.l χ)) (I I' : Fin ρ → (O × C) ⊕ X)
    (h : ∀ j, ((I j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank)) :
    (Matrix.of fun j => Sum.elim Ω L (I j)).det / (Matrix.of fun j => Sum.elim Ω L (I' j)).det ∈ D.k₀ := by
  classical
  obtain ⟨d, ω, hd, hω⟩ := hD.exists_theta_addition_numerator δ hK (φ := Empty.elim) fun f => f.elim
  obtain ⟨𝒟, -, derivation_coordinate_eq_sum⟩ := hD.derivation_coordinate_eq_sum
  let rr : (O → C) → (O × C) ⊕ X → Fin ρ → arithmetic_compatibility_of_three_comparisons S := fun c =>
    Sum.elim (fun p i => ω i p.1 p.2) fun χ i => (D.exists_equivariant_coordinate_algebra χ c)⁻¹ * d i (.inr (.inl (χ, c)))
  have key : ∀ I : Fin ρ → (O × C) ⊕ X, (∀ j : Fin ρ, (j : ℕ) < (Matrix.of Ω).rank → (I j).isLeft = true) →
      (Matrix.of fun j => Sum.elim Ω L (I j)).det ≠ 0 → ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) →
      prime_weight_term S (Matrix.of fun j => rr c (I j)).det = (Matrix.of fun j => Sum.elim Ω L (I j)).det := fun I hI eva_108 c hc => by
    have r1 : ∀ p, (fun i => prime_weight_term S (rr c (.inl p) i)) = Ω p := fun p => funext fun i => (hω i _ _).trans (h_mem_2487 p i).symm
    refine ((prime_weight_term S).map_det _).trans (determinant_row_replacement ((Matrix.rank_le_card_width (Matrix.of Ω)).trans (Fintype.card_fin ρ).le) (Submodule.span _ (Set.range Ω))
      (Matrix.rank_eq_finrank_span_row (Matrix.of Ω)).symm _ (fun j i => prime_weight_term S (rr c (I j) i)) (fun j hj => ?_)
      (fun j => ?_) eva_108)
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, r1 p⟩
    · rcases I j with p | χ
      · exact (sub_eq_zero.2 (r1 p)).symm ▸ zero_mem _
      · have : (fun i => prime_weight_term S (rr c (.inr χ) i)) - L χ =
            ∑ o, ∑ b, (D.e χ o * ((prime_weight_term S (D.x o (c o)))⁻¹ * 𝒟 o (c o) b)) • Ω (o, b) := funext fun i => by
          have e : prime_weight_term S (rr c (.inr χ) i) = D.det_linear_evaluations_eq_det_mul_det (δ i) (D.exists_equivariant_coordinate_algebra χ c) := (map_mul _ _ _).trans (by rw [prime_weight_inv, hd]; rfl)
          rw [Pi.sub_apply, e, hD.character_derivative_formula _ χ hc, hL, add_sub_cancel_left]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_mem_2487, det_linear_evaluations_eq_det_mul_det, derivation_coordinate_eq_sum, Finset.mul_sum, mul_assoc]
        exact this.symm ▸ sum_mem fun o _ => sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  by_cases n1 : (Matrix.of fun j => Sum.elim Ω L (I j)).det = 0
  · rw [n1, zero_div]; exact zero_mem _
  by_cases power_growth_estimate_of_le_pow : (Matrix.of fun j => Sum.elim Ω L (I' j)).det = 0
  · rw [power_growth_estimate_of_le_pow, div_zero]; exact zero_mem _
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have shifted_commutator_sandwich_eq_zero := key I (fun j => (h j).1.2) n1
  have mul_106 := key I' (fun j => (h j).2.2) power_growth_estimate_of_le_pow
  rw [← shifted_commutator_sandwich_eq_zero _ c0, ← mul_106 _ c0]
  refine hD.use h0 h_arg_10914 trace_bound_of_entry_bounds δ (fun f => f.elim) hd hω Empty.elim (fun f => f.elim) 1 0 one_pos _ _ ?_
  filter_upwards [prime_weight_ne_zero_iff_eventually.1 ((mul_106 _ c0).trans_ne power_growth_estimate_of_le_pow),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => ultraproduct_eq_iff_eventually_eq.1 ((shifted_commutator_sandwich_eq_zero _ c0).trans (shifted_commutator_sandwich_eq_zero c hc).symm),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => ultraproduct_eq_iff_eventually_eq.1 ((mul_106 _ c0).trans (mul_106 c hc).symm)]
    with m e0 e1 e2
  refine ⟨e0, fun v c E P hc _ _ H => ?_⟩
  have fin : ∀ I : Fin ρ → (O × C) ⊕ X, v ((Matrix.of fun j => rr c (I j)).det m) ≤ E ^ 0 * P ^ 1 := fun I => by
    refine (congrArg v ((Pi.evalRingHom (fun m => S.k m) m).map_det _)).le.trans
      ((H (fun j i => rr c (I j) i m) (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp))
    rcases I j with p | χ
    · exact .inl ⟨p.1, p.2, rfl⟩
    · exact .inr (.inl ⟨χ, rfl⟩)
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, e2 c fun o => hD.nz _ _ _ _ (hc o).1]
  exact ⟨fin I, fin I'⟩

theorem AffineRelationSystem.exists_quartic_duplication_matrix (hD : D.AffineRelationSystem) [Nonempty C] (h0 : integral_differential_tensor_lattice) (h_arg_10914 : polynomial_atlas_arithmetic_condition) (pow_dvd_of_mem_sup_span : dedekind_lift_condition_1) :
    ∃ δ : D.residue_derivation_compatible, (∃ j, δ (D.gen j) ≠ 0) ∧ (∀ o b, δ (D.characteristic_locus δ o b) = 0) ∧ ∀ χ, δ (D.gaussian_twist_jet δ χ) = 0 := by
  classical
  obtain ⟨ρ, I, δ, tr, hI, hK, hz⟩ := is_transcendence_basis_sum_elim (F := D.k₀) D.gen
  have hρ : 0 < ρ := Nat.pos_of_ne_zero fun e => by
    obtain ⟨p | χ, h⟩ := hD.pos
    · exact h (hD.alg _ (hz e (.inl p)))
    · exact h (hD.alg _ (hz e (.inr χ)))
  obtain ⟨𝒟, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum⟩ := hD.derivation_coordinate_eq_sum
  obtain ⟨Ω, h_mem_2487⟩ : ∃ Ω : O × C → Fin ρ → S.G, ∀ p i, Ω p i = D.characteristic_locus (δ i) p.1 p.2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : X → Fin ρ → S.G, ∀ χ i, L χ i = D.det_linear_evaluations_eq_det_mul_det (δ i) (D.l χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨valuation_det_le_of_span, hcb⟩ : ∃ valuation_det_le_of_span : (Fin ρ → S.G) → D.residue_derivation_compatible, ∀ x a, valuation_det_le_of_span x a = (fun i => δ i a) ⬝ᵥ x := ⟨_, fun x => deriv_eq_sum_of_weighted_sum x δ⟩
  have def_101 : ∀ x o b, D.characteristic_locus (valuation_det_le_of_span x) o b = Ω (o, b) ⬝ᵥ x := fun x o b => by
    simp only [characteristic_locus, hcb, dotProduct, h_mem_2487, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have ist_100 : ∀ x χ, D.det_linear_evaluations_eq_det_mul_det (valuation_det_le_of_span x) (D.l χ) = L χ ⬝ᵥ x := fun x χ => by
    simp only [det_linear_evaluations_eq_det_mul_det, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have inj : ∀ x, (∀ j, valuation_det_le_of_span x (D.gen j) = 0) → x = 0 := fun x h => funext fun j => by
    have := h (I j)
    rw [hcb] at this
    simpa [dotProduct, hI] using this
  have matrix_criterion_of_valuation_reduction : ∀ δ : D.residue_derivation_compatible, (∀ o b, D.characteristic_locus δ o b = 0) → ∀ o c, δ (prime_weight_term S (D.x o c)) = 0 := fun δ h o c => by
    simp only [derivation_coordinate_eq_sum, h, mul_zero, Finset.sum_const_zero]
  have parameter_product_le_1 : ∀ δ : D.residue_derivation_compatible, (∀ o c, δ (prime_weight_term S (D.x o c)) = 0) → ∀ o b, D.characteristic_locus δ o b = 0 := fun δ h o b => by
    simp only [characteristic_locus, h, mul_zero, Finset.sum_const_zero]
  have rk : (Matrix.of (Sum.elim Ω L)).rank = ρ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x ?_),
      Module.finrank_fin_fun]
    rintro (p | χ)
    · exact matrix_criterion_of_valuation_reduction _ (fun o b => (def_101 x o b).trans (congrFun hx (.inl (o, b)))) _ _
    · exact (mul_eq_zero.1 ((ist_100 x χ).trans (congrFun hx (.inr χ)))).resolve_left
        (inv_ne_zero (prime_weight_ne_zero_iff_eventually.2 (.of_forall (hD.exists_bounded_polynomial_constant χ))))
  obtain ⟨x, x0, x1, deformed_anticommutator⟩ | ⟨Y, J, mixed_anticommutator_eq_scaled_delta, y2⟩ := pow_dvd_of_mem_sup_span S.G D.k₀ ρ _ _ _ Ω L rfl rk hρ (hD.reduce_to_relatively_closed_field h0 h_arg_10914 tr δ hK h_mem_2487 hL)
  · have a1 : ∀ o b, D.characteristic_locus (valuation_det_le_of_span x) o b = 0 := fun o b => (def_101 x o b).trans (x1 _)
    refine ⟨valuation_det_le_of_span x, not_forall.1 fun h => x0 (inj x h), fun o b => by rw [a1, map_zero], fun χ => ?_⟩
    rw [gaussian_twist_jet, ist_100, dot_product_ad_eq _ (deformed_anticommutator χ), zero_sub, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [derivation_int_mul_1, block_submodule, map_coefficients_of_algebra_compatibility _ _ (augmented_inverse_family_property (fun z => valuation_det_le_of_span x z = 0) (dot_product_ad_eq _ hD.algebraic_relation_of_cofinite_specializations.1)
      (fun c => ⟨dot_product_ad_eq _ (hD.algebraic_relation_of_cofinite_specializations.2 c), dot_product_ad_eq _ (inv_mem (hD.algebraic_relation_of_cofinite_specializations.2 c))⟩) (fun b => by rw [a1, map_zero]) fun c => by
        rw [prime_weight_div, Derivation.leibniz_div, matrix_criterion_of_valuation_reduction _ a1, matrix_criterion_of_valuation_reduction _ a1, smul_zero, smul_zero, sub_zero, smul_zero])
      fun q => dot_product_ad_eq _ (map_rat_mem_of_inv_nat_mem q), mul_zero]
  · have a1 : ∀ i o b, D.characteristic_locus (valuation_det_le_of_span fun j => Y j i) o b ∈ D.k₀ := fun i o b => (def_101 _ o b).symm ▸ y2 (o, b) i
    have a2 : ∀ i j, D.characteristic_locus (valuation_det_le_of_span fun j => Y j i) (J j).1 (J j).2 = if j = i then 1 else 0 := fun i j =>
      (def_101 _ _ _).trans (congrFun (congrFun mixed_anticommutator_eq_scaled_delta j) i)
    have a3 : ∀ i j, Y j i ∈ D.K := fun i => exists_local_modular_solution D.K (fun (p : O × C) i => δ i (prime_weight_term S (D.x p.1 p.2)))
      (fun p i => hK i _ (frame_generator_lift_property (.inl p))) (fun x hx => by
        have : (Matrix.of fun j => Ω (J j)) *ᵥ x = 0 := funext fun j =>
          (def_101 x _ _).symm.trans (parameter_product_le_1 _ (fun o c => (hcb x _).trans (hx (o, c))) _ _)
        rw [← Matrix.one_mulVec x, ← mul_eq_one_comm.1 mixed_anticommutator_eq_scaled_delta, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero])
      (fun j => Y j i) fun p => by
        rw [← hcb, derivation_coordinate_eq_sum]
        exact sum_mem fun b _ => mul_mem (eventually_eq_of_equal_invariants _ _ _) (D.K.algebraMap_mem ⟨_, a1 i _ b⟩)
    refine ⟨valuation_det_le_of_span fun j => Y j ⟨0, hρ⟩, not_forall.1 fun h => ?_, fun o b => dot_product_ad_eq _ (a1 _ o b), fun χ => dot_product_ad_eq _
      (hD.weighted_and_affine_bounds h0 h_arg_10914 tr (fun i => valuation_det_le_of_span fun j => Y j i) (fun i a ha => ?_) J ⟨0, hρ⟩ a2 (a1 _) χ)⟩
    · have := a2 ⟨0, hρ⟩ ⟨0, hρ⟩
      rw [parameter_product_le_1 _ fun o c => h (.inl (o, c)), if_pos rfl] at this
      exact zero_ne_one this
    · rw [hcb]
      exact sum_mem fun j _ => mul_mem (hK j a ha) (a3 i j)
end ModularDivisibilityData

end is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
