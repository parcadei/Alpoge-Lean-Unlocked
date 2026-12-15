import P.GroupConditionOfCoprime_M24306
import P.AdmissiblePeriodInvSmul_M40162

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

variable {K : faltings_data} [NumberField K] {A : AbelianVariety_2 K} {e : base_field →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem Com_100.Isc_100.exists_compatible_ninefold_cover {F : Com_100 A e g} {X : SeparatingFormFamily g k _ _}
    (cover : F.Isc_100 X) :
    ∃ Y : SeparatingFormFamily g (k * 9) _ _, F.Isc_100 Y ∧ ∀ a, Y.map a = 0 → ∃ l,
      a = (9 : ℝ) • period_lattice_vector l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (period_coordinate_space (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← nsmul_inv_cast_smul (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.exi_130, mul_ne_zero X.ne_zero (by
    decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h =>
      X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h =>
      ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o =>
        ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1,
          fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by
            simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by
      simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • period_lattice_vector l = _
    rw [smul_comm, mul_smul, nsmul_inv_cast_smul (by decide)]
  · obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
    change N.mulVec (period_vector X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec
      (period_vector X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

theorem padic_coefficient_condition.padic_coefficient_comparison {M : padic_galois_group} {ε C Γ} [AddCommGroup C] {X : SeparatingFormFamily g (k * 9) C Γ}
    {Y : AlgebraicThetaData M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : base_field →+* PadicAlgCl p} {a₀} (h : padic_coefficient_condition ι Y.θ a₀) (t : p ≠ 3)
      (h_mem_2487 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • period_lattice_vector l) {σ : Γ} {γ : RingAut base_field}
      (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : padic_galois_compatibility ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ}
      (n₀ : n ≠ 0) {a a' : matrix_parameter_space (Fin g)}
    (ha : X.map (n ^ 2 • geometric_differential a) = 0) (move : X.action σ (X.map (geometric_differential a)) = X.map
      (geometric_differential a')) (b : paired_residue_indices (Fin g) 9) :
    ‖ι (residue_matrix_weight 9 ε Y.θ ((16 * n) • a) b - 1 * residue_matrix_weight 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι
      (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (exists_nonzero_residue_sum Y.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have one := operator_compatibility.theta_phase_norm_eq_one (ε := ι) (operator_compatibility.quartic_relations_of_theta_realization Y.dyadic_quadratic_valuation_bound)
  have eigenvector_eq_zero (m : ℕ) (x : matrix_parameter_space (Fin g)) : geometric_differential (m • x) = m • geometric_differential x :=
    map_nsmul (AddMonoidHom.mk' geometric_differential geometric_differential_add) m x
  have k₀ : 0 < 16 * k :=
    Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) :=
    mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : paired_residue_indices (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : residue_period_coordinates b' = residue_period_coordinates b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [residue_period_coordinates, b'] <;> push_cast <;> field_simp
  have tb : X.base_estimate_of_norm_transform b' = stable_of_integral_pairing 1 (geometric_differential (matrix_parameter_of_residues b))
    (theta_value_1 X.Ω) := by
    rw [show geometric_differential (matrix_parameter_of_residues b) = residue_period_coordinates b by
      ext <;> simp [residue_period_coordinates, geometric_differential, matrix_parameter_of_residues], ← hb]
    refine ite_eq_left fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((integer_series_to_laurent b).1 ⬝ᵥ l.2 - (integer_series_to_laurent b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, residue_vector_eq_inv_smul_period, real_pairing_smul_left_1,
      real_pairing_smul_left_1, real_pairing_smul_right_2, real_pairing_period_vectors]
    push_cast
    ring
  obtain ⟨κ, exists_rational_intertwiner_of_weight_vanishing⟩ : ∃ κ, ∀ x, κ * theta_value_1 X.Ω (geometric_differential x) = e (Y.θ x / Y.θ a₀) :=
    ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← h_mem_2487, Y.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (matrix_parameter_pairing (matrix_parameter_of_residues b) x) * (Y.θ (x + matrix_parameter_of_residues b) / Y.θ a₀)
  have v₁ (x) : κ * X.base_estimate_of_norm_transform b' (geometric_differential x) = e (v x) := by
    rw [tb, stable_of_integral_pairing, mul_left_comm, ← geometric_differential_add, exists_rational_intertwiner_of_weight_vanishing, geometric_pairing_eq,
      map_mul, Y.dyadic_quadratic_valuation_bound.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by
      simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + matrix_parameter_of_residues b))
  obtain ⟨G, hG, law⟩ := X.matrix_pair_compatibility_of_transform σ b'
  have value (m : ℕ) (x x' : matrix_parameter_space (Fin g)) (m₀ : m ≠ 0)
    (hx : X.map (m ^ 2 • geometric_differential x) = 0)
      (u : X.action σ (X.map (geometric_differential x)) = X.map (geometric_differential x')) :
        (σ.1 κ • G + -κ • X.base_estimate_of_norm_transform b') (geometric_differential ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, eigenvector_eq_zero _ x, law m _ _ m₀ hx u, ← eigenvector_eq_zero]
    simp [sub_eq_add_neg]
  have add (x y : base_field) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ :=
    map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by
          simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 :=
    padic_norm_nat_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.LatticeThetaFunction (σ.1 κ • G + -κ • X.base_estimate_of_norm_transform b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.base_estimate_is_theta_function b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ :=
    theta.weighted_frame_of_homogeneous_eval.even_weight_frame_estimate (P := P) (κ := κ) X.exi_130 (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.dyadic_quadratic_valuation_bound.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := exists_differential_of_admissible_periods hx
      exact ⟨_, le x, (exists_rational_intertwiner_of_weight_vanishing x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := exists_differential_of_admissible_periods hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := mem_period_kernel_iff.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [torsion_card_le_degree_pow, ← hl, eigenvector_eq_zero, smul_comm, nsmul_inv_cast_smul (by decide), ← geometric_differential_add, exists_rational_intertwiner_of_weight_vanishing,
        ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ :=
        exists_differential_of_admissible_periods (x := (k * 9) • torsion_card_le_degree_pow ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2,
        ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, torsion_card_le_degree_pow, smul_inv_smul₀ (by
          positivity), period_lattice_vector_zsmul, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • geometric_differential x) = 0 := by
        rw [hx, smul_comm, torsion_card_le_degree_pow, nsmul_inv_cast_smul (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by
        rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [eigenvector_eq_zero, hx, torsion_card_le_degree_pow, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := geometric_differential ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := exists_nonzero_smul_mem_matrix_set ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by
        rw [Nat.cast_smul_eq_nsmul, ← eigenvector_eq_zero,
          (mem_period_kernel_iff.1 hm).choose_spec]⟩)
  rw [value _ a a' (by
    positivity) (SeparatingFormFamily.map_nsmul_zero_of_dvd ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by
    rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [residue_matrix_weight, mul_div_assoc] using this

theorem Com_100.Isc_100.padic_action_on_torsion {F : Com_100 A e g} {X : SeparatingFormFamily g k _ _}
    (cover : F.Isc_100 X) {p : ℕ}
    [Fact p.Prime] {ι : base_field →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : faltings_field_data K, padic_galois_compatibility ι 1 γ.1 → ∀ (j : ℕ) (P : faltings_model_data A),
      3 ^ j • P = 0 → γ • P = P) {γ : faltings_field_data K}
    (f : padic_galois_compatibility ι 1 γ.1) {N : ℕ} {P : faltings_model_data A} (n : ¬ p ∣ N) (o : N • P = 0) :
      γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.exists_compatible_ninefold_cover
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, h_mem_2487, hπ⟩ :=
    dedekind_domain_field_condition_2.exists_algebraic_theta_uniformization (A := dedekind_domain_field_condition_2.proper_model A) (j := X.map) ⟨F.dim_eq, X.exi_130,
    ⟨fun a z => mem_period_lattice_iff_exists_vector.2
    (X.integral a z), _, X.ne_zero, fun l hl => (mem_period_lattice_iff_exists_vector.1 hl).elim fun a q =>
      q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := exists_bounded_principal_multiple (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_annihilators_force_zero ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j)
      ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.exists_independent_descent τ (exists_algebraically_closed_lift b.le τ) rfl (m • a) (m • a) (h (exists_algebraically_closed_lift b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_2 e γ.1
  let s : fixing_subgroup (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.wit_101 (σ := s) hσ
  have inj : Function.Injective (integral_realization_type.map_abelian_variety_points A (i := algebraMap K base_field) e rfl) :=
    map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl
  refine torsion_difference_annihilated (A := dedekind_domain_field_condition_2.proper_model A) (γ := γ) (mul_ne_zero m₀ (by
    decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P :=
    (arithmetic_geometry_principle_1 K (dedekind_domain_field_condition_2.proper_model A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : number_field_extension_data_1 K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.exists_theta_mem_mul_with_smul_identity _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.exists_theta_mem_mul_with_smul_identity Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.difference_mem_of_theta_approx t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o,
      ha', o', sub_zero,
      smul_zero])) (bal.padic_coefficient_comparison t h_mem_2487 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ :=
          exists_point_base_change_preimage (A := dedekind_domain_field_condition_2.proper_model A)
          (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl (by
            positivity) z
        exact (act R).trans
          (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' :=
        a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans
        (((variety_base_change.map_abelian_variety_points (dedekind_domain_field_condition_2.proper_model A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

private theorem eq_zero_of_three_primary_relation {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ}
    (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (coprime_annihilators_force_zero ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z,
        map_zero,
        neg_zero]

private theorem principal_unit_fixed_on_torsion {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q,
    3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ)
      (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by
      rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine eq_zero_of_three_primary_relation (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine eq_zero_of_three_primary_relation U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem fixed_of_pow_fixed_on_torsion {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (principal_unit_fixed_on_torsion (div 3 three_ne_zero) k₀ S h j P o)

section Model
open Matrix Module

theorem algebraic_label_condition.prime_relation_of_rescaling {g p : ℕ} [Fact p.Prime] {ι : rational_alg_closure →+* PadicAlgCl p}
    {e : rational_alg_closure →+* ℂ} {c c' : ℂ}
    {y y' : paired_residue_indices (Fin g) 9 → rational_alg_closure} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a))
      (r : algebraic_label_condition ι y) :
    algebraic_label_condition ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := maximal_coordinate_of_proportional ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : padic_galois_group} [NumberField K] [NumberField M] {A : ProperIntegralVariety K}
    {e : rational_alg_closure →+* ℂ} {ε : ℚ → rational_alg_closure}
  {g p : ℕ} {X : AlgebraicThetaData M e ε (Fin g)} {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A}
    [Fact p.Prime] {ι : rational_alg_closure →+* PadicAlgCl p}

omit [NumberField K] in
theorem fixes_prime_to_p_torsion (b : dedekind_domain_field_condition_2.TorsionUniformization A X π) (t : p ≠ 3)
    (all : (∀ γ : number_field_extension_data_1 K, is_frobenius_lift_1 ι 1 γ.1 → ∀ (j : ℕ) (P : weierstrass_representation_space A),
      3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : number_field_extension_data_1 K, is_frobenius_lift_1 ι 1 γ.1 → ∀ (N : ℕ) (P : weierstrass_representation_space A), ¬ p ∣ N →
        N • P = 0 → γ • P = P) :
    (∀ γ : number_field_extension_data_1 K, is_frobenius_lift_1 ι 1 γ.1 → ∀ (N : ℕ) (P : weierstrass_representation_space A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : number_field_extension_data_1 K, is_frobenius_lift_1 ι 1 γ.1 → ∀ P : weierstrass_representation_space A, 3 • P = 0 →
        γ • P = P) ∧ ∃ a₀, padic_coefficient_condition ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (exists_bounded_principal_multiple t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ =>
      all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_annihilators_force_zero ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.exists_independent_descent τ (exists_algebraically_closed_lift b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (exists_algebraically_closed_lift b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.measure_estimate_of_continuous_graph.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := exists_pow_fixing_finset γ.1 (S ∪ Finset.univ.image fun i => (β i : rational_alg_closure))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : is_frobenius_lift_1 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using operator_compatibility.frobenius_lift_pow f k
  refine fixed_of_pow_fixed_on_torsion (fun n z => (arithmetic_geometry_principle_1 K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine torsion_difference_annihilated m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.exists_theta_mem_mul_with_smul_identity (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.exists_theta_mem_mul_with_smul_identity P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.exists_independent_descent ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.group_condition_of_coprime t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

variable {K : faltings_data} [NumberField K] {A : AbelianVariety_2 K} {e : base_field →+* ℂ} {g k : ℕ}

theorem Com_100.derivative_bound_iff_uniformization (F : Com_100 A e g) {Ω} {y : paired_residue_indices (Fin g) 9 →
    base_field} (k₀ : k ≠ 0)
    (cover : lattice_matrix_condition F.exp.ker Ω k) (rep : is_etale_polynomial_presentation e y (theta_coefficient 9 Ω)) (exists_bounded_rational_representation : abelian_variety_condition_3 A)
      {w : faltings_base_field K}
    (t : ¬ base_field_order_condition w 3) : padic_embedding_condition A w ↔ ∀ E : PadicPlaceEmbedding w, algebraic_label_condition E.e y ∧
      ∀ s : faltings_field_data K, padic_galois_compatibility E.e 1 s.1 →
      ∀ P : faltings_model_data A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinite_place_bounds_1, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := exists_bounded_rational_representation e g F
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨P, hP⟩ := s.exists_period_linear_equiv
  let j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 (dedekind_domain_field_condition_2.proper_model A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (period_vector Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    dedekind_domain_field_condition_2.exists_algebraic_theta_uniformization (A := dedekind_domain_field_condition_2.proper_model A) (j := j) ⟨F.dim_eq, s,
      ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact mem_period_lattice_iff_exists_vector.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (dedekind_domain_field_condition_2.period_vector_eq_matrix_mul _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := mem_period_lattice_iff_exists_vector.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (dedekind_domain_field_condition_2.period_vector_eq_matrix_mul _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, N₀, hj⟩ hε
  have point (c : paired_residue_indices (Fin g) 9) :
    geometric_differential (matrix_parameter_of_residues c) = residue_period_coordinates c := by
      ext <;> simp [residue_period_coordinates, geometric_differential, matrix_parameter_of_residues]
  have value (c) : κ * e (y c) = X.c * e (X.θ (matrix_parameter_of_residues c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing (matrix_parameter_of_residues c) :)
  have c₀ : X.c ≠ 0 := (exists_nonzero_residue_sum X.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have exists_monic_division_degree_bound (E : PadicPlaceEmbedding w) (m : ℕ) : base_field_order_condition w m ↔ E.p ∣ m :=
    (PadicClosureEmbedding.prime_condition_iff_dvd ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : PadicPlaceEmbedding w) : E.p ≠ 3 := fun q => t ((exists_monic_division_degree_bound E 3).2 q.dvd)
  have key (E : PadicPlaceEmbedding w) := fixes_prime_to_p_torsion (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.padic_action_on_torsion (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (prime_relation_slice_iff (ne E)).2
    ((h E).1.prime_relation_of_rescaling infinite_place_bounds_1 value)⟩ γ f m R fun d => o ((exists_monic_division_degree_bound E m).2 d)⟩
  obtain ⟨three, exists_derivation_value_of_ne_zero⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((exists_monic_division_degree_bound E m).1 d)
  exact ⟨((prime_relation_slice_iff (ne E)).1 exists_derivation_value_of_ne_zero).prime_relation_of_rescaling c₀ fun a => (value a).symm, three⟩

end NumberFieldEmbeddings_1

end
