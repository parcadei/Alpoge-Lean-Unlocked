import P.ExistsResidueSpecialization_M98960

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integer_exponent_data.B
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {A : Subgroup T.G} {K : IntermediateField ℚ ℂ} {p : ℕ} {G : T.X → ℂ}

theorem localization_specialization_agreement {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} {t : B} (h : ((algebraMap B (Localization.Away t)).comp f).Etale) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (x y : ι → B), ∀ φ ψ : B →+* ℂ, φ t ≠ 0 → ψ t ≠ 0 → φ.comp f = ψ.comp f →
      (φ = ψ → ∑ i, φ (x i) * ψ (y i) = φ t ^ n * ψ t ^ n) ∧ (φ ≠ ψ → ∑ i, φ (x i) * ψ (y i) = 0) := by
  letI := ((algebraMap B (Localization.Away t)).comp f).toAlgebra
  haveI : Algebra.Etale A (Localization.Away t) := RingHom.etale_algebraMap.1 h
  obtain ⟨τ, a, b⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1
    (inferInstance : Algebra.FormallyUnramified A (Localization.Away t))
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset τ
  obtain ⟨⟨_, n, rfl⟩, c⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers t) (Sum.elim (fun i : S => i.1.1) fun i : S => i.1.2)
  choose z c using c
  refine ⟨n, S, inferInstance, z ∘ .inl, z ∘ .inr, fun φ ψ u v e => ?_⟩
  letI := (φ.comp f).toAlgebra
  let φ' : Localization.Away t →ₐ[A] ℂ := ⟨IsLocalization.Away.lift t u.isUnit, fun _ => IsLocalization.Away.lift_eq _ _ _⟩
  let ψ' : Localization.Away t →ₐ[A] ℂ := ⟨IsLocalization.Away.lift t v.isUnit, fun a =>
    (IsLocalization.Away.lift_eq _ _ _).trans (RingHom.congr_fun e a).symm⟩
  have i : ∀ s, φ' (algebraMap B _ s) = φ s := IsLocalization.Away.lift_eq t u.isUnit
  have j : ∀ s, ψ' (algebraMap B _ s) = ψ s := IsLocalization.Away.lift_eq t v.isUnit
  have k : ∑ i, φ (z (.inl i)) * ψ (z (.inr i)) = φ t ^ n * ψ t ^ n * ∑ i ∈ S, φ' i.1 * ψ' i.2 := by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← i (z _), ← j (z _), c, c, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, i, j, map_pow, map_pow, mul_mul_mul_comm]; rfl
  refine ⟨fun q => k.trans ?_, fun q => k.trans (mul_eq_zero_of_right _ (by_contra fun n => q (RingHom.ext fun s => ?_)))⟩
  · subst q
    rw [show ∑ i ∈ S, φ' i.1 * ψ' i.2 = 1 by simpa using congrArg φ' b, mul_one]
  · have := congrArg (Algebra.TensorProduct.productMap φ' ψ') (a (algebraMap B _ s))
    rw [map_mul, map_zero, mul_eq_zero, or_iff_left (by simpa using n)] at this
    exact (by simpa [sub_eq_zero, i, j] using this : ψ s = φ s).symm
variable {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} (h : m.Num_100 V K π s p) (hp : p.Prime)
include h hp
theorem small_range_observable {a : m.A V ⊤} (n : a ∉ m.map_aeval_eq_zero_of_ker_le V ⊤) : ∃ x, m.WittCoordinateLift V x ∧ m.cartier_image_condition Alg_100 x ∧ V.valuation (T.ev x a) = 1 := by
  obtain ⟨w, u⟩ := h.pow_dvd_of_mem_sup_span
  letI := (T.ι.comp (algebraMap Alg_100 T.R)).toAlgebra
  let r : Option m.κ → m.A V ⊤ := fun o => o.elim a fun i => ⟨_, m.coordinate_mem_of_irreducible_chart V i⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_generic_extension (K := Alg_100) w hp.ne_zero (by simpa using (u.valuation_map_lt_one_iff_2 p).2 (by simpa using h.derivation_of_leibniz_1.1))
    (fun o => T.ι (r o)) fun o => (u _).1
  have h_le_4472 : ∀ o, w.valuation (T.ι (r o)) = 1 → V.valuation (y o) = 1 := fun o q =>
    (is_unit_at_iff_valuation_eq_one V ((u.algebraic_relation_of_cofinite_specializations _).1 (y2 o).1)).2 fun l => q.not_lt ((y2 o).2.1 ((u.valuation_map_lt_one_iff_2 _).2 l))
  obtain ⟨c, k, v⟩ := h.exists_character_of_unit_valuation u
  replace v := fun i q => h_le_4472 (some i) ((monomial_valuation_one_iff T.ι w (fun i => (u (r (some i))).1) c).1 v i q)
  obtain ⟨x, e⟩ := m.specialize_of_kernel_inclusion (MvPolynomial.aeval fun o => (r o).1) ((Algebra.ofId Alg_100 ℂ).comp (MvPolynomial.aeval y)) m.op.1 (fun P =>
    (Algebra.adjoin_le (S := ThetaLevelHypotheses m.Γ) (Set.range_subset_iff.2 fun o => m.mem_of_mem_function_space (r o).2)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩))
    (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := fun o => (r o).1) (⟨T.ι, fun _ => rfl⟩ : T.R →ₐ[Alg_100] T.Ω) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, mixed_anticommutator_eq_scaled_delta _ this.symm, map_zero]) (fun i => .X (some i)) (fun i => MvPolynomial.aeval_X _ _)
    ⟨c, k, fun i q => by simpa using window_unit_ne_zero (v i q)⟩
  replace e : ∀ o, T.ev x (r o) = y o := fun o => by simpa using (e (.X o)).symm
  exact ⟨x, witt_coordinate_lift_iff.2 ⟨fun i => Set.mem_of_eq_of_mem (e (some i)) ((u.algebraic_relation_of_cofinite_specializations _).1 (y2 _).1), c, k, fun i q => (congrArg _ (e (some i))).trans
    (v i q)⟩, fun i => Set.mem_of_eq_of_mem (e (some i)) (y _).2, (congrArg _ (e none)).trans (h_le_4472 none (u.exists_adjoin_coeffs_of_valuation_cover n))⟩
theorem exists_finsupp_of_integral_evaluations {a : m.A V ⊤} (n : a ∉ m.map_aeval_eq_zero_of_ker_le V ⊤) (k : G ∈ has_prescribed_valuation_exponents T) (i : ∀ g ∈ m.Γ, ∀ x, G (g • x) = G x)
    (b : ∀ x, m.WittCoordinateLift V x → m.cartier_image_condition Alg_100 x → V.valuation (T.ev x a) = 1 → G x ∈ V) :
    ∃ l : T.R →₀ ℂ, (∀ u ∈ l.support, l u ∈ V ∧ u ∈ m.A V ⊤) ∧ ∀ x, G x = ∑ u ∈ l.support, l u * T.ev x u := by
  classical
  obtain ⟨S, li, e⟩ := h.homogeneous_relation_of_graded_vanishing
  replace e := e ⊤ le_top
  have ind : ∀ (N : AddSubgroup T.R), S ⊆ N → (∀ c : Alg_100, c.1 ∈ V → ∀ f ∈ N, c • f ∈ N) → ∀ f ∈ m.A V ⊤, f ∈ N := fun N a b f q =>
    Submodule.span_induction (p := fun f _ => f ∈ N) a (zero_mem _) (fun _ _ _ _ => add_mem) (by
      rintro ⟨_, c, q, rfl⟩ x _ r; exact Set.mem_of_eq_of_mem (Algebra.smul_def c x).symm (b c q.1 x r)) ((e f).1 q)
  obtain ⟨r, c, f, fx, q⟩ := exists_evaluation_linear_combination k i
  obtain ⟨l, l1, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ (v := fun f x => T.ev x f) (s := S) (x := G)).1 (by
    let N := ((Submodule.span ℂ ((fun f x => T.ev x f) '' S)).restrictScalars Alg_100).comap (LinearMap.pi fun x => (T.ev x).toLinearMap)
    rw [show G = ∑ i, c i • fun x => T.ev x (f i) from funext fun x => by simp [q]]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (show f i ∈ N from ?_)
    obtain ⟨d, g, -, z⟩ := h.continuous_at_gram_of_coordinates (fx i)
    exact z ▸ N.smul_mem d (ind N.toAddSubgroup (fun _ t => Submodule.subset_span ⟨_, t, rfl⟩) (fun c _ _ => N.smul_mem c) _ g.2))
  have exists_square_decomposition_of_quartic : ∀ u ∈ l.support, u ∈ m.A V ⊤ := fun u t => (e u).2 (Submodule.subset_span (l1 t))
  have ev : ∀ x, Finsupp.linearCombination ℂ (fun f x => T.ev x f) l x = ∑ u ∈ l.support, l u * T.ev x u := fun x => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨l, fun u t => ⟨?_, exists_square_decomposition_of_quartic u t⟩, ev⟩
  obtain ⟨u₀, t₀, homogeneous_relation_matrix⟩ := l.support.exists_max_image (fun u => V.valuation (l u)) ⟨u, t⟩
  have n₀ := Finsupp.mem_support_iff.1 t₀
  obtain ⟨d, d1, d2, d3⟩ := exists_residue_specialization (V := V) (fun u : l.support => ⟨l u / l u₀, (V.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (homogeneous_relation_matrix u u.2) zero_le)⟩) (Pi.single ⟨u₀, t₀⟩ 1) (by simp [Pi.single_apply, apply_ite Subtype.val, n₀])
  obtain ⟨ρ, r1, r2⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[Alg_100] Alg_100) (li.notMem_span (l1 t₀)) 1
  have add_le_mul_add_div : ∀ u ∈ S, ρ u = if u = u₀ then 1 else 0 := fun u t => by
    split_ifs with z
    exacts [z ▸ r2, LinearMap.congr_fun r1 ⟨u, Submodule.subset_span ⟨u, ⟨t, z⟩, rfl⟩⟩]
  have g1 : ∑ u, d u • u.1 ∈ m.A V ⊤ := sum_mem fun u _ => Algebra.smul_def (d u) u.1 ▸ mul_mem (m.derivation_variable_mem_supported (d1 u)) (exists_square_decomposition_of_quartic u u.2)
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := small_range_observable h hp (a := a * ⟨_, g1⟩) fun z => (h.linear_dependence_of_minpoly_degree_bound.mem_or_mem z).elim n fun z => by
    obtain ⟨w, u⟩ := h.pow_dvd_of_mem_sup_span
    obtain ⟨c, g, g2, lift_compatibility_of_intertwining⟩ := h.continuous_at_gram_of_coordinates (m.mem_of_mem_function_space g1)
    have := (u _).2.2 z
    simp only [lift_compatibility_of_intertwining, Algebra.smul_def c, map_mul, u.exists_adjoin_coeffs_of_valuation_cover g2, mul_one, u.valuation_map_lt_one_iff_2] at this
    have level_subgroup_of_matrix_and_polynomial : (ρ g).1 ∈ V := ind (V.toSubring.toAddSubgroup.comap ((Algebra.linearMap Alg_100 ℂ).comp ρ).toAddMonoidHom) (fun u t => by
      change (ρ u).1 ∈ V; rw [add_le_mul_add_div u t]; split_ifs; exacts [V.one_mem, V.zero_mem]) (fun c t f z => by
        change (ρ _).1 ∈ V; rw [map_smul]; exact mul_mem t z) _ g.2
    refine this.ne (valuation_factors_eq_one_of_mul_eq_one ((V.valuation_le_one_iff _).1 this.le) level_subgroup_of_matrix_and_polynomial ((congrArg _ ?_).trans d2)).1
    refine (congrArg Subtype.val ((ρ.map_smul c g).symm.trans (congrArg ρ lift_compatibility_of_intertwining.symm))).trans ?_
    rw [map_sum, AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun u _ => by simp [add_le_mul_add_div u (l1 u.2), Pi.single_apply, apply_ite Subtype.val, Subtype.ext_iff]
  obtain ⟨cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := valuation_factors_eq_one_of_mul_eq_one (m.eval_mem_of_generators_mem_1 x1.1 _ a.2) (m.eval_mem_of_generators_mem_1 x1.1 _ g1) ((congrArg _ (map_mul _ _ _)).symm.trans cubic_parameter_bound)
  have := d3 (fun u => ⟨_, m.eval_mem_of_generators_mem_1 x1.1 _ (exists_square_decomposition_of_quartic u u.2)⟩) (fun u => mem_algebraicClosure_iff.2 (is_algebraic_eval_of_cartier_image deformed_anticommutator _)) (by simpa [Algebra.smul_def] using delta_le_initial_mul_pow_two)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_coe_sort _ fun u => l u * T.ev x u, ← ev, map_div₀] at this
  exact (V.valuation_le_one_iff _).1 ((homogeneous_relation_matrix u t).trans ((eq_of_div_eq_one this).ge.trans ((V.valuation_le_one_iff _).2 (b x x1 deformed_anticommutator cubic_parameter_bound))))
omit h hp
theorem analytic_integral_condition_holds : analytic_integral_condition_1 := by
  rintro T m V p ⟨hp, K, π, s, -, h⟩ A o le ⟨l, exists_unique_adic_variable_lift⟩ u hu ⟨x₀, i₀, j₀⟩ r a f fx norm_sq_mul_pow_le_sum_of_squares c k
  obtain ⟨n, ι, _, x, y, e⟩ := localization_specialization_agreement (etale_comp_localization_of_away_map (exists_unique_adic_variable_lift c k ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩ rfl).1)
  rw [filtration_inf_bound] at e
  haveI := m.lie_germ_compatible o
  haveI := Fintype.ofFinite (m.lie_germ_condition A)
  let F : T.X → ℂ := fun z => ∑ i, a i * T.ev z (f i)
  let γ : m.lie_germ_condition A → T.G := fun q => q.out.1⁻¹
  have g : ∀ q, γ q ∈ m.Γ := fun q => inv_mem q.out.2
  have fa : ∀ t ∈ A, ∀ z, F (t • z) = F z := fun t q z => by simp only [F, eval_smul_of_invariant (fx _) q]
  have rc : ∀ t f, (fun z => T.ev (t • z) f) ∈ has_prescribed_valuation_exponents T := fun (t : T.G) f => Algebra.subset_adjoin ⟨T.ρ t⁻¹ f, by simp only [eval_action, inv_inv]⟩
  choose b evr_100 blm_100 using fun i => exists_finsupp_of_integral_evaluations h hp (a := ⟨u, hu⟩) (G := fun z => ∑ q, T.ev (γ q • z) (y i) * F (γ q • z))
    (fun z => (eval_specialization_eq_eval_1 i₀.1 z).ne j₀) (Set.mem_of_eq_of_mem (by ext; simp [F]) (sum_mem fun q (_ : q ∈ Finset.univ) => mul_mem (rc (γ q) (y i))
      (sum_mem fun j (_ : j ∈ Finset.univ) => (has_prescribed_valuation_exponents T).smul_mem (rc (γ q) (f j)) (a j)))) (fun t q z => Eq.symm (Fintype.sum_equiv
        (MulAction.toPerm (⟨t, q⟩ : m.Γ)) _ _ fun w => by
          obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) (⟨t, q⟩ * w.out)
          have : γ (MulAction.toPerm (⟨t, q⟩ : m.Γ) w) • t • z = d.1.1⁻¹ • γ w • z := by
            rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]; simp [γ, e, mul_smul]
          rw [this, fa d.1.1⁻¹ (A.inv_mem d.2), eval_smul_of_invariant (g := d.1.1⁻¹) (m.sum_smul_div_pow_mem.1 (y i).2).1 (A.inv_mem d.2)]))
    fun z q t v => sum_mem fun w _ => mul_mem (eval_mem_of_generators_mem (q.smul (g w)).1 (y i).2) (norm_sq_mul_pow_le_sum_of_squares _ (q.smul (g w))
      (fun j => Set.mem_of_eq_of_mem (eval_smul_of_invariant (m.mem_subgroup_space_of_mem_top j) (g w) z) (t j)) ((congrArg _ (eval_smul_of_invariant (m.mem_of_mem_function_space hu) (g w) z)).trans v))
  have key : ∀ z, T.ev z (m.compare_compatible_matrix_images c) ^ (n + n + 1) * F z = ∑ i, ∑ u ∈ (b i).support, b i u * T.ev z (m.compare_compatible_matrix_images c * x i * u) := fun z => by
    by_cases z0 : T.ev z (m.compare_compatible_matrix_images c) = 0
    · simp [z0]
    have local_congruence_of_intertwining := fun q => eval_smul_of_invariant (m.mem_of_mem_function_space (m.mem_submonoid_of_conjugate_period_lattice (K := ⊤) V c)) (g q) z
    replace e := fun q => e ((T.ev z : T.R →+* ℂ).comp (m.B V A).subtype) ((T.ev (γ q • z) : T.R →+* ℂ).comp (m.B V A).subtype) z0
      ((local_congruence_of_intertwining q).trans_ne z0) (RingHom.ext fun t => (eval_smul_of_invariant (f := (Subring.inclusion l t).1) (by rw [filtration_inf_bound]; exact m.mem_of_mem_function_space t.2) (g q) z).symm)
    have ist_101 : ∀ q, γ q ∈ A ↔ q = (1 : m.Γ) := fun q => by
      rw [← q.out_eq', QuotientGroup.eq, q.out_eq', mul_one]; rfl
    simp only [map_mul, mul_left_comm (b _ _), ← Finset.mul_sum, ← blm_100, mul_assoc, pow_succ']
    simp only [Finset.mul_sum, ← mul_assoc (T.ev z (x _).1)]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single ((1 : m.Γ) : m.lie_germ_condition A) (fun q _ t => ?_) (by simp), ← Finset.sum_mul, fa _ ((ist_101 _).2 rfl), pow_add]
    · exact congrArg (_ * ·) (congrArg (· * _) (((e _).1 (RingHom.ext fun t => (eval_smul_of_invariant (m.sum_smul_div_pow_mem.1 t.2).1 ((ist_101 _).2 rfl) z).symm)).trans
        (congrArg (_ * · ^ n) (local_congruence_of_intertwining _))).symm)
    refine (Finset.sum_mul _ _ _).symm.trans (mul_eq_zero_of_left ((e q).2 fun w => t ((ist_101 q).1 (m.mem_of_fixed_evaluations (x := z) o le (g q) fun f r => ?_))) _)
    obtain ⟨n, s⟩ := h.exists_pow_mul_mem hp r
    simpa [hp.ne_zero, eq_comm] using RingHom.congr_fun w ⟨_, s⟩
  let ε := (Fintype.equivFin (Σ i, (b i).support)).symm
  refine ⟨_, _, fun j => ⟨_, (evr_100 _ _ (ε j).2.2).1⟩, fun j => ⟨_, mul_mem (mul_mem (l (m.mem_submonoid_of_conjugate_period_lattice V c)) (x (ε j).1).2) (l (evr_100 _ _ (ε j).2.2).2)⟩,
    fun z => (key z).trans (Eq.trans ?_ (ε.sum_comp fun j => b j.1 j.2 * T.ev z (m.compare_compatible_matrix_images c * x j.1 * j.2)).symm)⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_coe_sort _ _).symm

end finite_scale_index.integer_exponent_data.B
