import P.InvariantSiegelFamily_M82902
import P.ExistsBoundAfterMatrixMap_M24552

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations.is_metric_interpolant
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.dist_le_of_observable_family_close.T

theorem trdeg_of_independent_coordinate_polynomials {G B : Type} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B] (Q : Ideal B) [hQ : Q.IsPrime]
    (n : (Nat.card G : B) ∉ Q) (t : B) (h : ∀ g : G, (∀ b, g • b ∈ Q ↔ b ∈ Q) → g • t - t ∈ Q) :
    ∃ a c : B, (∀ g : G, g • a = a) ∧ (∀ g : G, g • c = c) ∧ c ∉ Q ∧ c * t - a ∈ Q := by
  classical
  let D : Subgroup G :=
    { carrier := {g | ∀ b, g • b ∈ Q ↔ b ∈ Q}
      mul_mem' := fun {g g'} a a' b => by rw [mul_smul, a, a']
      one_mem' := fun b => by rw [one_smul]
      inv_mem' := fun {g} a b => by rw [← a, smul_inv_smul] }
  have ex : ∀ g : G, ∃ u, u ∉ Q ∧ (g ∉ D → g • u ∈ Q) := fun g => by
    by_cases k : g ∈ D
    · exact ⟨1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, fun k' => (k' k).elim⟩
    by_contra z
    have map_zeta_ratio_inv_action : ∀ b, g • b ∈ Q → b ∈ Q := fun b a => by_contra fun a' => z ⟨b, a', fun _ => a⟩
    have determinant_product_equations_of_fintype : ∀ (j : ℕ) b, g ^ j • b ∈ Q → b ∈ Q := fun j => by
      induction j with
      | zero => intro b a; rwa [pow_zero, one_smul] at a
      | succ j ih => intro b a; rw [pow_succ', mul_smul] at a; exact ih b (map_zeta_ratio_inv_action _ a)
    refine k fun b => ⟨map_zeta_ratio_inv_action b, fun a => determinant_product_equations_of_fintype (orderOf g - 1) _ ?_⟩
    rwa [← mul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, one_smul]
  choose u u1 mem_subfield_of_algebraic_sequence using ex
  have valuation_eq_uniformizer_pow_2 : ∀ {ι : Type} [Fintype ι] (f : ι → B), (∀ i, f i ∉ Q) → ∏ i, f i ∉ Q := fun f k a =>
    let ⟨i, _, b⟩ := Ideal.IsPrime.prod_mem_iff.1 a; k i b
  let v : B := ∏ δ : D, δ.1 • ∏ g, u g
  have v0 : v ∉ Q := valuation_eq_uniformizer_pow_2 _ fun δ k => valuation_eq_uniformizer_pow_2 u u1 ((δ.2 _).1 k)
  have v1 : ∀ g ∈ D, g • v = v := fun g k => by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, k⟩ : D)) _ _ fun δ => (mul_smul _ _ _).symm
  have v2 : ∀ g, g ∉ D → g • v ∈ Q := fun g k => by
    rw [Finset.smul_prod']
    refine Ideal.IsPrime.prod_mem_iff.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [OneMemClass.coe_one, one_smul, Finset.smul_prod']
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨g, Finset.mem_univ _, mem_subfield_of_algebraic_sequence g k⟩
  have exists_uniform_adjoint_residual_bound : ∀ (b : B) (g : G), g • ∑ g' : G, g' • b = ∑ g' : G, g' • b := fun b g => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun δ => (mul_smul _ _ _).symm
  refine ⟨∑ g : G, g • (v * t), ∑ g : G, g • v, exists_uniform_adjoint_residual_bound _, exists_uniform_adjoint_residual_bound _, fun k => ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D),
      Q.add_mem_iff_left (sum_mem fun g a => v2 g (Finset.mem_filter.1 a).2),
      Finset.sum_congr rfl fun g a => v1 g (Finset.mem_filter.1 a).2, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card] at k
    obtain ⟨j, e⟩ := D.card_subgroup_dvd_card
    exact n (by rw [e, Nat.cast_mul]; exact Q.mul_mem_right _ ((hQ.mem_or_mem k).resolve_right v0))
  · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    rw [smul_mul', ← mul_sub]
    by_cases k : g ∈ D
    · exact Q.mul_mem_left _ (by rw [← neg_sub]; exact neg_mem (h g k))
    · exact Q.mul_mem_right _ (v2 g k)

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {A : Subgroup T.G}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem exists_valuation_adapted_coordinates (h : m.Num_100 V K π s p) (hp : p.Prime) (u : m.ValuationIntegralityCriterion V w) (l : m.Ari_100 A) (n : ¬ p ∣ A.relIndex m.Γ) (t : m.B V A)
    {f f' : T.R} (a : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) (a' : f' ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) (pair_eq_code_of_equality : f' ≠ 0) (k : w.valuation (T.ι t.1 ^ p - T.ι f / T.ι f') < 1) :
    ∃ b ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, ∃ c ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, w.valuation (T.ι t.1 - T.ι b / T.ι c) < 1 := by
  obtain ⟨G, _, _, _, q, qs, -, cd, ac⟩ := l.exists_ring_model_of_galois_rat_func V
  obtain ⟨Q, hQ, mQ⟩ := u.exists_common_valuation_denominator A
  have h_loc_20493 : ∀ b : m.B V A, T.ι b.1 ∈ w := fun b => u.int (m.sum_smul_div_pow_mem.1 b.2).2
  have h_loc_3339 : (p : m.B V A) ∈ Q := (mQ _).2 (by simpa using (u.valuation_map_lt_one_iff_2 (p : Alg_100)).2 (by simpa using h.derivation_of_leibniz_1.1))
  have h_loc_20795 : (Nat.card G : m.B V A) ∉ Q := fun z => by
    obtain ⟨x, y, e⟩ := Nat.Coprime.cast (R := m.B V A) ((hp.coprime_iff_not_dvd (n := Nat.card G)).2 (cd ▸ n))
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (e ▸ add_mem (Q.mul_mem_left _ h_loc_3339) (Q.mul_mem_left _ z)))
  obtain ⟨c, hc, r, hr, c1, e⟩ := h.exists_column_choice_for_det_product le_rfl u a a' pair_eq_code_of_equality (by
    have := sub_mem (pow_mem (h_loc_20493 t) p) ((w.valuation_le_one_iff _).1 k.le)
    rwa [sub_sub_cancel] at this)
  have up : ∀ y ∈ m.B V m.Γ, ∃ y' : m.B V A, y'.1 = y ∧ ∀ g : G, g • y' = y' := fun y z =>
    ⟨⟨y, m.sum_smul_div_pow_mem.2 ⟨fun g x => (m.sum_smul_div_pow_mem.1 z).1 g (l.le x), (m.sum_smul_div_pow_mem.1 z).2⟩⟩, rfl, fun g => by
      obtain ⟨g, rfl⟩ := qs g
      rw [ac]; exact Subtype.ext ((m.sum_smul_div_pow_mem.1 z).1 g g.2)⟩
  obtain ⟨c, rfl, c2⟩ := up c hc
  obtain ⟨r, rfl, r2⟩ := up r hr
  have i0 : T.ι f' ≠ 0 := (map_ne_zero_iff _ local_inclusion_injective).2 pair_eq_code_of_equality
  have shifted_commutator_sandwich_eq_zero : c * t ^ p - r ∈ Q := (mQ _).2 (by
    have e' := congrArg T.ι e
    rw [map_mul, map_mul] at e'
    have : T.ι (c * t ^ p - r).1 = T.ι c.1 * (T.ι t.1 ^ p - T.ι f / T.ι f') := by
      rw [mul_sub, ← mul_div_assoc, e', mul_div_cancel_right₀ _ i0]; simp
    rwa [this, map_mul, c1, one_mul])
  obtain ⟨b, d, blm_100, d2, d0, mul_106⟩ := trdeg_of_independent_coordinate_polynomials Q h_loc_20795 t fun g z => by
    have mul_106 := (z _).2 shifted_commutator_sandwich_eq_zero
    rw [smul_sub, smul_mul', smul_pow', c2, r2] at mul_106
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := sub_mem mul_106 shifted_commutator_sandwich_eq_zero
    rw [sub_sub_sub_cancel_right, ← mul_sub] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    have scaled_product_le_scaled_sq := (hQ.mem_or_mem ad_mul_vec_eq_inclusion_mul_ad_mul_projection).resolve_left fun y => ((mQ _).1 y).ne c1
    have connected_invariant_open_comparison : (p : m.B V A) ∣ (g • t - t + t) ^ p - (g • t - t) ^ p - t ^ p := by
      obtain ⟨y, e⟩ := exists_add_pow_prime_eq hp (g • t - t) t
      rw [e, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
      simp only [mul_assoc, dvd_mul_right]
    rw [sub_add_cancel] at connected_invariant_open_comparison
    have card_orthogonal_set_le := sub_mem scaled_product_le_scaled_sq (Q.mem_of_dvd connected_invariant_open_comparison h_loc_3339)
    exact hQ.mem_of_pow_mem p (by convert card_orthogonal_set_le using 1; ring)
  have exi_145 : ∀ y : m.B V A, (∀ g : G, g • y = y) → y.1 ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := fun y z g x =>
    congrArg Subtype.val ((ac ⟨g, x⟩ y).symm.trans (z _))
  have d1 : w.valuation (T.ι d.1) = 1 := (is_unit_at_iff_valuation_eq_one w (h_loc_20493 d)).2 (mt (mQ d).2 d0)
  have d3 : T.ι d.1 ≠ 0 := fun z => by simp [z] at d1
  refine ⟨_, exi_145 b blm_100, _, exi_145 d d2, ?_⟩
  have : T.ι t.1 - T.ι b.1 / T.ι d.1 = T.ι (d * t - b).1 / T.ι d.1 := by
    rw [eq_div_iff d3, sub_mul, div_mul_cancel₀ _ d3, mul_comm]; simp
  rw [this, map_div₀, d1, div_one]
  exact (mQ _).1 mul_106

theorem transform_mem_conjugate_space (Φ : T.R ≃ₐ[Alg_100] T.R) {f : T.R} (a : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) : T.ι (Φ f) ∈ AffineLieMorphism T ⊤ (adjoint_conjugate_bracket_coordinates m Φ) :=
  m.generated_subring_le (V := ⊤) (K := ⊤) (S := (AffineLieMorphism T ⊤ (adjoint_conjugate_bracket_coordinates m Φ)).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨k, trivial⟩, rfl⟩, congrArg T.ι (Φ.commutes c).symm⟩)
    (fun i => Subfield.subset_closure ⟨_, .inr ⟨i, rfl⟩, rfl⟩) (m.lie_span_eq_top a)
theorem exists_ratio_of_fixed_sections (Φ : T.R ≃ₐ[Alg_100] T.R) {y : T.Ω} (a : y ∈ AffineLieMorphism T K (adjoint_conjugate_bracket_coordinates m Φ)) :
    ∃ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, ∃ f' ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, f' ≠ 0 ∧ y = T.ι (Φ f) / T.ι (Φ f') := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Subfield.mem_closure_iff.1 a
  have le : Subring.closure (T.ι '' ((T.algebraic_relation_of_cofinite_specializations ⊤ K : Set T.R) ∪ adjoint_conjugate_bracket_coordinates m Φ)) ≤ (ThetaLevelHypotheses m.Γ).toSubring.map (T.ι.comp (Φ : T.R →+* T.R)) :=
    Subring.closure_le.2 (by
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      exacts [⟨_, (ThetaLevelHypotheses m.Γ).algebraMap_mem c, congrArg T.ι (Φ.commutes c)⟩, ⟨_, m.mem_subgroup_space_of_mem_top i, rfl⟩])
  obtain ⟨f, k, rfl⟩ := le hb
  obtain ⟨f', k', rfl⟩ := le hc
  by_cases z : f' = 0
  · exact ⟨0, (ThetaLevelHypotheses m.Γ).zero_mem, 1, (ThetaLevelHypotheses m.Γ).one_mem, one_ne_zero, by simp [z]⟩
  · exact ⟨f, k, f', k', z, rfl⟩

theorem hol_100 (ins : graded_family_bound_of_height_growth) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) : tripotent_valuation_extension_condition := by
  intro T m m' V p s g Φ x cr sl N o galois_valuation_estimate exists_alg_equiv_of_fixed_values
  by_contra n
  obtain ⟨ist_101, ite_101, ite_102⟩ := ins T m m' V p s g Φ cr
  obtain ⟨w, u', map_zeta_ratio_inv_action⟩ := ite_102 x sl
  obtain ⟨u, eta_100⟩ := ite_101 w u' map_zeta_ratio_inv_action
  obtain ⟨hp, K, π, s', -, h⟩ := cr.g_of_lefschetz_and_symmetric_operators.2.2.1
  have l : m'.Ari_100 (N ⊓ m'.Γ) := ⟨(T.up N o).2.1 _ m'.op.1, inf_le_right, by rwa [Subgroup.inf_subgroupOf_right]⟩
  have pb : ∀ y f, T.ev y (Φ.symm f) = T.ev (g⁻¹ • s⁻¹ • y) f := fun y f => by
    have := cr.pb.1 (g⁻¹ • s⁻¹ • y) (Φ.symm f)
    rw [Φ.apply_symm_apply, smul_inv_smul, smul_inv_smul] at this
    exact this.symm
  have fx : ∀ i, Φ.symm (m.z i) ∈ T.exists_base_coordinates_of_galois_stable_line (N ⊓ m'.Γ) := fun i γ a => eq_of_agree_on_eigenvectors fun y => by
    rw [eval_action, pb, pb]
    conv_rhs => rw [← m.mem_subgroup_space_of_mem_top i _ (exists_alg_equiv_of_fixed_values γ a.1 a.2), eval_action]
    rw [← T.adjoint_commutator_estimate]
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  have ex : ∀ f, (T.ext Φ.toRingEquiv).toRingHom (T.ι f) = T.ι (Φ f) := fun f => ext_apply_inclusion _ f
  obtain ⟨K₁, π₁, r₁, -⟩ := norm_kronecker_eq_mul.1 T V p _ hp h.derivation_of_leibniz_1.1 eta_100 0 Fin.elim0 Fin.elim0 fun i => i.elim0
  have H : ∀ i, ∃ y ∈ AffineLieMorphism T ⊤ (adjoint_conjugate_bracket_coordinates m' Φ), w.valuation (T.ι (m.z i) - y) < 1 := fun i => by
    obtain ⟨a, ha, k⟩ := r₁.2.1 (T.ι (m.z i)) (Subfield.subset_closure ⟨_, .inr (.inr ⟨i, rfl⟩), rfl⟩) (u (projective_filtration_family m V i)).1
    obtain ⟨f, hf, f', hf', pair_eq_code_of_equality, rfl⟩ := exists_ratio_of_fixed_sections Φ ha
    obtain ⟨b, hb, c, hc, k'⟩ := exists_valuation_adapted_coordinates h hp u' l (by rwa [Subgroup.inf_relIndex_right]) ⟨_, m'.sum_smul_div_pow_mem.2 ⟨fx i, ist_101 i⟩⟩ hf hf' pair_eq_code_of_equality
      (by rwa [bilinear_operation_bound, comap_valuation_lt_one_iff_3, map_sub, map_pow, map_div₀, ex, ex, ex, Φ.apply_symm_apply])
    rw [bilinear_operation_bound, comap_valuation_lt_one_iff_3, map_sub, map_div₀, ex, ex, ex, Φ.apply_symm_apply] at k'
    exact ⟨_, div_mem (transform_mem_conjugate_space Φ hb) (transform_mem_conjugate_space Φ hc), k'⟩
  choose y mixed_anticommutator_eq_scaled_delta y2 using H
  obtain ⟨K₂, π₂, r₂, h_le_4472⟩ := norm_kronecker_eq_mul.1 T V p _ hp h.derivation_of_leibniz_1.1 eta_100 _ (fun _ => adjoint_conjugate_bracket_coordinates m' Φ) (fun j => y ((Fintype.equivFin m.κ).symm j))
    fun j => mixed_anticommutator_eq_scaled_delta _
  obtain ⟨b, hb⟩ := r₂.2.2
  exact (y2 b).not_ge (hb _ (by simpa using h_le_4472 (Fintype.equivFin m.κ b)))

end finite_scale_index.IntegralValuations.is_metric_interpolant
