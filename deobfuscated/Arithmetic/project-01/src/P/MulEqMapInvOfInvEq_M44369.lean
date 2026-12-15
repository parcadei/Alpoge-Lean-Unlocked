import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

namespace IntegralZeroSetBounds

section h_arg_1017

variable {g : ℕ}

noncomputable def period_real_linear_map (Ω : Matrix (Fin g) (Fin g) ℂ) : V (Fin g) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := eve_101 Ω
  map_add' a b := by
    ext i
    simp only [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, Pi.add_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_expression_eq_scale (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : period_real_linear_map Ω a = eve_101 Ω a := rfl

theorem period_real_linear_map_injective {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) : Function.Injective (period_real_linear_map Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : a.1 = 0 := by
    have hm : (Ω.map Complex.im) *ᵥ a.1 = 0 := by
      ext i
      have := congrArg Complex.im (congrFun ha i)
      simpa [matrix_expression_eq_scale, eve_101, complex_of_rooted_direction_system, mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using this
    by_contra eva_108
    have := h.2.dotProduct_mulVec_pos eva_108
    rw [hm, dotProduct_zero] at this
    exact lt_irrefl _ this
  have h2 : a.2 = 0 := by
    ext i
    have := congrFun ha i
    simp only [matrix_expression_eq_scale, eve_101, complex_of_rooted_direction_system, h1, Pi.add_apply, Pi.zero_apply] at this
    simpa [mulVec, dotProduct, complex_of_rooted_direction_system] using this
  exact Prod.ext h1 h2

theorem linear_independent_smul_generator : Module.finrank ℝ (V (Fin g)) = Module.finrank ℝ (Fin g → ℂ) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

noncomputable def period_linear_equiv {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) : V (Fin g) ≃ₗ[ℝ] (Fin g → ℂ) :=
  LinearEquiv.ofBijective (period_real_linear_map Ω) ⟨period_real_linear_map_injective h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank linear_independent_smul_generator).1 (period_real_linear_map_injective h)⟩

noncomputable def mul_eq_map_inv_of_inv_eq {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) : V (Fin g) →ₗ[ℝ] V (Fin g) :=
  (period_linear_equiv h).symm.toLinearMap ∘ₗ (Complex.I • LinearMap.id) ∘ₗ (period_linear_equiv h).toLinearMap

theorem scale_complex_structure {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (v : V (Fin g)) :
    eve_101 Ω (mul_eq_map_inv_of_inv_eq h v) = Complex.I • eve_101 Ω v := by
  have := (period_linear_equiv h).apply_symm_apply (Complex.I • eve_101 Ω v)
  exact this

theorem eq_complex_structure_of_period_eq {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) {v w : V (Fin g)} (hw : eve_101 Ω w = Complex.I • eve_101 Ω v) :
    w = mul_eq_map_inv_of_inv_eq h v :=
  period_real_linear_map_injective h (by rw [matrix_expression_eq_scale, matrix_expression_eq_scale, hw, scale_complex_structure])

theorem span_range_eq_top : Submodule.span ℝ (Set.range (chain_of_injective_reindexing : auxiliary_index_type (Fin g) → V (Fin g))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : x = ∑ i, x.1 i • chain_of_injective_reindexing ((Pi.single i 1, 0) : auxiliary_index_type (Fin g)) +
      ∑ i, x.2 i • chain_of_injective_reindexing ((0, Pi.single i 1) : auxiliary_index_type (Fin g)) := by
    ext j <;> simp only [chain_of_injective_reindexing, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp [Pi.single_apply] <;>
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)] <;> simp
  rw [hx]
  exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end h_arg_1017

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {Y : ComplexTorusAction g' k' Γ}

theorem complex_structure_intertwine_2 (ψ : Hom Y X) (w : V (Fin g')) : ψ.real (mul_eq_map_inv_of_inv_eq Y.exi_130 w) = mul_eq_map_inv_of_inv_eq X.exi_130 (ψ.real w) := by
  obtain ⟨N, hN⟩ := ψ.linear
  refine eq_complex_structure_of_period_eq X.exi_130 ?_
  rw [hN, scale_complex_structure, hN, mulVec_smul]

def hom_polynomial_submodule (φ : Hom Y X) : Submodule ℚ (auxiliary_index_type (Fin g)) := ⨆ ρ : Hom X X, LinearMap.range (ρ.comp φ).exists_bounded_rational_representation

theorem real_span_reindex (φ : Hom Y X) (ρ : Hom X X) (w : V (Fin g')) :
    ρ.real (φ.real w) ∈ Submodule.span ℝ (chain_of_injective_reindexing '' (hom_polynomial_submodule φ : Set (auxiliary_index_type (Fin g)))) := by
  have key : Submodule.span ℝ (Set.range (chain_of_injective_reindexing : auxiliary_index_type (Fin g') → V (Fin g'))) ≤
      (Submodule.span ℝ (chain_of_injective_reindexing '' (hom_polynomial_submodule φ : Set (auxiliary_index_type (Fin g))))).comap (ρ.real ∘ₗ φ.real) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨(ρ.comp φ).exists_bounded_rational_representation c, Submodule.mem_iSup_of_mem ρ ⟨c, rfl⟩, ?_⟩
    show chain_of_injective_reindexing (ρ.exists_bounded_rational_representation (φ.exists_bounded_rational_representation c)) = ρ.real (φ.real (chain_of_injective_reindexing c))
    rw [φ.real_reindex, ρ.real_reindex]
  exact key (span_range_eq_top ▸ Submodule.mem_top)

theorem reindex_add (a b : auxiliary_index_type (Fin g)) : chain_of_injective_reindexing (a + b) = chain_of_injective_reindexing a + chain_of_injective_reindexing b := map_add matrix_to_period a b

theorem indexing_zero : chain_of_injective_reindexing (0 : auxiliary_index_type (Fin g)) = 0 := map_zero matrix_to_period

theorem hom_image_admissible (φ : Hom Y X) : rational_subspace_condition X.Ω (hom_polynomial_submodule φ) := by
  intro v wed_100 w hw
  rw [eq_complex_structure_of_period_eq X.exi_130 hw]
  have key : Submodule.span ℝ (chain_of_injective_reindexing '' (hom_polynomial_submodule φ : Set (auxiliary_index_type (Fin g)))) ≤
      (Submodule.span ℝ (chain_of_injective_reindexing '' (hom_polynomial_submodule φ : Set (auxiliary_index_type (Fin g))))).comap (mul_eq_map_inv_of_inv_eq X.exi_130) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.iSup_induction _ (motive := fun u : auxiliary_index_type (Fin g) =>
      mul_eq_map_inv_of_inv_eq X.exi_130 (chain_of_injective_reindexing u) ∈ Submodule.span ℝ (chain_of_injective_reindexing '' (hom_polynomial_submodule φ : Set (auxiliary_index_type (Fin g))))) hu ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      show mul_eq_map_inv_of_inv_eq X.exi_130 (chain_of_injective_reindexing (ρ.exists_bounded_rational_representation (φ.exists_bounded_rational_representation c))) ∈ _
      rw [← ρ.real_reindex, ← φ.real_reindex, ← complex_structure_intertwine_2 ρ, ← complex_structure_intertwine_2 φ]
      exact real_span_reindex φ ρ _
    · rw [indexing_zero, map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [reindex_add, map_add]
      exact add_mem hx hy
  exact key wed_100

theorem bot_admissible : rational_subspace_condition X.Ω ⊥ := by
  intro v wed_100 w hw
  have height_cons_one_le_sum : v = 0 := by
    simpa [indexing_zero] using wed_100
  rw [eq_complex_structure_of_period_eq X.exi_130 hw, height_cons_one_le_sum, map_zero]
  exact zero_mem _

theorem smul_not_mem_period_subgroup (cut : explicit_inequalities_dedekind_condition) (X : ComplexTorusAction g k Γ) (a : V (Fin g)) (ν : ℕ) (g₀ : g ≠ 0)
    (finset_spec : ν ≠ 0) (hs : torus_action_condition X (.range fun ρ : Hom X X => ρ.real a)) : ν • a ∉ X.period_subgroup_locus := by
  intro ha
  have ne : (⊥ : Submodule ℚ (auxiliary_index_type (Fin g))) ≠ ⊤ := by
    intro h
    have h1 : ((Pi.single ⟨0, Nat.pos_of_ne_zero g₀⟩ 1, 0) : auxiliary_index_type (Fin g)) ∈ (⊥ : Submodule ℚ (auxiliary_index_type (Fin g))) :=
      h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 := congrArg (fun x : auxiliary_index_type (Fin g) => x.1 ⟨0, Nat.pos_of_ne_zero g₀⟩) h1
    simp at h2
  obtain ⟨r, r₀, eval_append_rename_right, F, F₀, hF, hz⟩ := cut g k Γ X ⊥ ν ne finset_spec bot_admissible
  refine F₀ (hs r r₀ eval_append_rename_right F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ 0 (zero_mem _) ?_
  rw [sub_zero, ← map_nsmul]
  exact ρ.real_map_mem_period_subgroup_1 ha

theorem hom_image_eq_top (cut : explicit_inequalities_dedekind_condition) (X : ComplexTorusAction g k Γ) (a : V (Fin g)) (ν : ℕ) (finset_spec : ν ≠ 0)
    (hs : torus_action_condition X (.range fun ρ : Hom X X => ρ.real a)) (φ : Hom Y X) (b : V (Fin g'))
    (hb : ν • a - φ.real b ∈ X.period_subgroup_locus) : hom_polynomial_submodule φ = ⊤ := by
  by_contra ne
  obtain ⟨r, r₀, eval_append_rename_right, F, F₀, hF, hz⟩ := cut g k Γ X (hom_polynomial_submodule φ) ν ne finset_spec (hom_image_admissible φ)
  refine F₀ (hs r r₀ eval_append_rename_right F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ _ (real_span_reindex φ ρ b) ?_
  rw [← map_nsmul, ← map_sub]
  exact ρ.real_map_mem_period_subgroup_1 hb

def torus_action_compatibility (X : ComplexTorusAction g k Γ) (σ : Γ) (p : ℕ) (x : auxiliary_index_type (Fin g)) : Prop :=
  ∃ s : ℕ, p ^ s • (X.action σ (x : auxiliary_index_type (Fin g) ⧸ X.lattice) - (x : auxiliary_index_type (Fin g) ⧸ X.lattice)) = 0

theorem weighted_coordinate_set_add {σ : Γ} {p : ℕ} {x y : auxiliary_index_type (Fin g)} (hx : torus_action_compatibility X σ p x) (hy : torus_action_compatibility X σ p y) :
    torus_action_compatibility X σ p (x + y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s + t, ?_⟩
  have e₁ : ∀ z : auxiliary_index_type (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ s • p ^ t • z := fun z => by rw [pow_add, mul_smul]
  have e₂ : ∀ z : auxiliary_index_type (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ t • p ^ s • z := fun z => by
    rw [pow_add, mul_comm, mul_smul]
  rw [QuotientAddGroup.mk_add, map_add, add_sub_add_comm, smul_add, e₂, hs, e₁, ht, smul_zero, smul_zero, add_zero]

theorem hom_preserves_polynomial_condition {σ : Γ} {p : ℕ} (hp : p.Prime) (hY : Y.prime_action_condition σ p) (ψ : Hom Y X) (c : auxiliary_index_type (Fin g')) :
    torus_action_compatibility X σ p (ψ.exists_bounded_rational_representation c) := by
  obtain ⟨m₁, h_arg_2121, hm₁⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem c
  have hm : (k' * m₁) • c ∈ Y.lattice := by
    rw [mul_smul]
    exact Y.exponent _ hm₁
  obtain ⟨s, m', hm', h_loc_21093⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero Y.ne_zero h_arg_2121) p hp.one_lt.ne'
  have eventually_distance_bound_of_rationality : Nat.Coprime (p ^ s) m' := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hm')
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 eventually_distance_bound_of_rationality
  have h_loc_17113 : ((k' * m₁ : ℕ) : ℤ) • c ∈ Y.lattice := by rw [natCast_zsmul]; exact hm
  have hc : c = (u * (p ^ s : ℕ) : ℤ) • c + (v * m' : ℤ) • c := by rw [← add_smul, huv, one_smul]
  have h1 : ((m' • ((u * (p ^ s : ℕ) : ℤ) • c) : auxiliary_index_type (Fin g')) : auxiliary_index_type (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : ((m' : ℤ) * (u * (p ^ s : ℕ))) = u * ((k' * m₁ : ℕ) : ℤ) := by rw [h_loc_21093]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem h_loc_17113 u
  have commuting_period_relation := ψ.action σ _ _ (hY m' _ hm' (by rw [← QuotientAddGroup.mk_nsmul]; exact h1))
  have h2 : (((p ^ s) • ((v * m' : ℤ) • c) : auxiliary_index_type (Fin g')) : auxiliary_index_type (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : (((p ^ s : ℕ) : ℤ) * (v * m')) = v * ((k' * m₁ : ℕ) : ℤ) := by rw [h_loc_21093]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem h_loc_17113 v
  obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (Y.action σ ((v * m' : ℤ) • c : auxiliary_index_type (Fin g')))
  have eventually_exists_adjoint_slice := ψ.action σ _ _ hc'.symm
  have h3 : ((p ^ s • (c' - (v * m' : ℤ) • c) : auxiliary_index_type (Fin g')) : auxiliary_index_type (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, hc', ← map_nsmul,
      ← QuotientAddGroup.mk_nsmul, h2, map_zero, zero_sub, neg_eq_zero]
  refine ⟨s, ?_⟩
  have h4 := (QuotientAddGroup.eq_zero_iff _).2 (ψ.lattice _ ((QuotientAddGroup.eq_zero_iff _).1 h3))
  rw [map_nsmul, map_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub] at h4
  conv_lhs => rw [hc, map_add, QuotientAddGroup.mk_add, map_add, commuting_period_relation, eventually_exists_adjoint_slice]
  rw [add_sub_add_left_eq_sub]
  exact h4

theorem prime_condition_of_hom {φ : Hom Y X} (htop : hom_polynomial_submodule φ = ⊤) {σ : Γ} {p : ℕ} (hp : p.Prime)
    (hY : Y.prime_action_condition σ p) : X.prime_action_condition σ p := by
  intro n y hn hy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx : x ∈ hom_polynomial_submodule φ := htop ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ : torus_action_compatibility X σ p x := by
    refine Submodule.iSup_induction _ (motive := torus_action_compatibility X σ p) hx ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      exact hom_preserves_polynomial_condition hp hY (ρ.comp φ) c
    · exact ⟨0, by simp⟩
    · intro x y hx hy
      exact weighted_coordinate_set_add hx hy
  have hn' : n • (X.action σ (x : auxiliary_index_type (Fin g) ⧸ X.lattice) - (x : auxiliary_index_type (Fin g) ⧸ X.lattice)) = 0 := by
    rw [smul_sub, ← map_nsmul, hy, map_zero, sub_zero]
  have eventually_distance_bound_of_rationality : Nat.Coprime (p ^ s) n := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)
  have h1 : addOrderOf (X.action σ (x : auxiliary_index_type (Fin g) ⧸ X.lattice) - (x : auxiliary_index_type (Fin g) ⧸ X.lattice)) ∣ 1 :=
    eventually_distance_bound_of_rationality.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hs) (addOrderOf_dvd_of_nsmul_eq_zero hn')
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  rw [one_smul] at h2
  exact sub_eq_zero.1 h2

end IntegralZeroSetBounds

theorem eventually_transfer_to_alg_closed_fields : explicit_inequalities_dedekind_condition → IntegralZeroSetBounds := by
  intro cut g k Γ X a ν g₀ finset_spec hs
  refine ⟨IntegralZeroSetBounds.smul_not_mem_period_subgroup cut X a ν g₀ finset_spec hs, fun g' k' Y φ b hb S hY => ?_⟩
  intro e p _ ι σ γ hp hσ hγ
  exact IntegralZeroSetBounds.prime_condition_of_hom (IntegralZeroSetBounds.hom_image_eq_top cut X a ν finset_spec hs φ b hb) Fact.out (hY e p ι σ γ hp hσ hγ)

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
