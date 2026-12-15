import P.ExistsEquivariantPeriodAction_M47078
import P.TrdegOfIndependentCoordinatePolynomial_M72208
import P.Core_M13217

namespace NumberFieldEmbeddings_1.SeparatingFormFamily

open ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData DualLieFrames.T

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : SeparatingFormFamily g k C Γ)

private theorem odd_power_product_relation {F : V (Fin g) → ℂ} (h : X.LatticeThetaFunction F) :
    period_function_condition_1 X.Ω (X.map.comp (index_to_vector g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, eve_101⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, valuation_estimate_smul, scale_estimate_real_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (eve_101 _ hl) (16 • a), trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, smul_add, sym_nsmul_left, sym_nsmul_right]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure RelativeSlopeMeasure (Y : ComplexTorusAction g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (chain_of_injective_reindexing a) = 0
  action_eq_iff_map_action_eq : ∀ σ (a a' : auxiliary_index_type (Fin g)), Y.action σ a = a' ↔ X.action σ (X.map (chain_of_injective_reindexing a)) = X.map (chain_of_injective_reindexing a')

theorem exists_preimage_of_nsmul_kernel {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, chain_of_injective_reindexing a = x :=
  exists_preimage_of_multiple_mem n₀ (mem_lattice_iff_exists_embedding.2 (X.integral _ h))

theorem exists_relative_slope_measure : ∃ Y, X.RelativeSlopeMeasure Y := by
  let π := X.map.comp (index_to_vector g)
  have up (l) (hl : l ∈ NondegenerateAdjointRepresentation (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) : ∃ n : ℕ, n ≠ 0 ∧ X.map (n • chain_of_injective_reindexing a) = 0 ∧ X.map (n • chain_of_injective_reindexing b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨n, n₀, hn⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
    have e {c} {m : ℕ} (h : m • c ∈ NondegenerateAdjointRepresentation (Fin g)) : X.map ((k * m) • chain_of_injective_reindexing c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], map_nsmul_zero_of_dvd (e hm) (dvd_mul_right _ _),
      map_nsmul_zero_of_dvd (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.exists_preimage_of_nsmul_kernel n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ := finite_place_sum.ControlledFiberMap.exists_equivariant_lift_preserving_subgroup ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action) (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : auxiliary_index_type (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have mat_109 {σ n a a'} (h : TranslatedFrame (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • chain_of_injective_reindexing a)) = X.map ((n : ℝ)⁻¹ • chain_of_injective_reindexing a') := by
    simpa [π, index_to_vector, reindex_smul_1] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.exi_130, X.ne_zero, fun a h => IntegralPolynomials_4.mem_adjoint_representation_iff.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := mat_109 h
    replace h' := mat_109 h'
    rw [← nsmul_inv_cast_smul n₀ (chain_of_injective_reindexing a), ← mul_smul] at ha
    rw [← nsmul_inv_cast_smul n₀ (chain_of_injective_reindexing b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← substitution_reindex, ← substitution_reindex, ← nsmul_inv_cast_smul n₀ (chain_of_injective_reindexing a),
      ← nsmul_inv_cast_smul n₀ (chain_of_injective_reindexing b), ← nsmul_inv_cast_smul n₀ (chain_of_injective_reindexing a'), ← nsmul_inv_cast_smul n₀ (chain_of_injective_reindexing b')]
    generalize (_ : ℝ) • chain_of_injective_reindexing a = x, (_ : ℝ) • chain_of_injective_reindexing b = y, (_ : ℝ) • chain_of_injective_reindexing a' = x', (_ : ℝ) • chain_of_injective_reindexing b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) : X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := sym_integral_on_kernel (show X.map (U x - x') = 0 by rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((action_preserves_torsion_iff (hU y hb).1 _).2 hb)
    obtain ⟨v, wed_100⟩ := sym_integral_on_kernel ((action_preserves_torsion_iff h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, AdjointGeneratingTriple.sym_add_left_2] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, AdjointGeneratingTriple.sym_add_right_1, sym_nsmul_left, sym_nsmul_right] at e hu wed_100 ⊢
    refine ((congrArg (fun t => σ.1 (ex t)) (by push_cast; ring)).trans e).trans (AdjointGeneratingTriple.ex_eq_of_sub_even (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu, ← wed_100]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.matrix_pair_compatibility_of_transform σ 0
    refine ⟨16, by norm_num, _, fun z => ?_, _, X.odd_power_product_relation (base_estimate_is_theta_function 0), X.odd_power_product_relation hF, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 (X.exi_130.reduction_ne_zero_of_even (m := 2) (by decide) (by decide) 0)
      have e : field_range_le_of_ratios_generate (0 : FiniteRelationWitnesses (Fin g) (16 * k)) = 0 := by ext <;> simp [field_range_le_of_ratios_generate]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • field_range_le_of_ratios_generate b)
      rw [nsmul_inv_cast_smul (by norm_num), base_estimate_of_norm_transform, e, if_pos (show derivation_coordinate_condition _ _ from fun l _ => ⟨0, by simp [sym]⟩),
        AdjointGeneratingTriple.period_action_zero] at this
      exact hb (by simp [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, nsmul_inv_cast_smul N₀] using c N _ _ N₀ (by rwa [sq, mul_smul, nsmul_inv_cast_smul N₀]) (mat_109 h)

noncomputable def eval_weighted_homogeneous_scale {t : ℕ} (t₀ : t ≠ 0) : SeparatingFormFamily g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  exi_130 := X.exi_130
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ a)⟩
  integral a h := X.integral a (by rw [← nsmul_inv_cast_smul t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← nsmul_inv_cast_smul t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U => Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)), (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : ComplexTorusAction g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.RelativeSlopeMeasure Y)
include h

theorem RelativeSlopeMeasure.lattice_theta_function_scale_iff {F : V (Fin g) → ℂ} : period_function_condition_1 Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.eval_weighted_homogeneous_scale t₀).LatticeThetaFunction F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : trdeg_of_independent_coordinate_polynomials ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      trdeg_of_independent_coordinate_polynomials 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2]
    congr 2
    push_cast
    ring
  rw [period_function_condition_1, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using differentiable_germ_smul (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ _))).trans ((h.mem_iff l).1 hl))) _)⟩
  · have := differentiable_germ_smul k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a => congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.exists_preimage_of_nsmul_kernel one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : chain_of_injective_reindexing b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← nsmul_inv_cast_smul t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem RelativeSlopeMeasure.invariant_spanning_family_criterion {ι : Type} {ψ : ι → V (Fin g) → ℂ}
    (form : ∀ i, period_function_condition_1 Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (integral_solution_of_inverse_matrices : ∀ F, period_function_condition_1 Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, galois_period_compatibility σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.eval_weighted_homogeneous_scale t₀).TranslationInvariantForms fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.lattice_theta_function_scale_iff t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (action_preserves_torsion_iff e _).2 ha
    obtain ⟨x, hx⟩ := X.exists_preimage_of_nsmul_kernel (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.exists_preimage_of_nsmul_kernel (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : V (Fin g)} {x} (hx : chain_of_injective_reindexing x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = chain_of_injective_reindexing (n • x) := by
      rw [reindex_nsmul_1, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, reindex_nsmul_1, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : TranslatedFrame (Y.action σ) n (n • x) (n • x') := by
      rw [TranslatedFrame, smul_comm, smul_comm _ n, nsmul_inv_smul n₀, nsmul_inv_smul n₀, h.action_eq_iff_map_action_eq, hx, hx']
      exact e
    obtain ⟨y, hy⟩ := Y.exists_finite_congruence_representatives_1 σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.difference_mem_of_theta_approx (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.exists_integer_substitution hl (move.nsmul_mem_of_mem_kernel n₀ mem)
    beta_reduce
    rw [value hx, value hx', ComplexTorusAction.action_apply_reindexed (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (chain_of_injective_reindexing (n • x')), trdeg_of_independent_coordinate_polynomials, reindex_add, sym_reindex_eq_substitution, auxiliary_substitution_nsmul_left, ← substitution_smul_right, hz,
      AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), AdjointGeneratingTriple.ex_zero_2, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (integral_solution_of_inverse_matrices _ ((h.lattice_theta_function_scale_iff t₀).2 (base_estimate_is_theta_function b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.eval_weighted_homogeneous_scale t₀).base_estimate_of_norm_transform b) ▸ this

end NumberFieldEmbeddings_1.SeparatingFormFamily
