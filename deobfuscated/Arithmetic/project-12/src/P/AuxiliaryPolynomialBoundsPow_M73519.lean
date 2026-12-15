module

public import P.TensorPowerHeightBound_M38209
public import P.SquareCornerBounds_M96319

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegralPrimeSums
variable {V : Type} {satisfies_polynomial_system_1 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)] [∀ v, Fintype (Wo v)]

abbrev polynomial_system_family (satisfies_polynomial_system_1 Wo : V → Type) (m ν : ℕ) : Type := (∀ s : IndependentTriple V m, Fin ν → satisfies_polynomial_system_1 s.1.2 × Wo s.1.2) → ℚ

abbrev triple_block_equiv (y : V → double_block_equiv) (m : ℕ) (s : IndependentTriple V m) : double_block_equiv := indexed_block_value y s.1

def polynomial_solution_bound (T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (m R ν : ℕ) (a : polynomial_system_family satisfies_polynomial_system_1 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ

variable {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def auxiliary_polynomial_bounds_pow (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem integral_condition_product {a : ι → polynomial_system_family satisfies_polynomial_system_1 Wo m ν} (h : ∀ i, polynomial_solution_bound T m R ν (a i)) (w : Fin n → ι) :
    polynomial_solution_bound T m R (n * ν) fun x => rational_array_evaluation a w fun s => auxiliary_polynomial_bounds_pow _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h_loc_10794, h'⟩ := (independent_triple_family T m R).exists_binary_weight_reduction n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', h_loc_10794, funext fun x => ?_⟩
  rw [h', rational_array_evaluation]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem polynomial_solution_bound.exists_unit_factorization_at_simple_root {a : polynomial_system_family satisfies_polynomial_system_1 Wo m ν} (h : polynomial_solution_bound T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : polynomial_system_family satisfies_polynomial_system_1 Wo m (n * ν), polynomial_solution_bound T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : IndependentTriple V m → double_block_equiv), G.val (is_term_eval_section a' p) = n * G.val (is_term_eval_section a p) := by
  have e : rational_weight_compatibility (fun x => rational_array_evaluation (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => auxiliary_polynomial_bounds_pow _ n ν (x s))
      (exists_uniform_valuation_bound_of_is_algebraic n a) := rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => auxiliary_polynomial_bounds_pow _ n ν) fun _ => rfl
  exact ⟨_, integral_condition_product (fun _ => h) _, e.2.exists_residue_specialization.local_factor_congruence (siegel_pow_ne_zero h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem uniform_bound_on_compact_flats [Nonempty V] (h0 : T ≠ 0) (y : V → double_block_equiv) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (h_loc_3150 : ∀ G ∈ K, differential_order_condition G T y c) (hs : ∀ G ∈ K, s < G.val (is_term_eval_section T y)) (m : ℕ) :
    ∃ (r finset_spec : ℕ), 0 < finset_spec ∧ ∀ ν, finset_spec ∣ ν → ∃ a : Fin r → polynomial_system_family satisfies_polynomial_system_1 Wo m ν, (∀ i, polynomial_solution_bound T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (is_term_eval_section (a i) (triple_block_equiv y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : polynomial_system_family satisfies_polynomial_system_1 Wo m ν, polynomial_solution_bound T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (is_term_eval_section a (triple_block_equiv y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, wed_100⟩ := flat_differential_order_estimate G h0 y (h_loc_3150 G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ wed_100⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a nonvanishing_on_closed_ball_of_frequently ha wed_100 using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (is_term_eval_section (a G) (triple_block_equiv y m))})
    (fun G => isOpen_lt continuous_const (Flat.continuous_coordinate_eval _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, wed_100 _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : polynomial_system_family satisfies_polynomial_system_1 Wo m ν', (polynomial_solution_bound T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (is_term_eval_section (a G) (triple_block_equiv y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (is_term_eval_section a' (triple_block_equiv y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (nonvanishing_on_closed_ball_of_frequently G).exists_unit_factorization_at_simple_root (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem word_evaluation_exp_bound {a : ι → polynomial_system_family satisfies_polynomial_system_1 Wo m ν} (ha : ∀ i, polynomial_solution_bound T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : rational_family_order_bound T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(rational_array_evaluation a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := integral_condition_product ha w
  have := abs_eval_le_exp_height (u := u) hT hR hθ fun s => (auxiliary_polynomial_bounds_pow _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem integral_congruence_estimate (F : Flat) (y : V → double_block_equiv) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (is_term_eval_section Y y) ≤ F.val (is_term_eval_section T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.half_support_integral (triple_block_equiv y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → polynomial_system_family satisfies_polynomial_system_1 Wo m ν), (∀ i, polynomial_solution_bound T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, SquareCornerBounds F (triple_block_equiv y m) (rational_array_evaluation a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (is_term_eval_section T y) + Flat.half_support_integral y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := integral_flat_evaluation_bound F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := integral_condition_product ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : BasedComparisonFamily (fun z => A fun s => (auxiliary_polynomial_bounds_pow _ n ν).symm (z s)) A :=
    BasedComparisonFamily.sub' (fun _ => (auxiliary_polynomial_bounds_pow _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (auxiliary_polynomial_bounds_pow _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun eva_108 => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (auxiliary_polynomial_bounds_pow _ n ν).symm (z s)
  · refine (F.exists_residue_specialization res _).trans ((h4 (res.local_factor_congruence eva_108)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end Ari_102.FiniteConfigurations.IntegralPrimeSums
